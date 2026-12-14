import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1

section RedScope
-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
second largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

/-- Candidates with largest element 154, second largest 148 to 149. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 154 ≤ a → a ≤ 154 → 148 ≤ b → b ≤ 149 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 154, second largest 150. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 154 ≤ a → a ≤ 154 → 150 ≤ b → b ≤ 150 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  by_cases c1 : b ≤ 149
  · exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
end RedScope

namespace ChildH1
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
  | 1,1 => (1,4,89,0x4040404040404040404280400000000000000000000010101010101010101010a02)
  | 1,2 => (1,8,89,0x40404041004000000000000000000000000010101010101010108030000000000000000010081c040404040404040404281000000000000000000000010101010101010101010a03)
  | 1,3 => (1,16,89,0x4040804000000000000000000000000000000000001010103030000000000000000000000000000000000404040c1010000000000000000004020a000000000000000101020600000000000000000000000000000000404040404141c000000000000000004020f0101010101010101030a060000000000000000010083c040404040404040404281c00000000000000000000010101010101010101010a04)
  | 1,4 => (1,32,89,0x4040400000000000000000000000000000000000001010203000000000000000000000000000000000000000040414000000000000000006020a0000000000000001030206000000000000000001008380000000000000004040820000000000000000000000000000000000000010102090000000000000000000000000000000000404040c10280000000000000000040216000000000000010101030b00000000000000018181050000000000404040c0c142c0000000000000004060418000000000001010103040c0000000000000000010086800000000000000040408340000000000000000000000000000000000010101030d0000000000000000010086800000404040404040c1c3000000000000404040608150101010101010101030a0b0000000000000000010085c000404040404040404282800000000000000000000000101010101010101010905)
  | 1,5 => (1,52,97,0x404082c00000000000000000000000000000000000000000001010d00000000000000000001808680000000000000000040c083800000000000000000004021e00000000000000010101030f00000000000000000000000000000000000000000040c084000000000000000060606061e00000000000001030303041000000000000000010181818880000000000000004040c0c4800000000000000000606042400000000000000000303021300000000000000000101010a00000000000000000040c0850000000000000000000000000000000000000000000010115000000000000000000000000000000000000000000404085400000000000000000000000000000000000000010103031600000000000000000001008b8000000000000000404040c5c00000000000000000606042c00000000000100010303051700000000000000010101818b8000000000404040c0c0c1858000000000404040606060c2800000000010101030303061500000000000000000181810b0000000000000000c0c0c0c5800000000000000040606062e00000000000001010303041700000000000001010101820b000000000000000000008045c000000000000000000000000000000000000000000010116000000000000000000000000000000000000000000004045400000000000000000004022a00000000000001010103041400000000000001010101820940004040404040c0c0c0c2c3c000000000000040404040820010000000001010101020a100000000000000000000100878000000000000000004040834000000000000000000000000000000000001010101010506)
  | 1,6 => (7,82,105,0x40484000000000000000000000602420000000000000000000103022200000000000000000000010091800000000000000000404040c8c000000000000000000000000000000000000000000000103022400000000000000000181818191800000000000000040c0c0c10900000000000000000040406064a0000000000000001010303042500000000000000000001818113000000000000000000c0c0c0c9800000000000004040606060a4a000000000000000103030304260000000000000000000101811300000000000000004040c0c109400000000000006060606060a4600000000000003030303030524000000000000018181818182928000000000000000c0c0c0c10980000000000000006060606084c000000000000000303030304270000000000000001818181821400000000000000c0c0c0c0c14a000000000000000000006060452000000000000000000000301290000000000000000000181811400000000000000000000c0c08a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010129000000000000000000000000000000000000000000000040c08a8000000000000000000000402560000000000000000010101032b0000000000000000000181811500000000000000000040c0c0cac000000000000000004040606560000000000010101030303062a0000000000010101018181831400000000000040404040c0c18a40000000000000000060606065200000000000003030303030528000000010101818181818184134040c0c0c0c0c0c0c0c0c0c308c0004040404060606060606144800000000000202020303030625000000000000000101818182128000000000000000008080c0c980000000000000000000606044c00000000000000020202030425000000000000000000000100930000000000000000000000000000000000000000000000000000000000000000000000001010223000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004023e0000000000000000010103031e0000000000000001010101820e0000000040404040c0c0c0c2064000000000000000404040408340000000000000000010101031c)
  | 1,7 => (42,119,66,0x30303034b00000040c0c0c1130000000020203034d0000004040c0c1134000000000303024e00000000c0c0c0d38000202030303054d00000040c0c0c1138000000000203024e0000004040c0c1134000303030303054b0000c0c0c0c0c1530000303030303054d0000c0c0c0c0c1534000003030303044e0000c0c0c0c0c153b030303030303074dc0c0c0c0c0c0c1d38000003030303044e00000000c0c0c0d34000003030303044b00000000c0c0c0d30000003030303044c00000000c0c0c0d2c0000030303030449c0c0c0c0c0c0c1d1b03030303030307470000c0c0c0c0c152000000303030304490000c0c0c0c0c1524000003030303044a000000c0c0c0c112c000303030303054b0000000000c0c0930000000000003014c0000000000c0c092c000000000303024c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c052000000000000000000000000000000000000000000030302480000000000c0c0924000000020203034900000040c0c0c112000000203030304460000004040c0c111c00000003030303470000c0c0c0c0c151800020203030305470000004040c0c1124000000000002014b)
  | 1,8 => (159,160,18,0x3019a)
  | 2,1 => (1,8,73,0x40404041004000004040404040a040002020202020206030000000000000180818000404040404041810000204040404040c09020202020202020803)
  | 2,2 => (1,16,74,0x1010103010000000000408080c0800000000000202020300000000000000000000000010101010405040000000080808081014000000000202030306000000000000c100818000001010101040507000080808080810181e02020202020205080600000000000000c041c0001010101010106070000408080808081819020202020202020804)
  | 2,3 => (1,32,82,0x1010100000000000000808080800000000000002020203000000000000000000000000000000000010102050000000000000081408140000000000020203030600000000000000010041c000000000001010403080000000000808081810200000000002020306040900000000000000c1008280000000000010406030a000000000000808100c2c0000000000020202030b0000000000000182408280000010000010407060b000000000000808140c300000000000030303030c000000000000c0c100c340000000101010405050d000080000080814181c300000000000020306030d000000000000c0c180c340000010101040406060c8080408081010101c24280202000001020205080b0000000000000000c042c0000000001010101040a00000000004040808102001000002020202020805)
  | 2,4 => (1,57,89,0x180838000000000000000014042000000000000000040a0412000000000000000203020a00000000000000020401050000000000000001020082c00000000000000040c0418000000000000000205020d000000000000000204010680000000000000010180838000000000000040408061e000000000000020202030f0000000000000000000000000000000000000001c04400000000000040a161c081e00000000000003090c0310000000000000018305018880000000000000c141c0c48000000000404080a0c0a240000000000000103070313000000000000000083810a0000000000000001420085000000000000000020c042a0000000000000105080315000000000002038406020a000000000041014203014540000000004040a0a120a2c00000000030303070c0516000000000180818385028b8000000000010101c20105c00000004040a0c14180c2c00000000000204080a0417000000000001028304020b8000000000c1018181814580000040606080e1a200e28000000010102050b0e0615000000000000000304810b0000000000004101c281058000000000000040a10062e0000000000000203060317000000000000810202020b0000000000000000810085c000000000000000806042e0000000000000003070216000000000001820384020a000000000000408141c1054000000000000040a0e062a00000000020204050705140000000181818282838309404000c0c1014141824283c00000002020406060a0c20000000000000010204031000000000000000000180878000000000000000004043400000000000000040404140000000002020202020506)
  | 2,5 => (8,87,82,0xa011f000000000001c282c0c7c00000306080b1014061e000000c101c203c50187c0000000305060d1105200000000000c18283c108400000000070a0f140421000000000001c30480c880000000000040a0f0323000000000001828380c8c000000000001060a03240000000000000283c089000000000080b0f120423000000000002830400c900000000000000a0d0225000000000000028340894000000000000000a012600000000000001c24089800000005050707080525000000000001010180c98000000000003040703260000000000014344c0c940000000b0f141b1b05230000000182c405c6c149000000004070d14170525000000000181c4854109800000000060813160426000000000001c404c0c9c0000000000000a0f02280000000000014283c0ca0000000000003070a0329000000000001024280ca4000000050506090a0528000000000000c18280ca4000000000000030a022a0000000000000042808a80000000000000002012b0000000000000001c04ac000000000002070b032a00000000000000c2808ac000000000001040a032b000000000001828340ca8000000060a0f1014052800000001428303c4c14a400000000050a0d11042a0000000102428384c14a80000000407080c0f052b0000008101c24283818ac02050507080a0e13082a000080c101818243c1cac0000000103070c0f052b00000000c2024303414a8000707090b0c11130728000000c182424303018a4000003030609090b0629000000c0c1824242c18a000030307090a0b0c0726c142024242c38585c248c02060606090b1115082400000000c1420304414940000000003080c12042500000000000001c2c089800000000000006090226000000000101c243010940000000000040509032600000000000001420089800000000000003060225000000000000c10140c8c0000000000000001012400000000000000000000000000000000000000000000000000000000240484000000000006090a031e00000000000001020087c0000000000000708021f000000000000c1c200c780000000303050707051c0000000040810100c14700000000000000201021e)
  | 2,6 => (46,128,68,0x1b01470000000001b1b02480000000181b1b034900012151b1b1b054900f1014171b1b064aa0c0e1112181b074b70b0e10121b1b074b0070b0e10151b064c007090b0f131b064c6090d10141b1b074b0060a0e111b1b064c000090d0f1b1b054d0000a0d101b1b054d00008090c101b054e007070a0e111b064e000090d10121b054d0000000001115024e0000000000011014e0000000001b1b024d0000e1b1b1b1b054b0000000001b1b024c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001013024d0000f10111212054b0000000000e10024c000000000000e014c0000000000e11024b0000b0e1b1b1b0549f121b1b1b1b1b074600d1b1b1b1b1b06470001b1b1b1b1b0548000001b1b1b1b0449000001b1b1b1b0449000000b1b1b1b044a0000000001b1b024b0000000001b1b024b0000000001b1b024c0000000001b1b024c0000000101b1b034b0000000001b1b024c000000000001b014d000000000001b014d000000000000e014e000000000090c024e0000000000d10024d0000000000a0d024e000000000000d014e0000000000b0d024d00009090a0b0c054b000000000080b024c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d014b00000000000000000000000000000a014c000000000060a024b00000090b0e12044900a0d1114141b06460000b0f12131b0547000000b0e111b0448000000c0e121b0448000000a0d11150449000070b0e121505490080c1012141b0648000060b0d10140549000090b0d10140549003090a0d0f1106490000004070b0c044b0000000000609024d0000000000003014f)
  | 2,7 => (171,172,21,0x1b019a)
  | 3,1 => (1,16,89,0x40408040000000000000004040404000000000000000203020300000000000001818181820000000000010101010101000000000020608080a0a0a0000000002030303050506000000000000000203010300000000000000404140c1c00000000000404040c080e00000003020303060606060000000000818181818283800000004080c0c1010181c000406060808080808100d0103030303030303030a04)
  | 3,2 => (1,32,81,0x4040804000000000000000402040000000000000003010300000000000001818102000000000000010100814000000000608080a080a00000000020203060406000000000000000300838000000000000041408200000000000040410061000000000000303070309000000000000018201050000000000000142408280000000000040a0c06160000000003040609040b0000008283030505030500000000c18181c1c142c00000004080e0c100a180000020305060809060c00000001818183848286800000c0c10101c241834020608080808101410180002030303030509070d00000000000202040186800000004041414241430000402040c0c12120e140000000002030606040b00000000818181818285800000004080c1010142800000606080808080c1103030303030303030905)
  | 3,3 => (1,59,90,0x1004180000000000000003060206000000000000000001c041c000000000000000107020800000000000000008140824000000000000000303020a00000000000000010280828000000000000000309020b00000000000000000180430000000000000000007010d00000000000000018300834000000000000000009010e0000000000000000020043c00000000000004080c030f00000000000001024240c4000000000000406090e041000000000018282c383c143c000000000408090b0c051000000000000101c2834104400000000000404070d0412000000000101820303c144800000002040607090f061300000000c0c0c182434185000000003040407090e06140000000001010101028145400000000000003080c031500000000000182830481050000000000004070b10041500000000000001818300c5800000000000203090e0416000000000000010202c0c5c000000000000040609031700000000000001834480c58000000000000000b0e0217000000000000010282c0c5c000000000508090e110516000141c20303c3c4c4c205000000406080c0c0f1007150000000101c242034341858000000000506090a0a05160000000000010181c28105c000000010304060a0c0617000000010181c2430341858000000000407070a0d051700000001018181c2834185c000104060607080b0d081680c08141c2020202c38285000020204070706080c08150040c0c10080c101c28245402020000010306070a09140000000000c1018182c1448000000010407080c0c060f00000000004101020241440000000000002030606041000000000000080c0c0c103c000000000001020304040d000000000080c1010101428000000000001020202040a)
  | 3,4 => (11,98,91,0x30045c000000000000000609810c0000000000000070d1103190000000000810181e2a0a32000000000101c2438541468000000000002848608820d800000000000406090e041c000000000000608142a083800000000000000c20380c74000000000000000306010f0000000000000040a0e031e0000000000000000e18043e0000000000000002030087c000000000003060b0e020f0000000000006091319041f000000000000a0c202c0840000000000000014304c0c8400000000000006080b81908000000000000000c12022200000000000000000180246000000000000000003c048c0000000000000000000000000000000000000000000000000000000000242e3c0646000000000000000005804900000000000000000000000000000000000000001301250000000000000000018024c000000000000000304c0898000000000006098c8e021280000000000000c161903260000000000000183030064c000000000405454687c1494000008888c0d8f1090839180000000c151a1a1e1f0624000000000242a2e34380a4a00000000000485058641098000000000009098a8b0213000000000000a0f11160427000000000000c14202c08500000000000c20404c6414a000000000000406098b0214800000000080c101316052900000001218202832380c5000000002028344c586c18a4000000000306088b0c8295000000006090f13151a062a000000004121a1e222c0c560000000202434404c5c18ac000304858688898a8d041500005070a0b0c0f1115082b80c0c0c101216161822145601410181c202838485c24a802828385868a0b8d0f84940000004070b0f14181c07290000000080e161a26320c54000000408182c3c4c641ca800000000000305870b02158000000000005090d11042b0000000000c101a22300a54000000000001818344410ac00000000000003068881958000000000000000b0f022a000000000000022303a06500000000000000003c4c08a40000000000000008888114800000000000008111203280000000001c1e262e380a4c00034444c5868687c7c208c00058586898b8b8d8e041200000000b0e1113161906250000000161c22222a2c0c4a0000000002c3838484c1498000000000005858806821300000000000050b0b0d042500000000000000a0a16064c00000000000000c202c0c980000000000010305868212800000000060b0d10110523000000000000a12141e0848000000000001024303c109000000000020405868802918000004080a0b0b0f10072140a0c0c121418181616143e00000000c181824281c1884000000000000820303021180000000000000001020225)
  | 3,5 => (59,145,70,0x90bc091000000001e2227034500000064708090111801316191d2125064630404c546474841d1cc0f12161a1c2007473c505860708cbc1d1800c1012171e2406470024303840587419200000b0d12181d05480000002840546c1124000070c10161d054900202c4060708419200060b0f16191d0649101c30485c6c781d2400d14161a1d1f06484c60687488bcbc1d1801317191f2f2f0647003c4c5874bcbc19200000012191e2f0449000000546c7cbc11240000012171d2f044a000000004468740d2c000000f14191e044b000000384458681130000000010141a034c00000040506cbc112c000000d11161a044c00000000004c5c093400000000f1317034d00000000000000000000000000000000000000000000000480534000000000000f014e0000000000000000000000000000000000000000000bcbcbc0d2c000000000002f014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcbcbc0d2c0000000002f2f024c0000000000bcbc09300000000002f2f024b0000bcbcbcbcbc1526f2f2f2f2f2f2f07460080bcbcbcbcbc191c01d2f2f2f2f2f0648000000bcbcbcbc1124000002f2f2f2f0449000000607080bc11280000000181c2f034b00000054647888112c0000000141b1f034c00000000546c7c0d300000015191e21044b00000044586c801130000000012151e034d000000004860740d34000000010141a034e000000004458740d380000012191c20044d0000004058607011380000d1215171c054e00404854646c881935114181d23282b074b004858648090a4193000e13171f2427064d000048647c8ca0153400000141a1f25044e0000485c7488901538012191f212326064d002c4460747c8c193800c1317191b20064e3c4c546474808c1d34e12161a1c1f23074d00283848586470193c000000b0f13160451000000002034440d4c000000000000b0155)
  | 3,6 => (203,204,22,0x2f019a)
  | 4,1 => (1,32,210,0x101010000000000000000000000000000000000000000000000808080800000000000000000000000000000000000000000000030302030000000000000000000000000000000000000000000040c100c100000000000000000000000000000000000000000000103040305000000000000000000000000000000000000000001014141410140000000000000000000000000000000000000004050606060506000000000000000000000000000000000000010141418181c181c00000000000000000000000000000000000506060607070707080000000000000000000000000000000041414181c1c1c202024200000000000000000000000000000000000050406060608090709000000000000000000000000000000000000018181c1c1c24182800000000000000000000000000000000000104060608080a070a0000000000000000000000000000000000000101018202024182c000000000000000000000000000000000000040407090a0a060b0000000000000000000000000000000000000141c202428281828000000000000000000000000000000000000010508090a0b060b000000000000000000000000000000000000004081824282c18300000000000000000000000000000000000010303050a0a0c070c00000000000000000000000000000000000080c100c14202c1c3400000000000000000000000000000000020202030404090c080d000000000000000000000000000000c00040c1014142830302830000000000000000000000000000000010202050506060a0a090d0000000000000000000000000000000080c1018181818182c2434000000000000000000000000000204050706070607070b0b0b0c0000000000000000000000c10141c1c18101c18181c28282838280000000000000000000004050505060504040405060606060e0b0000000000000001010101418181410101010101414101c1c442c000000000000000105040404020404040401040406060607110a000000004040c08140800000000000000101010141818181854220201000200000000000000000004000000000304040404041905)
  | 4,2 => (1,59,147,0x280830000000000000000000000000000205060306000000000000000000000000000080a0e060e000000000000000000000000000141c200c20000000000000000000000000028283840204800000000000000000000000004040609040a0000000000000000000000000080e1214081400000000000000000000000001414202c102c00000000000000000000000000030405818600000000000000000000000000003080a030d00000000000000000000000000010121a061a0000000000000000000000000001820300c38000000000000000000000000000103848187800000000000000000000000000070b0e030f00000000000000000000000000008161a0620000000000000000000000000c14242c3414400000000000000000000002830586878783078000000000000000000040405090c0d10071000000000000000000000000080c141c200a220000000000000000000000000141c2c38104800000000000000000000000283040689028900000000000000000000000000407091004130000000000000000000000000000e141c0628000000000000000000000000028282c48105000000000000000000000000404850608028a800000000000000000005090a0c0c0d130715000000000000008080c1218181a22282814280000000000010082428242834343448482c5400000000000002838404858606068707050b0000000000000050609090b0a0b0c0f140a16000000000000000000c14121014181e20102e0000000000000000c1c201c242c303c50245c0000000000018202838385058687890a058b000000000000103030104070b0c0e0f110b1700000000002040200000c1012181c2026182e000000000000000101c202834383c4c4c245800000000000002848485070787090a0a050a0000000000000000001040a0b0c0e10100815000000000000000000004060e14181c220e2c0000000000000000000041c20303840481c5800000000000000000000018285058708830b8000000000000000000000404060e0f1106170000000000000000000000808062020260c2c000000000000000000000080000103448185c00000000000000000000000000028508818b8000000000000000000000001050a0f1105160000000000000000000060812162022240e280000000000000000000040c18202c3c401c5400000000000000000001828284050607038a80000000000000001020506060a0a0a0e09140000000000002080a0c0c0c0c1014161e16240000810141418101010181c242c3434343c3c0000010102018180810202030304040487080000004000100000000000304050304060e10800000000000000000000000204080c0c221e00000000000000000000000000410141810340000000000000000000000020283030282850000000000000000000000002030303030507)
  | 4,3 => (7,89,115,0x9008f000000000000000000011151b031e000000000000000001e262a32083e0000000000000244048505470187c00000003048688090a8d0e0e848f000000006080a0f101316191b091f0000000000e12181c24282a3010400000000001c1c203440484c642084000000000004048688090b8f83908000000000000000a0d101518052200000000000000000101c282a0846000000000000000002c44487c108c00000000000000000006880a819200000000000000000000d12180324000000000000000001c28384208460000000000000000028385070109000000000000000000486888c821280000000000000000000e171f03250000000000000000000161c2e064c000000000000000000028445c0c98000000000000000006890e0f821280000000000000000000f151b0326000000000000000001a223236084c000000000002830385c6470801c940000000587890b0c8d8f90918491800000000101011161a1b1d1f08240000000001c2222243032343e104a000000000203040444858686c209800000000058687890a0b8b910413000000000090b0c1112111d2108270000000000012121e1c1c223e0e50000000000000000302c384c8414a000000000000000000605080b821480000000000000000020e141c04290000000000000000020283e4a0850000000000000000003044688410a4000000000000000004070b8c8215000000000000000000b0e171f042a0000000000000000000141a2e065600000000000000000002844640cac0000000000000000068b8e108215000000000000000000a10131c042b0000000000000000e1a22323c0a560000000000000243c5c6c748818a80000000588098b8d0f11129304940000000070f1115171b1e232309290000000181c22222632383c4012540000028303c444c586468788028a800050485868889098b0b8c0d0595c07080c0e0f0f1312121517180d2b010181814201c22222628343c18540000000343030383c40485c6824ac000000030384858687888a8c849580001040507080d0f1315161a0b2a406060018182224282e383a401a50000000000003c4048545c6c701ca400000000000007888a8a8b8e0314800000000000f111215171c1d072800000001e20242a2e36383a40124c000004054545c6c6c6c6c7480288c0000000005080a8a8b0c8d0e841200000000000070c0c0f1617180725000000000060e12182022262c104a0000000000810181c3c444448209800000000000182850708080b039300000000000040a0c0d111615072500000000000041010141e22260e4c00000000000001818243c4448189800000000000000000007890a819280000000000000000001515190323000000000000000000000242e0448000000000000000000000405c089000000000000000000000080b811180000000000000003061015150521000000000040e1216202a2c2c103c00000000000081020303844501c7c000000000000020485070788830f800000000020408080b0c0f11081e000000406080e1212181a18201438000000000000810101824241c1c78000000000000000001020282021000000000000000000000002020222)
  | 4,4 => (48,130,86,0xe4f80920000003337393c3e3f06460000b8c4c8dce8f0f41d1c0282b2d2f3539393b08487c949ca4b0c8d4d4e4252612325272d31323538094900848898a0b4b8c8d0212801c1f2324282b2e30084b006c78848c9ca8b0bc212c019191e202425282a084c5c60687c808c94a4c025300001c2022262d3238074b00000000008898b8d0113000000000000002930024d0000000000000098ac093400000000000002026024e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f34024b00000000000000a4b8093000000000000000028014d0000000000000090a4093400000000000002225024e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d31024b00000000000000a4b009300000000000000282c024c000000000094a0b4c4112c0002325272a3134340749909cacb8bcc4dcdce02518025272c2c2e3335350847008c90a0a8b0c0c4cc21200002224262a2d2d2f07490084888c90acb0b0b821240202222232a2b2c2d084a00007c848490a0a8b01d2c01b1d1e2224262a2b084b0064646c8088889ca42131617171d1f2023272a094c0000686874909ca4ac1d2c0000000001d212629044c000000000000008898093400000000000002225024d00000000000000748409380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4b0092c0000000000000252a024c000000000000000098053400000000000002025024d00000000000000687c09380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0b8092c00000000000002328024c00000000000000789409300000000001a20282c044b0000587084a0b0b8c81d25e25292b2e2f3436370946009098a4a8b8c0d4d4211c01f2224272b2d303308480078808c98a8acbcc8212001a1c202126282c2d084958647074849ca4acb42525519191c222527292f0949004c5454647c848c98212c000111214171c1d20074d0000003c4048545c6c193c000000000000010150251)
  | 4,5 => (177,178,23,0x4e019a)
  | 5,1 => (1,61,170,0x100410000000000000000000000000000000000000050105000000000000000000000000000000000000014041800000000000000000000000000000000060606030600000000000000000000000000000001014181c101c000000000000000000000000000005050508080508000000000000000000000000000000014181c20102400000000000000000000000000000005060808040a000000000000000000000000000001c20242828142800000000000000000000000000000606080a0a050b00000000000000000000000000000001c1c282c103000000000000000000000000000000006090a0a040d000000000000000000000000000001c20243034143400000000000000000000000000000807090b0d050e000000000000000000000000000000020242834103c0000000000000000000000000000070a0b0c0e050f000000000000000000000000000002024282c30144000000000000000000000000000080a0b0c0e0e06100000000000000000000001c2028303030343c3c243c000000000000000000000007080a0b0c0c0e10081000000000000000000000000000020242c3438441844000000000000000000000000000004090c0f10051200000000000000000000000000010303c3c48481848000000000000000000000000000b0e0e0e1013061300000000000000000000000001c24383c3840481c50000000000000000000000008080a0e101212140814000000000000000000000002024303c48484c4c205400000000000000000000070c0f0e1111131314091500000000000000000202c343c3c3c444c4c50502c500000000000000000050a0d0c0f0e0f101213140b15000000000000000000814242c3834383c444c542c58000000000000000003070b0b0a0c0f0e1113150b1600000000000000000000c2020282c343434444c285c000000000000000004020607080b0d0d0f12140b1700000000000000000080810242c303044484c582c58000000000000000000000004090a0c0e1111130817000000000000000000000001824283040484c50205c0000000000000000000007070b0f101213151509160000000000000000014282c383c444444484c502c5000000000000000000207090e0e0f0f0f1110140b15000000000000000000810202c2834303840404c2c58000000000000000005070706090a0c0d1010150b1600000000000000000101814141424242c34384c2c5c0000000000000005030000000504070a0b0f160c17000000000000c00000000000c181c202c5054583858000000000000000000000000030507090d0f130717000000000000000000000000008182428343c501c5c000000000000000000000103060a0c0c121314091600000000000000000081828282c3044445050502c500000000000000000020607090a0b0c0d1011110b150000000000000000c142024202c2c303030304030540000000000000307080a0b0c0c0b0b0b0c0e0e0d140000000081818242c302820282028302c303444404b030808080a080607070808090b0b0b0b0c0f0f140f000040c1c1c180c080c0800202020202020242848400004030603000000000000000002060606080912100000c00000000000000000000000c1414202024483c00000000000000000000000202040608080809080d0000000000000000000000000000c201c141c1c1828000000000000000000000000000104040405030608)
  | 5,2 => (8,94,124,0x19011a000000000000000000000001519021b000000000000000000000121718031c000000000000000001016161a1c051c0000000000000000e1413141a1b061d0000000000000070e0f1214171a071e00000000000080b0f1213151a1b081e0000000000000070d1010151719071f00000000000000b0e1013151a1b071f000000000070c0d1217191b1e1e091e0000000000007080f1516191d1d081f0000000000000000b1214171d1b0620000000000000000000f1515191905210000000000000000c131417181c062100000000000000008111315191b0622000000000000000000e1114161a0523000000000000000000e12141b1c052300000000000000000000e12181c042400000000000000000000f161c1d04240000000000000000c141b1a1d2006230000000000000000b1215191c1d06240000000000000000b0e16181c1e06250000000000000000c14181c1e2006250000000000000000c12181a1c1f062600000000000000c1215181b1c2007260000000000f111115171b1d1f2109250000000000d0e0f1113191b1d1e092600000000000000f1216181b1c1e0726000000000000012171a1b1d202007250000000001618191c1a1b1f2021092300000000012151619171b1c1e2009240000000000000051611191c1d1f0725000000000000000070e13171c1e0626000000000000005091418191c2507260000000000000000a1114171a1d0627000000000000000080e1114151c0628000000000000005080b11151927072800000000000000000080b1516250529000000000000000000b12171b2505290000000000000090d16181e252807280000000000000000c15191b1f2506290000000000000000b1218191f21062a0000000000000090e16181e1e27072a0000000000000000c14191b1c25062b00000000000000a1818191b1c25072b00000000013171716171c212426092a00000000010121513181c1d2224092b000000000000a1516171c1f2127082b0000000001513171d1e20232628092a00f13151a1e1d1f1f24252627280d2800000161a1a1c1d1e1e1f2224250b29000000b16191a19191b1e1e1f200b2a000090f18171516181a1c1e1f240c2a000000e1513131311161a1c1c1d0b2b0000e10000000151517171b1c200c2bc000000000000001517191c1e210e2a00000000000000000001618191d042b00000000000000000131515181d052b000000000000000131415181d1f062a0000000000c0f1014161a1e20270928000000000090a0b0f1015191b1d092900000000000000a0b1414161a1c072900000000000000c131418181c1f07280000000000c0f1418191b1e202309260090b0f13151a1b1b1d1f2020220d23000000a11131416181919191a1c0b2400000000d1112131415151617180a25000000a0f0f10101011131516180b2500000000c09090a0c0e111214160a26000000000000006090e0f11151707260000000000000000a0d14151618062500000000000000000001013131504260000000000000000000100e101404260000000000000000b090b0f131506250000000000000020a0c11141618072300000000000000002030c111415062400000000000000000060c1011140524000000000000001080b0d111316072300000000002030a0e0f1316181b092100000050c0d0f12131818191b1b0b1e0000000080b0c0e0f11131518170a1f0000003090a0b0b0e10101313130b1f00000000607070a0b0b0d0f0f0f0a2000000000003020305060a0b0c0b092200000000000000000020306090b05240000000000000000000000003080226)
  | 5,3 => (54,137,86,0x3d0148000000000000e8f0fc0d2000000000034373a3d0449000000c4c4cce4e8fc192672e2f3135383a3f40094894a0acb4c4ccdcecf025240002a2f313237383d07490000b8c0d0d8e4fd001d22b3031353b3c4041420946a0acb0c4dce0f0fd00251c000002c3235383d3d06480000000000c4d8ecec1124000000000343a3a3d04490000000000b8d4dce0112800000000000003337024b00000000000000d0e8092c00000000000003136024c00000000000000c8d409300000000002f30343a044b0000000000b8b8c0dc113000000000000000031014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc053400000000032373a3c044b0000000000c4ccd8dc113000000000000003434024d00000000000000c8d8093400000000000003132024e00000000000000c8e0093800000000030343737044d0000000000b8c8ccd0113800000000031323336044e000000bcc4c8ccd4dc1936d3030323334363739094ba8acacb8c0c8ccd0d42530000002b2d30333436064c00000000c0c0ccd8d8152c0000030323336393b0649c4c8ccd0d8e0ececf0251ad2f303233343636390947000000bcc4ccd0d4dc19200000000003033343504490000000000c8ccd0e011240000000002f2f3236044a00000000000000b8d0092c00000000000003435024b00000000000000c0d0093000000000000003232024c0000000000bcc0ccd4112c0000000002a2c2f34044c0000000000000000bc053400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035014d0000000000bcd8e0e0112c0000000002c323637044c00000000000000c4d0093400000000000003035024d00000000000000b0c8093800000000000002f33024e0000000000b8bcc4e01134000000000292c2c32044e0000000000acacc0d411380000029292e31343a064d989ca8b8bcd4e8ecf8252e425262a2b3135363b094c0000989cb4c0c8d8e01d30000292e2f3435373c074ba8acbcccd4e4ecf90425266272c2e313537383f094a0000009cb0b4ccd4d41930000000000292c2f32044e0000000000009ca8b00d40000000000000000290152)
  | 5,4 => (190,191,23,0x66019a)
  | 6,1 => (6,90,133,0xe808e800000000000000000000000006c7408780000000000000000000003838383c083c00000000000000000001c1c1d1d1d051f0000000000000000e8e8e8e8f0f0f038f8000000000707074747878787878782878000000000383838383c3e3e3e3e3e143e0000000001b1d1d1d1d1f202020200a200000000000c8e0e8e8f0f1010101005108000000000687070787c7c8484848428840000000003434343a3e404042424414440000000001b1b1b1b1e20202020220a2300000000000000e0e0f909090909184118000000000000000007480848488881890000000000000000003c40404446460c4800000000000001e1e1e21232323230823000000000000000000f8f9112121203120000000000000000000080808c909014940000000000000000042424246464a0c4a000000000000000000021212121240526000000000000000001111111111128313000000000000008c8c8c8c8c8c94942094000000000000000004646464646460c4c00000000000000000242424242424062600000000000001212121212121212041280000000008c8c8c8c8c8c8c8c8c8c288c000000000484848484848484848481448000000000252525252525252425250a250000000000c8e0e8e8e92929292928513000000000070747478787884989898289800000000032363a3c3c3c3c3c3c4a144e00000000015181a1d1f1f1f1f1f230a2800000000000000a0f0f0f8f8f9013841400000000000000000050687878849418a4000000000000000002e323642444e0c5200000000000001316181b22252828082800000000000000000098d91111313031480000000000000000000707070788c14a80000000000000000032383a3a3c420c5400000000000000000001c1d1d1e1f052b000000000000000000c8d8e8f0f92031580000000000000546068748088949420a8000000000000000002a3a3e424a4c0c56000000000000000001e1e21262727062b00000000000000d8f911393941414041500000000007c8c949ca0a0a0a0a0a028a000000000046464c4c4e52525252521452000000021212123232729292929290b2a0000f8f9112121212131394141415069500000000808c9090909090989898a42cac00000003c40464646464646464e5416560001a1d1f22242424242424282a2a0d2a00000000d111192121212129294140595800000007c88888c8c8c94949494a42cac000343e3e000000484a4c4c4c52521a55b00000000002526262626262828280f280000000000011929292929292929284948000000000000000989898989898981ca40000000000000004c4c4c4c4c4c4c0e500000000000025252525252525252509260001191919191919191919191919186918000000080849090909090909090902c900000000003c444448484848484848144a00000001012121d212223232323250b25000000000088888890e90908d8c8c85130000000044444444447858606068682c98000242424242424262a2e2e2e2e2e1a4a000000000121212131313131313150a260000000000009898989898989898984930000000000000000444444444444441c940000000000020202020202022262a1246000000000000d0d0d10101011111209240000000000000000686888888888883920000000000000000384040404048481c8c000000000001a1a2020222222242412420000b0b0d1111111111111316181b0d1e00000000587090909090909098a8b858f80000000303c3c3c4848484c4c50582c7c000161a1a1a1e1e26262628282c2c1a3c0000c0c0c0d0d10121414141412120d1e000000606060606070889898909090610000000003434343434343840483c3c2c880000000000000001a1a1a1c1c1c1a0e480000000000000000000000e0e0e0e0426)
  | 6,2 => (50,131,95,0x4545024900000000008a8a8c8c8c0a9001050d151919191919182519f20202122a3a3a3a3a38523bf3f3f414346464747470a48787e80808088888c8c8c1492fd0101050505111111242925e1f2020a0a0a0a0a0a40525383b3d404242424242460a4b000000828284848486940e9600000000000105051120113000000000000002222a501a600000000000045484b4b044b0000000000008a8a92920898000000000000000001180534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096029a000000000001212d2d2c112c0000000000024242424022600000000000000000049014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002500a680000000000048484a4a044b0000000000008c8c90900898000000000000011919180d300000000000023a3a3a382258000004747474747474707498c8c8c8c8c8c8c8c8c8c148d111d1d1d1d1d1d1d1d1c291e0a2a2a3a3a3a3a3a3a3852400353535353e464646460949686868686868686c6c741492d0d0d0d0d0d0d0d0d0dc2929a9a9a9a9a9a9a9a9a9a852580000034343434343434074b00000000000068686868089800000000000000d4d4d40d300000000000019999a9a822580000000000031313333044c00000000000000000062029a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032014d000000000000666666660896000000000000c0c0c0cc1130000000000000000001800a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d405340000000000019191b1b022580000000000030303336044c00000000000000626c6e0698000000000000ccdce8e8112c00000189c1c9c9c9d1d03a4b539393939393b3e40430a4666747474747474767a7e148ec8dcdcdce8e8e8ececf02921a9a9a9b9b9d9d9d9e1f85243434343535383a3c3c3c0a4968686868686c7276767a149400d4d4d4d4d4d4d8e0e825300000000001a9a9a9b1b02a7000000000000000036360250)
  | 6,3 => (180,181,23,0x7b019a)
  | 7,1 => (57,140,71,0x11918091c000222323232302a3004242454747470647868686868c8e8e0e910d1111111919201d2002222222222238324c54545454545480749008c8c8c8c90900c900000011919191811240000023a3a3a382248047474747474706488c8c8c8c8c8c8c0e8c011d1d1d1d1d1c191c02424242424240324000048484848480549009292929292920c92012525252525281928000000024242501a58000000000494b024b00000000000094029800000000012d2c093000000000025a581258000000000004c014c00000000000098029a000000000001340534000000000002600a700000000004a4d024e00000000009a9a049a0000000000012c053800000000026260127000000004c4c4c034d009696969696960c96013131313131301930000262626262602a6804a4a4b4b4b4d064d008e8e929292980c9d191919191929341d3800023a3a5a6a682a680000000004b4b024e00000000000098029c0000000001313009340001f1f22a5a582a580000000003d3d024c0000000000007a02980000000000f8f8092c0001e1e1f212102a4bc3f43434343430746007a80808084840c8e00f0f8f8f8fcfc19200001e9e9e9e9e82a4803d3d3d3d3d3d0649007c7c7c7c7c7c0c9400000000f4f4f40d2c0000000001e9e81258000000000003e014c0000000000787804980000000000f0fc092c000000000001e80a60000000000003c014d0000000000007a029a000000000000f405380000000001f1f012700000000003e3e024d0000000000007e029c0000000000f900093800000001fa0a081a6803f4040404040064b008080808080800c98000105050505041534020a0a0a0a0a0832680424242424242064e868686868686860e9c0109090909090819340000021212121022700000043434343044e008282868686860c9b051111111111101d2c02122a2a2a2a2832641434345454546074c8484868c8c8c8c0e9801090909111d1c193800021a1a1a1a282a8000000000043430252)
  | 7,2 => (196,197,24,0x89019a)
  | 8,1 => (178,179,24,0x8f019a)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 4 rfl
    (every_append 4 (every_zero (RO 1 0)) v_1_0_0.out rfl)

def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 8 rfl
    (every_append 8 (every_zero (RO 1 1)) v_1_1_0.out rfl)

def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 16 rfl
    (every_append 16 (every_zero (RO 1 2)) v_1_2_0.out rfl)

def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 32 rfl
    (every_append 32 (every_zero (RO 1 3)) v_1_3_0.out rfl)

def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 52 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 52 rfl
    (every_append 52 (every_zero (RO 1 4)) v_1_4_0.out rfl)

def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 82 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 82 rfl
    (every_append 82 (every_zero (RO 1 5)) v_1_5_0.out rfl)

def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 110 = true) := ⟨by decide +kernel⟩

def v_1_6_1 : Holds (everyFrom (RO 1 6) 110 9 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 119 rfl
    (every_append 119 (every_append 110 (every_zero (RO 1 6)) v_1_6_0.out rfl) v_1_6_1.out rfl)

def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 160 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 160 rfl
    (every_append 160 (every_zero (RO 1 7)) v_1_7_0.out rfl)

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

def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)

def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 57 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 57 rfl
    (every_append 57 (every_zero (RO 2 3)) v_2_3_0.out rfl)

def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 83 = true) := ⟨by decide +kernel⟩

def v_2_4_1 : Holds (everyFrom (RO 2 4) 83 4 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 87 rfl
    (every_append 87 (every_append 83 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 114 = true) := ⟨by decide +kernel⟩

def v_2_5_1 : Holds (everyFrom (RO 2 5) 114 14 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 128 rfl
    (every_append 128 (every_append 114 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)

def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 172 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 172 rfl
    (every_append 172 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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

def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 59 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 59 rfl
    (every_append 59 (every_zero (RO 3 2)) v_3_2_0.out rfl)

def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 55 = true) := ⟨by decide +kernel⟩

def v_3_3_1 : Holds (everyFrom (RO 3 3) 55 43 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 98 rfl
    (every_append 98 (every_append 55 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl)

def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 90 = true) := ⟨by decide +kernel⟩

def v_3_4_1 : Holds (everyFrom (RO 3 4) 90 43 = true) := ⟨by decide +kernel⟩

def v_3_4_2 : Holds (everyFrom (RO 3 4) 133 12 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 145 rfl
    (every_append 145 (every_append 133 (every_append 90 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl)

def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 204 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 204 rfl
    (every_append 204 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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

def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 33 = true) := ⟨by decide +kernel⟩

def v_4_1_1 : Holds (everyFrom (RO 4 1) 33 26 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 59 rfl
    (every_append 59 (every_append 33 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 39 = true) := ⟨by decide +kernel⟩

def v_4_2_1 : Holds (everyFrom (RO 4 2) 39 25 = true) := ⟨by decide +kernel⟩

def v_4_2_2 : Holds (everyFrom (RO 4 2) 64 25 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 89 rfl
    (every_append 89 (every_append 64 (every_append 39 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl)

def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 84 = true) := ⟨by decide +kernel⟩

def v_4_3_1 : Holds (everyFrom (RO 4 3) 84 36 = true) := ⟨by decide +kernel⟩

def v_4_3_2 : Holds (everyFrom (RO 4 3) 120 10 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 130 rfl
    (every_append 130 (every_append 120 (every_append 84 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl)

def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 178 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 178 rfl
    (every_append 178 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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

def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 26 = true) := ⟨by decide +kernel⟩

def v_5_0_1 : Holds (everyFrom (RO 5 0) 26 35 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 61 rfl
    (every_append 61 (every_append 26 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl)

def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 39 = true) := ⟨by decide +kernel⟩

def v_5_1_1 : Holds (everyFrom (RO 5 1) 39 14 = true) := ⟨by decide +kernel⟩

def v_5_1_2 : Holds (everyFrom (RO 5 1) 53 26 = true) := ⟨by decide +kernel⟩

def v_5_1_3 : Holds (everyFrom (RO 5 1) 79 15 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 94 rfl
    (every_append 94 (every_append 79 (every_append 53 (every_append 39 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl)

def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 93 = true) := ⟨by decide +kernel⟩

def v_5_2_1 : Holds (everyFrom (RO 5 2) 93 36 = true) := ⟨by decide +kernel⟩

def v_5_2_2 : Holds (everyFrom (RO 5 2) 129 8 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 137 rfl
    (every_append 137 (every_append 129 (every_append 93 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl)

def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 191 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 191 rfl
    (every_append 191 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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

def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 26 = true) := ⟨by decide +kernel⟩

def v_6_0_1 : Holds (everyFrom (RO 6 0) 26 15 = true) := ⟨by decide +kernel⟩

def v_6_0_2 : Holds (everyFrom (RO 6 0) 41 18 = true) := ⟨by decide +kernel⟩

def v_6_0_3 : Holds (everyFrom (RO 6 0) 59 19 = true) := ⟨by decide +kernel⟩

def v_6_0_4 : Holds (everyFrom (RO 6 0) 78 12 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 90 rfl
    (every_append 90 (every_append 78 (every_append 59 (every_append 41 (every_append 26 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl)

def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 87 = true) := ⟨by decide +kernel⟩

def v_6_1_1 : Holds (everyFrom (RO 6 1) 87 35 = true) := ⟨by decide +kernel⟩

def v_6_1_2 : Holds (everyFrom (RO 6 1) 122 9 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 131 rfl
    (every_append 131 (every_append 122 (every_append 87 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl)

def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 181 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 181 rfl
    (every_append 181 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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

def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 92 = true) := ⟨by decide +kernel⟩

def v_7_0_1 : Holds (everyFrom (RO 7 0) 92 36 = true) := ⟨by decide +kernel⟩

def v_7_0_2 : Holds (everyFrom (RO 7 0) 128 12 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_append 128 (every_append 92 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl)

def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 197 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 197 rfl
    (every_append 197 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

namespace N154

def cut : ℕ → ℕ
  | 1 => 159 | 2 => 171 | 3 => 203 | 4 => 177 | 5 => 190 | 6 => 180 | 7 => 196 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 3 | 2 => 27 | 3 => 47 | 4 => 78 | 5 => 102 | 6 => 123 | 7 => 137 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 154 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 3)

theorem comp1 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 3 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 3) (Nat.pow 2 27)

theorem comp2 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47)

theorem comp3 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78)

theorem comp4 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102)

theorem comp5 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102) (Nat.pow 2 123)

theorem comp6 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl, show cb 6 = 123 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 3) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102) (Nat.pow 2 123) (Nat.pow 2 137)

theorem comp7 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 3 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl, show cb 6 = 123 from rfl, show cb 7 = 137 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

def b148_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_137_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b148_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b148_137_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_137_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b148_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_137_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b148_137_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_137_c7.out (by omega) (by omega) hf hst

def b148_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b148_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b148_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b148_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b148_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b148_138_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b148_138_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b148_138_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_138_c10.out (by omega) (by omega) hf hst

def b148_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_139_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b148_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c b148_139_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b148_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b148_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b148_139_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_139_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b148_139_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b148_139_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_139_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b148_139_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b148_139_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_139_c10.out (by omega) (by omega) hf hst

def b148_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c3 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c4 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c5 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c6 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_132_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b148_140_132_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem b148_140_132 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b148_140_132_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_140_132_c1.out (by omega) (by omega) hf hst

def b148_140_c8 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c10 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_140_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_140_138_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b148_140_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b148_140_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_140_138_c1.out (by omega) (by omega) hf hst

def b148_140_c13 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b148_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b148_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b148_140_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_140_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b148_140_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_140_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        obtain rfl : a = 132 := by omega
        exact b148_140_132 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b148_140_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_140_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b148_140_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_140_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b148_140_138 c hst
        ·
          exact R5 c b148_140_c13.out (by omega) (by omega) hf hst

def b148_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b148_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b148_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b148_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b148_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b148_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b148_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b148_141_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b148_141_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_141_c11.out (by omega) (by omega) hf hst

def b148_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_124_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 123) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

def b148_142_124_c1 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_124 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with g | g
  ·
    exact R4 c b148_142_124_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_124_c1.out (by omega) (by omega) hf hst

def b148_142_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_c4 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_128_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

def b148_142_128_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_128 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b148_142_128_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_128_c1.out (by omega) (by omega) hf hst

def b148_142_c6 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_130_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 112) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

def b148_142_130_c1 : Holds (levelK K4 (Nat.pow 2 112) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

def b148_142_130_c2 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

def b148_142_130_c3 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_130 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with g | g
  ·
    rcases Nat.lt_or_ge a 112 with g | g
    ·
      exact R4 c b148_142_130_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_142_130_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R4 c b148_142_130_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_142_130_c3.out (by omega) (by omega) hf hst

def b148_142_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_132_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b148_142_132_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_132 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b148_142_132_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_132_c1.out (by omega) (by omega) hf hst

def b148_142_133_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b148_142_133_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_133 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b148_142_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_133_c1.out (by omega) (by omega) hf hst

def b148_142_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b148_142_134_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b148_142_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_134_c1.out (by omega) (by omega) hf hst

def b148_142_135_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b148_142_135_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_135 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b148_142_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_135_c1.out (by omega) (by omega) hf hst

def b148_142_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_142_137_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b148_142_137_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b148_142_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_137_c1.out (by omega) (by omega) hf hst

def b148_142_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_142_138_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b148_142_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_138_c1.out (by omega) (by omega) hf hst

def b148_142_139_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b148_142_139_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b148_142_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_139_c1.out (by omega) (by omega) hf hst

def b148_142_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_142_140_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_142_140_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b148_142_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b148_142_140_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_142_140_c2.out (by omega) (by omega) hf hst

def b148_142_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b148_142_141_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b148_142_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b148_142_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_142_141_c1.out (by omega) (by omega) hf hst

theorem b148_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b148_142_c0.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 124 := by omega
          exact b148_142_124 c hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b148_142_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_142_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b148_142_c4.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 128 := by omega
          exact b148_142_128 c hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b148_142_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            obtain rfl : a = 130 := by omega
            exact b148_142_130 c hst
          ·
            exact R5 c b148_142_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact b148_142_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact b148_142_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b148_142_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            obtain rfl : a = 135 := by omega
            exact b148_142_135 c hst
          ·
            exact R5 c b148_142_c13.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b148_142_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact b148_142_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b148_142_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact b148_142_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact b148_142_141 c hst

def b148_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_143_138_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b148_143_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b148_143_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_143_138_c1.out (by omega) (by omega) hf hst

def b148_143_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_143_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_143_142_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b148_143_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b148_143_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_143_142_c1.out (by omega) (by omega) hf hst

theorem b148_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b148_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b148_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_143_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b148_143_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_143_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b148_143_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b148_143_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 138 := by omega
          exact b148_143_138 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b148_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_143_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b148_143_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b148_143_142 c hst

def b148_144_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b148_144_134_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b148_144_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b148_144_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_144_134_c1.out (by omega) (by omega) hf hst

def b148_144_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_144_140_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b148_144_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b148_144_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_144_140_c1.out (by omega) (by omega) hf hst

def b148_144_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_144_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_144_142_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_144_142_c2 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b148_144_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b148_144_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R4 c b148_144_142_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_144_142_c2.out (by omega) (by omega) hf hst

def b148_144_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_144_143_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b148_144_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b148_144_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_144_143_c1.out (by omega) (by omega) hf hst

theorem b148_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b148_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b148_144_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b148_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b148_144_c6.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 134 := by omega
          exact b148_144_134 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b148_144_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b148_144_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_144_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b148_144_140 c hst
        ·
          exact R5 c b148_144_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b148_144_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact b148_144_143 c hst

def b148_145_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_145_142_c1 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_145_142_c2 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_145_142_c3 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b148_145_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 121 with g | g
    ·
      exact R4 c b148_145_142_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_145_142_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R4 c b148_145_142_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_145_142_c3.out (by omega) (by omega) hf hst

def b148_145_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_145_c13 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b148_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b148_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b148_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b148_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_145_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b148_145_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_145_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b148_145_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b148_145_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_145_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b148_145_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b148_145_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b148_145_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_145_c13.out (by omega) (by omega) hf hst

def b148_146_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b148_146_138_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b148_146_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b148_146_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_146_138_c1.out (by omega) (by omega) hf hst

def b148_146_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_146_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_146_142_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_146_142_c2 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b148_146_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b148_146_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R4 c b148_146_142_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_146_142_c2.out (by omega) (by omega) hf hst

def b148_146_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b148_146_143_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b148_146_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b148_146_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_146_143_c1.out (by omega) (by omega) hf hst

def b148_146_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_146_144_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_146_144_c2 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b148_146_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b148_146_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R4 c b148_146_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_146_144_c2.out (by omega) (by omega) hf hst

def b148_146_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b148_146_145_c1 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b148_146_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    exact R4 c b148_146_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_146_145_c1.out (by omega) (by omega) hf hst

theorem b148_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b148_146_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_146_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b148_146_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_146_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b148_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_146_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b148_146_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            exact R5 c b148_146_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b148_146_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b148_146_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_146_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b148_146_138 c hst
        ·
          exact R5 c b148_146_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b148_146_c13.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact b148_146_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b148_146_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b148_146_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b148_146_145 c hst

def b148_147_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b148_147_140_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b148_147_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b148_147_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_147_140_c1.out (by omega) (by omega) hf hst

def b148_147_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b148_147_142_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b148_147_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b148_147_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_147_142_c1.out (by omega) (by omega) hf hst

def b148_147_c14 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b148_147_144_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b148_147_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b148_147_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b148_147_144_c1.out (by omega) (by omega) hf hst

def b148_147_c16 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b148_147_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_147_146_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b148_147_146_c2 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b148_147_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b148_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c b148_147_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b148_147_146_c2.out (by omega) (by omega) hf hst

theorem b148_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b148_147_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_147_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b148_147_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_147_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b148_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_147_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b148_147_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            exact R5 c b148_147_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b148_147_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b148_147_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b148_147_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b148_147_140 c hst
        ·
          exact R5 c b148_147_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b148_147_142 c hst
        ·
          exact R5 c b148_147_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b148_147_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            exact R5 c b148_147_c16.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 146 := by omega
            exact b148_147_146 c hst

theorem s148 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 148)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 154 (insert 148 C), ∃ T ⊆ insert 154 (insert 148 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 148 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 137 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b148_137 c hst
      ·
        obtain rfl : a = 138 := by omega
        exact b148_138 c hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        obtain rfl : a = 139 := by omega
        exact b148_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b148_140 c hst
        ·
          obtain rfl : a = 141 := by omega
          exact b148_141 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact b148_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b148_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b148_144 c hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact b148_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b148_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact b148_147 c hst

def b149_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_137_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b149_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R5 c b149_137_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b149_137_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_137_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b149_137_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_137_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b149_137_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_137_c6.out (by omega) (by omega) hf hst

def b149_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_138_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b149_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b149_138_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_138_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b149_138_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_138_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b149_138_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b149_138_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_138_c8.out (by omega) (by omega) hf hst

def b149_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b149_139_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b149_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_139_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b149_139_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_139_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b149_139_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_139_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b149_139_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b149_139_c7.out (by omega) (by omega) hf hst

def b149_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_140_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b149_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b149_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b149_140_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b149_140_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_140_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b149_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b149_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_140_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b149_140_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b149_140_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_140_c11.out (by omega) (by omega) hf hst

def b149_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_141_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b149_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b149_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b149_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b149_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b149_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b149_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b149_141_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b149_141_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_141_c11.out (by omega) (by omega) hf hst

def b149_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_135_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b149_142_135_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b149_142_135 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_142_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_142_135_c1.out (by omega) (by omega) hf hst

def b149_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_142_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b149_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b149_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b149_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b149_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b149_142_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b149_142_135 c hst
        ·
          exact R5 c b149_142_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b149_142_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_142_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b149_142_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_142_c13.out (by omega) (by omega) hf hst

def b149_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_137_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_143_137_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b149_143_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b149_143_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_143_137_c1.out (by omega) (by omega) hf hst

def b149_143_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_143_c13 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b149_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b149_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b149_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_143_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b149_143_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_143_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b149_143_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b149_143_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 137 := by omega
          exact b149_143_137 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b149_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_143_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b149_143_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_143_c13.out (by omega) (by omega) hf hst

def b149_144_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c5 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c6 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_133_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b149_144_133_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_133 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b149_144_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_133_c1.out (by omega) (by omega) hf hst

def b149_144_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 119) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b149_144_134_c1 : Holds (levelK K4 (Nat.pow 2 119) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b149_144_134_c2 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with g | g
  ·
    exact R4 c b149_144_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R4 c b149_144_134_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b149_144_134_c2.out (by omega) (by omega) hf hst

def b149_144_135_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b149_144_135_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_135 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_144_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_135_c1.out (by omega) (by omega) hf hst

def b149_144_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b149_144_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_144_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_136_c1.out (by omega) (by omega) hf hst

def b149_144_137_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b149_144_137_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_144_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_137_c1.out (by omega) (by omega) hf hst

def b149_144_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_144_138_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_144_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_138_c1.out (by omega) (by omega) hf hst

def b149_144_c15 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_144_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_144_140_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b149_144_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_140_c1.out (by omega) (by omega) hf hst

def b149_144_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_144_141_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_144_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_141_c1.out (by omega) (by omega) hf hst

def b149_144_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_144_142_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_142_c1.out (by omega) (by omega) hf hst

def b149_144_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_144_143_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b149_144_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_144_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_144_143_c1.out (by omega) (by omega) hf hst

theorem b149_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b149_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b149_144_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            exact R5 c b149_144_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b149_144_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b149_144_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_144_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b149_144_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b149_144_c8.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 133 := by omega
            exact b149_144_133 c hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b149_144_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact b149_144_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b149_144_136 c hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            obtain rfl : a = 137 := by omega
            exact b149_144_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact b149_144_138 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b149_144_c15.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact b149_144_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b149_144_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b149_144_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b149_144_143 c hst

def b149_145_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b149_145_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b149_145_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_145_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_145_136_c1.out (by omega) (by omega) hf hst

def b149_145_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b149_145_141_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b149_145_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_145_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_145_141_c1.out (by omega) (by omega) hf hst

def b149_145_c12 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_c13 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_145_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_145_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b149_145_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_145_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_145_144_c1.out (by omega) (by omega) hf hst

theorem b149_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b149_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b149_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b149_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_145_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b149_145_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_145_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b149_145_136 c hst
        ·
          exact R5 c b149_145_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b149_145_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_145_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b149_145_141 c hst
        ·
          exact R5 c b149_145_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b149_145_c13.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 144 := by omega
          exact b149_145_144 c hst

def b149_146_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b149_146_138_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b149_146_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b149_146_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_146_138_c1.out (by omega) (by omega) hf hst

def b149_146_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_c13 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_146_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b149_146_143_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b149_146_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b149_146_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_146_143_c1.out (by omega) (by omega) hf hst

def b149_146_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_146_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b149_146_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_146_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_146_144_c1.out (by omega) (by omega) hf hst

def b149_146_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_146_145_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b149_146_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b149_146_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_146_145_c1.out (by omega) (by omega) hf hst

theorem b149_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b149_146_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b149_146_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b149_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b149_146_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b149_146_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b149_146_138 c hst
        ·
          exact R5 c b149_146_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b149_146_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_146_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b149_146_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b149_146_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b149_146_145 c hst

def b149_147_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b149_147_140_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b149_147_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b149_147_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_147_140_c1.out (by omega) (by omega) hf hst

def b149_147_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_147_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_147_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b149_147_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_147_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_147_144_c1.out (by omega) (by omega) hf hst

def b149_147_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b149_147_145_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b149_147_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_147_145_c1.out (by omega) (by omega) hf hst

def b149_147_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_147_146_c1 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b149_147_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    exact R4 c b149_147_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_147_146_c1.out (by omega) (by omega) hf hst

theorem b149_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b149_147_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_147_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b149_147_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_147_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b149_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_147_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b149_147_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_147_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b149_147_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_147_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b149_147_140 c hst
        ·
          exact R5 c b149_147_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b149_147_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 144 := by omega
          exact b149_147_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b149_147_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact b149_147_146 c hst

def b149_148_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b149_148_142_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b149_148_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b149_148_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_148_142_c1.out (by omega) (by omega) hf hst

def b149_148_c14 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b149_148_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b149_148_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b149_148_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_148_144_c1.out (by omega) (by omega) hf hst

def b149_148_c16 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b149_148_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b149_148_146_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b149_148_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b149_148_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b149_148_146_c1.out (by omega) (by omega) hf hst

def b149_148_147_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_148_147_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b149_148_147_c2 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b149_148_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b149_148_147_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      exact R4 c b149_148_147_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b149_148_147_c2.out (by omega) (by omega) hf hst

theorem b149_148 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b149_148_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_148_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b149_148_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_148_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b149_148_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_148_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b149_148_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            exact R5 c b149_148_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b149_148_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b149_148_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b149_148_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b149_148_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            exact R5 c b149_148_c12.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 142 := by omega
            exact b149_148_142 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b149_148_c14.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 144 := by omega
          exact b149_148_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c b149_148_c16.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b149_148_146 c hst
          ·
            obtain rfl : a = 147 := by omega
            exact b149_148_147 c hst

theorem s149 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 149)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 154 (insert 149 C), ∃ T ⊆ insert 154 (insert 149 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 149 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 137 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b149_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b149_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact b149_139 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact b149_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b149_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b149_142 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact b149_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b149_144 c hst
        ·
          obtain rfl : a = 145 := by omega
          exact b149_145 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        obtain rfl : a = 146 := by omega
        exact b149_146 c hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact b149_147 c hst
        ·
          obtain rfl : a = 148 := by omega
          exact b149_148 c hst

end N154

end OMA.SumDistinct9

theorem solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N154.s148 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
    · exact OMA.SumDistinct9.N154.s149 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
end ChildH1

namespace ChildH2
/-! Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9
open ChildH1.OMA.SumDistinct9

open Finset

/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

end

namespace St0
open ChildH1.OMA.SumDistinct9 ChildH1.OMA.SumDistinct9.St0

end St0

namespace N154
open ChildH1.OMA.SumDistinct9 ChildH1.OMA.SumDistinct9.N154

def b150_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_137_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b150_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c b150_137_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b150_137_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_137_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b150_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_137_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b150_137_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_137_c7.out (by omega) (by omega) hf hst

def b150_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_138_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b150_138_136_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b150_138_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b150_138_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_138_136_c1.out (by omega) (by omega) hf hst

def b150_138_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b150_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b150_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b150_138_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_138_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b150_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b150_138_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_138_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b150_138_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b150_138_136 c hst
        ·
          exact R5 c b150_138_c10.out (by omega) (by omega) hf hst

def b150_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_139_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b150_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_139_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b150_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b150_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b150_139_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_139_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b150_139_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_139_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_139_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b150_139_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b150_139_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_139_c10.out (by omega) (by omega) hf hst

def b150_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_130_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

def b150_140_130_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem b150_140_130 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b150_140_130_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_140_130_c1.out (by omega) (by omega) hf hst

def b150_140_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_140_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_140_138_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b150_140_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b150_140_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_140_138_c1.out (by omega) (by omega) hf hst

def b150_140_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b150_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b150_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b150_140_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          obtain rfl : a = 130 := by omega
          exact b150_140_130 c hst
        ·
          exact R5 c b150_140_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b150_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_140_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b150_140_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_140_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b150_140_138 c hst
        ·
          exact R5 c b150_140_c12.out (by omega) (by omega) hf hst

def b150_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_141_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b150_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_141_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b150_141_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b150_141_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b150_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_141_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b150_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b150_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_141_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b150_141_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_141_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b150_141_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_141_c12.out (by omega) (by omega) hf hst

def b150_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b150_142_134_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b150_142_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b150_142_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_142_134_c1.out (by omega) (by omega) hf hst

def b150_142_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_142_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_142_140_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b150_142_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b150_142_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_142_140_c1.out (by omega) (by omega) hf hst

def b150_142_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b150_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b150_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b150_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_142_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b150_142_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_142_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact b150_142_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b150_142_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_142_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b150_142_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_142_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b150_142_140 c hst
        ·
          exact R5 c b150_142_c13.out (by omega) (by omega) hf hst

def b150_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b150_143_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b150_143_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b150_143_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_143_136_c1.out (by omega) (by omega) hf hst

def b150_143_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c11 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_143_c13 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b150_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b150_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b150_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_143_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_143_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_143_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b150_143_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b150_143_136 c hst
        ·
          exact R5 c b150_143_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b150_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_143_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b150_143_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_143_c13.out (by omega) (by omega) hf hst

def b150_144_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b150_144_134_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b150_144_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b150_144_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_144_134_c1.out (by omega) (by omega) hf hst

def b150_144_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b150_144_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b150_144_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b150_144_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_144_136_c1.out (by omega) (by omega) hf hst

def b150_144_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_144_138_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b150_144_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b150_144_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_144_138_c1.out (by omega) (by omega) hf hst

def b150_144_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_144_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_144_142_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b150_144_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b150_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_144_142_c1.out (by omega) (by omega) hf hst

def b150_144_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b150_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b150_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b150_144_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b150_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_144_c6.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 134 := by omega
          exact b150_144_134 c hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b150_144_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 136 := by omega
          exact b150_144_136 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b150_144_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 138 := by omega
          exact b150_144_138 c hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b150_144_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_144_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b150_144_142 c hst
        ·
          exact R5 c b150_144_c15.out (by omega) (by omega) hf hst

def b150_145_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b150_145_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b150_145_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b150_145_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_145_136_c1.out (by omega) (by omega) hf hst

def b150_145_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_145_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b150_145_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b150_145_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_145_140_c1.out (by omega) (by omega) hf hst

def b150_145_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_145_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_145_143_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b150_145_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b150_145_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_145_143_c1.out (by omega) (by omega) hf hst

def b150_145_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_145_144_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b150_145_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b150_145_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_145_144_c1.out (by omega) (by omega) hf hst

theorem b150_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b150_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b150_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b150_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_145_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b150_145_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_145_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b150_145_136 c hst
        ·
          exact R5 c b150_145_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b150_145_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_145_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b150_145_140 c hst
        ·
          exact R5 c b150_145_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b150_145_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b150_145_144 c hst

def b150_146_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c3 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c4 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c5 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c6 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_132_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 123) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b150_146_132_c1 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_132 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with g | g
  ·
    exact R4 c b150_146_132_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_132_c1.out (by omega) (by omega) hf hst

def b150_146_133_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b150_146_133_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_133 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b150_146_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_133_c1.out (by omega) (by omega) hf hst

def b150_146_134_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b150_146_134_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_134 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b150_146_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_134_c1.out (by omega) (by omega) hf hst

def b150_146_135_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b150_146_135_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_135 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b150_146_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_135_c1.out (by omega) (by omega) hf hst

def b150_146_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b150_146_136_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_136 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b150_146_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_136_c1.out (by omega) (by omega) hf hst

def b150_146_137_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b150_146_137_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b150_146_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_137_c1.out (by omega) (by omega) hf hst

def b150_146_138_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_146_138_c1 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_146_138_c2 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_146_138_c3 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b150_146_138_c4 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    rcases Nat.lt_or_ge a 120 with g | g
    ·
      exact R4 c b150_146_138_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_146_138_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      exact R4 c b150_146_138_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R4 c b150_146_138_c3.out (by omega) (by omega) hf hst
      ·
        exact R4 c b150_146_138_c4.out (by omega) (by omega) hf hst

def b150_146_139_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b150_146_139_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_146_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_139_c1.out (by omega) (by omega) hf hst

def b150_146_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_146_140_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_146_140_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b150_146_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b150_146_140_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_146_140_c2.out (by omega) (by omega) hf hst

def b150_146_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b150_146_141_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_146_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_141_c1.out (by omega) (by omega) hf hst

def b150_146_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_146_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b150_146_143_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_146_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_146_143_c1.out (by omega) (by omega) hf hst

def b150_146_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_146_144_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_146_144_c2 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_146_144_c3 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R4 c b150_146_144_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_146_144_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b150_146_144_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_146_144_c3.out (by omega) (by omega) hf hst

def b150_146_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_146_145_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_146_145_c2 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b150_146_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b150_146_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c b150_146_145_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_146_145_c2.out (by omega) (by omega) hf hst

theorem b150_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b150_146_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_146_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b150_146_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          ·
            exact R5 c b150_146_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_146_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b150_146_c5.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b150_146_c6.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_146_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b150_146_c8.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            obtain rfl : a = 132 := by omega
            exact b150_146_132 c hst
          ·
            obtain rfl : a = 133 := by omega
            exact b150_146_133 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b150_146_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            obtain rfl : a = 135 := by omega
            exact b150_146_135 c hst
          ·
            obtain rfl : a = 136 := by omega
            exact b150_146_136 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b150_146_137 c hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            obtain rfl : a = 138 := by omega
            exact b150_146_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b150_146_139 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b150_146_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            obtain rfl : a = 141 := by omega
            exact b150_146_141 c hst
          ·
            exact R5 c b150_146_c19.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b150_146_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b150_146_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b150_146_145 c hst

def b150_147_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b150_147_140_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b150_147_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c b150_147_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_147_140_c1.out (by omega) (by omega) hf hst

def b150_147_c12 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_c13 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_147_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_147_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b150_147_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b150_147_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_147_144_c1.out (by omega) (by omega) hf hst

def b150_147_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b150_147_145_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b150_147_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b150_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_147_145_c1.out (by omega) (by omega) hf hst

def b150_147_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_147_146_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_147_146_c2 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b150_147_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c b150_147_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_147_146_c2.out (by omega) (by omega) hf hst

theorem b150_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b150_147_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b150_147_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b150_147_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b150_147_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b150_147_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact b150_147_140 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b150_147_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_147_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b150_147_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact b150_147_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact b150_147_146 c hst

def b150_148_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b150_148_142_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b150_148_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_148_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_148_142_c1.out (by omega) (by omega) hf hst

def b150_148_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_c16 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 116) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c1 : Holds (levelK K4 (Nat.pow 2 116) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c2 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c3 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c4 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c5 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_148_146_c6 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b150_148_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    ·
      exact R4 c b150_148_146_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R4 c b150_148_146_c1.out (by omega) (by omega) hf hst
      ·
        exact R4 c b150_148_146_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R4 c b150_148_146_c3.out (by omega) (by omega) hf hst
      ·
        exact R4 c b150_148_146_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R4 c b150_148_146_c5.out (by omega) (by omega) hf hst
      ·
        exact R4 c b150_148_146_c6.out (by omega) (by omega) hf hst

def b150_148_147_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b150_148_147_c1 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b150_148_147 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 146 with g | g
  ·
    exact R4 c b150_148_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_148_147_c1.out (by omega) (by omega) hf hst

theorem b150_148 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b150_148_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_148_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b150_148_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_148_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b150_148_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_148_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b150_148_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b150_148_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_148_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b150_148_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_148_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b150_148_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            exact R5 c b150_148_c12.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_148_c13.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b150_148_142 c hst
        ·
          exact R5 c b150_148_c15.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c b150_148_c16.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b150_148_146 c hst
          ·
            obtain rfl : a = 147 := by omega
            exact b150_148_147 c hst

def b150_149_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c6 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c7 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c8 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c9 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c10 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c11 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c12 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c13 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c14 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_c15 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_144_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b150_149_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b150_149_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b150_149_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b150_149_144_c1.out (by omega) (by omega) hf hst

def b150_149_c17 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_146_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_149_146_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b150_149_146_c2 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b150_149_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b150_149_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R4 c b150_149_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_149_146_c2.out (by omega) (by omega) hf hst

def b150_149_c19 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b150_149_148_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_149_148_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b150_149_148_c2 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b150_149_148 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b150_149_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      exact R4 c b150_149_148_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b150_149_148_c2.out (by omega) (by omega) hf hst

theorem b150_149 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b150_149_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_149_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b150_149_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          ·
            exact R5 c b150_149_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_149_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b150_149_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_149_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b150_149_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            exact R5 c b150_149_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_149_c9.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b150_149_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b150_149_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b150_149_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            exact R5 c b150_149_c13.out (by omega) (by omega) hf hst
          ·
            exact R5 c b150_149_c14.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b150_149_c15.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b150_149_144 c hst
          ·
            exact R5 c b150_149_c17.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b150_149_146 c hst
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            exact R5 c b150_149_c19.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 148 := by omega
            exact b150_149_148 c hst

theorem s150 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 150)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 154 (insert 150 C), ∃ T ⊆ insert 154 (insert 150 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 150 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 137 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b150_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b150_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact b150_139 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact b150_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b150_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b150_142 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact b150_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b150_144 c hst
        ·
          obtain rfl : a = 145 := by omega
          exact b150_145 c hst
    ·
      rcases Nat.lt_or_ge a 148 with g | g
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b150_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact b150_147 c hst
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          obtain rfl : a = 148 := by omega
          exact b150_148 c hst
        ·
          obtain rfl : a = 149 := by omega
          exact b150_149 c hst

end N154

end OMA.SumDistinct9

theorem solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N154.s150 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
end ChildH2

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 :=
  OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.main ChildH1.solution ChildH2.solution
