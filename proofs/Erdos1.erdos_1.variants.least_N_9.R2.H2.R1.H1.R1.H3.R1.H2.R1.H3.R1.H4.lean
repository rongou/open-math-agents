import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! Nine-element subsets of [1, 154] with maximum 154, second-largest element 151 and third-largest
element in 137..143 have a subset-sum collision.

Reuse: the rank and envelope theory, the certified-stage checker, the free-mask search engine
and its completeness lemmas (everything from the start of the namespace up to the `St0`
namespace) are taken unchanged from the merged sibling proof of the maximum-160 slice with
second-largest element 154 and third-largest element at least 147 in this same problem tree.
All credit for that machinery goes to its authors.

New here: the stage tables `St0.stages`, recomputed for the window 154 by an independent
implementation of the envelope recursion with a requirement-propagation pass (they certify
that the largest of any 2..8 elements is at least 27, 47, 78, 102, 123, 137, 143); the lemma `third` that
produces the search state after the three largest elements directly from the hypotheses of
this step; and freshly generated kernel-checked search certificates for the
slice (2271645 search nodes in 11 blocks). -/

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
  | 2,1 => (1,8,88,0x10101010401000000000202020202050200000202020202020207030000000000000000030103000001010101010101070401010101020202020209040002020202020202020803)
  | 2,2 => (1,16,88,0x10101030100000000000001020203020000000000000102020303000000000000000000000000000000000001010403040000000000010202020405000000000000020203030600000000000000030402060000000001010101040507000000020202020204060702020202020202020509060000000000000000030107000001010101010101070701000101020202020209060002020202020202020804)
  | 2,3 => (1,32,88,0x101010000000000000001020202000000000000000202020300000000000000000000000000000000000001010205000000000000010205030500000000000002020303060000000000000000040107000000000000010104030800000000010202020605080000000000020203060409000000000000000304020a000000000001010406040a000000000001020204040b000000000001020202040b000000000000000609020a000000000001010407040b000000000000020205030c000000000002030303040c000000000000030304030d000000000001010405040d000000000102020506050c000000000000020306030d000000000000030306030d000001010101040406070c020202020204040407090a020202000202020205090b000000000000000003010b000000000101010101050a00000000010202020205080000000000020202020405)
  | 2,4 => (1,57,104,0x4010700000000000000000001050208000000000000000001020503090000000000000000020203030a0000000000000000000408020a0000000000000000010408030b0000000000000000010206030c0000000000000000000206020d0000000000000000020408030d0000000000000000010306030e0000000000000000000204020f0000000000000000020202030f00000000000000000000000000000000000000000001010703100000000000000002050b0e040f000000000000000003090c0310000000000000000003070a031100000000000000000405070312000000000000000205050604120000000000000000030307031300000000000000000004070214000000000000000004050903140000000000000000020206031500000000000000000206090315000000000000000407080c0414000000000000000405080c041500000000000002020505090516000000000002030303070c0616000000000000030304070a0517000000000001010404070806170000000001020205060a0c0716000000000000020305080a051700000000000001020606080517000000000000020306060605160000000001040404070d1007140000000000020202050b0e061500000000000000000006090216000000000000010104070a0516000000000000000002050703170000000000000000030306031700000000000000030404040416000000000000000001020503170000000000000000000105021700000000000000000303070316000000000000010404070805140000000000000001020406041500000000000000000204080315000000000000010205050805140000000000030303060608061201010101030404060606090b0f00000102010202040404070910000000000000020202020505100000000000000000000003010f0000000000000000000101020d0000000000000000000101020a00000000000000020202020406)
  | 2,5 => (8,86,88,0xa0b021f0000000006080b1013051e000000040507081013061f000000020505060d110620000000000103070b0f05210000000004070b0e130521000000000404080c110522000000000202060a0e0523000000000206090a0e052300000000000206080c0424000000000002050a0e04240000000002080e101305230000000000020c0e110424000000000000080a0e032500000000000004080d032500000000000001050a032600000000000001080a0326000000000004080808042500000000000306060604260000000000040404070426000000000102050e120525000000000c12151b1b052300000101070d13191b072400000000050b0e141705250000000000090c1215042600000000070a0c121405260000000000040a0e110427000000000000060a0e0328000000000003060c0e0428000000000000040a0b032900000000000005080b032900000000030607090a052800000000000405070b0429000000000002030506042a000000000000030409032a000000000000000107022b000000000000000309022b000000000000070a0e032a00000000000000080c022b00000000000006060a032b000000000104070b0f052a00000204080c0f101407280000000004080c0e120529000000000004080b0e042a000000000206080e13052a000000000004080c11042b000000000507090a0e052b0000040508080b0f13072a000003030606060a0f072b000003040404080d10072b00000105070a0a0d0e072a010507080a0c0e111309280003020606090a0d0f08290000040407080b0d0d0729000000020707090a0e06280000000207090c0c0c062600020a0a0a0d101619082300000808080b0e14170724000001060606090f0f0725000000000207090d13052500000000000005080b03260000000000000006090226000000000004070709042500000000000000000201260000000000000000000000000000000000000003012500000000000001020503230000000000000000030124000000000000000101022400000000000000000000000000000000000000010121000000000000030407031e000000000000000105021f000000000000000004011f000000000000010506031e000000000304070708051c000000000102050504051c000000000000000302021e)
  | 2,6 => (46,126,72,0x1b0149000000001b1b1b034900000014191b1b044a00000e11121a1b054b0b0d0f10141b1b074b0a0b0d0e11181b074c000b0b0c13171b064c090a1115191b1b074b070b0f13171b1b074c00000e12161b1b054d00001014181b1b054d00000e0e12161b054e00000c0f13171b054e0a0c101417181b074d08080c1014161a074e0000001013161a044e00000000161b1b034d0000001b1b1b1b044b000000001b1b1b034c000000001b1b1b034d0000000000001b014d0000000000000000000000000000000000000000000000001b014d00000000000000000000000000000000000000000000000016014d00000000141414034b00000000121212034c00000010101013044c00000000111417034b000000151b1b1b044916191b1b1b1b1b074614171b1b1b1b1b074700001b1b1b1b1b05480000001b1b1b1b044900001a1b1b1b1b0549000000151b1b1b044a00000013191b1b044b00000e14171b1b054b00000000151b1b034c00000000000006014c0000000004070d034b00000000000208024c00000000000006014d00000000000001014d00000000000000000000000000000000000000000000000407024d00000000000205024e00000000000006014e0000000004070a034d000000080b0b0b044b00000000090909034c00000000070707034d00000000000005014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014b0000000105080b04490105070b0f13130746000304070b0f11064700000004080c0f044800000005090d0d04480000000003070b03490000000005090d0349000004080c10140548000002060a11120549000004080f1010054900030a0d0e101106480000070b0c0e10054900000001090a0d044b00000000000207024d)
  | 2,7 => (169,170,24,0x1b019a)
  | 3,1 => (1,16,160,0x10101030100000000000000000000000000010102020205020000000000000000000000000001020203030503000000000000000000000000000002030303040400000000000000000000000001020304040406040000000000000000000000000003040404050505000000000000000000000000030303030305060600000000000000000000000000000000040602060000000000000000010101010101010101050a0700000000000000000000000202020202020607070000000000000000010203030303030306060a060000000000000002030303030303030303030b070000000000010303040404040404040404040d070000000202040404040404040404040404040f060303030303030303030303030303030303031204)
  | 3,2 => (1,32,160,0x101010000000000000000000000000000000001020202000000000000000000000000000000000303020300000000000000000000000000000002030303040000000000000000000000000000020203040405000000000000000000000000000003030405040500000000000000000000000000000103030604060000000000000000000000000000000000060107000000000000000000000000000001010105040800000000000000000000000000010202020805080000000000000000000000000002030303070509000000000000000000000000010303030404060a000000000000000000000101030404040509080a000000000000000000000002020404050506070b000000000000000000000000030305060606060b00000000000000000000000004040606070a060a000000000000000000000000010104050607060b000000000000000000000000000203060708050c000000000000000000000000030306060809060c000000000000000000000000020303030709060d000000000000000000000002020304040709070d00000000000000000000030404040404080a080c000000000000000000000303030303030509080d000000000000000000000000000000040408030d0000000000000100000001010101010505090c0c0000000000000000020202020202060608090a0a0000000000000000010203030303030306060a0b0000000000000002030303030303030303030b0b0000000000010303040303030303030304040d0a0000000202040001020202020304040404040f080301000000000000000303030303030303031205)
  | 3,3 => (1,61,120,0x1010400000000000000000000000003010500000000000000000000000304020600000000000000000000010306030600000000000000000000000007010700000000000000000000000107020800000000000000000000000206020900000000000000000000000203020a0000000000000000000003040a030a00000000000000000000040509030b00000000000000000001040506040c00000000000000000000010407030d0000000000000000000003070c030d00000000000000000000010809030e00000000000000000000000306020f00000000000000000000000309020f0000000000000000000000000401100000000000000000000000020a021000000000000000000001050b0f040f0000000000000000000205090c04100000000000000000000305060c04110000000000000000000306070d041200000000000000030607080c0f06120000000000000303060608090f07130000000000000203030307090d07140000000000020203040407090f08140000000000000003030404040a06150000000000000001030303090d0615000000000000000000060a0c12041400000000000001010105070b1107150000000000000002020206060c06160000000000000002030303090f06160000000000000103040404080c071700000000000001030405050909071700000000000105050506060e12081600000000000305060606070b0f081700000000040406060707080b0c091700000101030305070808080b0c0b16000001030406080808080b0d130b1400000000010303050708080b0f09150000000000000001030405080c06160000000000000001020305080a06160000000000000000020404070905170000000000000003040405080c0617000000000000030405060a0c0d071600000000000001010507070a0c071700000000000002060707070b0d071700000000030306060608080b0d091600000203030307070808080c0e0b140000000202030404070707090d0a150000000003040404040406080c09150000000303030303030307070b0a140000000000000004040408080c0612000000010101050505090909090a0f000000000102020202060605050910000000010202030303000000010a10000002020303000000000000010b0f010300000000000000000202020d0d00000000000000000002040404040a00000000000000000001010101040a)
  | 3,4 => (12,98,120,0xd011700000000000000000000000a0f021800000000000000000000070d0f0319000000000000000002080c0f16051900000000000000010608090f16061a00000000000000000306090d14051b00000000000000000004070910041c00000000000000030404040b16061c00000000000000000003030a11041d00000000000000000000000710021e00000000000000000001070d13041e00000000000000000002060c10041f00000000000000000103090d0f051f0000000000000003080a0e161c061e0000000000000000040709151b051f00000000000000000204061016052000000000000000000005070d130421000000000000000004080c1218052100000000000000000208090f15052200000000000000000007090e1204230000000000000003050a0b0e0f0623000000000000000003070a0b0c052400000000000000000405080d1505240000000000000000040b12191e0523000000000000000001070f161b0524000000000000000000000412170325000000000000000000010d141504250000000000000000000000030b02260000000000000000000000050c022600000000000000000000050a1203250000000000000000000001030b03260000000000000000000000040e022600000000000000000000080f1703250000000000000106080e181c2207230000000000000003060813171e0624000000000000000003050b121b052500000000000000000004090c120426000000000000000001070d13160526000000000000000000060e10140427000000000000000000070c0e110428000000000000000004090c0e14052800000000000000000006090b110429000000000000000003050a0f1205290000000000000003070d13191c06280000000000000000060d14161b05290000000000000000060d121518052a00000000000000030a1012161c062a0000000000000002090e101117062b00000000000000040b0e101418062b000000000000080b0d1114161c072a000000000007070a0c0c0f1117082b000000060707070b0b0c0c0c120a2b030306060608080b0b0b0f15190d2a030307070808080c0e14181a200d2800000004070707090d1315191f0a290000000000040406080e12141a082a0000000000030303090d0f151d082a0000000000000000060a0c1218052b000000000000000507080d0d13062b0000000000000006080a0e141a062a00000000000000000707070d13052b000000000000000404040a1014062b0000000000000005090d0d1111062a0000000002060a0a0e0e121a1d092800000000000607070a0b0b1317082900000000000707070808101418082900000007080808090d101010100a28060808080808080808080808090d260000000000000000040b0e11150523000000000000000001080b0c1205240000000000000000000505080a04250000000000000000000205060a04250000000000000000000000030502260000000000000000000000000601260000000000000000000005090b032500000000000000000000010206032600000000000000000000000306022600000000000000000000000408022500000000000000000103090d0e05230000000000000000000005080b03240000000000000000000005080e032400000000000000000204090d0f052300000000000001070a0a0a0d0f072100000000040405070a0c0c0905091f000000000000000104060909020621000000000000000000000305010323)
  | 3,5 => (59,145,72,0x272f0244000000001f262d0345000000191c232a04460014161a20252c06460d1214151b212807470f1214181c1f2607471115181a20272f0746001013151b222d0647000f1010101722064800000f0f151c2305480000000c121920044900000b0f151c250549000c0e151e262c064800090d141b2127064906080f181e2428074900131b1d23272906481c2224282e2f2f0746001d2123292f2f064700181c1e262f2f06480000001b232b2f04490000001e262e2f04490000001b21292f044a00000000162228034b00000013192329044b00000010141e24044c00000000171d27034c0000001a202c2f044b000000171d252b044c000000001c2228034d000000191d2329044d00000015161c22044e00000013191f23044e0010161b1c1f20064d00101318191c1d064e0e101516191a1e074e0000151617272f054d000020282f2f2f054b00000000292f2f034c00000000002d2f024d00000000272e2f034d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108024b00000000000002014c00000000000006014c0000000000070f024b0000000818191a0449111516191a1f21074600121316171c1f0647000f101314191f06480000000c10161c04490000000d13191a0449000000060c1216044a00000000070d13034b000000040a1218044b00000000030f15034c00000000081218034c0000000b111b1f044b000000060c161c044c00000000070d19034d00000000060e14034d00000000010911034e00000000040c14034e00000009111317044d000000060c0e12044e000001070b0d13054e0006080c12141c064d070b1117202729074b00080e141b2226064c000309111a2123064d00000a131a2024054d0000000f161d23044e00000c131a2020054e000d181f1f1f20064d00020d141a1c1f064e00080f15171a1e064e091013171b1d20074d070e141a1b1d22074d00030a0f15191b064f000000050c13160451000000000209100353000000000000080155)
  | 3,6 => (203,204,24,0x2f019a)
  | 4,1 => (1,32,208,0x10101000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000002030303030000000000000000000000000000000000000000000103040304000000000000000000000000000000000000000000010404030500000000000000000000000000000000000000000405050504050000000000000000000000000000000000000104050506060606000000000000000000000000000000000000030405060607060700000000000000000000000000000000000304050607070707080000000000000000000000000000010405050606070708080a080000000000000000000000000000000001040606060608090809000000000000000000000000000000000203050607070709080a00000000000000000000000000000000020306070708080a080a000000000000000000000000000000000000040506080909060b000000000000000000000000000000000000030407090a0a060b00000000000000000000000000000000000005080a0a0a0a060a0000000000000000000000000000000001010106090b0b0b080b0000000000000000000000000000000001010202070a0b0b080c000000000000000000000000000000000103030307090a0c080c00000000000000000000000000000000000404040408080b070d00000000000000000000000000000000040304040404090b080d0000000000000000000000000001010103040405050a0c0c0b0c000000000000000000000000000000010204050506060a0a090d00000000000000000000000000000203030405060606060b0a0d000000000000000000000000000304040606070707070b0b0b0c0000000000000000000003040507070707070707070a0a0a0e0a0000000000000000000304050606060606060606060606060f0b000000000000000104050606070606060606060607070707110b000000000202020306070706050504040406060607070606140a00000000030603060504020202020203050603040404060614080402000304020000000000000304000101010404040404041805)
  | 4,2 => (1,59,176,0x30106000000000000000000000000000000000000040602060000000000000000000000000000000000000607020700000000000000000000000000000000000407080308000000000000000000000000000000000406070804090000000000000000000000000000000003060609040a000000000000000000000000000003040607090a060a000000000000000000000000000000050507080b050b000000000000000000000000000000030506090b050c000000000000000000000000000000000104090a040d0000000000000000000000000000000000080b0d030d0000000000000000000000000000000001060a0c040e000000000000000000000000000000000102090d040f0000000000000000000000000000000103080d0e050f0000000000000000000000000000000004040c0e041000000000000000000000000000000005050a0e0e0510000000000000000000000000010506060e0f0f0f080f000000000000000000000000000205070b0f1010071000000000000000000000000000010307080d0f10071100000000000000000000000000000206080c0e0f061200000000000000000000000000000204080c0d120612000000000000000000000000000000000408091104130000000000000000000000000000000001080a0f041400000000000000000000000000000002060a0b11051400000000000000000000000000000003060a0c110515000000000000000000000000000102080b0c0d130715000000000000000000000001070a0c0c0d1114140914000000000000000000000106090b0b0d0d0d12120a1500000000000000000001070a0b0b0c0c0d0d0e0e0b160000000000000000000306070a0c0c0c0c0e0f140b16000000000000000000000102060b0c0d0d0d0f100a17000000000000000000000004080b0b0d0d0e1014091700000000000000000003050a0b0c0c0e0e1013150b160000000000000000000106060908090c0d0f0f110b1700000000000000000006060503050a0c0e0e10130b17000000000000000602000002080a0b0d0f0f14140d160000000002000000040606080a0a0f1010141414101400000000000000000000030406060b0e101010100a150000000000000000000000020707070c0f11111109160000000000000000000000000607080d0f1011120816000000000000000000000000000307090d0f10120717000000000000000000000000040104080d0e0b0d081700000000000000000000000003040306070a0c0f0816000000000000000000000000000103030306090b0717000000000000000000000000000103030404080b07170000000000000000000000000202040405090c11081600000000000000000000000002040508090f1212081400000000000000000000000000020305090b1010071500000000000000000000000001030405090a0c0e0815000000000000000000000103040505060a0a0a0f0a14000000000000000203030404060606060b0b0f0f0d1200000000000304040506070707070b0b0b0e0e0e0f0f00000000000003040506060707070707070a0a0a0e1000000000000304050506060605030406060606060f100000000104030404060300010305050607070404110f0200000002000000000000010203050000000001140d0000000000000000000000000000000000000203020a00000000000000000000000000000000020403030407)
  | 4,3 => (8,89,136,0x11011e0000000000000000000000000a141a031e00000000000000000000000a131519041f00000000000000000009111314151d061f000000000000020a0e1213151b1d1e091e00000000000004090b101314171b1c091f00000000000000070c111214151718082000000000000000060c0d13131516190821000000000000020c0d11131417191f09210000000000000008090d0f1217181b082200000000000000000406090e14181b0723000000000000000002060a1316191f072300000000000000000002050c14181b062400000000000000000001050d151a1d0624000000000000000003090e131920220723000000000000000000050e11181c1e0624000000000000000000000e10171b1d0525000000000000000000000e13191c1f052500000000000000000000011015171b0526000000000000000000000009111b210426000000000000000000000d171c21220525000000000000000000000d13181d1e0526000000000000000000000b14181e2205260000000000000000051414191e222207250000000000101015151a1a1e2323230a2300000000000000111516161e1f1f1f082400000000000000071215171b1f202008250000000000000005111317181d1f20082600000000000001061216181c1e1f2209260000000000000002040709101c1d2208270000000000000000000508090c0e1106280000000000000000010607090a0f1107280000000000000000010208080a0b11072900000000000000010206080a0c0f140829000000000000000204070c0d10191f08280000000000000000000308090e151b06290000000000000000000000020a1016042a000000000000000000000206081013052a000000000000000000000002070b13042b000000000000000000000003070f17042b0000000000000000000005090d111f052a0000000000000000000001050b1114052b00000000000000000000030b0e1319052b000000000000000002090d131a1d25072a000000000000050d14161b1d2326260928000000000000030e1014151b1f24240929000000000000040c0e1012171d1e20092a0000000000000a0d0e1317191a1e20092a000000000007080a10121317171a1c0a2b0000000607090f11111313131718180c2b0406070d1011111212131314141e230f2a000000090b0b101212121214151a1f0c2b00000000080b0b1113131315161a1b0b2b00000008090b111313141416171f230c2a0607090f1212141415171b1d1f22240f280000030b0b0b0c12141515191b1d200d290000000000000b0b0d131515191a1c09290000000000000a0b0d131516181e210928000000000a0b0d1315171a1c1d22220b26090a0c1214141517181b1e1e2222220f230000000b0b0c12141418191a1e1e1e0c240000000000070b0b101515161a1a1a0a25000000000003080b0c1114161616160a2500000000000204090b0d12151617170a26000000000000000b0b0b0b12130c0c0826000000000000000000050606080a100625000000000000000000000102040607052600000000000000000000000001020403260000000000000000000000000003040225000000000000000000000000010709032300000000000000000000000000030502240000000000000000000000000001020224000000000000000000000000000607022300000000000000000000000205090a042100000000000000000205060b121314071e0000000000000000000203070e0f12061f00000000000000000000050b0c0e10051f00000000000000000107080a0c0d12071e00000000000003040608090c0d0b06091c000000000000000000020506080904061e0000000000000000000000010204030420)
  | 4,4 => (47,130,96,0x4301480000000000393b4143440546000000003233393d414206470000002c2e2f353b3c3e0748000026282b2c3337383c08491c242627282f3435383c0a4900002526282c30313538084a0000002326282c2f3134074b00001f2427282b2d2f30084b00000020252628292b2c074c000020212727292a2d37084c20212527282b2d333c420a4b00000000262b2c2f383e064c000000000000002d3339034d00000000000000003336024d00000000000000000032014e0000000000000000323a024e00000000000000000042014d0000000000000000000000000000000000000000000000000000000000000000003f014d00000000000000004446024b00000000000000000042014c0000000000000000003c014d0000000000000000003a014d00000000000000000036014e0000000000000000353b024e00000000000000000040014d00000000000000000000000000000000000000000000000000000000000000000043014d00000000000000004344024b00000000000000000040014c00000000000000003b3c024c00000000000000384044034b0000000034363b4044440649323237373c3c404545450a460000333338383c41414108470000002f3434383d3d3d07480000002b2f303439393907490000002b2c2c34353535074900000018181927353636074a0000001919191a222223074b0000001515151a1e1f23074b000000111111161a1a1f074c00000d0d0d1216161b1b084c0909090e121217171c1c0a4b000000000a0a0e13181a064c000000000000000a0e16034d00000000000000001213024d0000000000000000000e014e00000000000000000a0b024e0000000000000000000b014d0000000000000000000000000000000000000000000000000000000000000000000e014d00000000000000001319024b00000000000000000018014c00000000000000000014014d00000000000000000012014d0000000000000000000c014e0000000000000000080a024e0000000000000000000f014d0000000000000000000000000000000000000000000000000000000000000000000c014d0000000000000000141c024b0000000000000000001c014c0000000000000000181b024c00000000000000151b21034b0000000010161f22232806490c121b21232627292d2e0a4600001721242527272d2e08470000002223252628292e074800001e1f212326272a2f08480000001a1d1f2226282b0749000016191d1e2226282908491216191a1f2627282a320a4800001216171b22232628084a000000101213191f2022074c000000000c0d11151b1c064e00000000000a0b0d131505500000000000000000000b0152)
  | 4,5 => (176,177,24,0x4e019a)
  | 5,1 => (1,62,184,0x301030000000000000000000000000000000000000000040104000000000000000000000000000000000000000205020500000000000000000000000000000000000000030502060000000000000000000000000000000000000406060306000000000000000000000000000000000001040707040700000000000000000000000000000000000204070804080000000000000000000000000000000000020408090409000000000000000000000000000000000002050909040a0000000000000000000000000000000306090a0a0a060a0000000000000000000000000000000006070a0b0b050b000000000000000000000000000000000104090b0c050c000000000000000000000000000000000003070c0c040d00000000000000000000000000000000060a0b0d0d050d0000000000000000000000000000000105080b0d0e060e0000000000000000000000000000000206080b0c0e060f00000000000000000000000000010107070b0d0d0f080f0000000000000000000000000000000408080c0e0e06100000000000000000000000000000000307080b0e0f0610000000000000000000000000000101080b0e0f0f0f080f000000000000000000000000000000030b0d0f101006100000000000000000000000000000000106070e101006110000000000000000000000000000000204070c0f0f061200000000000000000000000000000003080c0d1012061200000000000000000000000000000003090b0d1013061300000000000000000000000000000004080a0d0f130614000000000000000000000000000005070a0e1212140714000000000000000000000000000000060e10121313061500000000000000000000000000000e0f111113141407150000000000000000000001090f0f0f0f12141414140b1400000000000000000000020a0e10101010131515150b150000000000000000000102070b0f101011111415150c160000000000000000000102080a0c0f0f12121414160c160000000000000000000002040a090d1012101212150b170000000000000000000005050a0a0b0d0d0f1313160b17000000000000000003050505080a090d13141416160d160000000000000000000002020105080c12131414140b170000000000000000000000000005070e0f131515150817000000000000000000000001020a0e1115151515150a1600000000000000000005070c1214141414141414140c140000000000000000000204090f11121213151515150c150000000000000000000002090a0f0f0f10121315150b1600000000000000000003070a0a0a0e090b0d0e14150c1600000000000000000000040a090b0809090c0d0d120b17000000000000000000040804020206090a0c0c0e130c170000000000000005030000000102060a0a0d0e12140e160000000000000000000000000000030708080d0f1007170000000000000000000000000001050607090b0e130817000000000000000000000000000105080a0c1014140816000000000000000000000002060a0b0b11111414140a140000000000000000000000030709090b0c0d1111110a150000000000000000000002070707090b0c0c0c0c120b150000000000000002020408080b0b0c0d0d0d0d12120e140000000000000307080a0a0b0c0d0d0d0d0d1111110f1200000003030709090a0c0c0c0c0c0c0c0c0f0f0f0f120f000000000004080a090a0a06080a0a0a0a0a0a0a0a1010000000000307090400000003040408090b0b0b0b0a1110000000040400000000000000020307090803070303120f010000000000000000000002030000000000010101150d000000000000000000000000000000000002030707040a0000000000000000000000000000000000020203030409)
  | 5,2 => (8,94,128,0x1a011a000000000000000000000000141a021b00000000000000000000000d1519031c0000000000000000000c16171a1c051c00000000000000000d1315151a1b061d00000000000000080e121416191c071e000000000003090f111416171c1d091e000000000001070a0d1215181b1d091f0000000000010a0d0f1315191d1d091f00000000000a1010171a1d1e1e1e091e0000000000010b0b121a1b1e1f1f091f00000000000008080f15161d1f1f082000000000000000000712131b1e1e062100000000000000040a12181c1c2107210000000000000000081015191d2006220000000000000000070d12161d1e06230000000000000002080e161c1f220723000000000000000003090e181e2006240000000000000000000a141a1e22052400000000000000050b151b202323072300000000000000000a10161e212106240000000000000000060d151a2022062500000000000000030c121520222307250000000000000000050d1a202123062600000000000000040d1b1c1f2123072600000000000416161c1c202222240925000000000010141517171d212123092600000000000f1012181c1c20222209260000000000000f12171b1b1e2223082500000000001015151a1f2023232309230000000000041112161a2122242409240000000000000d0d14171a1c2424082500000000000000000617181b1c23062600000000000000050b0f1a1c1c25072600000000000000000610111b1b2206270000000000000000070e0f19191e062800000000000000050b0e10131d2307280000000000000000060c0e11141e0629000000000000000000080f121d21052900000000000000060c13141c2126072800000000000000000a11141a1c2106290000000000000000081015181b20062a00000000000000070d13151a1e24072a00000000000000000a12151b1d21062b00000000000000091216161b1c26072b000000000009131416191c212627092a00000000000a10121417181e2324092b00000000000b11131618191e2127092b00000000000c14171a1e20242828092a00000c1115191e1f1f25252828280c2800000a0c171b1d1d1f20202525250c290000000d151b1b1b1b1e202020200b2a00000c12181c1c1c1c1f212121270c2a0000000f171b1c1c1d1d202121220b2b00000e14161600171d1e202022270c2b0e0f0000000000001e1e212226280e2a000000000000000000001b212123042b000000000000000000001b1f2226042b0000000000000000181e1e212427062a00000000000017171b1f222527270828000000000000121218181c2022220829000000000010111313171d20202309290000000000001012181e1e1e2424082800000000001116191f1f1f2424240926000011131b1f1f1f1f1f232323230c2300000f11161c1e1e1e1e1e1e1e1e0c2400000000101718181b1d1f1f1f1f0a2500000000121313120c0c0e0e0e130a250000000010110707070b0b0b0c0e0a2600000000000000000606060b0b0d062600000000000000000006060c0c1005250000000000000000000001070a0b0426000000000000000000000208080a0426000000000000000000030305090b05250000000000000000000406090e0f05230000000000000000000101050b0b05240000000000000000000001090a0f042400000000000000000004050a101105230000000000000102070c0f121415082100000000020c0d121212161617190a1e0000000000070b0d0d0d12121315091f00000000040a0a0a0b0d0f1313100a1f00000000000505050a0a0c0e0e0f092000000000000002020205050b0b0c0822000000000000000000000202060a042400000000000000000000000000030126)
  | 5,3 => (54,136,88,0x3c420248000000000000393b3f0349000000003434393a44054900313234373a3f44450848282e303035363c41420949292f313436373c3d450949003235373b3d41454508483238383d42424646460946003333393d3d4343430847003030373a3d3e3e3e0848000000003a3b3e3f3f054900000000003d3f3f4604490000000000003e3e41034a0000000000003c3c41034b000000000000004046024b000000000000000041014c000000000000004044024c0000000000003f4449034b0000000000003d3f44034c0000000000003b3e43034d000000000000000046014d00000000000000000000000000000000000000000000000000000000000049014d00000000000000000000000000000000000000000000000000000000000049014d000000000000474a4a034b000000000000424545034c000000000000404343034d000000000000004144024d00000000000000003f014e000000000000004046024e000000000000414647034d0000000000003f4142034e00000000003e404247044e000000003e40424547054d003a3a3e4042464648084b0035353b3b3f414143084c333436363a40404246094c0000353b3f3f414545074b000021212527272b310749202426262c30303233094600232525272b2b31310847001e20202426282c2c0848000000001f21242628054900000000001f2426280449000000000000242527034a0000000000001f2025034b000000000000002026024b000000000000000027014c000000000000002225024c000000000000232326034b000000000000212124034c0000000000001c1c1f034d00000000000000001d014d0000000000000000000000000000000000000000000000000000000000001d014d00000000000000000000000000000000000000000000000000000000000020014d00000000000023282b034b000000000000222729034c0000000000001d2227034d000000000000002226024d000000000000000025014e000000000000002026024e000000000000252a2a034d000000000000252828034e000000000020272729044e000000002727282b2c054d00282828292c2f3636084b0023232329292d3333084c2020202424292e2e34094c00212125292b2f3134084b21292a2f303235373d094924252a30313636383e0949002122272c2f323435084b00000000222c2d3232054d000000000000272b2d034f00000000000000242a0251)
  | 5,4 => (189,190,24,0x66019a)
  | 6,1 => (6,90,136,0x1d011d000000000000000000000000001b1d021e00000000000000000000001c1c1c1e041e00000000000000000000191c1d1d1d051f0000000000000000171c1d1d1e1e1e071f000000000016191b1d1e1e1e1e1e1e0a1e00000000001618181a1d1f1f1f1f1f0a1f0000000000171717191b1e1e1f1f200a20000000000014171818181c1c1e20200a2100000000001718181919191d2021210a2100000000001416181919191c2021220a220000000000101315181a1a1b1f20220a23000000000000001019191a1c2121230823000000000000000000111a1b212122062400000000000000000017191e22222306240000000000000013161b21232323230823000000000000000000151f222324240624000000000000000000001c1f2223240525000000000000000000181b1f212325062500000000000000000000171c1f212405260000000000000000001416181f22250626000000000000001013151c2323252508250000000000000000001119212323230626000000000000000000191e24242424062600000000000000162424242424242408250000000000232323232323232323230a230000000000212424242424242424240a2400000000001e2222242424242525250a250000000000191c1d1d1d21232425250a2600000000001c1d1d1e1e1e212126260a260000000000191b1d1e1e1e1e1e1e270a27000000000015181a1d1f1f1f1f1f230a2800000000000000141e1e1f1f1f20270828000000000000000000141a1e1e2125062900000000000000000017191b2122270629000000000000001316181b222528280828000000000000000000131b222226260629000000000000000000001c1c1c1e23052a000000000000000000191c1d1d1e21062a000000000000000000001c1d1d1e1f052b000000000000000000191b1d1e1f24062b0000000000000015181a1d20222525082a000000000000000000151d1f212526062b0000000000000000001e1e21262727062b000000000000001b1f222727282828082a00000000001f2325272828282828280a280000000000232326262829292929290a290000000021232323232729292929290b2a00001f1f222323242427272828282a0d2a0000000020222424242424262626290b2b000000001e2023232323232323272a0b2b00001e1f2123242424242424282a2a0d2a000000001a222324242424252528280b2b000000001f222223232325252525290b2b00001a1f1f000000242626262629290d2a1b00000000002324262626262828280f28000000000000202224252525252525092900000000000000002525262626262607290000000000000000262626262626260728000000000000202225252525252525092600001e1e1e232323232323232323230d23000000001f232424242424242424240b2400000000001e2224242424242424240a25000000001012121d232323232323250b250000000000111111121d21212121240a260000000011111111111e1618181a1a0b260000121212121212131517171717170d250000000000121212131313131313150a260000000000001313131313131313130926000000000000000011111111111111072500000000000010101010101011131509230000000000000d0d0d101010111112092400000000000000000d0d1111111111072400000000000000000e10101010121207230000000000000d0d10101111111212092100000b0b0d1111111111111316181b0d1e000000000b0e1212121212121315170b1f000000000c0f0f0f121212131314160b1f00000b0d0d0d0f0f131313141416160d1e00000c0c0c0d0d10121414141412120d1e0000000c0c0c0c0c0e1113131212120c20000000000d0d0d0d0d0d0e10120f0f0b2200000000000000000d0d0d0e0e0e0d072400000000000000000000000e0e0e0e0426)
  | 6,2 => (50,131,96,0x454502490000000000454546464605480041434546464646464609463e4040424547474747470a473f3f3f414346464747470a483c3f40404044444646460a493f4040414141444444490a493c3e40414141414141480a4a383b3d404242424242460a4b0000004141424242434a074b00000000000041414448044c0000000000000044454a034c00000000000045484b4b044b00000000000045454949044c00000000000000000046014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b014d000000000000484b4b4b044b00000000000048484848044c00000000000000000049014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a014d00000000000048484a4a044b00000000000046464848044c00000000000000464646034c00000000000047474747044b000000474747474747470749464646464646464646460a46444747474747474747470a47414545474747474747470a4800353535353e4646464609493434343434343436363a0a49343434343434343434370a4a353535353535353535350a4b00000034343434343434074b00000000000034343434044c00000000000000353535034c00000000000033333535044b00000000000031313333044c00000000000000000031014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032014d00000000000033333333044b00000000000030303033044c00000000000000000030014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035014d00000000000032323636044b00000000000030303336044c00000000000000313637034c00000000000033373a3a044b00000031383939393a3a07493539393939393b3e40430a46333a3a3a3a3a3a3b3d3f0a47323737373a3a3a3b3b3c0a4835353537373b3b3b3c3f0a483434343535383a3c3c3c0a49343434343436393b3b3d0a4a0035353535353536383a094c00000000003535353636054e000000000000000036360250)
  | 6,3 => (180,181,24,0x7b019a)
  | 7,1 => (57,140,72,0x464602470000444646464605460042424547474706474343434346474707484344444446464807480044444444444706494545454545454807490046464646484806480000004646464604490000004747474704490047474747474706484646464646464607460047474747474706470048484848484806480000484848484805490049494949494906490049494949494a064a0000000048484a034b0000000000494b024b0000000000004a014c00000000004b4b024c00000000004b4b024b0000000000004c014c0000000000004c014d0000000000004d014d0000000000004c014e00000000004a4d024e00000000004d4d024d0000000000004b014e00000000004c4c024e000000004c4c4c034d004b4b4b4b4b4b064b004c4c4c4c4c4c064c00004c4c4c4c4c054d004a4a4b4b4b4d064d0047474949494c064e46464646464a4d074e000047474b4d4d054d00000000004b4b024e0000000000004c014e00000000004c4c024d00003e3e454b4b054b00000000003d3d024c0000000000003d014c00000000003e3e024b00003c3c3e424205493c3f43434343430746003d40404042420647003c3e3e3e3f3f064800003d3d3d3d3d0549003d3d3d3d3d3d0649003e3e3e3e3e3e064a000000003d3d3d034b00000000003d3d024b0000000000003e014c00000000003c3c024c00000000003c3f024b0000000000003d014c0000000000003c014d0000000000003d014d0000000000003d014e00000000003e3e024e00000000003e3e024d0000000000003f014e00000000003e40024e000000003f4141034d003f4040404040064b00404040404040064c00004141414141054d00414141414141064d00424242424242064e43434343434343074e00424242424242064d00000042424242044e00000043434343044e00414143434343064d41444444444444074b00424545454545064c41434345454546074c42424346464646074c00424242444747064e000043434343450550000000000043430252)
  | 7,2 => (196,197,24,0x89019a)
  | 8,1 => (178,179,24,0x8f019a)
  | _,_ => (0,0,0,0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_1 : verifiedLayers stages 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_2 : verifiedLayers stages 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_3 : verifiedLayers stages 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_4 : verifiedLayers stages 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_5 : verifiedLayers stages 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_6 : verifiedLayers stages 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_7 : verifiedLayers stages 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem verified_8 : verifiedLayers stages 8 = true := by decide +kernel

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

namespace G

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 203 | 4 => 176 | 5 => 189 | 6 => 180 | 7 => 196 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 27 | 3 => 47 | 4 => 78 | 5 => 102 | 6 => 123 | 7 => 137 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 154 := by
  interval_cases r <;> decide +kernel

/-- The search context of a collision-free nine-element subset of [1, 154]. -/
theorem ctx (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 154) (hc : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) : Ctx A 154 cb := by
  have inj : (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, Finset.mem_powerset.mp hS, T, Finset.mem_powerset.mp hT, hne, heq⟩
  have hsd : Erdos1.IsSumDistinctSet A 154 := ⟨hA, inj⟩
  exact ⟨hsd, hc, by decide,
    fun B hB hne h8 => bound_on_subset cut_le St0.verified cert hsd hc hB hne h8⟩

/-- The third-largest element a of A (below the maximum N and the second-largest b) and the
search state reached after N, b and a have been chosen. -/
theorem third {A : Finset ℕ} (N b U : ℕ) (hbN : b < N) (c : Ctx A N cb) (hN : N ∈ A) (hb : b ∈ A)
    (h3 : ∀ x ∈ A, U < x → x = N ∨ x = b) :
    ∃ a, 137 ≤ a ∧ a ≤ U ∧ a ∈ A ∧ (∀ x ∈ A, a < x → x = N ∨ x = b) ∧
      St A 6 a (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  classical
  let C : Finset ℕ := (A.erase N).erase b
  have hbe : b ∈ A.erase N := Finset.mem_erase.mpr ⟨by omega, hb⟩
  have hCc : C.card = 7 := by
    change ((A.erase N).erase b).card = 7
    rw [Finset.card_erase_of_mem hbe, Finset.card_erase_of_mem hN, c.2.1]
  have hCA : C ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : ∀ x, x ∈ C ↔ x ∈ A ∧ x ≠ N ∧ x ≠ b := by
    intro x
    simp only [C, Finset.mem_erase]
    tauto
  have ha := Finset.max'_mem C hne
  have hl0 := c.2.2.2 C hCA hne (by omega)
  rw [hCc] at hl0
  have hl : 137 ≤ C.max' hne := hl0
  obtain ⟨haA, haN, hab⟩ := (hmem _).mp ha
  have haU : C.max' hne ≤ U := by
    by_contra hgt
    rcases h3 _ haA (by omega) with e | e
    · exact haN e
    · exact hab e
  have hmaxp : ∀ x ∈ A, C.max' hne < x → x = N ∨ x = b := by
    intro x hx hlt
    by_contra hh
    have hh' := not_or.mp hh
    have hle := Finset.le_max' C x ((hmem x).mpr ⟨hx, hh'.1, hh'.2⟩)
    omega
  have hbP : b ∉ insert N (∅ : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    omega
  have haP : C.max' hne ∉ insert b (insert N (∅ : Finset ℕ)) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    exact not_or.mpr ⟨hab, haN⟩
  refine ⟨C.max' hne, hl, haU, haA, hmaxp, C.erase (C.max' hne),
    insert (C.max' hne) (insert b (insert N ∅)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha, hCc]
  · exact (Finset.erase_subset _ _).trans hCA
  · intro x hx
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
    rcases hx with e | e | e
    · exact e ▸ haA
    · exact e ▸ hb
    · exact e ▸ hN
  · refine Finset.disjoint_left.mpr fun x hx hp => ?_
    have hxC := (hmem x).mp (Finset.mem_of_mem_erase hx)
    have hxne := (Finset.mem_erase.mp hx).1
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hp
    rcases hp with e | e | e
    · exact hxne e
    · exact hxC.2.2 e
    · exact hxC.2.1 e
  · exact free_insert (free_insert (free_insert free_empty (Finset.notMem_empty _)) hbP) haP
  · intro x hx
    exact lt_of_le_of_ne (Finset.le_max' C x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 27)

theorem comp2 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47)

theorem comp3 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78)

theorem comp4 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102)

theorem comp5 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102) (Nat.pow 2 123)

theorem comp6 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl, show cb 6 = 123 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 102) (Nat.pow 2 123) (Nat.pow 2 137)

theorem comp7 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 102 from rfl, show cb 6 = 123 from rfl, show cb 7 = 137 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem t_151_137 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  exact R5 c t_151_137_c0.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem t_151_138 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  exact R5 c t_151_138_c0.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem t_151_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  exact R5 c t_151_139_c0.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_140_c1 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem t_151_140 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  rcases Nat.lt_or_ge x 139 with g0 | g0
  · exact R5 c t_151_140_c0.out (by omega) (by omega) hf hst
  exact R5 c t_151_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_141_c1 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem t_151_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  rcases Nat.lt_or_ge x 139 with g0 | g0
  · exact R5 c t_151_141_c0.out (by omega) (by omega) hf hst
  exact R5 c t_151_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_142_c1 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem t_151_142 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  rcases Nat.lt_or_ge x 137 with g0 | g0
  · exact R5 c t_151_142_c0.out (by omega) (by omega) hf hst
  exact R5 c t_151_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def t_151_143_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem t_151_143 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨x,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ x := h1
  rcases Nat.lt_or_ge x 138 with g0 | g0
  · exact R5 c t_151_143_c0.out (by omega) (by omega) hf hst
  exact R5 c t_151_143_c1.out (by omega) (by omega) hf hst

end G

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro A hA hN hb _ h3 hc _ _ _
  by_contra hno
  have c := OMA.SumDistinct9.G.ctx A hA hc hno
  obtain ⟨a, ha1, ha2, _, hmax, hst⟩ :=
    OMA.SumDistinct9.G.third 154 151 143 (by decide) c hN hb h3
  interval_cases a
  · exact OMA.SumDistinct9.G.t_151_137 c hst
  · exact OMA.SumDistinct9.G.t_151_138 c hst
  · exact OMA.SumDistinct9.G.t_151_139 c hst
  · exact OMA.SumDistinct9.G.t_151_140 c hst
  · exact OMA.SumDistinct9.G.t_151_141 c hst
  · exact OMA.SumDistinct9.G.t_151_142 c hst
  · exact OMA.SumDistinct9.G.t_151_143 c hst
