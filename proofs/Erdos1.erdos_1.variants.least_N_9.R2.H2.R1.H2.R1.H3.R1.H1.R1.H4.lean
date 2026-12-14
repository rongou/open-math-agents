import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

/-! Proof of R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H1 (exact maximum 159, second-largest element in 143..151).

Reuse: the generic rank/envelope/free-mask machinery in `OMA.SumDistinct9` is adapted from
upstream PR #75236 and the merged sibling proof for maximum 157 (second-largest 156), which in
turn adapted the bounds machinery from `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1`. All credit
for that shared infrastructure goes to its authors.

New here: `bellGap`, `bound_on_subset_gap`, `second_largest_of_bell`, and `slice_gap`, which
use the exact window width `b` and gap `N - b` at the top envelope step to tighten all subset
lower bounds for `b < N`; minimal top-down certified stage tables `St0` for this slice; and
kernel-checked search certificates closing every candidate with `b` in `143..151`. -/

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

/-- `Cov A j F lo hi`: no next element `a` in `[lo,hi)` continues the search state. -/
def Cov (A : Finset ℕ) (j F lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → F.testBit (1450+a) = true → St A j a (fcommon F (Nat.pow 2 a)) → False

theorem cj {A : Finset ℕ} {j F l m h : ℕ} (x : Cov A j F l m) (y : Cov A j F m h) : Cov A j F l h :=
  fun a h1 h2 => (Nat.lt_or_ge a m).elim (x a h1) fun g => y a g h2

theorem cp {A : Finset ℕ} {j F p : ℕ} (h : St A j p (fcommon F (Nat.pow 2 p)) → False) :
    Cov A j F p (p+1) :=
  fun a h1 h2 _ hst => h (by obtain rfl : a = p := (by omega); exact hst)

theorem nd {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (x : Cov A j F (bd (j+1)) hi) (hj : j+1 ≤ 8 := by decide) : St A (j+1) hi F → False :=
  fun h => let ⟨a, h1, h2, hf, hst⟩ := st_step c hj h; x a h1 h2 hf hst

/-- One top-step envelope transition peeling off N above an 8-element set bounded by b < N,
using window width b and the gap (N - b) on the shifted copy. -/
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max ((i - j) - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2^n) (m / 2 + 1 - (m - 2^n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ i d, f i d ≤ g i d) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def verifiedLayers7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) (8 - r)

theorem verifiedLayers7_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 - r → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers7 st r = true := every_intro h

theorem certified_le7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8 - r)
    (h : verifiedLayers7 st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ (8 - r) = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Tighter lower bound on max(B) for B ⊆ A.erase N (|B| ≤ 7) when all elements of A.erase N
are at most b < N, using window width b and gap N - b at the top step. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N b : ℕ}
    (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hN : N ∈ A) (hle : ∀ y ∈ A.erase N, y ≤ b)
    (hB : B ⊆ A.erase N) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let U := A.erase N
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr7 : r ≤ 7 := h7
  have hUA : U ⊆ A := erase_subset N A
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hN, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hUins : insert N U = A := insert_erase hN
  have hUsd : Erdos1.IsSumDistinctSet U b := by
    refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hUA hx))).1, hle x hx⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    exact congrArg (Subtype.val : A.powerset → Finset ℕ) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hUA)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hUA)⟩ heq)
  have hm : cut r ≤ 512 := hcut r hr hr7
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P' := U \ B
  have hdis : Disjoint P' B := disjoint_sdiff_self_left
  have hPB : P' ∪ B = U := sdiff_union_of_subset hB
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hB, hUcard]
  let w := B.max' hne
  have hwb : w ≤ b := hle _ (hB (max'_mem B hne))
  let i := rank U t
  let j := rank U (t - N)
  have ht_eq : cut r = i + j := by
    rw [← ht, ← hUins, rank_insert hNU t]
  have hji : j ≤ i := rank_mono U (by omega)
  have hi_le : i ≤ 2 ^ 8 := by simpa [hUcard] using rank_le U t
  have hwinA := window h t b
  rw [ht, ← hUins, rank_insert hNU (t + b)] at hwinA
  change rank U (t + b) + rank U (t + b - N) ≤ cut r + b at hwinA
  have g0 : i ≤ rank U (t + b) := rank_mono U (by omega)
  have g1 : j ≤ rank U (t + b - N) := rank_mono U (by omega)
  have h0 := growth U b hle (by omega) t
  have h1 := growth U b hle (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift : t - (N : ℤ) + (b : ℤ) = t + (b : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  have hgap := window hUsd (t + b - N) (N - b)
  have eqGap : (t + (b : ℤ) - (N : ℤ)) + ((N - b : ℕ) : ℤ) = t := by omega
  rw [eqGap] at hgap
  let d := rank U (t + b) - i
  let d' := rank U (t + b - N) - j
  let L := expand 8 i - i
  let K := max ((i - j) - (N - b)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; change expand 8 i ≤ rank U (t + b) at h0; omega
  have hd'lo : K ≤ d' := by
    dsimp [K, d']
    change expand 8 j ≤ rank U (t + b - N) at h1
    change i ≤ rank U (t + b - N) + (N - b) at hgap
    omega
  have hdd' : d + d' ≤ b := by dsimp [d, d']; omega
  have e0 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + b) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (b - d) (by
      rw [hPB, eqShift]; change rank U (t + b - N) ≤ j + (b - d); dsimp [d, d'] at *; omega)
  rw [hPB, hp] at e0 e1
  have eqShiftW : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [eqShiftW] at e1
  have hwinW := window h t w
  rw [ht, ← hUins, rank_insert hNU (t + w)] at hwinW
  have hsum_env : envelope r (8 - r) i d + envelope r (8 - r) j (b - d) ≤ w := by
    change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
    change envelope r (8 - r) j (b - d) + j ≤ rank U (t + w - N) at e1
    change rank U (t + w) + rank U (t + w - N) ≤ cut r + w at hwinW
    omega
  have hbell_le : bellGap 8 (N - b) (cut r) b (envelope r (8 - r)) ≤ w := by
    unfold bellGap
    refine Nat.le_trans (minFrom_le _ _ _ j (by omega) (by omega)) ?_
    dsimp only
    have hsub : cut r - j = i := by omega
    rw [hsub]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) ≤ w
    rw [if_pos (by omega)]
    exact Nat.le_trans (minFrom_le _ _ _ d hdlo (by omega)) hsum_env
  have hcert_r := hcert r hr hr7
  have hmono := bellGap_mono 8 (N - b) (cut r) b (fun ii dd => certified_le7 st r (8 - r) ii dd le_rfl (hv r hr hr7))
  exact (hcert_r.trans hmono).trans hbell_le

/-- Certified lower bound on the second-largest element of any 9-element sum-distinct set
with exact maximum N ≤ 160, using a single bell step (no stage table needed for r = 8). -/
theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Directly turn a fixed-b slice refutation into a collision, using gap-certified bounds sb. -/
theorem slice_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut sb : ℕ → ℕ} {N b : ℕ}
    (hN160 : N ≤ 160) (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → sb r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    (hsbN : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ N)
    (hsb8 : sb 8 ≤ b)
    (hrej : ∀ A : Finset ℕ, Ctx A N sb →
      ¬ St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hbA : b ∈ A)
    (hle : ∀ y ∈ A.erase N, y ≤ b) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases hNB : N ∈ B
    · exact (hsbN B.card (card_pos.mpr hne) hB8).trans (le_max' B N hNB)
    · have hBU : B ⊆ A.erase N := fun x hx =>
        mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
      by_cases h7 : B.card ≤ 7
      · exact bound_on_subset_gap hbN hcut hv hcert hsd hcard hN hle hBU hne h7
      · have hB8eq : B.card = 8 := by omega
        have hUcard : (A.erase N).card = 8 := by rw [card_erase_of_mem hN, hcard]
        have hBeq : B = A.erase N := eq_of_subset_of_card_le hBU (by omega)
        have hbB : b ∈ B := by rw [hBeq]; exact mem_erase.mpr ⟨by omega, hbA⟩
        rw [hB8eq]
        exact hsb8.trans (le_max' B b hbB)
  have c : Ctx A N sb := ⟨hsd, hcard, hN160, hbound⟩
  have hb_er : b ∈ A.erase N := mem_erase.mpr ⟨by omega, hbA⟩
  have hbN_ne : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hst : St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) := by
    refine ⟨(A.erase N).erase b, insert b {N}, ?_,
      (erase_subset _ _).trans (erase_subset _ _),
      insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr hN⟩, ?_,
      free_insert (free_insert free_empty (notMem_empty _)) hbN_ne, ?_⟩
    · rw [card_erase_of_mem hb_er, card_erase_of_mem hN, hcard]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · exact (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hp)
    · intro x hx
      have hne_b : x ≠ b := (mem_erase.mp hx).1
      have hx_le := hle x (mem_of_mem_erase hx)
      omega
  exact hrej A c hst

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,81,0x404040c0400000004040404040a040001020202020202070300000000000000018081800040404040404041c120404040404040404120802020202020202020803)
  | 2,2 => (1,16,81,0x404040c04000000000002040406040000000000020202030300000000000000000000000000000000404100c100000000000040404060a000000000002020303060000000000000182010300000000004040410101c00000404040404080c0f0202020202020205090600000000000000018083800040404040404041c1e0400040404040404120c02020202020202020804)
  | 2,3 => (1,32,82,0x1010100000000000000408080800000000000001020203000000000000000000000000000000000000101050000000000000081408140000000000010203030600000000000000010041c000000000001010403080000000000808081810200000000002020306040900000000000000c1008280000000001010406040a00000000004080810102c0000000002020202040b0000000000000182408280000000000010407030b000000000000808140c300000000000030303030c000000000000c0c100c340000000001010405040d0000004080808141818300000000000020306030d000000000000c0c180c340000010101040406060c8080808081010101c24290202020202020205090b0000000000000000c042c0000000001010101040a00000000008080808102002010202020202020805)
  | 2,4 => (1,57,89,0x200838000000000000000414082000000000000000040a0412000000000000010203030a000000000000000204010500000000000000410200c2c00000000000002040c0618000000000000000306020d000000000000018204018680000000000000008180838000000000000000206041e000000000000000202020f0000000000000000000000000000000000000041c08400000000000040a161c081e00000000000003090c0310000000000000020384818880000000000000c141c0c48000000000002080a0c08240000000000000203070313000000000000000203810a00000000000000814200c5000000000000000040c042a0000000000000206090315000000000002038406020a000000000041014203014540000000004040a0a120a2c00000000030303070c0516000000000181820384828b8000000040410101c20185c00000404040a0c14180e2c00000000020305080a0517000000000081830304028b8000004040c101818181c580002020808080e1a201028000000010202050b0e0615000000000000000304810b0000000000004101c28105800000000000004080e062e0000000000000303060317000000000000810202020b0000000000000000c14085c000000000000040a0c062e0000000000030306060416000000018082020384030a00000000000081014201054000000000004060a10082a000000000102050508051400000001818183030403094040410101018181824283c00000404040608080e0e20010000000202020205091000000000000000000180878000000000004000004103400000000000000040404140000000002020202020506)
  | 2,5 => (7,90,98,0xa011d00000000000000000102c08780000000000000004090e031e0000000000000000c20300c7c00000000000003070a0b041f000000000101c202c4050187800000000030507081014061f000000000041014183444188000000000000003070b0f042100000000000101c283850148400000000000000080c1103220000000000000001828380c8c00000000000006090a0e04230000000000000001c20300c9000000000000000060a100324000000000000024384050108c000000000000060b0e110424000000000000018242838109400000000000000060a0d0325000000000000000001828089800000000000000000507022600000000000000c142020109400000000000001030606042600000000000000010101c0c9800000000000002050d120425000000000003040506c78148c0000000000060c11151c052400000000000082c304c5c1494000000000000090a11150426000000000000018283c58109800000000000000060a0f03270000000000000001828340ca000000000000000090b0c03280000000000000001824280ca40000000000000104090a042900000000000081418242814a00000000000000304060b042900000000000000404202c10a80000000000000006090b032a00000000000000000002804ac00000000000000000009012b00000000000000000202808a800000000000000000109022b00000000000000000182808ac00000000000001090c10042a0000000000820303c405018a00000000000070c0d10140529000000000000c242c344414a8000000000006090a0e14052a00000000000101c20304414ac000000000205070a0a0e062b0000000101418202c3c501ca800000002030606060a0f072b000000004080c10202c3c1cac0000000002060a0a0d0e062a00010141c20283034445024a0000303060606090a0d100929000000008101c202c34341ca4000000020207080c0c0d072800008081c1c2028303030249a020707080a0a0d0f16190b2300008101c1c202c30445c249000000000060606090d0f062500000000008081c242c341894000000000000020207070426000000000000000001424089800000000000003070a0d0425000000000000008081c1c1098000000000000000002020226000000000000000000000000000000000000000000004012300000000000000000000000000000000000000000000201240000000000000000000000000000000000000000003070221000000000000810181c28147800000000000001030407041f0000000000000040c1c24107c00000000000000000209021e000000000000000141c280c7000000000010505080808061900000000000080c181810146400000000000000010302031b)
  | 2,6 => (41,133,76,0x13191e034800000000a10151a044900000070c12171b0549000000013171a1b04480000013191f242805460000000181c242804470000014151a212505480000f1213191e2206490001012161c202806490000f1014191e24064a00a0d0e1012171d074b80b0c0e10141b1e084b609090c0e11181c084c0000a0b0c13171b064c0000a1115101f21064b0000002070c1121054c000000003090e1d044d0000000000a1b1d034d00000000000001b014e00000000000001b014e000000000001017024d000000000000014014e000000000000016014e000000000001b1f024d0000002061f1f1f054b0000000041d1d1f044c0000000011b1b1d044d000000000001b1b024d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1f0249000001f1f1f34370546000001d1d1d24350547000001b1b1b1d270548000000000001b2702490000000000000240149000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1e024600000000000171b024700000000000171b024800000000000001d014800000000000000501490000000000002070249000000000040b1d0348000000000040a0e0349000000000050c1103490000000090a0d11044800000090d12181d054600000000a0f1419044700000060b060a1105470000004080f101105460030a0e0f121215074400000070c0d0f100546000000005090b0d0448000000000020207034a)
  | 3,1 => (1,16,130,0x101010301000000000000000000000000408080c0800000000000000000000010203030403000000000000000000000080c0c0c101000000000000000000004040404040504000000000000000080810101010141c14000000000000000202030303030507060000000000000000000000000101808180000000000000000010101010105060700000000000000000080808080818181f03030303030303030303030306060f06000000000000008080c0c0c0c0c0c201c000000000000030404040404040408070000000000010080c101010101010241800000100030303030303030303030c04)
  | 3,2 => (1,32,130,0x1010100000000000000000000000000408080800000000000000000000000103030303000000000000000000000040c0c0c1010000000000000000000000303040404050000000000000000000000810101410140000000000000000000000030306030600000000000000000000000000018041c0000000000000000000000000105020800000000000000000000008080820102000000000000000000000000303070309000000000000000000000000c10100c280000000000000000000004040509040a00000000000000000000010141418102c0000000000000000000102050609050b0000000000000000004141818282818280000000000000000010505070707060b000000000000000040808141c1c201c300000000000000002030306060809070c000000000000000040c0c0c0c1c241c340000000000000004040404040709070d0000000000808101010101010202828300000000000020203030303030509090d000000000000000000000001010200c340000000000000101010101050509080c00000000000080808080818182424242b00000000000000030203030306060f0b00000000000000804080c0c0c0c0c202c0000000000000302020404040404080a00000000000000808101010101010202000000000030203030303030303030a05)
  | 3,3 => (1,63,105,0x40204000000000000000000020302030000000000000000000101810200000000000000000000c1008140000000000000000040808060c00000000000000000303060306000000000000000000000380838000000000000000000041c0820000000000000000000040c04120000000000000000000203020a00000000000000000002050105000000000000000000c14240c2c0000000000000000000a0c04180000000000000000000405020d00000000000000000083860186800000000000000000014180838000000000000000000040e041e000000000000000106070b040f000000000000000101840482080000000000000000c1c2834104000000000000a0c14161c1e0c1e00000000000506090b0b0c0610000000000002028305050683088000000000010101c1c1c34184800000000040a0e0e10181e0e24000000000203060608090f07130000000081018181838486840a00000000c080810101c243c205000000000000406080808140c2a000000000000020303090d05150000000000000003050609020a000000000000004141c2c44145400000000000002040c0c180a2c000000000000020203090f05160000000000000000020406018b80000000000000014142424105c0000000000040a0c0c1a240c2c0000000000000206070b0f05170000000000010202840585830b800000000001c201c2434441858000000020a10141c1e26261028000000000107080b0c101007150000000000008304048686830b00000000000102020242828185800000000000a0a0e1214160c2e0000000005060509090b0c07170000000001830305050606838b0000000000c1c1c1c1c2c341c5c000000040a0c0c0e0e161a102e0000020303060608080b0d09168101018183038404040607060a00010101010101c1c1c2434285404040806080808080c1018162a020203030303030307070b0b140000000000018182040406030900000000410141420243030203c000000000004040c0a12120c20000000000001010103060606100000000080000001818181840780000000000000c10100c10143400000000020206060808080e1400000001010303030303030808)
  | 3,4 => (10,101,113,0x3c48085800000000000000141a1e24280a2a000000000000060a0b0e0f120616000000000002830485858609838b800000000000814182828344c1c60000000000000040a0e0e1a240c320000000000000407080c0f16061900000000000001830404878b030d0000000000000080c18243450186c0000000000000206080e12200c38000000000000010204040b16061c000000000000000001818508820e8000000000000000000001c4008780000000000000000020e1a26083c000000000000000001060c10041f000000000000000001848687820f8000000000000082028385870187800000000000000040e122a360a3e0000000000000000040610160420000000000000000000028689819080000000000000000142c486010840000000000000000000a1c28064400000000000000000000041002230000000000000000000005078111800000000000000000000142c089000000000000000000000142204480000000000000000050e191e042300000000000000000005078981920000000000000000000142c3c0c940000000000000000000a161e064a00000000000000000000050b02260000000000000000000003078113000000000000000000c403c501094000000000000000000142426064c0000000000000000050a0f140426000000000000020307098c1003128000000001040446474788488208c000000000020182c34363c3e0e480000000000030c1314181b1c07250000000000010488098a8a8c839300000000000203c404c5454581c98000000000006141e2028282e0e4e000000000000060a0f1111170628000000000002050608090b0c839400000000000101c2c40484c5c1ca400000000020c181a202226321052000000060b0d0e0e1215191c09280000000384058607070a0b0e04948000004101c202834344c586828a8000002080e12141420282c381454000000010408090b0e101117092b000000010484058587080a0c049580000141824282c344450587028a800000a0e0e0e1416181e222e14560205060507070a0b0c0c0c120c2b000002830404050585878a8c8515000001c20202030385060688028a0000000020c0e121a262a323e125200000000000406080e12141a072a000000000001018486878a8e8395000000000000000182430486014ac000000000000060e101a1a260c560000000000030508090e1417072a0000000000000102830386098315800000000000000001028345010ac0000000000000010141a22220a540000000000080a0d0e121719072800000000000003840405880903148000000000000001c2034404414a40000000000000e1a1c1c1c1c0c5000000007080808080b13191a0926000000000506870b0d0d8f0f84118000000002828284c505c70702090000000000004102022282a320e4a0000000000000d0e1112161606250000000000000000070789098213000000000000000001c30403810980000000000000e101618161a0c4a0000000000000008080a0d0e052600000000000000000384850782130000000000000000420303438149400000000000e1014161a20220e460000000000000708090a0e100624000000000000038405050687831200000000000102020282c34381c8c000000080a0c101414161c1e124303020407070a0b0c0c0c10120d1e000002020304040505058688850f80000040c18181c200c20303c287c0000040604000c0a0e12161e143c000000000000030000040a0a061d)
  | 3,5 => (49,156,139,0xa004fc000000000000000000000000111296019f800000000000000000000001e1f232a044000000000000000000000032383a3e4c0a82000000000000000005c6464687894b01d0400000000000000098a0b8c0c8d10940421000000000000000131415181920262b08420000000000000262a2a2c3a46505660128200000000000004050505c748894acc025080000000000000000088b8d8f92949803a1800000000000000000015171d22252c064400000000000000000242a323a404e640e8800000000000000000004860687c98b41914000000000000000000088a8c8e11950323000000000000000000e0f161a20252c074600000000000000000141e26283642500e8e000000000000000142c3c4c60707c98211c0000000000000000070a0c0d10139903a300000000000000000000000151b222d04470000000000000000000000000002e440490000000000000000000000000054708c0d20000000000000000000000000000c9001248000000000000000000000000001c250249000000000000000000000002a3c4c58089000000000000000000000000506c849c11240000000000000000000000000f121401a4800000000000000000000001d232729044800000000000000000384448505c6c780e8c000000000000000000000848ca4d4ec151c000000000000000000000e0f13181b02a40000000000000000000000000002b310249000000000000000000000000000006e029200000000000000000000000000000c0052800000000000000000000000000001400a580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001780a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000646e049600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc052c00000000000000000000000017981801a4800000000000000002f3030303d4041074600000000000000000000e606060647c0c8e000000000000000000000bcc0c0c8c8152000000000000000000000179818181802a4800000000000000000000043030303005490000000000000000000000012222660089400000000000000000000000183038bc112c00000000000000000000008385868982a58000000000000000000000006080c12044c00000000000000000000000000e16220698000000000000000000000002038506c112c00000000000000000000000184888d02260000000000000000000000000000a13024d0000000000000000000000000001e2c049a000000000000000000000000000304c093800000000000000000000000000068c012700000000000000000000000020d141a044d0000000000000000000000000101e2a069c000000000000000000000000024404c0d38000000000000000000000003870a0d822680000000000000000030a0f15192021074b00000000000000000000a18262c343c0c980000000000000000000082440545c7419340000000000000000000407890b0d0e83268000000000000000000030a0d12181a064e00000000000000000000c142028303c0c9c00000000000000010283448606c707c213400000000000000020386090c8d0d8e042700000000000000004090f16171a1b1c084e00000000000000e1c2a2c2e3036383a129a00000000c284454585c6064003c5874312c00000000048809098b0b800000080d85a60000000050c101112000000000510170c4c00006141a1c000000000000162430381c97c200000000000000000304c5c748494412400000000000005088c0f101314161904a30000000000000060d12181d2327282f0947000000000000000101e2c323a424c581090000000000000014304c506c7c8098a42520000000000000000585088a8b0e8c92042480000000000000005090013000000250849000000000000000000000000000464804900000000000000000000000000000084052400000000000000000000000000001100a48000000000000000000000000000017014a)
  | 4,1 => (1,32,178,0x10102010000000000000000000000000000000000000080808080000000000000000000000000000000000000303020300000000000000000000000000000000000000810081000000000000000000000000000000000000004040205000000000000000000000000000000000001414140c14000000000000000000000000000000000204060604060000000000000000000000000000000081018181c141c000000000000000000000000000000040507070705080000000000000000000000000000c1818181c20201c2000000000000000000000000000040506060608090709000000000000000000000000000041418181c1c241c28000000000000000000000000010305070708080a080a000000000000000000000000000041018181c24241c2c0000000000000000000000000001040406080a0a070b00000000000000000000000000000142024282828182800000000000000000000000000000106090b0b0b060b0000000000000000000000000000408081c282c2c1c300000000000000000000000000003030308090a0c070c0000000000000000000000000001010080c20202c1c34000000000000000000000000000202030404090c070d000000000000000000004000008081014142830302c300000000000000000000000000002030606060a0a070d0000000000000000000000000041018181818182c20340000000000000000000003050706070707070b0b0a0c00000000000000010141c1c1c1c1c1c1c1c282828342800000000000000060506060606060606060606060d0b000000000000410101c181818181818181c1c1c1c3c2c0000000002050606050505050505070707070707100a00000001414141414141414141814181818181818442303020002000000000403040402030404040404041505)
  | 4,2 => (1,58,138,0x5060206000000000000000000000000010181c0c1c00000000000000000000000304060804080000000000000000000000004141c201024000000000000000000000000050609030a00000000000000000000000101c2428102800000000000000000000000207080b040b000000000000000000000000018202c0c3000000000000000000000000002080a030d00000000000000000000000001428340c3400000000000000000000000004080c030e0000000000000000000000004081830103c00000000000000000000000004090e030f00000000000000000000000001024380c400000000000000000000005050a0e0e051000000000000000004041818283c3c3c203c0000000000000000000202060b0c100610000000000000000000000000c183040104400000000000000000000000106080f041200000000000000000000000142030481048000000000000000000000005080911041300000000000000000000000181c243410500000000000000000000002080a0b1305140000000000000000000000020283044105400000000000000000000080c0c0d1305150000000000000002028303034445050205000000000000000060a0b0d0d0d12120815000000000000000081c302c303438382058000000000000000a0b0c0c0c0e0f14081600000000000000c1028303034343c40245c00000000000004080b0c0d0d0e101409170000000000c14203030303838404c542c5800000000000205080a0c0d0d0f0f110a17000000000000000142c34343838404c205c000000000001050a0b0c0d0f0f13140a16000000014141428282838404050505030500000000000000505060b0d0f101010091500000000000000000181c303c4444441c58000000000000000406080c0f111112081600000000000000000001020343c3c48185c00000000000000000000080b0d11120517000000000000000000818143c3c404c1c580000000000000000000005060f0a120517000000000000000000014182010243c185c000000000000000202040408090d11081600000000000000c0c10142c2c40484824500000000000000000030307090c101007150000000000000000808141428283038205400000000000000030606060a0a0a0f0814000000000001018181818182c2c3c3c28480003050506060707070b0b0b0e0e0e0e0f00000101014141c1c1c1c1c1c28282834400000000505060606060506060606060c1000410101418100c18180c181c1c1c1c3c3e050000000000000303070302060106100d0000000000c0c0800000000181818182c280000000000000000000204040404040606)
  | 4,3 => (6,91,132,0x131b021c00000000000000000000000121319031d00000000000000000000010111315041e00000000000000000060c0f13151b061e0000000000000000004080d111519061f00000000000000000080e1214151d061f0000000000002080c0e13151b1d1e091e000000000000004080c0f14171b1c081f00000000000000206080b12151718082000000000000000001050c10141519072100000000000000000010e1416191f06210000000000000000000030b14171b05220000000000000000000000210151a04230000000000000000000000714191f04230000000000000000000000004141b03240000000000000000000000004141d032400000000000000000000004191e22042300000000000000000000002101a1e04240000000000000000000000004121903250000000000000000000000211141a0425000000000000000000000010d11140426000000000000000000000060a101f04260000000000000000005070b141c2206250000000000000000004050710161e062600000000000000000010709121622062600000000000000003080d191e22220725000000000000715151a1a1e23232309230000000000003111116161a1f1f1f0924000000000000005090c0d16181c2008250000000000000000408090f151c20072600000000000000000040b1112162206260000000000000000000060d0f12220527000000000000000000000050f13210428000000000000000000000050f1322042800000000000000000000001050f1f042900000000000000000000000060f1f0329000000000000000000000080f1f240428000000000000000000000040a0f23042900000000000000000000000090e19032a000000000000000000000080c151b042a000000000000000000000040d1118042b0000000000000000000000c0e1416042b000000000000000000b0c10141c23062a0000000000000000007080e10161e062b00000000000000005060a0f141c21072b000000000000000080e10181d1f25072a000000000000a1014191d1f232626092800000000000080f1216171d1f2424092900000000000000e121213191d1e20082a000000000000a11111317191a1e20092a0000000000008100d121317171a1c092b00000000000000011131313171818072b00000000000040c0f121314141e23092a00000000000000012111012151a1e072b00000000000000a0b0d1315161a1b082b00000000a0b0d1313131416171f210b2a000000f1212131415171b1d1f21240c28000000a0b101313131517191b1e200c2900000000a0b0d13131315171a1a1c0b2900000000a0b0d1313131616181e210b28000000a0b0d131315171a1b1d21220c26a0b0d1313131318181b1d1e2222220f23000000a0b0d131313151a1a1e1e1e0c24000000000000a0b0d1313151a1a1a092500000000000000a0c10131316161608250000000000000000a0d111316171707260000000000000000a0b0d13131718072600000000000000a0b0d13131318190825000000000000000000a0b0d131313062600000000000000000000000050b1803260000000000000000000000009090e032500000000000000000000002060c1304230000000000000000000000004090b03240000000000000000000000005050c032400000000000000000000001060613042300000000000000000000001061316042100000000000000000000306131518051e00000000000000000000000111214031f000000000000000000000010b0f10041f0000000000000000000090b0d1011051e0000000000000010a0a0a0d0e0e13081c00000000001050a0a090a0f0d13130a19000000000000103030506090b0b0d091a00000000000000000000002040506041d00000000000000000000000000001011f)
  | 4,4 => (42,137,86,0x37014800000000000000cce4092000000000000002f360249000000000000b0c8d00d240000025292e323a4006480000009094a8b0d0e819240002324262832383c0749000098a0b8d0e0ed0c1d2272c3234393b414344094698a0b8c8cce4f50508251c0282c2e2f353b3c3e0848004c9cacb0c8dce0f02124f1321272e3435383c094900000088a4c0c4d4e01928000001f23282e3134064b0000000000a0b4a4c0112c0000000000000252b024c00000000000000a0dc093000000000024263036044b00000000000000a8c409300000000000000002d014d00000000000000a8b809340000000000000002a014e00000000000000505c09380000000001014152f044d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044014b00000000000000000000000000000000000003c014c000000000000007d10092c00000001b3b404444054960dcdcf0f10115151425180333338383c41414108470040404c54e0e8f4f4212000c0c0c1115151a1a08492020203444445858d42524000000009090d1232054a0000000000000024b8092c00000000000000011014b000000000000000000000000000000000000009014c000000000000000080052c0000000000000001c014c00000000000000006405340000000000000003a014d000000000000000044053800000000000000d0d024e0000000000242424381134000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058052c00000000000000000000000000000000000007405300000000000000191c024b0000000054607078901525115181a1f26393a3e0946004454606c84dce0e8211c00f1114181e1f212508482c304050686c7c949c252090a0c1214191b212609490000284854647c949c1d2400011151b2527292a07480000004c64848ca0a419240000d131b1f24282907490000646c847c9484981d21700001a1d20262b2f09460000005864747894b4191c0001217191a20272d074700004c586070888c9c1d1c000001112141a1f21064900000000343844586c152c0000000000a0b0d13044d)
  | 5,1 => (1,60,178,0x501050000000000000000000000000000000000000141408180000000000000000000000000000000000060606030600000000000000000000000000000000000000c1c081c00000000000000000000000000000000000205080308000000000000000000000000000000000001020240c240000000000000000000000000000000002050909040a000000000000000000000000000000c1820282828182800000000000000000000000000000004060a0b0b050b00000000000000000000000000000000014182c3010300000000000000000000000000000000003040a0c040d000000000000000000000000000000000141c343410340000000000000000000000000000000007070d0d040e00000000000000000000000000000000008142c34103c0000000000000000000000000000000002080d0e040f0000000000000000000000000000000000c242c38104000000000000000000000000000000004070a0f0f05100000000000000000000000000040420343c3c3c3c203c0000000000000000000000000000050b0c101010061000000000000000000000000000000001828384044144400000000000000000000000000000002080c0f110512000000000000000000000000000000014303c4448144800000000000000000000000000000011060b0f11051300000000000000000000000000000004040283848145000000000000000000000000000000d100f101213061400000000000000000000000000000343c4038404c1854000000000000000000000000000f05090e0f1414071500000000000000000000000001838344450505050205000000000000000000000000a0e0c0a10131415150915000000000000000000000000830202c444450545424580000000000000000000102060a0d1012121414160b160000000000000000000000c202834404448484854285c00000000000000000004050a0a0d1012111313160b17000000000000000001414142c3044484c5050585830580000000000000000050205050c0a0f12141414140c17000000000000000000008080c2c344048545454542c5c00000000000000000006080b0d101015151515150b160000000000000000000202c4044485050505050502c500000000000000000000000001212101215151515081500000000000000000000000000c203840545454542058000000000000000000000000030a0f101414141608160000000000000000000000000001c2834444448541c5c000000000000000000000000010707080c0e1214081700000000000000000000000001c1420283450585820580000000000000000000000000004080a0b0f141407170000000000000000000000000141c282c30303850205c000000000000000000000205080c0c0b0b0f14140a160000000000000000000081c20202c2c40445050502c5000000000000000000000000004080d0c0d111111081500000000000000000000000000c30243030303048205400000000000000000000000907080c0d0d0d1212091400000000000000000081830303434343434444444304800000000040c0c0c0c0c0c0c0c0c0c0c0f0f0f0f100f00000000020202028282828282828282828282828404000000303080808080a09090b0b0b0b0b0b0b0b0b1210000000c0c141c282020202020242c2c2c2c2c2c2c483c00020507030304040405050a0a0a0a070a0a0a0a130d800000000000000001c2014080c1c1c1c20202020542800000000000000020203030305050505050505020d06)
  | 5,2 => (5,90,106,0x1b011d0000000000000000000587008780000000000000010171c1d041e00000000000003444606874147c000000000d0e1315191d1d071f000282840405c687078787828780005060b0b14181a1e1f1f0a1f0000808202c3c5064687c7c288000000000080c1117181e1e0721000000000003050546c7084188400000000000011121a1b20052200000000000000c34607478148c000000000000000d1c1d220423000000000000000006464800c9000000000000000070f1a2204240000000000000305c748c8c148c0000000000000909181e21052400000000000000814208484149400000000000000051b1b22042500000000000000000285c880c98000000000000000712182204260000000000000384c70888814940000000000000a0e191e22052600000000000142830646888189800000000090c171a1e232307250002434545468848c8c8c8c288c000a0b1010161f202424240a240001c1c343450686c888c902894000000000711151720222307260000000000044488080849418980000000000000e151b1c200527000000000000020485c5c7014a00000000000000012121823042800000000000000000384c940ca400000000000000080f0f25042900000000000003c409494a014a00000000000000c0c122521052900000000000001c1c344c8014a80000000000000008111b24042a000000000000000002c44800cac00000000000000080f1b26042b0000000000000346084989c14a80000000000000c121e2324052b00000000000243c44787c9c18ac000000000e111c1f232828072a000384868687c9094a0a0a028a0000f1015151b20202525250a290003030484864748080808028a800000d10161b1c20212127092a0000000405858748084848820ac00000d15171b1c20202227092b0004c5060647078848898a028a80e0f1314151a1e1f2121230b2b0304448646c78787c7c88982cac1416191b1c1e1e1e2124270b2a058587070707c7c88949c9c2ca0000f0f18181d1d202022220a2903434484c6464787880808c2ca4001111191b1e1e1e1e24240a280545c68707c7c7c7c9090902c98171a1f1f1f1f1f232323230b230002c2c6464787878787878289000000011121a1a1f1f1f1f08250000000484868707c7c7c802094000000000019191e1e1e20062600000000000083c6c707c8018980000000005050a1a1c1f2107250000000000000202c34448014980000000000030c0c0e0e10062600000000028283c3c3c446c1c940005050a0b0b10151520200a2300008081c1c1c2c4040545428900000020303080d0d101010092400000000c20202c2c30303c208c000003030307070b0c0d1009210000408181c2434447070702878000000030305080c191919081f000000000041024484848581c7c00000000050c0c0c111116071e00000202020303040485c5c24730308090b0d0d111212100d0c1a0000018242c3030303434202470000000010a0a0c08090a07081e0000000000020201c101010188000000000000000000303040324)
  | 5,3 => (44,136,94,0x1080520000000000000000003e01490000000000000000e510092400000000000363f44450448000000000000c0f10508112400000000000003c3d4503490000000000e8f5051514152003038383d42424646460946b4b8cccce4f4f50d0d0c291ea2a3030373a3c3e3e3e0a48000000a0d0e0e8f8fcfc1d24000000034353a3e3f4606490000000000c4e0f0f50415280000000002b353a3a3f054b000000000000d4d4ed18112c0000000000000313636034c000000000000acc8c8dc11300000000002c2c313e49054b00000000009494a8e51015300000000002222273642054d0000000000000000f918093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000464602490000000001051919191815180000000003f4141414105470000000000f4f9090908152000000000000003d41420349000000000000c10105101124000000000002d3e3f43044a000000000000a0a0a0f8112c0000000000000242728034b0000000000000088989c0d300000000000000262629034c00000000009c9ca4a4a4152c00000000025252a2a2a054c0000000000808094949415340000000000000002020024d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a0092400000000024304444440546000000000088b5050504151c0000000001d283a3a3a0548000000000000d0d0d0ec1120000000000003030303504490000000000acacacc4c41524000002828282c2c313b0748000000000094a4a8b8d4152400000002029292c31320649000000a8a8b0b0b8c8f81d228282d2d2d2f38363c3c0a468c8ca0a4a4b8cccce0e0291e020252525292e2e33330a4800000000848498aca8b819280000000000000210026034c)
  | 6,1 => (5,92,108,0x1b011c000000000000000001b1c1c031c000000000000000181a1c1d041d000000000000016191b1b1d051e0000000001516171a1c1c1e071e000000000141518191b1d1d071f00000000019191a1b1d1e1e071f0001719191a1d1e1e1e1e1e0a1e000001818191d1e1f1f1f1f091f00000151517191d1d1f202009200000014141416171d1f2020092100000000015161b1e20212107210000000000000151d21212205220000000000000001e202022042300000000000001e2121212305230000000000000000021222203240000000000000000021222303240000000000000202123232305230000000000000002224242404240000000000000002022242404250000000000000202023232505250000000000000001a212124042600000000000001b1f1f212505260000000001b1c1c2223252507250000000001a1b1b1e232323072600000000000151d1e1e222406260000000001e1e1f2022242407250001c1e1e1f2323232323230a23000001d1d1e2223242424240924000001a1a1c1e22222525250925000001919191b1c2022232309260000000001a1b1d2121212607260000000000000181e1f1f2505270000000000000001b1c1c23042800000000000001a1b1b26270528000000000000000001a25250329000000000000000001e1e21032900000000000001c1e22232505280000000000000001d21232604290000000000000001d1e2326042a00000000000001c1e242728052a0000000000000001f252628042b00000000000002024242628052b00000000020212125272729072a0000000001f202023262728072b000000000001f2224262829062b00000000023232629292929072a000212327282828282828280a280001c2226262728292929290a2900000222323252727292929092a0002324242426252828282a0a2a00000221e24242426262629092b0000000222322232323272a082b0001e222223242324282a2a0a2a000001f0021232424252828092b00000000000232425252529062b00000000020202222262929072a0001a1d1f212323252828280a28000000000002024242525250629000000000000000252626260429000000000000000252626260428000000000001c1e1e2525250626000151d1d1d2323232323230a230000013141d2123232424240924000001414151523232424240925000131313141422232323250a25000000000141420212121240726000000000001418181822250626000000000131515181b1b1c0725000000000121414161a1a1c07260000000000013151818191b062600000000014151517191e1e07250001313131414181a1a1c210a2300000000000111111191b1b06240000000000000001010111304240000000000000001012131304230000000000011111112141906210000e0e0e1416171718191c0a1e000000e0e0f0f1015151717091f0000f0f101010111414141a0a1fe0e0e0f0f10141414151b180c1ef0f10151515141515171a1a0c1c0000f1313131314131414140a1d0000000000e1010101210120720000000000000d0f0f0f0f0e0622000000000000000000e0e0d03240000000000000000000000d0126)
  | 6,2 => (47,138,94,0x44014700000000000000000000000000000000000000045460248000000000000010d11180d240000000003e424144460549000000f8fcfd0d15151c1d20000003d3e3e41444446074900000000e10105051514192400000414142434546460748fd05050915191919191829180404041454647474747094700f4f4fd0515151d1d1c252003c3c3c3e3f434546460949000000f4f901111111241d240000000000041414148044a00000000000000000118052c000000000000000004a014b000000000000000001200530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128052c000000000000000003f014c0000000000000000011805300000000000000414141034b00000000fd0505091d1c19240404040464646464646094600d8dcdd1111111d1d1c251c0373738383838454547094800d8d8d8d8d8d8f0f0f02524000003737373d3d3d3d0749000000000000ecececec11280000000000000000036014b000000000000000000f4052c0000000000000000032014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034014b000000000000000000c805300000000000000000036014c00000000000000d0ecec0d2c0000000333838383c3e064900d8d8dce4fcfd0101002518036363737373b3d3f3f094700dcdce0e0e0e0f0f0f02523636363737383c3c3c3d0a48000000dcdce0f4f4f4f41d240000000373b3b3b3d440649000000d8e0e0ecf8f8fc1d2000000353737393d3d3f074900000000d8e0ece8f0f81924000003738383a3c413f0748d80000dc00ecf4f4fd10291800000000000003c3e3e0347)
  | 7,1 => (38,136,95,0x23240124000000000000000000470149000000000000008286900692000000000001091121201120000000000000023232301a480000000004344474747054900007a7c808a8e8e8e8e109000fd1919191919191918251800023a3a3a3a3a3a3a3842380003f3f4848484848480848000000007c86868890900c9200000001090d0d0d1524192400000001f1f1fa1a1a5032500000000003d3d3d484a054b000000007c7c929292960c9600000000fd252525292819300000023a424242525a583a64646464646494b4b4b4b0a4b0000008e8e8e949898980e98000000000001212d31301134000000000000025a2a281a680000000000000004646024e000000000000007c7c8e069c0000000000000000f4f809340000000000000000000000000000000000000000000000000000000000000007878049a00000000000000f90d0c0d2c0000000000000001fa1012600000000000000003e3e024d00000000000000007a7a049a0000000000000000f8f8093800000000000001f9f9f81a700000000000000000040014d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b014b00000000000000000000000000000000000000000000000000000000000000023a38125800000000000004748480349000000008a8c8c8c8c8c0c8c000000011d1d1d1d1d1c191c000000000242424242402a4000000000040414848480549000000008284848492920c920000000000f0f0f1252815280000000001e1e1e1e1e02a5800000003d3d3d3d3d3d064b000000007c7c7c7c7c7e0c9800000000000000f0f0f40d3000000000000001e9e9e81a5800000000000003e3e3e034c000000000000007e7e7e069a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000747604960000000000000000ecec0930000000000000000001e00a680000000000000003c3c024d00000000000000007a7a049c00000000000000f8f8f80d38000000000000000001e00a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c80a58000000000000000000000000000000000000000000000000000000000000000e4e4092c00000000000001c9ea201a4800000003e4445454545064600000000728a8c8c8c8c0c8e0000000001191d1d1d1c152000000002020a0a2a32303240000000041424242424506490000000078788082828c0c920000f0f0f0f10111212021200001e9e9e9e9ea0a1220424803e3e3e3e3e3f404345094900007a7a7a7a7e888c8e109000f4f4f50104f4f5191825180001f1f1f1f1f1f1f1f0423803f3f3f3f3f3f3f3f39094700007c7c7c7c70707278108c00f800e0e0e0e8f4f4f42511c9c9c9c9d9f1f1f1f1f052100000039393a3c3c3c3d0744000000000074747676760a8c000000000000e4ececec11200000000000000001d1e01250000000000000000003a014c)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers7 stages 1 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k <;> rfl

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
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 55 = true) := ⟨by decide +kernel⟩
def v_2_4_1 : Holds (everyFrom (RO 2 4) 55 35 = true) := ⟨by decide +kernel⟩
theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 90 rfl
    (every_append 90 (every_append 55 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 122 = true) := ⟨by decide +kernel⟩
def v_2_5_1 : Holds (everyFrom (RO 2 5) 122 11 = true) := ⟨by decide +kernel⟩
theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 133 rfl
    (every_append 133 (every_append 122 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)
theorem verified_2 : verifiedLayers7 stages 2 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5

def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 33 = true) := ⟨by decide +kernel⟩
def v_3_2_1 : Holds (everyFrom (RO 3 2) 33 30 = true) := ⟨by decide +kernel⟩
theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 63 rfl
    (every_append 63 (every_append 33 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl)
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 38 = true) := ⟨by decide +kernel⟩
def v_3_3_1 : Holds (everyFrom (RO 3 3) 38 10 = true) := ⟨by decide +kernel⟩
def v_3_3_2 : Holds (everyFrom (RO 3 3) 48 7 = true) := ⟨by decide +kernel⟩
def v_3_3_3 : Holds (everyFrom (RO 3 3) 55 38 = true) := ⟨by decide +kernel⟩
def v_3_3_4 : Holds (everyFrom (RO 3 3) 93 8 = true) := ⟨by decide +kernel⟩
theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 93 (every_append 55 (every_append 48 (every_append 38 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl) v_3_3_4.out rfl)
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 62 = true) := ⟨by decide +kernel⟩
def v_3_4_1 : Holds (everyFrom (RO 3 4) 62 7 = true) := ⟨by decide +kernel⟩
def v_3_4_2 : Holds (everyFrom (RO 3 4) 69 71 = true) := ⟨by decide +kernel⟩
def v_3_4_3 : Holds (everyFrom (RO 3 4) 140 9 = true) := ⟨by decide +kernel⟩
def v_3_4_4 : Holds (everyFrom (RO 3 4) 149 7 = true) := ⟨by decide +kernel⟩
theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 156 rfl
    (every_append 156 (every_append 149 (every_append 140 (every_append 69 (every_append 62 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl)
theorem verified_3 : verifiedLayers7 stages 3 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4

def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 23 = true) := ⟨by decide +kernel⟩
def v_4_0_1 : Holds (everyFrom (RO 4 0) 23 9 = true) := ⟨by decide +kernel⟩
theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_append 23 (every_zero (RO 4 0)) v_4_0_0.out rfl) v_4_0_1.out rfl)
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 23 = true) := ⟨by decide +kernel⟩
def v_4_1_1 : Holds (everyFrom (RO 4 1) 23 18 = true) := ⟨by decide +kernel⟩
def v_4_1_2 : Holds (everyFrom (RO 4 1) 41 17 = true) := ⟨by decide +kernel⟩
theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 58 rfl
    (every_append 58 (every_append 41 (every_append 23 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl)
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 32 = true) := ⟨by decide +kernel⟩
def v_4_2_1 : Holds (everyFrom (RO 4 2) 32 8 = true) := ⟨by decide +kernel⟩
def v_4_2_2 : Holds (everyFrom (RO 4 2) 40 24 = true) := ⟨by decide +kernel⟩
def v_4_2_3 : Holds (everyFrom (RO 4 2) 64 25 = true) := ⟨by decide +kernel⟩
def v_4_2_4 : Holds (everyFrom (RO 4 2) 89 2 = true) := ⟨by decide +kernel⟩
theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_append 89 (every_append 64 (every_append 40 (every_append 32 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl)
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 53 = true) := ⟨by decide +kernel⟩
def v_4_3_1 : Holds (everyFrom (RO 4 3) 53 71 = true) := ⟨by decide +kernel⟩
def v_4_3_2 : Holds (everyFrom (RO 4 3) 124 13 = true) := ⟨by decide +kernel⟩
theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 137 rfl
    (every_append 137 (every_append 124 (every_append 53 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl)
theorem verified_4 : verifiedLayers7 stages 4 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3

def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 14 = true) := ⟨by decide +kernel⟩
def v_5_0_1 : Holds (everyFrom (RO 5 0) 14 12 = true) := ⟨by decide +kernel⟩
def v_5_0_2 : Holds (everyFrom (RO 5 0) 26 11 = true) := ⟨by decide +kernel⟩
def v_5_0_3 : Holds (everyFrom (RO 5 0) 37 23 = true) := ⟨by decide +kernel⟩
theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 60 rfl
    (every_append 60 (every_append 37 (every_append 26 (every_append 14 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 22 = true) := ⟨by decide +kernel⟩
def v_5_1_1 : Holds (everyFrom (RO 5 1) 22 14 = true) := ⟨by decide +kernel⟩
def v_5_1_2 : Holds (everyFrom (RO 5 1) 36 7 = true) := ⟨by decide +kernel⟩
def v_5_1_3 : Holds (everyFrom (RO 5 1) 43 27 = true) := ⟨by decide +kernel⟩
def v_5_1_4 : Holds (everyFrom (RO 5 1) 70 20 = true) := ⟨by decide +kernel⟩
theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 90 rfl
    (every_append 90 (every_append 70 (every_append 43 (every_append 36 (every_append 22 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl)
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 81 = true) := ⟨by decide +kernel⟩
def v_5_2_1 : Holds (everyFrom (RO 5 2) 81 55 = true) := ⟨by decide +kernel⟩
theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_append 81 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl)
theorem verified_5 : verifiedLayers7 stages 5 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2

def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 24 = true) := ⟨by decide +kernel⟩
def v_6_0_1 : Holds (everyFrom (RO 6 0) 24 17 = true) := ⟨by decide +kernel⟩
def v_6_0_2 : Holds (everyFrom (RO 6 0) 41 21 = true) := ⟨by decide +kernel⟩
def v_6_0_3 : Holds (everyFrom (RO 6 0) 62 21 = true) := ⟨by decide +kernel⟩
def v_6_0_4 : Holds (everyFrom (RO 6 0) 83 9 = true) := ⟨by decide +kernel⟩
theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 92 rfl
    (every_append 92 (every_append 83 (every_append 62 (every_append 41 (every_append 24 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl)
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 123 = true) := ⟨by decide +kernel⟩
def v_6_1_1 : Holds (everyFrom (RO 6 1) 123 15 = true) := ⟨by decide +kernel⟩
theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 138 rfl
    (every_append 138 (every_append 123 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl)
theorem verified_6 : verifiedLayers7 stages 6 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1

def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 50 = true) := ⟨by decide +kernel⟩
def v_7_0_1 : Holds (everyFrom (RO 7 0) 50 68 = true) := ⟨by decide +kernel⟩
def v_7_0_2 : Holds (everyFrom (RO 7 0) 118 18 = true) := ⟨by decide +kernel⟩
theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 136 rfl
    (every_append 136 (every_append 118 (every_append 50 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl)
theorem verified_7 : verifiedLayers7 stages 7 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_7_0

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers7 stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
end St0

namespace B143

def cut : ℕ → ℕ | 1 => 0 | 2 => 184 | 3 => 184 | 4 => 185 | 5 => 185 | 6 => 181 | 7 => 180 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 63 | 3 => 98 | 4 => 123 | 5 => 135 | 6 => 138 | 7 => 142 | 8 => 143 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 143) (cut r) 143 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 63)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 63) (Nat.pow 2 98)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 63) (Nat.pow 2 98) (Nat.pow 2 123)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 63) (Nat.pow 2 98) (Nat.pow 2 123) (Nat.pow 2 135)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 63) (Nat.pow 2 98) (Nat.pow 2 123) (Nat.pow 2 135) (Nat.pow 2 138)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 63 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 63 from rfl, show cb 3 = 98 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 63 from rfl, show cb 3 = 98 from rfl, show cb 4 = 123 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 63 from rfl, show cb 3 = 98 from rfl, show cb 4 = 123 from rfl, show cb 5 = 135 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 63 from rfl, show cb 3 = 98 from rfl, show cb 4 = 123 from rfl, show cb 5 = 135 from rfl, show cb 6 = 138 from rfl] at h; exact h

abbrev Fb143 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 143)

theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 142 (fcommon Fb143 (Nat.pow 2 142))) : False :=
  Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 142) (fcommon Fb143 (Nat.pow 2 142)) false = false).symm.trans (comp6 c 142 _ hst false))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 143 Fb143 → False :=
  nd c (cp (a_142 c))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 143 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 143) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B143

namespace B144

def cut : ℕ → ℕ | 1 => 0 | 2 => 179 | 3 => 192 | 4 => 178 | 5 => 184 | 6 => 186 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 50 | 3 => 75 | 4 => 103 | 5 => 128 | 6 => 133 | 7 => 141 | 8 => 144 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 144) (cut r) 144 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 50)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 50) (Nat.pow 2 75)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 50) (Nat.pow 2 75) (Nat.pow 2 103)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 50) (Nat.pow 2 75) (Nat.pow 2 103) (Nat.pow 2 128)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 50) (Nat.pow 2 75) (Nat.pow 2 103) (Nat.pow 2 128) (Nat.pow 2 133)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 50 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 50 from rfl, show cb 3 = 75 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 50 from rfl, show cb 3 = 75 from rfl, show cb 4 = 103 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 50 from rfl, show cb 3 = 75 from rfl, show cb 4 = 103 from rfl, show cb 5 = 128 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 50 from rfl, show cb 3 = 75 from rfl, show cb 4 = 103 from rfl, show cb 5 = 128 from rfl, show cb 6 = 133 from rfl] at h; exact h

abbrev Fb144 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 144)

theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 141 (fcommon Fb144 (Nat.pow 2 141))) : False :=
  Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 141) (fcommon Fb144 (Nat.pow 2 141)) false = false).symm.trans (comp6 c 141 _ hst false))
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) (hst : St A 6 142 (fcommon Fb144 (Nat.pow 2 142))) : False :=
  Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 142) (fcommon Fb144 (Nat.pow 2 142)) false = false).symm.trans (comp6 c 142 _ hst false))
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb144 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 133 142) (R5 c 142 143))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 144 Fb144 → False :=
  nd c (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cp (a_143 c))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 144 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 144) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B144

namespace B145

def cut : ℕ → ℕ | 1 => 0 | 2 => 179 | 3 => 186 | 4 => 177 | 5 => 183 | 6 => 179 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 44 | 3 => 68 | 4 => 97 | 5 => 122 | 6 => 131 | 7 => 141 | 8 => 145 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 145) (cut r) 145 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 44)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 44) (Nat.pow 2 68)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 44) (Nat.pow 2 68) (Nat.pow 2 97)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 44) (Nat.pow 2 68) (Nat.pow 2 97) (Nat.pow 2 122)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 44) (Nat.pow 2 68) (Nat.pow 2 97) (Nat.pow 2 122) (Nat.pow 2 131)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 44 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 44 from rfl, show cb 3 = 68 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 44 from rfl, show cb 3 = 68 from rfl, show cb 4 = 97 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 44 from rfl, show cb 3 = 68 from rfl, show cb 4 = 97 from rfl, show cb 5 = 122 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 44 from rfl, show cb 3 = 68 from rfl, show cb 4 = 97 from rfl, show cb 5 = 122 from rfl, show cb 6 = 131 from rfl] at h; exact h

abbrev Fb145 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 145)

theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb145 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 131 137) (R5 c 137 141))
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb145 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 131 138) (cj (R5 c 138 141) (R5 c 141 142)))
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb145 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 131 138) (cj (R5 c 138 142) (R5 c 142 143)))
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb145 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 131 138) (cj (R5 c 138 142) (R5 c 142 144)))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 145 Fb145 → False :=
  nd c (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cp (a_144 c)))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 145 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 145) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B145

namespace B146

def cut : ℕ → ℕ | 1 => 0 | 2 => 179 | 3 => 196 | 4 => 185 | 5 => 182 | 6 => 182 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 39 | 3 => 64 | 4 => 92 | 5 => 118 | 6 => 131 | 7 => 140 | 8 => 146 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 146) (cut r) 146 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 39)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 39) (Nat.pow 2 64)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 39) (Nat.pow 2 64) (Nat.pow 2 92)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 39) (Nat.pow 2 64) (Nat.pow 2 92) (Nat.pow 2 118)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 39) (Nat.pow 2 64) (Nat.pow 2 92) (Nat.pow 2 118) (Nat.pow 2 131)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 39 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 39 from rfl, show cb 3 = 64 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 39 from rfl, show cb 3 = 64 from rfl, show cb 4 = 92 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 39 from rfl, show cb 3 = 64 from rfl, show cb 4 = 92 from rfl, show cb 5 = 118 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 39 from rfl, show cb 3 = 64 from rfl, show cb 4 = 92 from rfl, show cb 5 = 118 from rfl, show cb 6 = 131 from rfl] at h; exact h

abbrev Fb146 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)

theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb146 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 131 135) (cj (R5 c 135 138) (R5 c 138 140)))
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb146 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 141)))
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb146 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 142)))
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb146 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 131 136) (cj (R5 c 136 140) (cj (R5 c 140 142) (R5 c 142 143))))
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb146 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 131 136) (cj (R5 c 136 139) (cj (R5 c 139 142) (cj (R5 c 142 143) (R5 c 143 144)))))
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb146 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 131 136) (cj (R5 c 136 140) (cj (R5 c 140 143) (cj (R5 c 143 144) (R5 c 144 145)))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 146 Fb146 → False :=
  nd c (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cp (a_145 c)))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 146 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 146) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B146

namespace B147

def cut : ℕ → ℕ | 1 => 0 | 2 => 178 | 3 => 197 | 4 => 184 | 5 => 181 | 6 => 181 | 7 => 182 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 36 | 3 => 59 | 4 => 88 | 5 => 113 | 6 => 129 | 7 => 136 | 8 => 147 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 147) (cut r) 147 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 36)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 59)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 59) (Nat.pow 2 88)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 59) (Nat.pow 2 88) (Nat.pow 2 113)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 59) (Nat.pow 2 88) (Nat.pow 2 113) (Nat.pow 2 129)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 59 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 59 from rfl, show cb 4 = 88 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 59 from rfl, show cb 4 = 88 from rfl, show cb 5 = 113 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 59 from rfl, show cb 4 = 88 from rfl, show cb 5 = 113 from rfl, show cb 6 = 129 from rfl] at h; exact h

abbrev Fb147 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)

theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 136 (fcommon Fb147 (Nat.pow 2 136)) → False :=
  nd c (cj (R5 c 129 134) (R5 c 134 136))
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 137 (fcommon Fb147 (Nat.pow 2 137)) → False :=
  nd c (cj (R5 c 129 134) (cj (R5 c 134 136) (R5 c 136 137)))
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 138 (fcommon Fb147 (Nat.pow 2 138)) → False :=
  nd c (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 138)))
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 139 (fcommon Fb147 (Nat.pow 2 139)) → False :=
  nd c (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 139)))
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb147 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 129 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (R5 c 139 140)))))
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb147 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 129 135) (cj (R5 c 135 136) (cj (R5 c 136 139) (R5 c 139 141))))
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb147 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 129 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 141) (R5 c 141 142)))))
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb147 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 129 135) (cj (R5 c 135 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (R5 c 142 143)))))
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb147 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 129 134) (cj (R5 c 134 137) (cj (R5 c 137 140) (cj (R5 c 140 142) (R5 c 142 144)))))
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb147 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 129 134) (cj (R5 c 134 137) (cj (R5 c 137 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145)))))))
set_option maxHeartbeats 0 in
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 146 (fcommon Fb147 (Nat.pow 2 146)) → False :=
  nd c (cj (R5 c 129 133) (cj (R5 c 133 136) (cj (R5 c 136 139) (cj (R5 c 139 141) (cj (R5 c 141 143) (cj (R5 c 143 145) (cp (nd c (cj (R4 c 113 143) (R4 c 143 145))))))))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 147 Fb147 → False :=
  nd c (cj (cp (a_136 c)) (cj (cp (a_137 c)) (cj (cp (a_138 c)) (cj (cp (a_139 c)) (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cj (cp (a_145 c)) (cp (a_146 c))))))))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 147 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 147) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B147

namespace B148

def cut : ℕ → ℕ | 1 => 0 | 2 => 169 | 3 => 197 | 4 => 172 | 5 => 180 | 6 => 184 | 7 => 182 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 33 | 3 => 55 | 4 => 85 | 5 => 110 | 6 => 126 | 7 => 135 | 8 => 148 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 148) (cut r) 148 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 33)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 55)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 55) (Nat.pow 2 85)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 110)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 110) (Nat.pow 2 126)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 55 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 55 from rfl, show cb 4 = 85 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 55 from rfl, show cb 4 = 85 from rfl, show cb 5 = 110 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 55 from rfl, show cb 4 = 85 from rfl, show cb 5 = 110 from rfl, show cb 6 = 126 from rfl] at h; exact h

abbrev Fb148 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 148)

theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 135 (fcommon Fb148 (Nat.pow 2 135)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (R5 c 134 135)))
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 136 (fcommon Fb148 (Nat.pow 2 136)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (R5 c 134 136)))
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 137 (fcommon Fb148 (Nat.pow 2 137)) → False :=
  nd c (cj (R5 c 126 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (R5 c 136 137))))))
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 138 (fcommon Fb148 (Nat.pow 2 138)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (cj (R5 c 134 137) (R5 c 137 138))))
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 139 (fcommon Fb148 (Nat.pow 2 139)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (R5 c 138 139)))))
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb148 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 126 132) (cj (R5 c 132 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (R5 c 138 140)))))
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb148 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 126 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (R5 c 140 141)))))))
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb148 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 126 132) (cj (R5 c 132 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (R5 c 141 142)))))))
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb148 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 141) (R5 c 141 143)))))))
set_option maxHeartbeats 0 in
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb148 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 126 130) (cj (R5 c 130 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144)))))))))
set_option maxHeartbeats 0 in
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb148 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145)))))))))
set_option maxHeartbeats 0 in
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 146 (fcommon Fb148 (Nat.pow 2 146)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 133) (cj (R5 c 133 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 110 141) (R4 c 141 144)))) (R5 c 145 146)))))))))))
set_option maxHeartbeats 0 in
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 147 (fcommon Fb148 (Nat.pow 2 147)) → False :=
  nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cp (nd c (cj (R4 c 110 142) (R4 c 142 146))))))))))))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 148 Fb148 → False :=
  nd c (cj (cp (a_135 c)) (cj (cp (a_136 c)) (cj (cp (a_137 c)) (cj (cp (a_138 c)) (cj (cp (a_139 c)) (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cj (cp (a_145 c)) (cj (cp (a_146 c)) (cp (a_147 c))))))))))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 148 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 148) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B148

namespace B149

def cut : ℕ → ℕ | 1 => 0 | 2 => 166 | 3 => 198 | 4 => 171 | 5 => 174 | 6 => 182 | 7 => 174 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 31 | 3 => 50 | 4 => 81 | 5 => 107 | 6 => 125 | 7 => 133 | 8 => 149 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 149) (cut r) 149 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 31)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 50)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 50) (Nat.pow 2 81)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 50) (Nat.pow 2 81) (Nat.pow 2 107)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 50) (Nat.pow 2 81) (Nat.pow 2 107) (Nat.pow 2 125)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 50 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 50 from rfl, show cb 4 = 81 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 50 from rfl, show cb 4 = 81 from rfl, show cb 5 = 107 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 50 from rfl, show cb 4 = 81 from rfl, show cb 5 = 107 from rfl, show cb 6 = 125 from rfl] at h; exact h

abbrev Fb149 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 149)

theorem a_133 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 133 (fcommon Fb149 (Nat.pow 2 133)) → False :=
  nd c (cj (R5 c 125 130) (R5 c 130 133))
theorem a_134 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 134 (fcommon Fb149 (Nat.pow 2 134)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (R5 c 132 134)))
theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 135 (fcommon Fb149 (Nat.pow 2 135)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (R5 c 133 135)))
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 136 (fcommon Fb149 (Nat.pow 2 136)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (R5 c 135 136))))
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 137 (fcommon Fb149 (Nat.pow 2 137)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (cj (R5 c 133 136) (R5 c 136 137))))
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 138 (fcommon Fb149 (Nat.pow 2 138)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (R5 c 137 138)))))
set_option maxHeartbeats 0 in
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 139 (fcommon Fb149 (Nat.pow 2 139)) → False :=
  nd c (cj (R5 c 125 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (R5 c 138 139))))))))))
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb149 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (R5 c 139 140))))))
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb149 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (R5 c 140 141)))))))
set_option maxHeartbeats 0 in
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb149 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (R5 c 141 142)))))))))
set_option maxHeartbeats 0 in
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb149 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (R5 c 142 143))))))))))
set_option maxHeartbeats 0 in
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb149 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (cp (nd c (cj (R4 c 107 126) (R4 c 126 139)))) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144))))))))))
set_option maxHeartbeats 0 in
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb149 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145)))))))))))
set_option maxHeartbeats 0 in
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 146 (fcommon Fb149 (Nat.pow 2 146)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 107 139) (R4 c 139 143)))) (cj (R5 c 144 145) (R5 c 145 146))))))))))))
set_option maxHeartbeats 0 in
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 147 (fcommon Fb149 (Nat.pow 2 147)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 135) (cj (R5 c 135 136) (cj (R5 c 136 139) (cj (R5 c 139 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (cp (nd c (cj (R4 c 107 141) (R4 c 141 145)))) (R5 c 146 147))))))))))))
set_option maxHeartbeats 0 in
theorem a_148 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 148 (fcommon Fb149 (Nat.pow 2 148)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (R5 c 146 147) (cp (nd c (cj (R4 c 107 140) (R4 c 140 147))))))))))))))))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 149 Fb149 → False :=
  nd c (cj (cp (a_133 c)) (cj (cp (a_134 c)) (cj (cp (a_135 c)) (cj (cp (a_136 c)) (cj (cp (a_137 c)) (cj (cp (a_138 c)) (cj (cp (a_139 c)) (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cj (cp (a_145 c)) (cj (cp (a_146 c)) (cj (cp (a_147 c)) (cp (a_148 c)))))))))))))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 149 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 149) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B149

namespace B150

def cut : ℕ → ℕ | 1 => 0 | 2 => 165 | 3 => 214 | 4 => 170 | 5 => 175 | 6 => 184 | 7 => 161 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 29 | 3 => 48 | 4 => 78 | 5 => 104 | 6 => 125 | 7 => 132 | 8 => 150 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 150) (cut r) 150 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 29)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 48)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 48) (Nat.pow 2 78)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 48) (Nat.pow 2 78) (Nat.pow 2 104)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 48) (Nat.pow 2 78) (Nat.pow 2 104) (Nat.pow 2 125)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 48 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 48 from rfl, show cb 4 = 78 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 48 from rfl, show cb 4 = 78 from rfl, show cb 5 = 104 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 48 from rfl, show cb 4 = 78 from rfl, show cb 5 = 104 from rfl, show cb 6 = 125 from rfl] at h; exact h

abbrev Fb150 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 150)

theorem a_132 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 132 (fcommon Fb150 (Nat.pow 2 132)) → False :=
  nd c (cj (R5 c 125 129) (R5 c 129 132))
theorem a_133 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 133 (fcommon Fb150 (Nat.pow 2 133)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (R5 c 132 133)))
theorem a_134 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 134 (fcommon Fb150 (Nat.pow 2 134)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (R5 c 132 134)))
theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 135 (fcommon Fb150 (Nat.pow 2 135)) → False :=
  nd c (cj (R5 c 125 130) (cj (R5 c 130 133) (R5 c 133 135)))
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 136 (fcommon Fb150 (Nat.pow 2 136)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (R5 c 134 136))))
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 137 (fcommon Fb150 (Nat.pow 2 137)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (R5 c 136 137)))))
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 138 (fcommon Fb150 (Nat.pow 2 138)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (R5 c 136 138)))))
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 139 (fcommon Fb150 (Nat.pow 2 139)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (R5 c 138 139))))))
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb150 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140))))))))
set_option maxHeartbeats 0 in
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb150 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 139)))) (cp (nd c (cj (R4 c 104 138) (R4 c 138 140))))))))))))))))
set_option maxHeartbeats 0 in
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb150 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 134) (cj (R5 c 134 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cp (nd c (cj (R4 c 104 138) (R4 c 138 141))))))))))))
set_option maxHeartbeats 0 in
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb150 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 136) (cj (R5 c 136 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 141)))) (R5 c 142 143))))))))))
set_option maxHeartbeats 0 in
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb150 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 131) (cj (R5 c 131 133) (cj (R5 c 133 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144)))))))))))
set_option maxHeartbeats 0 in
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb150 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 104 139) (R4 c 139 140)))) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 141)))) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145))))))))))))
set_option maxHeartbeats 0 in
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 146 (fcommon Fb150 (Nat.pow 2 146)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 141)))) (cj (cp (nd c (cj (R4 c 104 139) (R4 c 139 142)))) (cj (R5 c 143 144) (cj (R5 c 144 145) (R5 c 145 146))))))))))))))
set_option maxHeartbeats 0 in
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 147 (fcommon Fb150 (Nat.pow 2 147)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 104 142) (R4 c 142 144)))) (cj (R5 c 145 146) (R5 c 146 147)))))))))))))))
set_option maxHeartbeats 0 in
theorem a_148 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 148 (fcommon Fb150 (Nat.pow 2 148)) → False :=
  nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 141)))) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (cp (nd c (cj (R4 c 104 136) (R4 c 136 146)))) (R5 c 147 148))))))))))))))))
set_option maxHeartbeats 0 in
theorem a_149 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 149 (fcommon Fb150 (Nat.pow 2 149)) → False :=
  nd c (cj (R5 c 125 129) (cj (R5 c 129 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 139)))) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 141)))) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (R5 c 146 147) (cj (R5 c 147 148) (cp (nd c (cj (R4 c 104 137) (R4 c 137 148)))))))))))))))))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 150 Fb150 → False :=
  nd c (cj (cp (a_132 c)) (cj (cp (a_133 c)) (cj (cp (a_134 c)) (cj (cp (a_135 c)) (cj (cp (a_136 c)) (cj (cp (a_137 c)) (cj (cp (a_138 c)) (cj (cp (a_139 c)) (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cj (cp (a_145 c)) (cj (cp (a_146 c)) (cj (cp (a_147 c)) (cj (cp (a_148 c)) (cp (a_149 c)))))))))))))))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 150 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 150) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B150

namespace B151

def cut : ℕ → ℕ | 1 => 0 | 2 => 164 | 3 => 214 | 4 => 182 | 5 => 174 | 6 => 183 | 7 => 178 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 27 | 3 => 47 | 4 => 77 | 5 => 102 | 6 => 124 | 7 => 132 | 8 => 151 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 159 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (159 - 151) (cut r) 151 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 27)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 77)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 77) (Nat.pow 2 102)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 77) (Nat.pow 2 102) (Nat.pow 2 124)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 77 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 77 from rfl, show cb 5 = 102 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 47 from rfl, show cb 4 = 77 from rfl, show cb 5 = 102 from rfl, show cb 6 = 124 from rfl] at h; exact h

abbrev Fb151 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 151)

theorem a_132 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 132 (fcommon Fb151 (Nat.pow 2 132)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (R5 c 131 132)))
theorem a_133 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 133 (fcommon Fb151 (Nat.pow 2 133)) → False :=
  nd c (cj (R5 c 124 129) (cj (R5 c 129 132) (R5 c 132 133)))
theorem a_134 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 134 (fcommon Fb151 (Nat.pow 2 134)) → False :=
  nd c (cj (R5 c 124 129) (cj (R5 c 129 131) (cj (R5 c 131 133) (R5 c 133 134))))
theorem a_135 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 135 (fcommon Fb151 (Nat.pow 2 135)) → False :=
  nd c (cj (R5 c 124 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (R5 c 134 135))))
theorem a_136 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 136 (fcommon Fb151 (Nat.pow 2 136)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (R5 c 135 136)))))
theorem a_137 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 137 (fcommon Fb151 (Nat.pow 2 137)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (R5 c 136 137)))))
theorem a_138 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 138 (fcommon Fb151 (Nat.pow 2 138)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (R5 c 137 138))))))
theorem a_139 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 139 (fcommon Fb151 (Nat.pow 2 139)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (R5 c 138 139)))))))
set_option maxHeartbeats 0 in
theorem a_140 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 140 (fcommon Fb151 (Nat.pow 2 140)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 129) (cj (R5 c 129 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140)))))))))
theorem a_141 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 141 (fcommon Fb151 (Nat.pow 2 141)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (R5 c 140 141))))))))
set_option maxHeartbeats 0 in
theorem a_142 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 142 (fcommon Fb151 (Nat.pow 2 142)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (R5 c 141 142)))))))))))
set_option maxHeartbeats 0 in
theorem a_143 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 143 (fcommon Fb151 (Nat.pow 2 143)) → False :=
  nd c (cj (R5 c 124 126) (cj (R5 c 126 127) (cj (cp (nd c (cj (R4 c 102 126) (R4 c 126 127)))) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 138)))) (cj (cp (nd c (cj (R4 c 102 138) (R4 c 138 139)))) (cj (cp (nd c (cj (R4 c 102 137) (R4 c 137 140)))) (cj (cp (nd c (cj (R4 c 102 139) (R4 c 139 141)))) (cp (nd c (cj (R4 c 102 137) (R4 c 137 142))))))))))))))))))))
set_option maxHeartbeats 0 in
theorem a_144 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 144 (fcommon Fb151 (Nat.pow 2 144)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cp (nd c (cj (R4 c 102 137) (R4 c 137 143)))))))))))))))
set_option maxHeartbeats 0 in
theorem a_145 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 145 (fcommon Fb151 (Nat.pow 2 145)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 140) (R4 c 140 143)))) (R5 c 144 145))))))))))))
set_option maxHeartbeats 0 in
theorem a_146 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 146 (fcommon Fb151 (Nat.pow 2 146)) → False :=
  nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 102 137) (R4 c 137 141)))) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 143)))) (cj (R5 c 144 145) (R5 c 145 146)))))))))))))))
set_option maxHeartbeats 0 in
theorem a_147 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 147 (fcommon Fb151 (Nat.pow 2 147)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 126) (cj (R4 c 126 137) (R4 c 137 143))))) (cj (R5 c 144 145) (cj (R5 c 145 146) (R5 c 146 147))))))))))))
set_option maxHeartbeats 0 in
theorem a_148 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 148 (fcommon Fb151 (Nat.pow 2 148)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 137)))) (cj (R5 c 138 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 137) (R4 c 137 143)))) (cj (R5 c 144 145) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 145)))) (cj (R5 c 146 147) (R5 c 147 148)))))))))))))))
set_option maxHeartbeats 0 in
theorem a_149 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 149 (fcommon Fb151 (Nat.pow 2 149)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 139) (R4 c 139 143)))) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (cp (nd c (cj (R4 c 102 145) (R4 c 145 146)))) (cj (cp (nd c (cj (R4 c 102 143) (R4 c 143 147)))) (R5 c 148 149)))))))))))))))
set_option maxHeartbeats 0 in
theorem a_150 {A : Finset ℕ} (c : Ctx A 159 cb) : St A 6 150 (fcommon Fb151 (Nat.pow 2 150)) → False :=
  nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 102 135) (R4 c 135 141)))) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 143)))) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (cp (nd c (cj (R4 c 102 144) (R4 c 144 146)))) (cj (R5 c 147 148) (cj (R5 c 148 149) (cp (nd c (cj (R4 c 102 135) (R4 c 135 149))))))))))))))))))))))

theorem reject {A : Finset ℕ} (c : Ctx A 159 cb) : St A 7 151 Fb151 → False :=
  nd c (cj (cp (a_132 c)) (cj (cp (a_133 c)) (cj (cp (a_134 c)) (cj (cp (a_135 c)) (cj (cp (a_136 c)) (cj (cp (a_137 c)) (cj (cp (a_138 c)) (cj (cp (a_139 c)) (cj (cp (a_140 c)) (cj (cp (a_141 c)) (cj (cp (a_142 c)) (cj (cp (a_143 c)) (cj (cp (a_144 c)) (cj (cp (a_145 c)) (cj (cp (a_146 c)) (cj (cp (a_147 c)) (cj (cp (a_148 c)) (cj (cp (a_149 c)) (cp (a_150 c))))))))))))))))))))

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 159) (hN : 159 ∈ A) (hbA : 151 ∈ A) (hle : ∀ y ∈ A.erase 159, y ≤ 151) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B151

end OMA.SumDistinct9

theorem oma_aux_b2cb05cfa3 : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro A hA hN hle hcard _ _ _
  by_contra hno
  obtain ⟨b, hb1, hb2, hbA, hmaxb⟩ := OMA.SumDistinct9.second_largest_of_bell (N := 159) (lo8 := 143) (cut8 := 178) (by decide) (by decide +kernel) A hA hN hcard hno
  have hb_le : b ≤ 151 := hle b (Finset.mem_erase.mpr ⟨by omega, hbA⟩)
  interval_cases b
  · exact hno (OMA.SumDistinct9.B143.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B144.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B145.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B146.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B147.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B148.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B149.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B150.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B151.slice A hA hN hbA hmaxb hcard)

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H4]
  intros
  have aux2 := oma_aux_b2cb05cfa3
  dsimp only [OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H1] at aux2
  apply aux2
  all_goals assumption
