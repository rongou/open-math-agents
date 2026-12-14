import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
/-! Signed subset-sum differences give the free-mask search.
The certified rank bounds and the soundness of the search are taken from the merged
proof of Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1.
The intervals below cover the fourth-largest element for each possible third-largest
element. -/

namespace OMA.SumDistinct9

open Finset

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

/-- The inequalities for a fixed subset-sum rank in one stage of the envelope. -/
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


/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Search the set bits in increasing order for a possible extension. -/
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

/-- The interval search includes every admissible next element in `[lo, hi)`. -/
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

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5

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

end

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019602)
  | 1,2 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019603)
  | 1,3 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019604)
  | 1,4 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019605)
  | 1,5 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019606)
  | 1,6 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019607)
  | 1,7 => (1,2,1209,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019608)
  | 1,8 => (1,2,17,0x1019e)
  | 2,1 => (1,8,82,0x10101010401000000808080808081808020202020202020208030000000000000000c040c0001010101010101070480808080808080808241202020202020202020903)
  | 2,2 => (1,16,90,0x1010103010000000000004080808100800000000000001020203030000000000000000000000000000000010101010405040000000000404080808141400000000000002020303060000000000000000c100818000000000101010104050700000080808080808101c1e0202020202020202050a06000000000000000000c041c0000010101010101010707008040808080808080824180202020202020202020904)
  | 2,3 => (1,32,90,0x101020100000000000000008080808000000000000000202020300000000000000000000000000000000000000001010500000000000000408140c1400000000000002020303060000000000000000010041c00000000000101010404080000000040408080818182000000000000202030604090000000000000000c100828000000000001010406040a0000000000008080810102c000000000001020202040b00000000000000018240828000000010001010407060b00000000000080808141030000000000202030303050c0000000000000080c100c34000000000001010405040d00000000808080814181830000000000002020306040d00000000000000c0c180c34000001010101040406070c808080808081010101c282a0201020002020202050a0b000000000000000000c042c000000010101010101060a00000080808080808081c200002000202020202020805)
  | 2,4 => (1,58,97,0x202020600000000000000000002008380000000000000000041408200000000000000002040a061200000000000000020203030a000000000000000002040105000000000000000001020082c0000000000000004040c061800000000000000000104020d0000000000000000020401068000000000000000410180c3800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000002040a161c0a1e0000000000020203090c05100000000000000002038501888000000000000000c14200c4800000000000002080a0c082400000000000000030307031300000000000000008203818a00000000000000410142410500000000000000004040c062a00000000000002020609041500000000000002038406020a00000000000041014202c1454000000000404040a0a120c2c0000000202030303070c071600000000000101020384828b800000000000410101c20145c0000000002020a0c14180c2c00000000000203050709051700000000000001830304020b8000000000010101818181458000000040808080e18200e2800000001020202050b0d071500000000000000000304810b000000000000004101c28105800000000000004040a10082e00000000000003030306041700000000000101820202028b000000000000000000814085c00000000000000000a0c042e00000000000003030607041600000000818202020384038a000000000040408101420185400000000000204080a100a2a0000000002020205050806140000000001818182828383094040404080c10141818242c3c0400020002040606080e14200000000000000101020504100000000000000000000180878000000000000040404041034000000000000020404040814000000000102020202020606)
  | 2,5 => (8,89,83,0x4011e00000000000080e10063c00000000008141c2c107c0000010101838505830f800000306080a0e11061e0000006080e101c220c3e00000001014183444148000000001818385870290800000000070a0e110421000000000081018220844000000000001424340c8c000000000283850702118000000000007080c0324000000000080c121a0848000000010142c3044148c000000000204050882120000000000005080c03250000000000010161a064a0000000000018242c0c9800000000028304048213000000006050808080525000000000000c0a0c064c000000000000c101c0c980000000001028588821280000000a11111111052300000000a142222220a48000000000243844441094000000010486088882930000004070a0d11110626000000008101622220a4e0000000101418283814a00000000102850687829400000000001050b0e0429000000000020c0c180852000000008101c242814a0000000000102038582148000000000001040b032a0000000000008121a06540000000000000102808ac00000000000005068115800000000080b0c0e042a0000000000010121a0656000000000001014280cac000000000204860702150000407080c0f10110728000000810181a1e220c520000010142030343818a80000810284050708039500000000407080c0f052b0000006080e14141c0c56008141420202c344420a80181818283030507041580202020404070b0e082b00000080c0e12181a0c540101014202c34444420a00000000284850607029480000030702090c0d062900000000a121216180a50000081424242c30301c9a830484850687888884918040607070b0d11110824000060808081218220e4a0000000001c243444109400000000000204868193000000000000006090226000000000080e141a084a0000000000014202c0c9800000000018103048213000000000040304070425000000006080a0a0a0a460000000000000040c089000000000000000030092000000000000006080223000000000080a101208420000c1418141824281c780000000001820384820f80000000004040609041f000000004080a0e120a3c004081010101c1c2020700000808102028201038d80000000000020302031d)
  | 2,6 => (45,129,91,0x222222068c0000000000044444444111c00000000088888888882a400000000f11111111110649000141a1c2222222222109201c202c383c44444444252a0283050607088888888525805080a0c0f10111111094b0000a1012181c22222210980001818242c30444444213000028384888888888884258000004080b11111111074c00000000012222222220a9a00000001c2c44444444193400000000040488888882a70000000000709111111054e00000001014222222220c9a0000000001c2c444444153800000003050588888883270000000001111111111054d00000000022222222220a960000000000044444444113000000000000008888881a68000000000011111111044d0000000000000002222049c0000000000000004444093800000000000008888881a68000000000000111111034e0000000000000222222069c0000000002044444444153400038505088888888884258000608080b0b111111084c00000000012141818220a980000000002024444444152c00000004088888888883248090c11111111111111094600c1622222222222222128e00000244444444444441d2000000000088888888882a48000000111111111111064900000000022222222220a9400000000000004444440d2c00000000000888888882258000000000009111111044c000000000002222222208980000000444444444444192c00000000000888888882260000000000000111111034d0000000000022222222089a00000000000002044440d3800000000000003058881a70000000000508111111054d0000000000000122222069c00000000000002024440d3800000000028283840882a6800000000060609090b054b00000000000000e0e1406980000000000000000024053400000000000000000880a6800000000000000000000000000000000000000022029c0000000000000004444093400000000000000000880a7000000000000000000000000000000000000002222049a0000000000044444444112c00000000000008888881a60000000000000000011014c00000000000000c0e16069600000000018284444441524000384888888888888842300000080a1111111111074700000001012222222220c900000000182844444444192000000000040888888882a4800000006090d111111064900000101418222222220e90000001418202c2c44441d2400000182840486088883a4801020507090c11111109480000000060a0e16181a0c94000000000080c182428153000000000000001820381a700000000000000000020150)
  | 2,7 => (170,171,21,0x11019e)
  | 3,1 => (1,16,137,0x404040c040000000000000000000000000204040604000000000000000000000001020303040300000000000000000000000101818182020000000000000000000000c10101010141000000000000000000004080808080a0c0a000000000000000002030303030305070600000000000000000000000000020301030000000000004040404040404040414281c00000002020202020204040404040c180f0101010101010202020202030306061006000000000000000000000101818181828380000000000000000040810101010101c1c000000000000000808080808080808100c0000000002020303030303030303030b04)
  | 3,2 => (1,32,137,0x4040804000000000000000000000000000404040400000000000000000000000002030303030000000000000000000000010181818202000000000000000000000000c0c1010101400000000000000000000060606080a0a0a0000000000000000000202020303060606000000000000000000000000000003008380000000000000000000000000404140c200000000000000000000002040404100a100000000000000000000000000203070309000000000000000000000000000182010500000000000000000000000000814240c28000000000000000000000000060a0c0616000000000000000000000003060609040b000000000000000000018303030505030500000000000000004040410181c1c1c202c00000000000000000004040a0e0e100c18000000000000000002030306060809070c0000000000000000010181818183848386800000000000000000c0c1010101c241c340000000000000408080808080810141218000000000000020303030303030509090d00000000000000000000000002020401868000000040000000000040404141420303002000000000004040402040a0c12121e15010000000000020000010203030606100b00000000000000000000010181818182858000000000000000004080c101010101c2800000000000000080808080808080810100000000000020303030303030303030a05)
  | 3,3 => (1,62,105,0x2010300000000000000000001018102000000000000000000c10100c140000000000000000020608060c00000000000000000303060306000000000000000000000380838000000000000000000041c0820000000000000000000040c04120000000000000000000203020a0000000000000000000185010500000000000000000001024082c000000000000000000000c02180000000000000000000006010d00000000000000000003860106800000000000000001020240c380000000000000000041012061e000000000000000306080c040f000000000000000182048482080000000000000001020283810400000000000080c14161c1e0c1e0000000000040408090b0c061000000000000002830505068288800000000000014181c1c34144800000000040a0a0e10181e0e24000000000303050608090f07130000000101818181838486840a00000000c0c0c10101c243c205000000000060606060808140e2a000000020000000303090d08150000000000000003050609020a000000000000004141c2c44145400000000000004040a0c180a2c000000000002030203090f06160000000000000000018405818b800000000000000040c1424105c00000000000000040c1622082c0000000000000002050a0d04170000000000000001038506020b80000000000041820243c4418580000000c0e12181e1e26261028000000000408090b0c101007150000000001830404048686838b00000001010101c2424282820580000000004080a0e0e14160e2e0000000002030405090b0c07170000000001830304850606838b00000000004181c1c1c2c341c5c000000040a0a0c0e0e161a102e0000020305060608080b0d09168101018183038404040607060a000040c1010101c18182430285400040806080806080c0e16142a020302020302030305070b0b14000000000001820203030483090000004040c10101c242c2c243c00000000000004060c12120a2000000000000000030305060410000000000000000101818182078000000000000001010101010340000000804020608080808101400000000020202020303020709)
  | 3,4 => (11,100,121,0xa0d12031500000000000000000005058708020b000000000000000001c242c3048145c000000000000000a0c12141a240c3000000000000000050607070c1206190000000000000202030406078a838c800000000000000001020243c5414680000000000000000060c121a240a360000000000000000030406090f051c00000000000000018182020509030e0000000000000000000080c2838107400000000000000000000000e20043c00000000000000000000060c13031e00000000000000000001030608020f8000000000000000008081c303c147c00000000000000000c141a28340a3c00000000000000000007091219041f0000000000000000000202868b0210000000000000000000004102848108400000000000000000000102430064200000000000000000000000d130222000000000000000000000000070091800000000000000000000002034088c0000000000000000000000000e024800000000000000000000000010012400000000000000000000080a8e01918000000000000000000002c445c0c900000000000000000000000182a044a000000000000000000000f1315032500000000000000000000050809019300000000000000000001c344860109800000000000000001a222830380a4a00000000000000000a0e121718052600000000000000050688898a8c031300000000000182c343c50546c7c209400000c101618202432363c3e40164600000000090b101215191a1b1e09240000000000048588090b0c0c8d8412800000000000028303c445460641c9800000000000e14181c22262a2c104c000000000002080a0c0d11121708270000000000000003858587080b8314000000000000010282c304854641ca0000000000000000e161c24262e0c52000000000000040a0d101113180729000000000385858707088a8c8d8494000000000001c2430343850586c20a400000000000c0e141618262c34105400000000030608090a0f14161b092a0000000000028384050708088a841580000000004141c2c2c3840505c24ac0000000c0c1214161a1e282a341454000000060707070a0c0c0e0f150a2b000102820283038405050506088615800080c1014141820242834546030aa0200020a0c0e10141a2830343e1c5000000000040506080a1115181d09290000000000818183038506088b84950000000000004080c202c30487020a8000000000000000008121420240a56000000000000000406080a0d12062b0000000000000283040487090b83950000000000000080c18141830481cac000000000000000000060c182208560000000000000000000006090e032a00000000000000000304870a0c8294000000000000000001018243c5014a40000000000000000080c121e260a52000000000000000406090f12150628000000000002030487890a0b8d0413000001014203c484c5c686878782c8c0000000008101824262c2e34321248000000000004090d1012131518082500000000000204860688090a0a84128000000000000102428343c48481c980000000000000c0e1214161e1e0e4c0000000000060606090b0c0c0d0825000000000000000203048504870313000000000000000100010203838189800000000000000000a0e1a1c1e0a4a00000000000204070a0d0d1011082300000000000001030384850708039200000000000000c1018242c3c401c90000000000000080c1216161c200e4600000000040608090a0b0b0d0f092100818282830384858606058483068f0000000000810141c2028281c18248000000000000002040a0e0e0e0c0e44000000000000000002020403060524)
  | 3,5 => (58,149,109,0x9090900d040000000000000003c484848088400000000000001b1d2424240543000000000000a8b8d0e921203220000000048485060687090902110000001a2022242c30364848128a0000a0b0d0e1014181a1d240a4600384858687090a8b8d121205a3000014282c304050505c6890291c000000c0e182024282c3448128e00000090c0f1214161a24240946000000004860708090b0c920423800000001c24343838404c68212000000000012181a1c222c340e9000000000000090a0c0f1317064900000000004048506888a1203a4800000141c1c282c4458909025200000000080a10141e282e48109200000000005060b1114242407490000000010387090a0b9212042400001434404c589090909090291800000121a1e282c2e484848128e00000000a0c1012152424240848000000003850708090b92120424800000002430384054909090212400000000c121a1c242a48481094000000404070a0d0f0f1624094b00000000000048586888b12032580000000000000002430489011300000000000000000e1a244808980000000000000000e142424044b0000000000000000009121201a6000000000000000000004c90093400000000000000000002448049a00000000000000000000012014e0000000000000000000000900a700000000000000000000004805340000000000000000000000000000000000000000000000000000000000000000000000000001200a68000000000000000009090900d2c00000000000000000484848069800000000000000000002424024d000000000000000000012120126800000000000000000000090053800000000000000000000048029c00000000000000000242424034d000000000000000000012120127000000000000000000009090093800000000000000000484848069a00000000000002424242424054b0000000000000121212121202a60000000000000090909090901530000000000004848484848480c96000000024242424242424240849912121212121212121212120623000048909090909090909090291c0000024484848484848484812900000000122424242424242408490000000089212121212121204248000000000489090909090901d28000000000202c48484848480e9600000000012171d24242424074b00000000000090c0d92121203260000000000384c5c646c90901d3000000001c2a2a2e343a404010960000000000f1216171b1e24074c00000000000078a0b0c0d9203268000000000344850586874901d34000000000001e24283034480c9c0000000000d0e1015171b24074e00000000007088a0b8f921203a68000000000344048587488901d38000000000002026323c3e480c9c00000000d10151a1c1f2024084d00007098c8d0e8e8f9212120525800000404c5c686c709090902530000001a222a303436484848129a0000a0e131617181b2424240a4d0000005088a0b0b0b8d8e9204a70000002c38485058606c90902538000141c20242a3036484848149a000000a0e101214181d1e24094e00000050688080a0c0c8d0f84a7000028343c48585c646c74902934000000e141820282c2e3234129e000000000090c0e12131417075100000000000040506080909032980000000000000001c28343c115400000000000000000000e1204ae000000000000000000000060159)
  | 3,6 => (205,206,22,0x24019e)
  | 4,1 => (1,32,210,0x1010100000000000000000000000000000000000000000000008080808000000000000000000000000000000000000000000020203030300000000000000000000000000000000000000000000c10100c100000000000000000000000000000000000000000000104040305000000000000000000000000000000000000000001014141410140000000000000000000000000000000000000004050506060506000000000000000000000000000000000000010141418181c181c000000000000000000000000000000000004060607070707070800000000000000000000000000000001410101c1c181c202024200000000000000000000000000000000000050606060608090709000000000000000000000000000000000000410181c1c1c241c2800000000000000000000000000000000000204060708080a070a0000000000000000000000000000000000000081018202424182c000000000000000000000000000000000000030406070a0a060b0000000000000000000000000000000000000141c282828281828000000000000000000000000000000000101010508090b0b080b000000000000000000000000000000000000008081c20282c18300000000000000000000000000000000000010303070a0a0c070c0000000000000000000000000000000000008080c101c202c1c3400000000000000000000000000000000000002040404080b060d000000000000000000000000000000000080c1414142430302030000000000000000000000000000000000303040606060a0a080d000000000000000000000000000000008101014181818182c2434000000000000000000000000000405060707070707070b0b0b0c0000000000000000000040c18181c1c1818181c1c1c2828283c280000000000000000000204060606060606060606060606060f0b000000000000000081010141c1c1410101010101414181c1c442c000000000000000204060604010104020104010406070707110a000000004081008140400000000000000081410141818181854220302010200000000000000000103020404030304040404041905)
  | 4,2 => (1,61,146,0xc04100000000000000000000000000000030402050000000000000000000000000000810100c1800000000000000000000000000040506030600000000000000000000000000010181c0c1c000000000000000000000000050607080408000000000000000000000000014141820102400000000000000000000000000040609030a0000000000000000000000010181c242814280000000000000000000000000405080b040b00000000000000000000000001018242c10300000000000000000000000000304080a040d0000000000000000000000000001c2c340c340000000000000000000000000006090c030e000000000000000000000000000081c340c3c00000000000000000000000003060d0e040f000000000000000000000000000102c380c40000000000000000000000003050a0d0e05100000000000000000000001018303c3c3c183c000000000000000000000105090d0e1006100000000000000000000000010182834401444000000000000000000000003060a0d0f051200000000000000000000000181c2c304014480000000000000000000000050609091005130000000000000000000000004182028381450000000000000000000000208080b0b110614000000000000000000000041824283040185400000000000000000008070a0b0c0d130715000000000000410181c283030344450502c5000000000000405070b0a0b0d0d0d12120b1500000000000081820282830302c3438382c580000000000030606080b0b0c0c0e0f140b16000000000000010141c2820282c343840285c0000000000030303070607070a0c10140b1700000000c080808101c20203038404c54345800000002020202030206050c0b0e0f110d1700000000004080404080c182c28343c4c305c00000001010002040607090d0f0f13140d16000000000000014202828344040505050285000000000000000000606090c101010100815000000000000000000018181c2c3440441c580000000000000000000606080b0e101107160000000000000000000001818242c3c44185c0000000000000000000006070b0c0e1206170000000000000000000181c282c40444c1c58000000000000000000000607090b0f1206170000000000000000000001c24282c3844185c00000000000000000006060a0a0a0d1007160000000000000001018181c242c3844482450000000000000000000020406080b0e0f0715000000000000000000c1014142024303420540000000000000202040606060a0a0a0e0a1400000000008101014181818182428383c304800040506070605060707090b0a0e0e0e0f0f000040c1814100818181814141c2428243c40000204050000030600000003050505060f1081000000000000000000000001014141c443c00000000000000000001010004070607070d0000000000000000004040814181818182028000000000000010201000103040304040a06)
  | 4,3 => (6,92,155,0x8008e000000000000000000000000000000f1218031c000000000000000000000000000181e242e083a00000000000000000000000002c34444c5414780000000000000000000004060789098a8d038f000000000000000000006070b0c0e131518081f000000000000000000a0c0e122024262a38123e000000000000000181824343844546c7478287800000000000000000303840687890b0d8d848f800000000000000000007080b0f13131518082000000000000000000000e0e10181c262830104200000000000000000001c202840404c587820840000000000000000000004048506890b0d83910000000000000000000000008080b12161b06230000000000000000000000010181e2c323c0c460000000000000000000000000283040586c149000000000000000000000000485868b0c8d831200000000000000000000008090c151720220723000000000000000000000001212162c383c0c480000000000000000000000000202458646c149400000000000000000000000000058b0c8f82128000000000000000000000000000a0e1619042600000000000000000000000000016242c40084c00000000000000000000000282c4858808818940000000000000000000000000487090b8f029300000000000000000000000080c0f151e22062600000000000000000000c181c282a3c4044104a00000000000001828343c50585c788c8c8c2c8c00000000000000038507878a0a8c8f8f0f851200000000000000000070d10101415191b1f09250000000000000000000081a1e22282c363e104c00000000000000000002c303838505c6c84209800000000000000000000058688078b0d8f839380000000000000000000000090c0d16191e062800000000000000000000000161a1c2c363c0c500000000000000000000000000203058646c14a400000000000000000000000004860b0d8f0294800000000000000000000000b16191a1d20062800000000000000000000000001a2a2e32380a5200000000000000000000000002c3854586414a800000000000000000000000405890a0b0c83150000000000000000000000000000b121316042b00000000000000000000000000e1c202c320a56000000000000000000000002c344458687c18a80000000000000000000000028587890b0c831580000000000000000000005090e1013161b072b000000000000000000616181e202a303a461254000000000000c182c34404c5c647488949430a000000000000183848607088a0b0e0f111186148000000000005060b0c0f101113191b1d200c2a000000000040814141a1e20262c30343a3a1a54000000000001c282c344048484c5858606830ac00000000020405068807880989898b0c0c069580000050607090d0f0e1010111314141a220f2a0000000000208141818181c1c2224282c341a56000000000102428201c3034383c404c546034ac00000203830202030505858707890a0c110795603030100020404090c0e1011151819222412280000000000000000c0c0c181e2228303c4014520000000000000000800000034445060606428a4000000000000000000000005088a0c0e908314000000000000000000000111418191d2022072600000000000000022283030303c3c4444441446000000000000000000040445060607474742090000000000000000000000688080a0a8c0c03928000000000000000000000a0b0d101415160725000000000000000000000040a161a1e28280e4c00000000000000000000000182c343c445018980000000000000000000003858687088b0b03928000000000000000000000506090d0f1114072600000000000000000000000000c1a1e22280a4c00000000000000000000000002c3c445060149400000000000000000000058688090b0c0c8391800000000000000000000000a0d0f11141806240000000000000000000000000161e2228300a48000000000000000000000002c3440404450188c00000000000000000000050586880808090390800000000000000000a0a0a0a0b0f111415091e0000000000000000000000a0c12161a20260e3e0000000000000000000000c182028303c401c7c0000000000000000000183040405868808040f0000000000000000404050809090d0c0d0f0a1c00000000000000000080c0c0c1012121414123800000000000000000000010101418180c101c7800000000000000000000000000000001828111000000000000000000000000000000000010124)
  | 4,4 => (46,132,117,0x6c0292000000000000000000030333503490000000000000141617989aa00324000000949ca8b4bcc8cd010100291800042464a50565a5e64688080168e01b1e2022282a2b2c2f3334350c48b0c8d0e8f929314151718189986a4d45c6068848c9098a8bcc0c4d0352402a2c32364042484e565c606418940121416171c1e2123282d2e300c4b009098a8b8d0f10921495161706258038404c50606478809098a0a8313161a22282a30343e42484c545e1a980001115161b202125282b32400b4b0000000000a8d0f119214171a84260000000000000068848894a8bc19340000000000000323c424a565c0c9a0000000000000141a1c21252a064e000000000000000000e90931682270000000000000000008ca8b50011340000000000000000000404c56069c000000000000000001b212528044e00000000000000000101214960226800000000000007c949ca90100192c00000000000003440464c80800c980000000000000001a1d212628054d00000000000000b0d8e9092938326800000000000004c5c64788494193800000000000000000363c4452089c000000000000000001d222840044d00000000000000000000f119381a70000000000000000006474889c11380000000000000000036425080089a00000000000001c2226294040064b00000000000000c0e9113162003260000000000000064788494a8b019300000000002c3438424c52808010960001417191c232526294040400b49c0c8f9111931496162020202006a300586c80808c94a4a8b9010100311c02830383c42444a50565c5e64189000015181c1f1f2124292b2c300b4900a8a8b8d8f901011149516160624805050585c7880808494a4acac312800020282a2e383e4242485056169600e111215181b1e1f2224282c0c4b0000000090b0b8d8e9010129504a60000000050505c687478849ca025300000000002e34363a484e525810960000000000000171a1f24262a064c00000000000000a0b0d8f9113832680000000000000005068788ca01534000000000000000002e343c48089c0000000000000000000181f25034e000000000000000000c8f11938226800000000000000000006474880d380000000000000000000303c46069c00000000000000000171e2225044d00000000000000d8f91139496832580000000000000646c7c8c94a8193000000000000000030343e464c0a9a000000000000000001a1d2026044d000000000000000000b0c8d908227000000000000000000505c708011380000000000000000030363e4a089a0000000000000000000151a20034e0000000000000000000098b0e81a70000000000000000004c687c8c113400000000000002c363e484c580c96000000000000012151b1f2227064c0000000000000088b0d8f0f93032600000000002c486070748898ac212c000001c2a30363e404a54565e14931161a1c1f2126282b2c2f33350d4600b0c0d0e10111394161698190623804850585c707c8898a4acb4b831200202426303a3e44485254585c189000e101215191c1f2025272a2b0c4960788088b0d0e0e8f9314149586a4b43c40485860686c848c989ca83524016181a22282a2c303c40444a189600000000c0e111315181b1d1f094d00000000000068708898b0c8d83a780000000000000002c3c44506015440000000000000000000161a2006a6000000000000000000000000a0155)
  | 4,5 => (177,178,23,0x40019e)
  | 5,1 => (1,63,201,0x402040000000000000000000000000000000000000000000203020300000000000000000000000000000000000000000182020182000000000000000000000000000000000000000001010140c14000000000000000000000000000000000000000606080a080c000000000000000000000000000000000000000405060604060000000000000000000000000000000000000002828303820380000000000000000000000000000000000000014181c201020000000000000000000000000000000000000000a0a0e1208120000000000000000000000000000000000000006060708040a000000000000000000000000000000000000030385050502850000000000000000000000000000000000000181c242c2c142c00000000000000000000000000000000000016161616180a180000000000000000000000000000000000000a0a0a0b0c050d00000000000000000000000000000003030383848586068406800000000000000000000000000000018182020242c34342038000000000000000000000000000000000c0c0e1216161a0e1e00000000000000000000000000000505050707090c0d0f090f000000000000000000000000000000000082040485860683880000000000000000000000000000000001424282c3038341c4000000000000000000000000000000e10161616181c1c1e121e00000000000000000000000000000007080b0c0c0d0e10081000000000000000000000000000000000000486068687888308800000000000000000000000000000000001c2c2c343c44184800000000000000000000000000000000101218202024240e2400000000000000000000000000000000090c0f1010121307130000000000000000000000000000000405058787880809840a0000000000000000000000000181c1c24242c40444448502c50000000000000000000000000000a0e0e12181c22242626142a0000000000000000000000000006080b0d0f11111314140a15000000000000000000000002850687878787888a0a0a0a060a00000000000000000000000001c28343c3c3c3c48484c502c540000000000000000000004040410161a1e1e201e2626261a2c00000000000000000000000203070a0a0e0f0f0f1113150c16000000000000000000000001018204048506060607888a860b8000000000000000000000c1014142020282c3434404c54345c00000000000000000808060608060c1416181e20282a2c1e2c000000000000000004030203030202070b0c0e0f1414140f17000000000000000181810101010102038585870888898a080b80000000000000c000000080c0c0c1c283838444850505444580000000000000004060404080c14182224222424282828202800000000000000030000020305090c0d111211111314151015000000000000000000000082030485060707070708088a868b00000000000000000000010141c20241c303834404448503458000000000000000000000204080a0e161618181a1c1e241a2e0000000000000000000002030706060b050a0a0b0c10110d17000000000000000001028302828202028404050688090a078b000000000000000000c14102c0c000410141828283c44483c5c00000000000002080a00000000000002060c1218202026222e0000000002020400000000000000030609090c0c0f121413160080808000000000000000000183048586868808898a0a0b8a0000c00000000000000000000041824242c2834343c4444585400000000000000000000000a0e10141414161818181824182a0000000000000000000608080a090a0d0c0b0c0d0d10110e140000000000030403040404068585050605860686858688090901010000c1818202c20242020282c2c2c28282c30383c3c5c3c0000000808040e0a100e0e0e121414140e10101414141428200000020000030506050606080b08070505060709080808151080000001818180810184050282800001020283040403038c07800000000000c141c140000000000000404000008181c1c483400000a0a00000000000000000000000000000a0c0e0e102a1400000000000000000000000000000000000303040404050608)
  | 5,2 => (7,96,187,0x1501190000000000000000000000000000000000000262c3206320000000000000000000000000000000000048585868106800000000000000000000000000000000088a8b0b8d028d80000000000000000000000000000000e1114141619061c0000000000000000000000000000c1a1c222c2e323610380000000000000000000000000001828444c54546468207400000000000000000000000003038407098a0a8b8d048f000000000000000000000000606090c0f1114161a1d0a1e000000000000000000000000a0c0e121a2026282e34143e00000000000000000000000181820303c404c546068287c000000000000000000030304048687098a8c0d0d8e860f0000000000000000000000007070809101417181b1c0a1f00000000000000000000000000e0e101a242832363612400000000000000000000000000001c2024404c546468208400000000000000000000000000040406898a8b0c900410800000000000000000000000000080a091114151a2008220000000000000000000000000001212121e2428323a104600000000000000000000000000000282840485468801c8c000000000000000000000000000000050688098d100312000000000000000000000000000000a0b0e131920210724000000000000000000000000000161a20323a4042461046000000000000000000000000000302c385468748084209000000000000000000000000000058507888a8d0e9004128000000000000000000000000000e0e0f14181a1e20082500000000000000000000000000016181a222e3c3c42104c0000000000000000000000000283034445860646c8424980000000000000000000000000688890b0b8d0e90120492800000000000000000000000b0d0e111213191a1d1e0a260000000000000000000001c181c1e22262e3236363c164c00000000000000030303038383c444c60686c74787c38940000000585858586068687878b0b8d8c0d8d8f0f9189118000000000000000b0c0c100e1115171b1c1c1b1e240e240000000000000000000001a1a1c20242e3838363648164a00000000000000000000000003438444460505c8084249800000000000000000000000008070807098c8e8f10049300000000000000000000000000d0e0e0c12171a1b2009270000000000000000000000000001a1a1622242632401050000000000000000000000000000182430404464748020a00000000000000000000000000000030406890a8d10039480000000000000000000000000000050c12131920210729000000000000000000000000000121e24323a40464a1050000000000000000000000000000183440546880848c20a400000000000000000000000000038587098c8e90108415000000000000000000000000007090c0f151a1d1e25092a0000000000000000000000000000e161c282e3a3e42105600000000000000000000000001c28345c6c6c70808c24ac000000000000000000000304060c8c8d0e0e909213859500000000000000000000005071416191a1a1a1e21230b2b0000000000000000000082024242a2e3232363a404c185600000000000000034343c444854686c70708088949c38a80000000385858687078a0a8d0e0f0f0f1192931314091400000000000000a070e1115181a1c1c1e20202323240f290000000000000001412202a30343434363a403c3e401c54000000000000000183048586064606468747478788838a800000000000000050686898b0b0b0d0c8d0c0e8e0f0715800000000000005070a0e12131519161416191b1d200f2b000000000040e141c1c20282a1e24282e3438363c402254000000000001824342c303c30303450546460646c7440ac0000000003058584850404840409080b0b0b8c8d8f089580000080a080707040004050c0d13121315171b1e1f132aa0e0a060000000000000e181c1e26263034383c40402c5141000000000000000000000002c3c445050686c707058a4000000000000000000000002850608098a8c0c0c8f051480000000000000000000007090b1013131617181e1e0b280000000000000000a0c1214182022222e30323c3c421c4c000000010142024243034384854546868787c848c8c488c00000000000003030385050788898a8b0c0d0f0f0e8792000000000000000000609090b0d121315171818191b0d25000000000000000000c1014162224262c2e2c2e2e361a4a0000000000000000000101c283438484c4448505458309800000000000000000002048586070687078889098d86130000000000000000006090a0808090b0d0f111516180d2500000000000000000080e0000080c1012161a2428281a4c000000000000000000000000000141c282c38404450209800000000000000000000000003038385868687890b049280000000000000000000004000a090b0b0c101315190b230000000000000000000000000000e0e0c12182024281048000000000000000000000000008080c10282c384060249000000000000000000000000000018203058607880a041180000000000000000000000000307090c0c0f14151909210000000000000000000060a1214181e222c30363638183c00000000000000000000810182024303848505c5c5c307c00000000000000000000018384050507088889098a858f8000000000000000000050708090a0c0d0f101010150c1e000000000000000000a0c10101010141616161622221a3c00000000000000000000018201810182028242420302c80000000000000000000000002000000018303838303051100000000000000000000000000000000000020405040424)
  | 5,3 => (50,136,158,0xe90009200000000000000000000000000000036383c034900000000000000000000000000ccccd8e0fc152400000000000000000002f313234363a40400848000000000000000000a0acbcbcc8c8d8e8f0252400000000000002325272c2d30323335373c0b490000000080848890a0a8b4c0c8d0d8e4ecf0392191d1e202125252a2e2f323336383a3c3d3d124654686c7878889094a8acb4bcccd4d8e4e4ec491c00000001d1d212324262a2b3033353637370e48000000000000007c8c90949cb4c0ccd8dcdc2d24000000000000000222325292e333537373a0a49000000000000000000848c94acc4c4d4d8e02528000000000000000001f2022282f30323538094b000000000000000000000084a8b0c0d8dce81d2c0000000000000000000000000292c333435054c00000000000000000000000000a8c0c8ccdc153000000000000000000000024292e3033363a074b00000000000000000000000000a4b8c4c8d815300000000000000000000000000002a2d2f34044d0000000000000000000000000098acacc0dc153400000000000000000000000000027282d31044e000000000000000000000000008c98a4b8c015380000000000000000000001f23272c2d333a074d000000000000000000000000000098a4bccc1138000000000000000000000000000002a3134034e0000000000000000000000000000acbcd8ec113400000000000000000000025293238393b3b074b00000000000000000000000000acc8d0d8e015300000000000000000000000000002d313334044d00000000000000000000000000a0b4c0c8d01534000000000000000000000000000292e3030044e0000000000000000000000000094a8acc0d015380000000000000000000002226272c303436074d0000000000000000000000000094a0bcc4c815380000000000000000000000000252c303134054e000000000000000000000094a4c0c4c8ccd01d3400000000000000000252b2b2d3132343435094b000000000000000000909c9ca8b0b8c8c8cc253000000000000000024252627282a2f3133350a4c000000000000009090949898acc0c4c8d4d42d2c00000002525252526272b2d3132323636370e499090949498989ca4b0c4c8ccccd0d8dce8e84919e1e212224252526272c2f3132323333343412470000000084888898989cacb4c4c8cccccccc3920000000000000023232627282d32323334340b4900000000000000008c949ca4b8c0c4c8ccd02924000000000000000002526262a2c2e313134094a0000000000000000008c9090989cacb4b4cc252c00000000000000000000024252627282f33074b00000000000000000000000000909ca0b0cc153000000000000000000000000002627293033054c00000000000000000000008890a0b0c4c8d81d2c000000000000000000000000024282d2e33054c0000000000000000000000000000a0a0a8bc113400000000000000000000000002426282b30054d000000000000000000000000000090949cac11380000000000000000000000000202224262d054e000000000000000000000074747c8098bccc1d340000000000000000000000000001d22292d044e000000000000000000000000000000909cb80d3800000000000000000000000000025292f32044d00000000000000000000007894acb0c4d4e41d2c0000000000000000000000000282a2f3235054c00000000000000000000000000009cacc0c41134000000000000000000000000021282d2d32054d000000000000000000000000000090a4acb8113800000000000000000000000002226272a2f054e0000000000000000000000788894a0a8bcd01d340000000000000000000000000212526282e054e000000000000000000000000008c9094b0bc15380000000000000000000001e2122282c2e37074d000000000000000000808c98a0a4c0d8e0e4252c0000000000000000020222327272d333537094c00000000000000007884848c94a8bcccd4d82930000000000000021212225282b31333435390b4b000000008484888c94a0b4b8c8d0d4dcecec3925d1f1f222325292b2d2e3334363a3a3d3e4312466c6c707880889498a4a8b8ccccdce0e8ecfc491c00000001c1d1f222426282b2e30343637380e490000000000000070848c9498a0acb0c4ccd42d2c000000000000000001c1e22262629292d30094d000000000000000000006060788890989ca4213c0000000000000000000000000192022252505510000000000000000000000000000007080880d4c0000000000000000000000000000000181e0255)
  | 5,4 => (185,186,23,0x58019e)
  | 6,1 => (5,98,165,0x120117000000000000000000000000000000000098c010c000000000000000000000000000000005050600c640000000000000000000000000001c1c2828320a320000000000000000000000000060a0e111515061a0000000000000000000000001038686888a8b038d80000000000000000000000c10283438404858207000000000000000000000410141c1e1e2028321238000000000000000000107070b0f0f0f0f11150a1d0000000000000000000838404868688080809050f00000000000000000008202020283840404444287800000000000000000000c0c1212141c222222123e00000000000000000000007090a0d0f0f1215081f0000000000000000000838505070808090b0d850f00000000000000000000182028383c3c404c5c247c0000000000000000000020e161e1e1e1e222812400000000000000000000010808090c1010101209210000000000000000001040404040608080889851080000000000000000000080824242c3c444450248800000000000000000000000061214182024240e4600000000000000000000002080a0c101113150823000000000000000000000000184868888898b039200000000000000000000000c28283848505c682090000000000000000000814161c242a2a2e364014460000000000000000000050b0f13141415181c092400000000000000000008286080a0a0a0a0b0c85128000000000000000041834343844545454545c2c94000000000000000040e1a1a1a1a1e24242a46164c0000000000000030307070e0e0e0e102222250c26000000000000001818406060711111191929286128000000000000000001028288c8c8c8c8c8c8c28980000000000000000008084448484848484848144c0000000000000001f222324242424242424240b2500000000000001111119191919191919191918611800000000000000090849090909090909090902c90000000000000000484a444448484a4a4a4a4a164a00000000000000000251f1f222222232325250a260000000000000001213130f8f8f909093131305930000000000000000889498986c6c789898989c2c9c00000000000000000004a4a2a4a4a4a4a4a4e12500000000000000000000232626262624262628092800000000000000000001212131313131313938494800000000000000000009058909494949ca0a024a40000000000000004646464646464c50505050165000000000000000024242424232424272929290b29000000000000000001212121192129294149485150000000000000000888884888c949898a0a0a82ca80000000000000003e323c4242484a4c4c4c52165600000000000001518181b1e2224272727272a0c2b00000000000000b8d0e0f9193139394141515061500000000000000007c648080909898a0a0a0a02cac00000000000002a3038424248484e52525252185600000000000161f21212121252829292929290d2a000000c8e901111111113141413139394141408140000005468788488888c8c98988c9090989ca440a4000001e2c363e424246464642424248484a5220540000010151c1f1f22241f1f1f1f1f20232627102a0000008888c0e0e10118e8e8e8f0f1010101208158000484848606074845c5c6470707c8080849c44ac024242424323c26262630323a3e3e3e464c502454013131313131a00000f17171a1d1d1d1e2224122ba0000000a000000000a8a8b8c0d0d0e0e129309958000000000000048545458646468687498909c30a8000000000001a282e2e3232344c4c4c4a4e501a5000000000000000000151717172525252525250a2900000000000000000090b0c13131313131313051480000000000000404c5c60989898989898989830a000000000000222a48484a4a4a4a4a4a4a4a4a1a4c000001d2121232323232323232323232323231023000000b8e8e900910121212121212121212120812000000005c5c707070849090909090909090903c94000002c2c2c2c2c3a4242464646464646464a204a000001717171717171d1d2020202121212124102600000000b8b8b8b8b8b8e0e0e0f0f0f0f111287930000000000005858585858686868687c8c949434940000000000000000028282828282836404646144c000000000000000001515151515151c2020240a2600000000000000b0b0b0b0b0b0b0e0e1092120612800000000000585858585858587484848c8c8c348c000000000000000002e2e2e2e2e3a3a4040401448000000000000000001717171717171c1c1c210a2400000000000000b0b0b0b0b0b0b0b0b0e909086118000000000005c5c5c5c5c5c5c5c74748080803484000002e2e2e2e2e2e2e2e2e3838383c3c3c3c203c000001616161616161616161616161a1a1a1a101f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0d880f8000545454545454545454545454545454546c447c000002a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a204200000000000141414141414141414141414140d23000000000000000000009090909090909090904928000000000000000000000003c3c3c3c3c3c3c1c9c00000000000000000000000000020202020200a520000000000000000000000000000000101010032b)
  | 6,2 => (53,140,111,0xe8f4091c00000000000001c1c1d1f2182a3000000000000363737383b3f06470000000000666e6e6e6e72780e90000000c0c0c4d0e0e0e0e0e825200001518181818191a9a9c1c0524a6262a2a31313131333335390c494c4c565e5e62626464666e74189000009cb4b4bcbcc8c8c8d0e029240001393949698181999999a8524a32325272a2e3131313333360c48464c505a60606262686a6a70188c000090b0b8b8c0c0c8ccd4d4291c0000013141697189898999984a40000002224272d2f2f313232094900000000465a5c5c5e646466109200000000009cb8b8b8c0cccc1d280000000001197979797989a03a580000000002929292f2f3032074b00000000004a4a4a525260600e98000000008888889494a8bcc421300000000001111131718181903a58000000000000023282a2f31054c0000000000000000484c525e089a00000000000000848c94bcc015340000000000000000011149801a7000000000000000000253131034e0000000000000044565664640a9a00000000000000009c9cb0c811380000000000000121214191982a700000000002222252c333434074d0000000046506868686868681096000000000094b8d4d4d4d4d41d3000000000011951b1b1b1b1b03a6800000000027303030303535074d00000000004a585858585e5e0e9c0000000090a4a4a4a4acacac21380000013939393941414159584a6800000262626262626262828094e00004c4c4c4c4c4c4c4c4c52149c9c9c9c9c9c9c9c9c9c9ca0a031340131313131313131313941585a5800000002626262626262628084c00000000008c8c8c6e4e4e4e0e9800000001151d1d1d1d1d1d1c212c02122a323a3a3a3a3a3a3a385a4c545464646464646464646460c460000888e8e8e8e8e8e8e8e8e148e00000115151d1d1d1d1d1d1c252000000212122a2a2a323232304a4800000004242424444444449084900000000007c7c82828282900e940000000000e0e0f4f4f4f5181d2c0000000001b9b9b9b9ba1a503a5800000000038383838383f48074c000000007272727272728a9410980000000000e4e4e905212d2c1d2c00000000000001d1da2a4a482a600000000000000003b414646044d0000000000000076768484960a9a000000000000000000f0f1200d38000000000000000001ea22581a7000000000000003d3e484a4c054d00000000000000007c888e92089c00000000000000f0f90d152815380000000001d9e9e9fa3a5a583a6800000003c3e4348484b4b4b084b00000000007a7a88889090900e980000000000ecf4f8f91111101d340000000001c9e1f1f1f1f2503a680000000003a3a3d3f3f3f46074e000000007476767c7e7e8094109c000000ececf0f8f90119252c2534000001d1d1e1e1e1fa022a384a7000038383a3b3d3d3f3f41490a4e6a70707278787a7a808a8e94189adce8e8f0f0f0fd0d19212928312c0001c1d1d1d1e9ea02223230526000035393b3b3b3e3e4040460a4c666c74767678787c7c848e8e1896d0e0e8e8f0f0f0f10d0d1d1c31280001a9a9c1c1d9e9e9e9ea185260000003335353535393c3d3d094e000000000062686c6c6c6c740ea0000000000000b8c8d4d8d8dc194800000000000001517999a9a82aa0000000000000000000030330256)
  | 6,3 => (192,193,23,0x6d019e)
  | 7,1 => (49,135,143,0x2380a4800000000000000000000000004545480349000000000000000000008c8c8c8c90900c90000000000000000001191919191919181d24000000000000022a3a3a3a3a3a3a3a384a4800000004546464747474747474747470c4882888c8c8c8c8c8c8c8c8c8c8c8c8c8c208d0909151d1d1d1d1d1d1d1d1d1d1d1d1c411e121a1a323a3a4242424242424242424082441434444464648484848484848484848104900000088888e929292929292929292921a92000000000001212525252525252525282928000000000000000242424242424242504258000000000000000494949494949494b084b00000000000000008e92929292929494109800000000000000000001212121292d2c193000000000000000000002324a5a5a5a583258000000000000000000000474a4c4c4c054c000000000000000000000090909698980a9a000000000000000000000001252d2d341134000000000000000000000000024a4a601a70000000000000000000000004a4a4a4d044e00000000000000000000009496969a9a0a9a0000000000000000000001252d2d2d2c1538000000000000000000023a526262626032700000000000000000000004c4c4c4c4c054d000000000000000000009696969696960c96000000000000000000000131313131301530000000000000000000000262626262602a68000000000000000000000004b4b4b4d044d00000000000000000000000000929298069c00000000000000000000000119192934113800000000000000000000023a3a5a6a682a680000000000000000000004848484b4b054e000000000000000000009090909090980c9c00000000000000000001252525253130193400000000000000024a4a4a4a4a5a5a5842580000000000000004848484848484848084c00000000000000009292929292929292109800000000000125252525252525252524292c000002424242424242424242424242406a4c646464646464646464646464646464610468e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e208ef0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f04121e9e9e9e9e9e9e9e9e9e9e9e9e9e9e9e88248000003b3b3b3b3b3b3b3b3b3b3b3b3b0d490000000000007474747474747474747414940000000000000000e8e8e8e8e8e8e8e8212c0000000000000001d9d9d9d9d9d9d9d842580000000000000003838383a3a3a3a3a084c000000000000000000006e6e747474740c9800000000000000000000dcececececec192c0000000000000000000001c1c1d9d9d82a600000000000000000000003636383c3c054d0000000000000000000000006c727a7a089a00000000000000000000000000dce8e80d38000000000000000000000001b1c1c1c022700000000000000000000003737373737054d00000000000000000000006e6e6e6e6e0a9c00000000000000000000e0e0e0e0e0e019380000000000000000000001b9b9b9b9b82a68000000000000000000037373737393c064b000000000000000000000070707070740a980000000000000000000000d8d8e0e0e41534000000000000000000000001b1c9c9c822680000000000000000000000000373a3a034e0000000000000000000000006c707074089c0000000000000000000000dcdce0ecec15340000000000000000000001b9b9b9c9e02a700000000000000000000383838383a3d064e000000000000000000007070727676760c9a0000000000000000e4e4e8e8e8e8e8f0212c0000000000000001c1d1d1d1d1d1d1d04260000000000000000393b3b3b3b3b3b3b084c000000000000727474747474747474761496000000e8e8e8e8e8e8e8e8e8e8f0fcfc3525d9d9d9d9d9d9d9d9d9d9e9e9f9fa02108233b3b3b3b3b3b3b3b3b3b3c3c3d4040411047787878787878787878787878787c82822090f4f4f4f4f4f4f4f4f4f4f4f4f4f4fd08412400000001e1e1e1e1e1e1e1e1e1e9e9f0625800000000000003c3c3c3c3c3c3c3c3e094d0000000000000000007a7a7a7a7a7a7a0e9e00000000000000000000ececf4f4f4f4194400000000000000000000000001d9f1f01a98000000000000000000000000000003c0155)
  | 7,2 => (183,184,24,0x83019e)
  | 8,1 => (178,179,24,0x8f019e)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_1 : Holds (everyFrom (RO 1 0) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 0)) v_1_0_0.out rfl) v_1_0_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_1 : Holds (everyFrom (RO 1 1) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 1)) v_1_1_0.out rfl) v_1_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_1 : Holds (everyFrom (RO 1 2) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 2)) v_1_2_0.out rfl) v_1_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_1 : Holds (everyFrom (RO 1 3) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 3)) v_1_3_0.out rfl) v_1_3_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_1 : Holds (everyFrom (RO 1 4) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 4)) v_1_4_0.out rfl) v_1_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_1 : Holds (everyFrom (RO 1 5) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 5)) v_1_5_0.out rfl) v_1_5_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_1 : Holds (everyFrom (RO 1 6) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 6)) v_1_6_0.out rfl) v_1_6_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 2 rfl
    (every_append 2 (every_zero (RO 1 7)) v_1_7_0.out rfl)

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
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 63 26 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 89 rfl
    (every_append 89 (every_append 63 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 86 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 86 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_2 : Holds (everyFrom (RO 2 5) 114 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_3 : Holds (everyFrom (RO 2 5) 124 5 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 129 rfl
    (every_append 129 (every_append 124 (every_append 114 (every_append 86 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl) v_2_5_2.out rfl) v_2_5_3.out rfl)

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
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 62 rfl
    (every_append 62 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 44 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 57 43 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 100 rfl
    (every_append 100 (every_append 57 (every_append 44 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 68 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 68 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 82 32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 114 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_4 : Holds (everyFrom (RO 3 4) 130 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_5 : Holds (everyFrom (RO 3 4) 139 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_6 : Holds (everyFrom (RO 3 4) 146 3 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_append 146 (every_append 139 (every_append 130 (every_append 114 (every_append 82 (every_append 68 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl) v_3_4_5.out rfl) v_3_4_6.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 206 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 206 rfl
    (every_append 206 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 29 32 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 61 rfl
    (every_append 61 (every_append 29 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 36 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 43 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 66 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_4 : Holds (everyFrom (RO 4 2) 90 2 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 90 (every_append 66 (every_append 43 (every_append 36 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 53 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 53 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 68 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 89 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_4 : Holds (everyFrom (RO 4 3) 106 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_5 : Holds (everyFrom (RO 4 3) 120 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_6 : Holds (everyFrom (RO 4 3) 124 8 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 132 rfl
    (every_append 132 (every_append 124 (every_append 120 (every_append 106 (every_append 89 (every_append 68 (every_append 53 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl) v_4_3_4.out rfl) v_4_3_5.out rfl) v_4_3_6.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 17 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 27 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 43 20 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 63 rfl
    (every_append 63 (every_append 43 (every_append 27 (every_append 17 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 26 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 35 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 39 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 45 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 57 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_6 : Holds (everyFrom (RO 5 1) 67 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_7 : Holds (everyFrom (RO 5 1) 82 14 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 96 rfl
    (every_append 96 (every_append 82 (every_append 67 (every_append 57 (every_append 45 (every_append 39 (every_append 35 (every_append 26 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 57 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 57 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 65 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 90 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_4 : Holds (everyFrom (RO 5 2) 97 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_5 : Holds (everyFrom (RO 5 2) 118 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_6 : Holds (everyFrom (RO 5 2) 126 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_7 : Holds (everyFrom (RO 5 2) 129 7 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_append 129 (every_append 126 (every_append 118 (every_append 97 (every_append 90 (every_append 65 (every_append 57 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl) v_5_2_4.out rfl) v_5_2_5.out rfl) v_5_2_6.out rfl) v_5_2_7.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 186 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 186 rfl
    (every_append 186 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 18 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 29 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 38 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 42 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 48 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_6 : Holds (everyFrom (RO 6 0) 58 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_7 : Holds (everyFrom (RO 6 0) 69 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_8 : Holds (everyFrom (RO 6 0) 80 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_9 : Holds (everyFrom (RO 6 0) 96 2 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 98 rfl
    (every_append 98 (every_append 96 (every_append 80 (every_append 69 (every_append 58 (every_append 48 (every_append 42 (every_append 38 (every_append 29 (every_append 18 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl) v_6_0_8.out rfl) v_6_0_9.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 61 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 61 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 71 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 93 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_4 : Holds (everyFrom (RO 6 1) 103 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_5 : Holds (everyFrom (RO 6 1) 120 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_6 : Holds (everyFrom (RO 6 1) 129 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_7 : Holds (everyFrom (RO 6 1) 134 6 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 140 rfl
    (every_append 140 (every_append 134 (every_append 129 (every_append 120 (every_append 103 (every_append 93 (every_append 71 (every_append 61 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl) v_6_1_5.out rfl) v_6_1_6.out rfl) v_6_1_7.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 56 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 56 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 66 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_3 : Holds (everyFrom (RO 7 0) 90 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_4 : Holds (everyFrom (RO 7 0) 98 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_5 : Holds (everyFrom (RO 7 0) 120 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_6 : Holds (everyFrom (RO 7 0) 125 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_7 : Holds (everyFrom (RO 7 0) 128 7 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 135 rfl
    (every_append 135 (every_append 128 (every_append 125 (every_append 120 (every_append 98 (every_append 90 (every_append 66 (every_append 56 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl) v_7_0_4.out rfl) v_7_0_5.out rfl) v_7_0_6.out rfl) v_7_0_7.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 184 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 184 rfl
    (every_append 184 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

namespace N158

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 170 | 3 => 205 | 4 => 177 | 5 => 185 | 6 => 192 | 7 => 183 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 17 | 3 => 36 | 4 => 64 | 5 => 88 | 6 => 109 | 7 => 131 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 158 := by
  interval_cases r <;> decide +kernel

end N158

end OMA.SumDistinct9

namespace OMA.SumDistinct9.N158

open Finset

noncomputable def finishFive : ℕ → ℕ → Bool → Bool :=
  k5 (Nat.pow 2 1) (Nat.pow 2 17) (Nat.pow 2 36) (Nat.pow 2 64) (Nat.pow 2 88)

def topMask : ℕ := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 157)

def thirdMask (a : ℕ) : ℕ := fcommon topMask (Nat.pow 2 a)

noncomputable def fourthRange (a lo hi : ℕ) : Bool :=
  levelK finishFive (Nat.pow 2 lo) (Nat.pow 2 hi) (thirdMask a) false

/-- Each fourth-largest entry in this interval fails to extend to a full set. -/
def Rejects (A : Finset ℕ) (a lo hi : ℕ) : Prop :=
  ∀ b, lo ≤ b → b < hi → (thirdMask a).testBit (1450+b) = true →
    ¬ St A 5 b (fcommon (thirdMask a) (Nat.pow 2 b))

theorem rejects_append {A : Finset ℕ} {a lo mid hi : ℕ}
    (left : Rejects A a lo mid) (right : Rejects A a mid hi) : Rejects A a lo hi := by
  intro b hlo hhi hb hst
  by_cases hm : b < mid
  · exact left b hlo hm hb hst
  · exact right b (Nat.le_of_not_gt hm) hhi hb hst

theorem rejects_checked {A : Finset ℕ} (c : Ctx A 158 cb) {a lo hi : ℕ}
    (checked : fourthRange a lo hi = false) : Rejects A a lo hi := by
  intro b hlo hhi hf hst
  have hc : Complete A 5 finishFive := by
    have h := k5_complete c
    rw [show cb 1 = 1 from rfl, show cb 2 = 17 from rfl, show cb 3 = 36 from rfl,
      show cb 4 = 64 from rfl, show cb 5 = 88 from rfl] at h
    exact h
  have hm : Mono finishFive := k5_mono _ _ _ _ _
  have ran := range_true hc hm hlo hhi hf hst false
  exact Bool.false_ne_true (checked.symm.trans ran)

theorem excludeThird {A : Finset ℕ} (c : Ctx A 158 cb) {a : ℕ}
    (checked : Rejects A a 109 a) : ¬ St A 6 a (thirdMask a) := by
  intro state
  obtain ⟨b, hbLo, hbHi, hbFree, next⟩ := st_step c (by decide : 5+1 ≤ 8) state
  exact checked b hbLo hbHi hbFree next

theorem initialState {A : Finset ℕ} (h158 : 158 ∈ A) (h157 : 157 ∈ A)
    (hcard : A.card = 9) (hsmall : ∀ y ∈ (A.erase 158).erase 157, y ≤ 148) :
    St A 7 149 topMask := by
  have h157er : 157 ∈ A.erase 158 := mem_erase.mpr ⟨by decide, h157⟩
  refine ⟨(A.erase 158).erase 157, {157, 158}, ?_, (erase_subset _ _).trans (erase_subset _ _),
    ?_, ?_, ?_, fun y hy => Nat.lt_succ_of_le (hsmall y hy)⟩
  · rw [card_erase_of_mem h157er, card_erase_of_mem h158, hcard]
  · exact insert_subset_iff.mpr ⟨h157, singleton_subset_iff.mpr h158⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_insert.mp hx' with rfl | hx'
    · exact (mem_erase.mp hx).1 rfl
    · have h := mem_singleton.mp hx'
      subst x
      exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · exact free_insert (free_insert free_empty (notMem_empty 158)) (by simp)

theorem fromRows (checked : ∀ {A : Finset ℕ}, Ctx A 158 cb → ∀ a, 131 ≤ a → a ≤ 148 →
    Rejects A a 109 a) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro A hA h158 h157 _ hsmall hcard
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A 158 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ he
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, he⟩
  have c : Ctx A 158 cb := ⟨hsd, hcard, by decide, fun B hB hn h8 =>
    bound_on_subset cut_le St0.verified cert hsd hcard hB hn h8⟩
  obtain ⟨a, haLo, haHi, _, next⟩ :=
    st_step c (by decide : 6+1 ≤ 8) (initialState h158 h157 hcard hsmall)
  exact excludeThird c (checked c a haLo (Nat.le_of_lt_succ haHi)) next

end OMA.SumDistinct9.N158

namespace OMA.SumDistinct9.N158

open Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_109 : Holds (fourthRange 131 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_113 : Holds (fourthRange 131 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_116 : Holds (fourthRange 131 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_119 : Holds (fourthRange 131 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_121 : Holds (fourthRange 131 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_123 : Holds (fourthRange 131 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_125 : Holds (fourthRange 131 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_126 : Holds (fourthRange 131 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_127 : Holds (fourthRange 131 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_128 : Holds (fourthRange 131 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_131_129 : Holds (fourthRange 131 129 131 = false) := ⟨by decide +kernel⟩

theorem row_131 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 131 109 131 :=
  rejects_append (rejects_checked c check_131_109.out) (
  rejects_append (rejects_checked c check_131_113.out) (
  rejects_append (rejects_checked c check_131_116.out) (
  rejects_append (rejects_checked c check_131_119.out) (
  rejects_append (rejects_checked c check_131_121.out) (
  rejects_append (rejects_checked c check_131_123.out) (
  rejects_append (rejects_checked c check_131_125.out) (
  rejects_append (rejects_checked c check_131_126.out) (
  rejects_append (rejects_checked c check_131_127.out) (
  rejects_append (rejects_checked c check_131_128.out) (
  rejects_checked c check_131_129.out))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_109 : Holds (fourthRange 132 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_113 : Holds (fourthRange 132 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_116 : Holds (fourthRange 132 116 118 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_118 : Holds (fourthRange 132 118 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_120 : Holds (fourthRange 132 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_122 : Holds (fourthRange 132 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_124 : Holds (fourthRange 132 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_125 : Holds (fourthRange 132 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_126 : Holds (fourthRange 132 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_127 : Holds (fourthRange 132 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_128 : Holds (fourthRange 132 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_129 : Holds (fourthRange 132 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_132_130 : Holds (fourthRange 132 130 132 = false) := ⟨by decide +kernel⟩

theorem row_132 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 132 109 132 :=
  rejects_append (rejects_checked c check_132_109.out) (
  rejects_append (rejects_checked c check_132_113.out) (
  rejects_append (rejects_checked c check_132_116.out) (
  rejects_append (rejects_checked c check_132_118.out) (
  rejects_append (rejects_checked c check_132_120.out) (
  rejects_append (rejects_checked c check_132_122.out) (
  rejects_append (rejects_checked c check_132_124.out) (
  rejects_append (rejects_checked c check_132_125.out) (
  rejects_append (rejects_checked c check_132_126.out) (
  rejects_append (rejects_checked c check_132_127.out) (
  rejects_append (rejects_checked c check_132_128.out) (
  rejects_append (rejects_checked c check_132_129.out) (
  rejects_checked c check_132_130.out))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_109 : Holds (fourthRange 133 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_113 : Holds (fourthRange 133 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_116 : Holds (fourthRange 133 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_119 : Holds (fourthRange 133 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_121 : Holds (fourthRange 133 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_123 : Holds (fourthRange 133 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_125 : Holds (fourthRange 133 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_126 : Holds (fourthRange 133 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_127 : Holds (fourthRange 133 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_128 : Holds (fourthRange 133 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_129 : Holds (fourthRange 133 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_130 : Holds (fourthRange 133 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_133_131 : Holds (fourthRange 133 131 133 = false) := ⟨by decide +kernel⟩

theorem row_133 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 133 109 133 :=
  rejects_append (rejects_checked c check_133_109.out) (
  rejects_append (rejects_checked c check_133_113.out) (
  rejects_append (rejects_checked c check_133_116.out) (
  rejects_append (rejects_checked c check_133_119.out) (
  rejects_append (rejects_checked c check_133_121.out) (
  rejects_append (rejects_checked c check_133_123.out) (
  rejects_append (rejects_checked c check_133_125.out) (
  rejects_append (rejects_checked c check_133_126.out) (
  rejects_append (rejects_checked c check_133_127.out) (
  rejects_append (rejects_checked c check_133_128.out) (
  rejects_append (rejects_checked c check_133_129.out) (
  rejects_append (rejects_checked c check_133_130.out) (
  rejects_checked c check_133_131.out))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_109 : Holds (fourthRange 134 109 112 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_112 : Holds (fourthRange 134 112 115 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_115 : Holds (fourthRange 134 115 118 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_118 : Holds (fourthRange 134 118 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_120 : Holds (fourthRange 134 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_122 : Holds (fourthRange 134 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_124 : Holds (fourthRange 134 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_125 : Holds (fourthRange 134 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_126 : Holds (fourthRange 134 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_127 : Holds (fourthRange 134 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_128 : Holds (fourthRange 134 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_129 : Holds (fourthRange 134 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_130 : Holds (fourthRange 134 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_131 : Holds (fourthRange 134 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_134_132 : Holds (fourthRange 134 132 134 = false) := ⟨by decide +kernel⟩

theorem row_134 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 134 109 134 :=
  rejects_append (rejects_checked c check_134_109.out) (
  rejects_append (rejects_checked c check_134_112.out) (
  rejects_append (rejects_checked c check_134_115.out) (
  rejects_append (rejects_checked c check_134_118.out) (
  rejects_append (rejects_checked c check_134_120.out) (
  rejects_append (rejects_checked c check_134_122.out) (
  rejects_append (rejects_checked c check_134_124.out) (
  rejects_append (rejects_checked c check_134_125.out) (
  rejects_append (rejects_checked c check_134_126.out) (
  rejects_append (rejects_checked c check_134_127.out) (
  rejects_append (rejects_checked c check_134_128.out) (
  rejects_append (rejects_checked c check_134_129.out) (
  rejects_append (rejects_checked c check_134_130.out) (
  rejects_append (rejects_checked c check_134_131.out) (
  rejects_checked c check_134_132.out))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_109 : Holds (fourthRange 135 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_113 : Holds (fourthRange 135 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_116 : Holds (fourthRange 135 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_119 : Holds (fourthRange 135 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_121 : Holds (fourthRange 135 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_123 : Holds (fourthRange 135 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_125 : Holds (fourthRange 135 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_126 : Holds (fourthRange 135 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_127 : Holds (fourthRange 135 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_128 : Holds (fourthRange 135 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_129 : Holds (fourthRange 135 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_130 : Holds (fourthRange 135 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_131 : Holds (fourthRange 135 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_132 : Holds (fourthRange 135 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_135_133 : Holds (fourthRange 135 133 135 = false) := ⟨by decide +kernel⟩

theorem row_135 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 135 109 135 :=
  rejects_append (rejects_checked c check_135_109.out) (
  rejects_append (rejects_checked c check_135_113.out) (
  rejects_append (rejects_checked c check_135_116.out) (
  rejects_append (rejects_checked c check_135_119.out) (
  rejects_append (rejects_checked c check_135_121.out) (
  rejects_append (rejects_checked c check_135_123.out) (
  rejects_append (rejects_checked c check_135_125.out) (
  rejects_append (rejects_checked c check_135_126.out) (
  rejects_append (rejects_checked c check_135_127.out) (
  rejects_append (rejects_checked c check_135_128.out) (
  rejects_append (rejects_checked c check_135_129.out) (
  rejects_append (rejects_checked c check_135_130.out) (
  rejects_append (rejects_checked c check_135_131.out) (
  rejects_append (rejects_checked c check_135_132.out) (
  rejects_checked c check_135_133.out))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_109 : Holds (fourthRange 136 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_113 : Holds (fourthRange 136 113 115 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_115 : Holds (fourthRange 136 115 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_117 : Holds (fourthRange 136 117 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_119 : Holds (fourthRange 136 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_121 : Holds (fourthRange 136 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_123 : Holds (fourthRange 136 123 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_124 : Holds (fourthRange 136 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_125 : Holds (fourthRange 136 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_126 : Holds (fourthRange 136 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_127 : Holds (fourthRange 136 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_128 : Holds (fourthRange 136 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_129 : Holds (fourthRange 136 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_130 : Holds (fourthRange 136 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_131 : Holds (fourthRange 136 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_132 : Holds (fourthRange 136 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_133 : Holds (fourthRange 136 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_134 : Holds (fourthRange 136 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_136_135 : Holds (fourthRange 136 135 136 = false) := ⟨by decide +kernel⟩

theorem row_136 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 136 109 136 :=
  rejects_append (rejects_checked c check_136_109.out) (
  rejects_append (rejects_checked c check_136_113.out) (
  rejects_append (rejects_checked c check_136_115.out) (
  rejects_append (rejects_checked c check_136_117.out) (
  rejects_append (rejects_checked c check_136_119.out) (
  rejects_append (rejects_checked c check_136_121.out) (
  rejects_append (rejects_checked c check_136_123.out) (
  rejects_append (rejects_checked c check_136_124.out) (
  rejects_append (rejects_checked c check_136_125.out) (
  rejects_append (rejects_checked c check_136_126.out) (
  rejects_append (rejects_checked c check_136_127.out) (
  rejects_append (rejects_checked c check_136_128.out) (
  rejects_append (rejects_checked c check_136_129.out) (
  rejects_append (rejects_checked c check_136_130.out) (
  rejects_append (rejects_checked c check_136_131.out) (
  rejects_append (rejects_checked c check_136_132.out) (
  rejects_append (rejects_checked c check_136_133.out) (
  rejects_append (rejects_checked c check_136_134.out) (
  rejects_checked c check_136_135.out))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_109 : Holds (fourthRange 137 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_114 : Holds (fourthRange 137 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_117 : Holds (fourthRange 137 117 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_119 : Holds (fourthRange 137 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_121 : Holds (fourthRange 137 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_123 : Holds (fourthRange 137 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_125 : Holds (fourthRange 137 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_126 : Holds (fourthRange 137 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_127 : Holds (fourthRange 137 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_128 : Holds (fourthRange 137 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_129 : Holds (fourthRange 137 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_130 : Holds (fourthRange 137 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_131 : Holds (fourthRange 137 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_132 : Holds (fourthRange 137 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_133 : Holds (fourthRange 137 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_134 : Holds (fourthRange 137 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_137_135 : Holds (fourthRange 137 135 137 = false) := ⟨by decide +kernel⟩

theorem row_137 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 137 109 137 :=
  rejects_append (rejects_checked c check_137_109.out) (
  rejects_append (rejects_checked c check_137_114.out) (
  rejects_append (rejects_checked c check_137_117.out) (
  rejects_append (rejects_checked c check_137_119.out) (
  rejects_append (rejects_checked c check_137_121.out) (
  rejects_append (rejects_checked c check_137_123.out) (
  rejects_append (rejects_checked c check_137_125.out) (
  rejects_append (rejects_checked c check_137_126.out) (
  rejects_append (rejects_checked c check_137_127.out) (
  rejects_append (rejects_checked c check_137_128.out) (
  rejects_append (rejects_checked c check_137_129.out) (
  rejects_append (rejects_checked c check_137_130.out) (
  rejects_append (rejects_checked c check_137_131.out) (
  rejects_append (rejects_checked c check_137_132.out) (
  rejects_append (rejects_checked c check_137_133.out) (
  rejects_append (rejects_checked c check_137_134.out) (
  rejects_checked c check_137_135.out))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_109 : Holds (fourthRange 138 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_114 : Holds (fourthRange 138 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_117 : Holds (fourthRange 138 117 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_119 : Holds (fourthRange 138 119 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_120 : Holds (fourthRange 138 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_122 : Holds (fourthRange 138 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_124 : Holds (fourthRange 138 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_125 : Holds (fourthRange 138 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_126 : Holds (fourthRange 138 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_127 : Holds (fourthRange 138 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_128 : Holds (fourthRange 138 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_129 : Holds (fourthRange 138 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_130 : Holds (fourthRange 138 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_131 : Holds (fourthRange 138 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_132 : Holds (fourthRange 138 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_133 : Holds (fourthRange 138 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_134 : Holds (fourthRange 138 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_135 : Holds (fourthRange 138 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_136 : Holds (fourthRange 138 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_138_137 : Holds (fourthRange 138 137 138 = false) := ⟨by decide +kernel⟩

theorem row_138 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 138 109 138 :=
  rejects_append (rejects_checked c check_138_109.out) (
  rejects_append (rejects_checked c check_138_114.out) (
  rejects_append (rejects_checked c check_138_117.out) (
  rejects_append (rejects_checked c check_138_119.out) (
  rejects_append (rejects_checked c check_138_120.out) (
  rejects_append (rejects_checked c check_138_122.out) (
  rejects_append (rejects_checked c check_138_124.out) (
  rejects_append (rejects_checked c check_138_125.out) (
  rejects_append (rejects_checked c check_138_126.out) (
  rejects_append (rejects_checked c check_138_127.out) (
  rejects_append (rejects_checked c check_138_128.out) (
  rejects_append (rejects_checked c check_138_129.out) (
  rejects_append (rejects_checked c check_138_130.out) (
  rejects_append (rejects_checked c check_138_131.out) (
  rejects_append (rejects_checked c check_138_132.out) (
  rejects_append (rejects_checked c check_138_133.out) (
  rejects_append (rejects_checked c check_138_134.out) (
  rejects_append (rejects_checked c check_138_135.out) (
  rejects_append (rejects_checked c check_138_136.out) (
  rejects_checked c check_138_137.out)))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_109 : Holds (fourthRange 139 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_114 : Holds (fourthRange 139 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_117 : Holds (fourthRange 139 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_120 : Holds (fourthRange 139 120 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_121 : Holds (fourthRange 139 121 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_122 : Holds (fourthRange 139 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_124 : Holds (fourthRange 139 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_126 : Holds (fourthRange 139 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_127 : Holds (fourthRange 139 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_128 : Holds (fourthRange 139 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_129 : Holds (fourthRange 139 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_130 : Holds (fourthRange 139 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_131 : Holds (fourthRange 139 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_132 : Holds (fourthRange 139 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_133 : Holds (fourthRange 139 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_134 : Holds (fourthRange 139 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_135 : Holds (fourthRange 139 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_136 : Holds (fourthRange 139 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_137 : Holds (fourthRange 139 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_139_138 : Holds (fourthRange 139 138 139 = false) := ⟨by decide +kernel⟩

theorem row_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 139 109 139 :=
  rejects_append (rejects_checked c check_139_109.out) (
  rejects_append (rejects_checked c check_139_114.out) (
  rejects_append (rejects_checked c check_139_117.out) (
  rejects_append (rejects_checked c check_139_120.out) (
  rejects_append (rejects_checked c check_139_121.out) (
  rejects_append (rejects_checked c check_139_122.out) (
  rejects_append (rejects_checked c check_139_124.out) (
  rejects_append (rejects_checked c check_139_126.out) (
  rejects_append (rejects_checked c check_139_127.out) (
  rejects_append (rejects_checked c check_139_128.out) (
  rejects_append (rejects_checked c check_139_129.out) (
  rejects_append (rejects_checked c check_139_130.out) (
  rejects_append (rejects_checked c check_139_131.out) (
  rejects_append (rejects_checked c check_139_132.out) (
  rejects_append (rejects_checked c check_139_133.out) (
  rejects_append (rejects_checked c check_139_134.out) (
  rejects_append (rejects_checked c check_139_135.out) (
  rejects_append (rejects_checked c check_139_136.out) (
  rejects_append (rejects_checked c check_139_137.out) (
  rejects_checked c check_139_138.out)))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_109 : Holds (fourthRange 140 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_114 : Holds (fourthRange 140 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_117 : Holds (fourthRange 140 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_120 : Holds (fourthRange 140 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_122 : Holds (fourthRange 140 122 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_123 : Holds (fourthRange 140 123 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_124 : Holds (fourthRange 140 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_125 : Holds (fourthRange 140 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_126 : Holds (fourthRange 140 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_127 : Holds (fourthRange 140 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_128 : Holds (fourthRange 140 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_129 : Holds (fourthRange 140 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_130 : Holds (fourthRange 140 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_131 : Holds (fourthRange 140 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_132 : Holds (fourthRange 140 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_133 : Holds (fourthRange 140 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_134 : Holds (fourthRange 140 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_135 : Holds (fourthRange 140 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_136 : Holds (fourthRange 140 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_137 : Holds (fourthRange 140 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_138 : Holds (fourthRange 140 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_140_139 : Holds (fourthRange 140 139 140 = false) := ⟨by decide +kernel⟩

theorem row_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 140 109 140 :=
  rejects_append (rejects_checked c check_140_109.out) (
  rejects_append (rejects_checked c check_140_114.out) (
  rejects_append (rejects_checked c check_140_117.out) (
  rejects_append (rejects_checked c check_140_120.out) (
  rejects_append (rejects_checked c check_140_122.out) (
  rejects_append (rejects_checked c check_140_123.out) (
  rejects_append (rejects_checked c check_140_124.out) (
  rejects_append (rejects_checked c check_140_125.out) (
  rejects_append (rejects_checked c check_140_126.out) (
  rejects_append (rejects_checked c check_140_127.out) (
  rejects_append (rejects_checked c check_140_128.out) (
  rejects_append (rejects_checked c check_140_129.out) (
  rejects_append (rejects_checked c check_140_130.out) (
  rejects_append (rejects_checked c check_140_131.out) (
  rejects_append (rejects_checked c check_140_132.out) (
  rejects_append (rejects_checked c check_140_133.out) (
  rejects_append (rejects_checked c check_140_134.out) (
  rejects_append (rejects_checked c check_140_135.out) (
  rejects_append (rejects_checked c check_140_136.out) (
  rejects_append (rejects_checked c check_140_137.out) (
  rejects_append (rejects_checked c check_140_138.out) (
  rejects_checked c check_140_139.out)))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_109 : Holds (fourthRange 141 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_114 : Holds (fourthRange 141 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_117 : Holds (fourthRange 141 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_120 : Holds (fourthRange 141 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_122 : Holds (fourthRange 141 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_124 : Holds (fourthRange 141 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_125 : Holds (fourthRange 141 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_126 : Holds (fourthRange 141 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_127 : Holds (fourthRange 141 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_128 : Holds (fourthRange 141 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_129 : Holds (fourthRange 141 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_130 : Holds (fourthRange 141 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_131 : Holds (fourthRange 141 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_132 : Holds (fourthRange 141 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_133 : Holds (fourthRange 141 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_134 : Holds (fourthRange 141 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_135 : Holds (fourthRange 141 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_136 : Holds (fourthRange 141 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_137 : Holds (fourthRange 141 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_138 : Holds (fourthRange 141 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_139 : Holds (fourthRange 141 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_141_140 : Holds (fourthRange 141 140 141 = false) := ⟨by decide +kernel⟩

theorem row_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 141 109 141 :=
  rejects_append (rejects_checked c check_141_109.out) (
  rejects_append (rejects_checked c check_141_114.out) (
  rejects_append (rejects_checked c check_141_117.out) (
  rejects_append (rejects_checked c check_141_120.out) (
  rejects_append (rejects_checked c check_141_122.out) (
  rejects_append (rejects_checked c check_141_124.out) (
  rejects_append (rejects_checked c check_141_125.out) (
  rejects_append (rejects_checked c check_141_126.out) (
  rejects_append (rejects_checked c check_141_127.out) (
  rejects_append (rejects_checked c check_141_128.out) (
  rejects_append (rejects_checked c check_141_129.out) (
  rejects_append (rejects_checked c check_141_130.out) (
  rejects_append (rejects_checked c check_141_131.out) (
  rejects_append (rejects_checked c check_141_132.out) (
  rejects_append (rejects_checked c check_141_133.out) (
  rejects_append (rejects_checked c check_141_134.out) (
  rejects_append (rejects_checked c check_141_135.out) (
  rejects_append (rejects_checked c check_141_136.out) (
  rejects_append (rejects_checked c check_141_137.out) (
  rejects_append (rejects_checked c check_141_138.out) (
  rejects_append (rejects_checked c check_141_139.out) (
  rejects_checked c check_141_140.out)))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_109 : Holds (fourthRange 142 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_114 : Holds (fourthRange 142 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_117 : Holds (fourthRange 142 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_120 : Holds (fourthRange 142 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_122 : Holds (fourthRange 142 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_124 : Holds (fourthRange 142 124 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_125 : Holds (fourthRange 142 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_126 : Holds (fourthRange 142 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_127 : Holds (fourthRange 142 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_128 : Holds (fourthRange 142 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_129 : Holds (fourthRange 142 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_130 : Holds (fourthRange 142 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_131 : Holds (fourthRange 142 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_132 : Holds (fourthRange 142 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_133 : Holds (fourthRange 142 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_134 : Holds (fourthRange 142 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_135 : Holds (fourthRange 142 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_136 : Holds (fourthRange 142 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_137 : Holds (fourthRange 142 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_138 : Holds (fourthRange 142 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_139 : Holds (fourthRange 142 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_140 : Holds (fourthRange 142 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_142_141 : Holds (fourthRange 142 141 142 = false) := ⟨by decide +kernel⟩

theorem row_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 142 109 142 :=
  rejects_append (rejects_checked c check_142_109.out) (
  rejects_append (rejects_checked c check_142_114.out) (
  rejects_append (rejects_checked c check_142_117.out) (
  rejects_append (rejects_checked c check_142_120.out) (
  rejects_append (rejects_checked c check_142_122.out) (
  rejects_append (rejects_checked c check_142_124.out) (
  rejects_append (rejects_checked c check_142_125.out) (
  rejects_append (rejects_checked c check_142_126.out) (
  rejects_append (rejects_checked c check_142_127.out) (
  rejects_append (rejects_checked c check_142_128.out) (
  rejects_append (rejects_checked c check_142_129.out) (
  rejects_append (rejects_checked c check_142_130.out) (
  rejects_append (rejects_checked c check_142_131.out) (
  rejects_append (rejects_checked c check_142_132.out) (
  rejects_append (rejects_checked c check_142_133.out) (
  rejects_append (rejects_checked c check_142_134.out) (
  rejects_append (rejects_checked c check_142_135.out) (
  rejects_append (rejects_checked c check_142_136.out) (
  rejects_append (rejects_checked c check_142_137.out) (
  rejects_append (rejects_checked c check_142_138.out) (
  rejects_append (rejects_checked c check_142_139.out) (
  rejects_append (rejects_checked c check_142_140.out) (
  rejects_checked c check_142_141.out))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_109 : Holds (fourthRange 143 109 114 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_114 : Holds (fourthRange 143 114 117 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_117 : Holds (fourthRange 143 117 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_120 : Holds (fourthRange 143 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_122 : Holds (fourthRange 143 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_124 : Holds (fourthRange 143 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_126 : Holds (fourthRange 143 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_127 : Holds (fourthRange 143 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_128 : Holds (fourthRange 143 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_129 : Holds (fourthRange 143 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_130 : Holds (fourthRange 143 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_131 : Holds (fourthRange 143 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_132 : Holds (fourthRange 143 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_133 : Holds (fourthRange 143 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_134 : Holds (fourthRange 143 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_135 : Holds (fourthRange 143 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_136 : Holds (fourthRange 143 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_137 : Holds (fourthRange 143 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_138 : Holds (fourthRange 143 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_139 : Holds (fourthRange 143 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_140 : Holds (fourthRange 143 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_141 : Holds (fourthRange 143 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_143_142 : Holds (fourthRange 143 142 143 = false) := ⟨by decide +kernel⟩

theorem row_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 143 109 143 :=
  rejects_append (rejects_checked c check_143_109.out) (
  rejects_append (rejects_checked c check_143_114.out) (
  rejects_append (rejects_checked c check_143_117.out) (
  rejects_append (rejects_checked c check_143_120.out) (
  rejects_append (rejects_checked c check_143_122.out) (
  rejects_append (rejects_checked c check_143_124.out) (
  rejects_append (rejects_checked c check_143_126.out) (
  rejects_append (rejects_checked c check_143_127.out) (
  rejects_append (rejects_checked c check_143_128.out) (
  rejects_append (rejects_checked c check_143_129.out) (
  rejects_append (rejects_checked c check_143_130.out) (
  rejects_append (rejects_checked c check_143_131.out) (
  rejects_append (rejects_checked c check_143_132.out) (
  rejects_append (rejects_checked c check_143_133.out) (
  rejects_append (rejects_checked c check_143_134.out) (
  rejects_append (rejects_checked c check_143_135.out) (
  rejects_append (rejects_checked c check_143_136.out) (
  rejects_append (rejects_checked c check_143_137.out) (
  rejects_append (rejects_checked c check_143_138.out) (
  rejects_append (rejects_checked c check_143_139.out) (
  rejects_append (rejects_checked c check_143_140.out) (
  rejects_append (rejects_checked c check_143_141.out) (
  rejects_checked c check_143_142.out))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_109 : Holds (fourthRange 144 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_113 : Holds (fourthRange 144 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_116 : Holds (fourthRange 144 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_119 : Holds (fourthRange 144 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_121 : Holds (fourthRange 144 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_123 : Holds (fourthRange 144 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_125 : Holds (fourthRange 144 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_126 : Holds (fourthRange 144 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_127 : Holds (fourthRange 144 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_128 : Holds (fourthRange 144 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_129 : Holds (fourthRange 144 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_130 : Holds (fourthRange 144 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_131 : Holds (fourthRange 144 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_132 : Holds (fourthRange 144 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_133 : Holds (fourthRange 144 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_134 : Holds (fourthRange 144 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_135 : Holds (fourthRange 144 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_136 : Holds (fourthRange 144 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_137 : Holds (fourthRange 144 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_138 : Holds (fourthRange 144 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_139 : Holds (fourthRange 144 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_140 : Holds (fourthRange 144 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_141 : Holds (fourthRange 144 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_142 : Holds (fourthRange 144 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_144_143 : Holds (fourthRange 144 143 144 = false) := ⟨by decide +kernel⟩

theorem row_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 144 109 144 :=
  rejects_append (rejects_checked c check_144_109.out) (
  rejects_append (rejects_checked c check_144_113.out) (
  rejects_append (rejects_checked c check_144_116.out) (
  rejects_append (rejects_checked c check_144_119.out) (
  rejects_append (rejects_checked c check_144_121.out) (
  rejects_append (rejects_checked c check_144_123.out) (
  rejects_append (rejects_checked c check_144_125.out) (
  rejects_append (rejects_checked c check_144_126.out) (
  rejects_append (rejects_checked c check_144_127.out) (
  rejects_append (rejects_checked c check_144_128.out) (
  rejects_append (rejects_checked c check_144_129.out) (
  rejects_append (rejects_checked c check_144_130.out) (
  rejects_append (rejects_checked c check_144_131.out) (
  rejects_append (rejects_checked c check_144_132.out) (
  rejects_append (rejects_checked c check_144_133.out) (
  rejects_append (rejects_checked c check_144_134.out) (
  rejects_append (rejects_checked c check_144_135.out) (
  rejects_append (rejects_checked c check_144_136.out) (
  rejects_append (rejects_checked c check_144_137.out) (
  rejects_append (rejects_checked c check_144_138.out) (
  rejects_append (rejects_checked c check_144_139.out) (
  rejects_append (rejects_checked c check_144_140.out) (
  rejects_append (rejects_checked c check_144_141.out) (
  rejects_append (rejects_checked c check_144_142.out) (
  rejects_checked c check_144_143.out))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_109 : Holds (fourthRange 145 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_113 : Holds (fourthRange 145 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_116 : Holds (fourthRange 145 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_119 : Holds (fourthRange 145 119 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_122 : Holds (fourthRange 145 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_124 : Holds (fourthRange 145 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_126 : Holds (fourthRange 145 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_127 : Holds (fourthRange 145 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_128 : Holds (fourthRange 145 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_129 : Holds (fourthRange 145 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_130 : Holds (fourthRange 145 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_131 : Holds (fourthRange 145 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_132 : Holds (fourthRange 145 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_133 : Holds (fourthRange 145 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_134 : Holds (fourthRange 145 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_135 : Holds (fourthRange 145 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_136 : Holds (fourthRange 145 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_137 : Holds (fourthRange 145 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_138 : Holds (fourthRange 145 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_139 : Holds (fourthRange 145 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_140 : Holds (fourthRange 145 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_141 : Holds (fourthRange 145 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_142 : Holds (fourthRange 145 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_143 : Holds (fourthRange 145 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_145_144 : Holds (fourthRange 145 144 145 = false) := ⟨by decide +kernel⟩

theorem row_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 145 109 145 :=
  rejects_append (rejects_checked c check_145_109.out) (
  rejects_append (rejects_checked c check_145_113.out) (
  rejects_append (rejects_checked c check_145_116.out) (
  rejects_append (rejects_checked c check_145_119.out) (
  rejects_append (rejects_checked c check_145_122.out) (
  rejects_append (rejects_checked c check_145_124.out) (
  rejects_append (rejects_checked c check_145_126.out) (
  rejects_append (rejects_checked c check_145_127.out) (
  rejects_append (rejects_checked c check_145_128.out) (
  rejects_append (rejects_checked c check_145_129.out) (
  rejects_append (rejects_checked c check_145_130.out) (
  rejects_append (rejects_checked c check_145_131.out) (
  rejects_append (rejects_checked c check_145_132.out) (
  rejects_append (rejects_checked c check_145_133.out) (
  rejects_append (rejects_checked c check_145_134.out) (
  rejects_append (rejects_checked c check_145_135.out) (
  rejects_append (rejects_checked c check_145_136.out) (
  rejects_append (rejects_checked c check_145_137.out) (
  rejects_append (rejects_checked c check_145_138.out) (
  rejects_append (rejects_checked c check_145_139.out) (
  rejects_append (rejects_checked c check_145_140.out) (
  rejects_append (rejects_checked c check_145_141.out) (
  rejects_append (rejects_checked c check_145_142.out) (
  rejects_append (rejects_checked c check_145_143.out) (
  rejects_checked c check_145_144.out))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_109 : Holds (fourthRange 146 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_113 : Holds (fourthRange 146 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_116 : Holds (fourthRange 146 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_119 : Holds (fourthRange 146 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_121 : Holds (fourthRange 146 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_123 : Holds (fourthRange 146 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_125 : Holds (fourthRange 146 125 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_126 : Holds (fourthRange 146 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_127 : Holds (fourthRange 146 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_128 : Holds (fourthRange 146 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_129 : Holds (fourthRange 146 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_130 : Holds (fourthRange 146 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_131 : Holds (fourthRange 146 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_132 : Holds (fourthRange 146 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_133 : Holds (fourthRange 146 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_134 : Holds (fourthRange 146 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_135 : Holds (fourthRange 146 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_136 : Holds (fourthRange 146 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_137 : Holds (fourthRange 146 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_138 : Holds (fourthRange 146 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_139 : Holds (fourthRange 146 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_140 : Holds (fourthRange 146 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_141 : Holds (fourthRange 146 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_142 : Holds (fourthRange 146 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_143 : Holds (fourthRange 146 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_144 : Holds (fourthRange 146 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_146_145 : Holds (fourthRange 146 145 146 = false) := ⟨by decide +kernel⟩

theorem row_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 146 109 146 :=
  rejects_append (rejects_checked c check_146_109.out) (
  rejects_append (rejects_checked c check_146_113.out) (
  rejects_append (rejects_checked c check_146_116.out) (
  rejects_append (rejects_checked c check_146_119.out) (
  rejects_append (rejects_checked c check_146_121.out) (
  rejects_append (rejects_checked c check_146_123.out) (
  rejects_append (rejects_checked c check_146_125.out) (
  rejects_append (rejects_checked c check_146_126.out) (
  rejects_append (rejects_checked c check_146_127.out) (
  rejects_append (rejects_checked c check_146_128.out) (
  rejects_append (rejects_checked c check_146_129.out) (
  rejects_append (rejects_checked c check_146_130.out) (
  rejects_append (rejects_checked c check_146_131.out) (
  rejects_append (rejects_checked c check_146_132.out) (
  rejects_append (rejects_checked c check_146_133.out) (
  rejects_append (rejects_checked c check_146_134.out) (
  rejects_append (rejects_checked c check_146_135.out) (
  rejects_append (rejects_checked c check_146_136.out) (
  rejects_append (rejects_checked c check_146_137.out) (
  rejects_append (rejects_checked c check_146_138.out) (
  rejects_append (rejects_checked c check_146_139.out) (
  rejects_append (rejects_checked c check_146_140.out) (
  rejects_append (rejects_checked c check_146_141.out) (
  rejects_append (rejects_checked c check_146_142.out) (
  rejects_append (rejects_checked c check_146_143.out) (
  rejects_append (rejects_checked c check_146_144.out) (
  rejects_checked c check_146_145.out))))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_109 : Holds (fourthRange 147 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_113 : Holds (fourthRange 147 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_116 : Holds (fourthRange 147 116 119 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_119 : Holds (fourthRange 147 119 121 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_121 : Holds (fourthRange 147 121 123 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_123 : Holds (fourthRange 147 123 125 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_125 : Holds (fourthRange 147 125 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_127 : Holds (fourthRange 147 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_128 : Holds (fourthRange 147 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_129 : Holds (fourthRange 147 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_130 : Holds (fourthRange 147 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_131 : Holds (fourthRange 147 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_132 : Holds (fourthRange 147 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_133 : Holds (fourthRange 147 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_134 : Holds (fourthRange 147 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_135 : Holds (fourthRange 147 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_136 : Holds (fourthRange 147 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_137 : Holds (fourthRange 147 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_138 : Holds (fourthRange 147 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_139 : Holds (fourthRange 147 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_140 : Holds (fourthRange 147 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_141 : Holds (fourthRange 147 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_142 : Holds (fourthRange 147 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_143 : Holds (fourthRange 147 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_144 : Holds (fourthRange 147 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_145 : Holds (fourthRange 147 145 146 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_147_146 : Holds (fourthRange 147 146 147 = false) := ⟨by decide +kernel⟩

theorem row_147 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 147 109 147 :=
  rejects_append (rejects_checked c check_147_109.out) (
  rejects_append (rejects_checked c check_147_113.out) (
  rejects_append (rejects_checked c check_147_116.out) (
  rejects_append (rejects_checked c check_147_119.out) (
  rejects_append (rejects_checked c check_147_121.out) (
  rejects_append (rejects_checked c check_147_123.out) (
  rejects_append (rejects_checked c check_147_125.out) (
  rejects_append (rejects_checked c check_147_127.out) (
  rejects_append (rejects_checked c check_147_128.out) (
  rejects_append (rejects_checked c check_147_129.out) (
  rejects_append (rejects_checked c check_147_130.out) (
  rejects_append (rejects_checked c check_147_131.out) (
  rejects_append (rejects_checked c check_147_132.out) (
  rejects_append (rejects_checked c check_147_133.out) (
  rejects_append (rejects_checked c check_147_134.out) (
  rejects_append (rejects_checked c check_147_135.out) (
  rejects_append (rejects_checked c check_147_136.out) (
  rejects_append (rejects_checked c check_147_137.out) (
  rejects_append (rejects_checked c check_147_138.out) (
  rejects_append (rejects_checked c check_147_139.out) (
  rejects_append (rejects_checked c check_147_140.out) (
  rejects_append (rejects_checked c check_147_141.out) (
  rejects_append (rejects_checked c check_147_142.out) (
  rejects_append (rejects_checked c check_147_143.out) (
  rejects_append (rejects_checked c check_147_144.out) (
  rejects_append (rejects_checked c check_147_145.out) (
  rejects_checked c check_147_146.out))))))))))))))))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_109 : Holds (fourthRange 148 109 113 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_113 : Holds (fourthRange 148 113 116 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_116 : Holds (fourthRange 148 116 118 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_118 : Holds (fourthRange 148 118 120 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_120 : Holds (fourthRange 148 120 122 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_122 : Holds (fourthRange 148 122 124 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_124 : Holds (fourthRange 148 124 126 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_126 : Holds (fourthRange 148 126 127 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_127 : Holds (fourthRange 148 127 128 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_128 : Holds (fourthRange 148 128 129 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_129 : Holds (fourthRange 148 129 130 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_130 : Holds (fourthRange 148 130 131 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_131 : Holds (fourthRange 148 131 132 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_132 : Holds (fourthRange 148 132 133 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_133 : Holds (fourthRange 148 133 134 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_134 : Holds (fourthRange 148 134 135 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_135 : Holds (fourthRange 148 135 136 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_136 : Holds (fourthRange 148 136 137 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_137 : Holds (fourthRange 148 137 138 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_138 : Holds (fourthRange 148 138 139 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_139 : Holds (fourthRange 148 139 140 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_140 : Holds (fourthRange 148 140 141 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_141 : Holds (fourthRange 148 141 142 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_142 : Holds (fourthRange 148 142 143 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_143 : Holds (fourthRange 148 143 144 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_144 : Holds (fourthRange 148 144 145 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_145 : Holds (fourthRange 148 145 146 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_146 : Holds (fourthRange 148 146 147 = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def check_148_147 : Holds (fourthRange 148 147 148 = false) := ⟨by decide +kernel⟩

theorem row_148 {A : Finset ℕ} (c : Ctx A 158 cb) : Rejects A 148 109 148 :=
  rejects_append (rejects_checked c check_148_109.out) (
  rejects_append (rejects_checked c check_148_113.out) (
  rejects_append (rejects_checked c check_148_116.out) (
  rejects_append (rejects_checked c check_148_118.out) (
  rejects_append (rejects_checked c check_148_120.out) (
  rejects_append (rejects_checked c check_148_122.out) (
  rejects_append (rejects_checked c check_148_124.out) (
  rejects_append (rejects_checked c check_148_126.out) (
  rejects_append (rejects_checked c check_148_127.out) (
  rejects_append (rejects_checked c check_148_128.out) (
  rejects_append (rejects_checked c check_148_129.out) (
  rejects_append (rejects_checked c check_148_130.out) (
  rejects_append (rejects_checked c check_148_131.out) (
  rejects_append (rejects_checked c check_148_132.out) (
  rejects_append (rejects_checked c check_148_133.out) (
  rejects_append (rejects_checked c check_148_134.out) (
  rejects_append (rejects_checked c check_148_135.out) (
  rejects_append (rejects_checked c check_148_136.out) (
  rejects_append (rejects_checked c check_148_137.out) (
  rejects_append (rejects_checked c check_148_138.out) (
  rejects_append (rejects_checked c check_148_139.out) (
  rejects_append (rejects_checked c check_148_140.out) (
  rejects_append (rejects_checked c check_148_141.out) (
  rejects_append (rejects_checked c check_148_142.out) (
  rejects_append (rejects_checked c check_148_143.out) (
  rejects_append (rejects_checked c check_148_144.out) (
  rejects_append (rejects_checked c check_148_145.out) (
  rejects_append (rejects_checked c check_148_146.out) (
  rejects_checked c check_148_147.out))))))))))))))))))))))))))))

end OMA.SumDistinct9.N158

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  apply OMA.SumDistinct9.N158.fromRows
  intro A c a hlo hhi
  interval_cases a
  · exact OMA.SumDistinct9.N158.row_131 c
  · exact OMA.SumDistinct9.N158.row_132 c
  · exact OMA.SumDistinct9.N158.row_133 c
  · exact OMA.SumDistinct9.N158.row_134 c
  · exact OMA.SumDistinct9.N158.row_135 c
  · exact OMA.SumDistinct9.N158.row_136 c
  · exact OMA.SumDistinct9.N158.row_137 c
  · exact OMA.SumDistinct9.N158.row_138 c
  · exact OMA.SumDistinct9.N158.row_139 c
  · exact OMA.SumDistinct9.N158.row_140 c
  · exact OMA.SumDistinct9.N158.row_141 c
  · exact OMA.SumDistinct9.N158.row_142 c
  · exact OMA.SumDistinct9.N158.row_143 c
  · exact OMA.SumDistinct9.N158.row_144 c
  · exact OMA.SumDistinct9.N158.row_145 c
  · exact OMA.SumDistinct9.N158.row_146 c
  · exact OMA.SumDistinct9.N158.row_147 c
  · exact OMA.SumDistinct9.N158.row_148 c
