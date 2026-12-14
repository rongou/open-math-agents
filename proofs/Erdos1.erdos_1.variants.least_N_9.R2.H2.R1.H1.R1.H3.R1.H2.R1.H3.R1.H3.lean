import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! Proof of Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3:
nine-element sum-distinct candidates of exact maximum 154, second-largest 151,
and third-largest in [144, 146] have a subset-sum collision.

Reuse: generic rank/envelope/free-mask machinery adapted from upstream PR #75236
and sibling proofs, combined with the gap-aware top-step Bellman bound bellGap. -/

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
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max (i - j - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2 ^ n) (m / 2 + 1 - (m - 2 ^ n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

/-- Gap-aware lower bound on the maximum of an r-element subset B of A.erase N (1 ≤ r ≤ 7)
when all elements of A.erase N are at most W ≤ N. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N W : ℕ}
    (hWN : W ≤ N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - W) (cut r) W (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N) (hNA : N ∈ A)
    (hW : ∀ y ∈ A.erase N, y ≤ W)
    (hc : A.card = 9) (hB : B ⊆ A) (hNB : N ∉ B) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hm : cut r ≤ 512 := hcut r hr h7
  let U := A.erase N
  have hBU : B ⊆ U := fun x hx => mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hAeq : insert N U = A := insert_erase hNA
  have hU_sd : Erdos1.IsSumDistinctSet U W := by
    refine ⟨fun y hy => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (mem_of_mem_erase hy))).1, hW y hy⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    have hSA : S ∈ A.powerset := mem_powerset.mpr ((mem_powerset.mp hS).trans (erase_subset _ _))
    have hTA : T ∈ A.powerset := mem_powerset.mpr ((mem_powerset.mp hT).trans (erase_subset _ _))
    have hEq := @h.2 ⟨S, hSA⟩ ⟨T, hTA⟩ heq
    exact Subtype.mk.inj hEq
  let P' := U \ B
  have hPB : P' ∪ B = U := sdiff_union_of_subset hBU
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hBU, hUcard]
  let w := B.max' hne
  have hwW : w ≤ W := hW w (hBU (max'_mem B hne))
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let i := rank U t
  let j := rank U (t - N)
  have ht' : i + j = cut r := by
    rw [← hAeq, rank_insert hNU] at ht
    exact ht
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 2 ^ 8 := by rw [← hUcard]; exact rank_le U t
  have hwin := window h t W
  rw [← hAeq, rank_insert hNU, rank_insert hNU] at hwin
  change rank U (t + W) + rank U (t + W - N) ≤ i + j + W at hwin
  have h0 := growth U W hW (by omega) t
  have h1 := growth U W hW (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift (z : ℕ) : t - (N : ℤ) + (z : ℤ) = t + (z : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  change expand 8 i ≤ rank U (t + W) at h0
  change expand 8 j ≤ rank U (t + W - N) at h1
  have g0 := rank_mono U (show t ≤ t + W by omega)
  have g1 := rank_mono U (show t - N ≤ t + W - N by omega)
  change i ≤ rank U (t + W) at g0
  change j ≤ rank U (t + W - N) at g1
  have hw_gap := window hU_sd (t + W - N) (N - W)
  have hgap_eq : t + (W : ℤ) - (N : ℤ) + ((N - W : ℕ) : ℤ) = t := by omega
  rw [hgap_eq] at hw_gap
  change i ≤ rank U (t + W - N) + (N - W) at hw_gap
  let d := rank U (t + W) - i
  let L := expand 8 i - i
  let K := max (i - j - (N - W)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; omega
  have hdhi : d + K ≤ W := by dsimp [d, K]; omega
  have e0 := envelope_sound P' B disjoint_sdiff_self_left r w W rfl (by omega)
    (fun x hx => le_max' B x hx) hwW (fun x hx => hW x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + W) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B disjoint_sdiff_self_left r w W rfl (by omega)
    (fun x hx => le_max' B x hx) hwW (fun x hx => hW x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (W - d)
    (by rw [hPB, eqShift]; change rank U (t + W - N) ≤ j + (W - d); dsimp [d]; omega)
  rw [hPB, hp] at e0 e1
  rw [eqShift] at e1
  change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
  change envelope r (8 - r) j (W - d) + j ≤ rank U (t + w - N) at e1
  have hbg : bellGap 8 (N - W) (cut r) W (envelope r (8 - r)) + (i + j) ≤
      rank U (t + w) + rank U (t + w - N) := by
    rw [← ht']
    unfold bellGap
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ W then minFrom _ L (W - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    omega
  have hwinw := window h t w
  rw [← hAeq, rank_insert hNU, rank_insert hNU] at hwinw
  change rank U (t + w) + rank U (t + w - N) ≤ i + j + w at hwinw
  have hmono : bellGap 8 (N - W) (cut r) W (certified st r (8 - r)) ≤
      bellGap 8 (N - W) (cut r) W (envelope r (8 - r)) :=
    bellGap_mono 8 (N - W) (cut r) W fun m' b' =>
      certified_le st r (8 - r) m' b' (by omega) (hv r hr h7)
  have hb := (hcert r hr h7).trans hmono
  change bound r ≤ w
  omega


/-- Slice driver for exact maximum 154, second-largest 151, third-largest c (144 ≤ c ≤ 146). -/
theorem slice_154_151_c {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb : ℕ → ℕ} {cval : ℕ}
    (hc1 : 144 ≤ cval) (hc2 : cval ≤ 146)
    (hcb8 : cb 8 = 151)
    (hcb_le : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ 154)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → cb r ≤ bellGap 8 3 (cut r) 151 (certified st r (8 - r)))
    (hrej : ∀ A : Finset ℕ, Ctx A 154 cb →
      ¬ St A 6 cval (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 cval)))
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 154) (h154 : 154 ∈ A) (h151 : 151 ∈ A)
    (hcA : cval ∈ A)
    (hsec : ∀ x ∈ A, 151 < x → x = 154)
    (hmaxc : ∀ x ∈ A, cval < x → x = 154 ∨ x = 151)
    (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A 154 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, Finset.mem_powerset.mp hS, T, Finset.mem_powerset.mp hT, hne, heq⟩
  have hmax151 : ∀ y ∈ A.erase 154, y ≤ 151 := by
    intro y hy
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hne : y ≠ 154 := (mem_erase.mp hy).1
    by_contra! hgt
    exact hne (hsec y hyA hgt)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      cb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases h154B : 154 ∈ B
    · exact (hcb_le B.card (card_pos.mpr hne) hB8).trans (le_max' B 154 h154B)
    · by_cases h8 : B.card = 8
      · have hBU : B ⊆ A.erase 154 := fun x hx => mem_erase.mpr ⟨fun e => h154B (e ▸ hx), hB hx⟩
        have hUcard : (A.erase 154).card = 8 := by rw [card_erase_of_mem h154, hcard]
        have hBeq : B = A.erase 154 := eq_of_subset_of_card_le hBU (by omega)
        have h151B : 151 ∈ B := hBeq ▸ mem_erase.mpr ⟨by omega, h151⟩
        rw [h8, hcb8]
        exact le_max' B 151 h151B
      · exact bound_on_subset_gap (by decide : 151 ≤ 154) hcut hv hcert hsd h154 hmax151 hcard hB h154B hne (by omega)
  have ctx : Ctx A 154 cb := ⟨hsd, hcard, by decide, hbound⟩
  let C := ((A.erase 154).erase 151).erase cval
  have h151_er : 151 ∈ A.erase 154 := mem_erase.mpr ⟨by omega, h151⟩
  have hc_er : cval ∈ (A.erase 154).erase 151 := mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, hcA⟩⟩
  have hCcard : C.card = 6 := by
    change (((A.erase 154).erase 151).erase cval).card = 6
    rw [card_erase_of_mem hc_er, card_erase_of_mem h151_er, card_erase_of_mem h154, hcard]
  have hCA : C ⊆ A := ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
  let P : Finset ℕ := insert cval (insert 151 {154})
  have hPA : P ⊆ A := insert_subset_iff.mpr ⟨hcA, insert_subset_iff.mpr ⟨h151, singleton_subset_iff.mpr h154⟩⟩
  have h151_not : (151 : ℕ) ∉ ({154} : Finset ℕ) := by decide
  have hc_not : cval ∉ insert (151 : ℕ) ({154} : Finset ℕ) := by
    intro hx
    rcases mem_insert.mp hx with h | h
    · omega
    · have := mem_singleton.mp h; omega
  have hF : FreeSound P (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 cval)) :=
    free_insert (free_insert (free_insert free_empty (notMem_empty _)) h151_not) hc_not
  have hst : St A 6 cval (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 cval)) := by
    refine ⟨C, P, hCcard, hCA, hPA, ?_, hF, ?_⟩
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · rcases mem_insert.mp hp with e | hp
        · exact (mem_erase.mp (mem_of_mem_erase hx)).1 e
        · exact (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hx))).1 (mem_singleton.mp hp)
    · intro x hx
      have hxc : x ≠ cval := (mem_erase.mp hx).1
      have hx151 : x ≠ 151 := (mem_erase.mp (mem_of_mem_erase hx)).1
      have hx154 : x ≠ 154 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hx))).1
      have hxA : x ∈ A := hCA hx
      by_contra! hge
      have hgt : cval < x := by omega
      rcases hmaxc x hxA hgt with rfl | rfl <;> contradiction
  exact hrej A ctx hst

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,162,0x101010101010101010101010c0100000000000000004040808080808080808082c080000000000000001020202020202020202020b03000000000000000000000000000000000000c040c0000000000010101010101010101010101010d04000000808080808080808080808080808080840120202020202020202020202020202020202021303)
  | 2,2 => (1,16,162,0x101010101010101010901000000000000000000404080808080808080828080000000000000001010202020202020202020b03000000000000000000000000000000000000000000000000000000101010101010101010101040c0400000000000000004040808080808080808082c140000000000000001010202020202020202030b060000000000000000000000000000000000c1008180000000000000001010101010101010101040b070000000000000000008080808080808080810281c0000000000010102020202020202020202050d06000000000000000000000000000000000000c041c0000000000010101010101010101010101010d070000008080808080808080808080808080808401a0202020202020202020202020202020202021304)
  | 2,3 => (1,32,162,0x101010101010107010000000000000000000000808080808080808200800000000000000000000020202020202020208030000000000000000000000000000000000000000000000000000000000000000101010101010107050000000000000000000000808080808080814201400000000000000000000020202020202020308060000000000000000000000000000000000010041c00000000000000000000000101010101010407080000000000000000000000808080808080818202000000000000000000000020202020202030608090000000000000000000000000000000000c1008280000000000000000010101010101010104060a0a0000000000000000004080808080808080810282c0000000000000101010202020202020202020c0b000000000000000000000000000000000182408280000000000000001010101010101010104070b0b000000000000000000004080808080808081424300000000000000000010202020202020303030a0c00000000000000000000000000000000c0c100c34000000000000000000010100010101010405090d00000000000000008040008080808080814182c300000000000000002000000020202020203060b0d00000000000000000000000000000000c0c180c340000000000000000010101010101010404060a0c000000000000000080808080808081010101c2c280000000000000002020202020202020202050b0b000000000000000000000000000000000000c042c0000000000010101010101000101010101010d0a000000808040000000000080800000004080840220000000000000000000000000002020202021305)
  | 2,4 => (1,58,105,0x202020600000000000000000000020083800000000000000040404141020000000000000040404040a0a120000000000020202020203060a0000000000000000000204010500000000404040404041020202c000000040404040404040c10180000000002020202020306070d0000000000000000018204018680000000404040404041018203800000000000204040404080c1e0000000000020202020202060f000000000000000000000000000000000000004040404041c184000000004040404040a161c101e000000020202020203090c08100000000000000000020385018880000000000000404101420144800000000000404040a0a0c0c24000000000000020303030705130000000000000001818203820a000000000000404041014241850000000000000000004040c062a000000000000000202060904150000000000000002038406020a00000000404040410142030205400000000040404040a0a120e2c000000020202030303070c08160000000000000181820385028b80000000404040410101c20205c000404040404040a0c1418142c000002020002020305080a09170000000000000181830304028bc0000000000041010181818305800000004040808080e1a2010280000000002020202050b0e07150000000000000000000304810b00000000000040404101c2818580000000000000404040a0e0a2e000000000000000000030602170000000000000000820202020b00000000000000000000808085c0000000000000000000002022e000000000000000000010502160000000000000000820384020a000000000000000001014200c540000000000000004080a10082a000000000002020205050806140000000000018181830303830900404040404040c101818242c3c000000000000000208080e082000000000000000000202050310000000000000000000000080878000000000000000000040408340000000000000000000204041400000000000000000202010307)
  | 2,5 => (9,89,75,0x16023c0000000001424380c7800000001028486020f800020203070a0b061f000080e101620280c3c40410141c204050207d010102828306888410002030303070b0f072100606080e161e280e424040410102030482088000001010305078291800000006090a0e04230000000000e101806480000000141c2c4010900000000487080a02118000000000c0e12032400000000012141c064a0000000002030380c9400000000030506019300000000508080a042600000000c101010084a0000000001818180c98000000020202038213000020202050e1406250000018242a363c0a46404041c344c6470209001010285870a0b83928000000000c1215032600000000a141c26084c0000000002030440c9c000000000203860194000000001050a0d0428000000000040c120652000000000101c200ca40000000001048501940000000000000030129000000000000002025400000000000000804a8000000000000000000000000000000002012b00000000000060e045400000000000041c08ac000000000002850115800000003090d10042a0060e10181e20280e500041420303440501ca40102028486068883952020206090a0e14082a00000080e1018220a5600410141c2828381cad0282840405878a0415000030606060a0e062b0000808080e121a0c5600000001c1c1c2410a8000001038486888294000000006070a0e04290000000000c121a065200000001c1c1c2410a00000010384860602936070a0a0d10161908230000c10161c282e0c48000081818243c48189400020203850789831280000000005070703260000000000000000000000000000000410089400000000000001009300000000000000101260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004048400000000018384818f000000000010406031f00000000000060c043e0000000001018280c7800000000818203820f0000000000000010120)
  | 2,6 => (50,132,84,0x1a01490000000000014181b0349000000d1213171a1b0648b0f1317181b1f2121094600d101417181c2121084700c0d1114151a212108480000b0f1213191e21074900a0e1012161c202108490080c0f1014191e21084a00000000011121a1e044b00000000000001b1f024b00000000000000000000000000000000000000000000000000000002121024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002121024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001414024b00000000000000000000000000000000000000000000000000000001417024b000000000151b2121044901016192121212121084600e1417202121212108470000f121e21212121074800000000000030f120349000000000010a0d13044900000000000080b11034a0000000000000060c024b00000000000000a0d024b00000000000000000000000000000000000000000000000000000000d0d024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206024b00000000003070f10044900003080d11121519074600001050b0f11131707470000003080e0f1216064800000070c0d10141506480000005090a0d111406490000206090a0e121607490000006070a0e0f14064a0000000000006090d034c00000000000000007014e)
  | 3,1 => (1,16,226,0x1010101010101010101010b01000000000000000000000000000000008080808080808080808082c0800000000000000000000000000000003030303030303030303030b0300000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c2c1000000000000000000000000000000004040404040404040404040b04000000000000000000000000000000010101010101010101010142c1400000000000000000000000000000000030303030303030303050a0600000000000000000000000000000000000000000000000001018081800000000000000000000000000010101010101010101010101050d07000000000000000000000000404080808080808080808080808183c1c000000000000000002020202030303030303030303030303060612060000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c4c1c0000000000040404040404040404040404040404040404040404150700000101010101010101010101010101010101010101010101010601b03030303030303030303030303030303030303030303030303031b04)
  | 3,2 => (1,32,226,0x10101010101060100000000000000000000000000000000000000000080808080808180800000000000000000000000000000000000000000303030303030603000000000000000000000000000000000000000000c0c0c0c0c0c18100000000000000000000000000000000000000004040404040404070500000000000000000000000000000000000101010101010101014241400000000000000000000000000000000030303030303030303060a0600000000000000000000000000000000000000000000000000018041c00000000000000000000000000000001010101010101010101050b08000000000000000000000000000000008080808080808080808202c2000000000000000000000000000000003030303030303030303070b090000000000000000000000000000000000c0c0c0c0c0c0c0c1010282800000000000000000000000000000004040404040404040405090b0a000000000000000000000000000000010101010101010101414182c2c00000000000000000000000000000003030303030303050606090b0b00000000000000000000000000000000000000000101818182828182800000000000000000000000000000001010101010105070707070b0b000000000000000000000000000000000080808080808181c1c20283000000000000000000000000000000000020303030303060608090a0c000000000000000000000000000000000080c0c0c0c0c0c0c1c24283400000000000000000000000000000000040404040404040407090a0d00000000000000000000000000000101010101010101010102028303000000000000000000000000000000103030303030303030305090c0d000000000000000000000000000000000000000000000001010200c3400000000000000000000000101010101010101010101010505090f0c0000000000000000004040804080808080808080808081818242448280000000000000000020202020100030303030303030303030606120b0000000000000000c0c0c0800000c0c0c0c0c0c0c0c0c0c0c0c0c4c2c0000000000040403010000010404040404030303030304040404150a000001010080000000010101010100c0c0c0c0c0c101010101010602300000000000303030303000000000000030303030303030303031b05)
  | 3,3 => (2,61,129,0xc04100000000000000000000000000808040a00000000000000000000000404040306000000000000000000018181818302830000000000000000000000000001c041c000000000000000002020202020e0c100000000000000000020202020206060900000000000000000181818181818305000000000000000000c0c0c0c102818280000000000000000080808080a120c160000000000000000040404040506060c0000000000000000018181818303830680000000000000000000000181c300c3400000000000000000002020a10120a1c0000000000000000000202020809050f00000000000000000000018384860207800000000000000000000101024241040000000000000000000080a12141c0a20000000000000000005060a0b0e0f060f00000000000000000303048585860308000000000000000000018182828341444000000000000000000080e0e0e1a0a240000000000000002060707080c0f071200000000000001818183030404878409800000000000c0c0c0c0c0c1c2434245000000008080808080808080e121e1628000000040404040404040404040a0b150000000181818181818181818486858a800000000000000000000182830481050000000020202020202020a0e1622162a000000000202020202020206060c0a160000000000018181818181818487848b000000000000c0c0c0c1010102030245c000000000008080808080a0a1212122e0000000404040505050506060e120b160000000181818282830303038587858b80000000000101018181c1c202c30245c00000000020a0a0e0e1010121e24142c0000000206060808090c0f0f13130b140000000001818303040486060808050a8000000000c0c0c0c1c202024343428580000000000000808081012141414102c0000000000000001040507080a0b07170000000000000000820303848586038b80000000000001018181828283034205800000000000000080e0e0e0e161a0e2e0000000000000104060707070b0d08170000000000018182020304040586848b0000000080c0c0c1c1c20202030382c500000000002080808080e0e0e121a142a000000000204040404040406080c0a150000000181018181818181838385858a000000000000000001010102020301848000000000202020a0a0a12121616141e00000000010202020202060303030a100000000001018101818000000001050800000000000000000000000040c0c0c6206000000000000000000000002081e1a0000000000000000000003030404040a)
  | 3,4 => (12,99,99,0x48045800000000000000000609810b8000000000000000a0d13031800000000000000e0e1a2408320000000001c1c20303c5818640000000003030404878b030d000000000030307090d14061b0000000000808080e12200c38000000000101010102c58187000000000000181818508828e800000000000000000710021e0000000000000020e1a26083c000000000000008183040107c00000000000181848687828f80000000004080a0e161c061e0000000000a0a12122a360c3e00000000014181818405818800000000003030303868983108000000000707080c12180621000000000000e10121e2a0a44000000000001820243848148c0000000000000505870782118000000000000000a0b0c0324000000000000012181a2a0848000000000003034486478148c00000000000586878b0d829200000000000080b0f121705250000000000000001e282a064a00000000000000000004804980000000000000000000c0093000000000000000151b1e0325000000000000000000036024c0000000000000000000600498000000000000000a8e90819280000000002191d1e21220623000000000002c34363c3e0a48000000000004058606c70149400000000000003880c0c8213000000000000608141516052600000000000000c20282e084e00000000000000824405810a000000000000003070a8c02140000000000000040b12170429000000000000014222632085200000000014384854647018a0000000000084870a0b0e031480000000000060d13161a052a0000000000c1420282c380c54000000000102c3840445c18ac00000004858587080a0c0395806060a0a0b0d1114161c0a2a80e0e0e0e1418181e222e16570181c1c1c2c2c303030482cac02030404058585878a8c85154070808080c0e14181a200b280080e0e0e121a262a323e145201010101018203848506828a800000181818486878a8e841500000000000060a0c1218052b000000000080e121a1a260c5600000081818282838506820a80000000001838383868983158000000000404040a1014062b00000080a0a121a1a2222105401418182828383848687828a00203030383850585898b8514c060707070708081014170b29000081010121a2022282812500000000000000000c24300c980000000183048487080903918000000000303060a0a0f0624000000000000006080e14084a000000000000004081c3410940000000000000000838501930000000000000000407070326000000000000002080e10084a0000000000000000408140c9800000000000000000102811300000000000000002080b032500000000000060c141a220a4600000000000000c1824341090000000000000018305878212000000000000508080a0c0523000000404060a10181e2010420000000000810202c281c18840000000000000083030282118000000000000000003030225)
  | 3,5 => (61,149,61,0x14159901a080008894acc811080363e4a52600a875171d22252c0644a8c8e90139903220060687c98b4151402a323846540a8c0001a20252c0446000000d909401a3800060707c98111c03034404e640a8c013151b222d054700808080b9102a400000054708c0d20000000000400292000000000250149000000f131601a400000000009c052400000000050029200000232729034801214171b1b02a300848ca4d4d8151c0383c4c606c0a9000000232b3103490000013171b01a480000084a4cc0d2800000004450049600000192329034b000000a0f1201a60000005c749c0d30028344058640a96011171d252b054c0080b0e111402a6800000008ca409340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26049200e141a20260546005888c8f9282a38010285870881520000001e323e06920000012182203490000006898e81a5000000003850092c00000061a2a069600000000810024c0000002858981a6000018406068112c000021a262a089800000080e12034d0000006878981a680000000003805380000000001e029c000000a1018034d0000000000880a7000000000058053800000263442069a0141f262626054b0048a0d909182a600103c5870781534000202e343c089a000000e151b034e00005088b0e022700304c6874841534012202e383c0a9c40f16191d21064e5088a0c8f908327001834445c6c15400000816222808a400000040b0e0354)
  | 4,1 => (1,32,187,0x40404040404040420040000000000000000000000000101010101010101010481000000000000000000000000003030303030303030309030000000000000000000000000000808080808080808100800000000000000000000000000010101010101010102014000000000000000000000000028282828282828282848280000000000000000000000000305060606060606060906000000000000000000000000000060c0c0c0c0c0c0e100e000000000000000000000000000101c1c1c1c1c1c1c202000000000000000000000000003838383838383840404840000000000000000000000000060606060606060809090900000000000000000000000080e0e0e0e0e0e0e0e121414000000000000000000010141c1c1c1c1c1c1c202028302800000000000000000000028303030303030304048485858000000000000000000000404040404040407090a0a0b0b00000000000000000000000000000000a10141414140c1400000000000000000000004040404040418242c2c2c2c2c000000000000000000000000010101010103850585848600000000000000000000000030303030303080a0a0c0a0c0000000000000000000000000080808080808101016121a0000000000000000000000010101010101010102430283400000000000000000002828282828282828285060606060000000000000000000030506060606060606060a0a0c0d000000000000000000000000c0c0c0c0c0c0c0c0c16141a0000000000000000000001c18181c181c1c1c1c2c2c2c30000000000000018383038383838383838383850505078500000000000000506060606060606060606060606060f0b00000000000000a0e0e0e0c0e0c0c0e0e0e0e0e0e0e1e16000000000001c1c1c1c181414181818181c1c1c1c1c4028000003030303028182818181820303020303030303098440404030000000000000404000101010404040404041605)
  | 4,2 => (1,59,131,0x280830000000000000000000000006060603060000000000000000000000c0c0c0e080e00000000000000000001c1c1c1c2014200000000000000000038383838384030480000000000000006060606060609070a000000000000e0e0e0e0e0e0e12141214000000000001c1c1c1c1c1c1c202c242c000000000000000303030303048583860000000000000000004040404090a060d0000000000000000000000010161a061a00000000000000000040404182c3018380000000000000000010101010506830780000000000000003030303080d0e070f0000000000000000008080808181c0c20000000000000000101014142838381c40000000000002828283030707878784878000000000003050606070c0f101009100000000000000000e0e0e101c20200e2200000000000000000202020303c3c1848000000000000000404040406868903890000000000000000009090909091106130000000000000000014141414141e0c28000000000000000282828282c2c4c1c500000000000000000000085858608828a800000000000000000b0b0c0c0d1306150000000000014141418181a2228281228000000000002c2c2c2c343434484824540000000000050585860606868707048b000000000000a0a0c0c0c0c0e0f140916000000000001010161a1a1a1a1e20122e00000000010102430343434384050285c000002028285060606070708098a860b00000000506060a0a0d0d0d0f0f110b170000000000c0a0c161a1a1c1c2026142e0000000141800002c30383c3c50502c5802000000000505050788080a0a0a070a000000000000606060b0e10101010091500000000000000e0e0e181e222222102c000000000000000202034404444481c580000000000000001038487080809038b8000000000000000509090e0e0e12071700000000000020c0c141414222226122c000000000000008081c240c182040205c0000000000000081818182020406040b80000000000000000000204090b110516000000000000002080a121620242410280000000000000081010142430404020540000000000010102028285050607048a8000000000003030506060a0a0a0f09140000000060a0c0c0c0c0c16161e1e1624c101818181c1c1c1c282c2c3838383c3c02828282830383838283838505050708500040506060000020206060606060f1060002000000000000060e0e0e04041e1e00000000000000c0c000000000004203400000000000000000000000000820105000000000000000000000020204020407)
  | 4,3 => (8,89,85,0x15011e000000000000a0a8d818f0000000000484c5464107c00000122226282a3a0c3ea0a0f1313151b1d1e091e5058589898a0b8d8e048f800030444850545c601c80000001a26262a2c320c420000d11131417191f0721000000689090b8c0d831100000034383858606c188c000181c1e282c323e0e460000000001015181b0424000000000000b8d0e8192000000000054648088108c0000000002230383c084800000000000001b1d022500000000000000e0f8112800000000000005c6c089800000000000003642044c000000000171c21220425000000000098c0e8f02130000000000506078881098000002828323c44440c4b315151a1a1e23232309231828a8b0b0f0f8f8f8492000044585c707c80801c94000002e2e303c40400c4c0001116181c1f1f220726000000a0c0c0e8e91031380000040545464647818a00001e22222c30343e0e500000000000212121604290000000000001048a019480000000002028407c10a0000000000080c1c22085200000000000000a0d022a000000000000005878115000000000000001c3408ac0000000000000162204560000000000b0e131b042a0000000000386898e021580000000003450687c10ac000001c202c3a3e4a0c54a0e16191d1f2326260928405090b0b8e8f92120494800048484c647478801caa02424262e32343c40125501012121317171a1c092b008888989898b8c0c0415c448484c4c5050788c24aa024242424282a343e125600713131315161a1b082b000098a0a0b0b8f9103950000005c686c78889018a00000000282a343a400a52000001213151a1a1c06290000000098b0c0f1082940000005c686c748888189a82a303a3c3c444444124721314191a1a1e1e1e0924000080a8b0b0d0d0d03928000304450585858581c94000000000262e2e2e084c00000000005080c0c04260000000020204060702928000000000001020200c9800000000000000008024c00000000000000002012500000000000000183011180000000000000000804900000000000000000000000000000000000000201230000000000002030381908000000814243c405018780000000020e161c200a3e000000003070a0e12051f00000018305050708030f000008101828302c241c740000000020408100e0a3e000000000000002010221)
  | 4,4 => (49,131,86,0xf0052400000000034383b43044800b0c8d0e4ed050d10211a6282e3233393d414209470000b0b8bcd4ecf0f81d20000002b2c3337383c064900009ca0bcd0d4e0f01d2400000282c30313538064a00000098a0b0bcc4d0192c0002427282b2d2f30074b000000000000a4acb00d3000000000000000037014c000000000000000108052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0053000000000000000044014b0000000000010111100d24000373c3c404545450746000000e0e0f1050504191c000003434383d3d3d0648000000bcc0d0e4e4e41924000001d1d1d22262706490000006464647888881928000001515151a1e1e064b00004444445868687c1d2c00000000000121216034c00000000000000004805300000000000000001a014b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014014c00000000000000007c052c000000000002a2b2d03490000989ca4acb8bcc81d18000002225272a2e30064700000078849498a8b819200001a1e2122272e2f074800000068787c8ca8ac1924000181a1b2127282a0749505464748c90a0b8c0252001213151b1d22242a084a00000000004c6c788811300000000000000001a014e)
  | 5,1 => (1,61,193,0x200820000000000000000000000000000000000000000014140814000000000000000000000000000000000000000a0a0a060c0000000000000000000000000000000000060606060605060000000000000000000000000000000003838383838383038000000000000000000000000000000202020202020201c20000000000000000000000000000000101010101010120e1200000000000000000000000000000000090909090909060a000000000000000000000000000000050505050505050385000000000000000000000000000000028282828282c2c1c2c000000000000000000000000000000001616161616180c18000000000000000000000000000000000b0b0b0b0c0c060d00000000000000000000000000000005050505060686838680000000000000000000000000000002c2c2c2c2c34381c380000000000000000000000000000000018181818181c0c1e0000000000000000000000000000000c0c0c0d0d0d0f070f0000000000000000000000000000000000068687070702880000000000000000000000000000000000038383c3c3c14400000000000000000000000000000001c1e1e1e1e1e1e0e1e000000000000000000000000000000000f101010101006100000000000000000000000000000000007080888888883088000000000000000000000000000000003c3c444444441848000000000000000000000000000000041c20242424240e240000000000000000000000000000000e101111121213071300000000000000000000000000000000070888888889830a0000000000000000000000000000000344048484848501c500000000000000000000000000000001c1c22242426260e2a000000000000000000000000000c0e0f0f111113141409150000000000000000000000050687878787890a0a0a0a058a000000000000000000000041c2c38404040404c545454305400000000000000000000000410181e20202222282a2a162c000000000000000000000303090d0f0f1112121414160c160000000000000000000000000005068688090909090a848b800000000000000000000000000002838444c4c4c4c58205c00000000000000000000000000161e24262628282c2c122c00000000000000000000000000060c1012121414141409170000000000000000000000000000068808098a8a8a8a840b80000000000000000000000000034344450545454545424580000000000000000000010101c2428282828282828281828000000000000000000000009090f12121515151515150b1500000000000000000000000505038606098a8a8a8a8a858b000000000000000000000280000001020203050505058305800000000000000000000000000000000080e181a242a0c2e000000000000000000000000000000000507070c13160617000000000000000000000000000001828284080a0b0b040b0000000000000000000000000000000000c1c2c345050185c000000000000000000000000000000000a121622222a0c2e0000000000000000000000000000030a0c0c0c1215150816000000000000000000000000048606868689090a0a0a050a00000000000000000000000001c1c3434343434444444285400000000000000000000000a0e0e1418181818181824162a000000000000000000000005090b0d0c0d0d0d0d12120b1400000000000000000083858605860686868686888888870900000000000142828242404303030303030303c3c3c3c443c000000000002101002000000141014141414141414142220000000000006020000000000000003070b0b0a0908081110000000008000000000000000000004848480000000818987c000000000000000000000000100000000000000404105c34000000000000000000000000000000000000040810100814000000000000000000000000000000000001030303030509)
  | 5,2 => (9,95,109,0x3202320000000000000000000171a021a000000000000000000c0c0d018d80000000000000005860606410700000000000028282e2e34380c380000000000d141515151a1b071d00000000000090a8b0b0c8e030f00000000003c5058585c70741c7800000000000002a2a30363a0a3e00000000000001318191d1d051f000000000080b8d0e8f0f0f038f00000000000054686c787c7c187c000000000002432363a3e3e0c40000000000000d171b1b1e1e062100000000000000d8e0e0e1082908000000000000000707474801088000000000000000363a3a3c08460000000000000001c1c1f2204230000000000000000d0d0f900212000000000000005c5c7880881490000000000002438404046460c460000000000013191e2021210624000000000000a0a0f0f90910312800000000050546c8080888c1c940000000000000003c404246084c000000000000000001f2123032600000000000000010111112021280000000000000008484848c109800000000000000000124444064c0000000000000000912232304250000000000488099191919183918000000000002850909090901890000000000001624262a48480c4a000000000000910111418230626000000000000005090b109302930000000000000000304c5894109c00000000000000014222e4608500000000000000000e1520270428000000000000000060a0c8d0214800000000000002c485c607814a4000000000001c2c303e4c500c50000000000000d16191a2626062900000000000068b8c0c919183150000000000385458787878a01ca800000000000001e3c3c3e4a0a5600000000000000f181f2028052b000000000078b0c90129394839500000000000040687880909818ac0000000002232363e3e424e0e560000010171e1e1e20242828092a0098e8f0f0f8f9292941414059400486c6c74747c80809494942ca402432363636363c4040404016553000000001c1c1f212121270c2a00000000000000010109091021580000000000000000080889c0cac00000000000000042444c5008540000000000000001f212123042b00000000000000000001113011580000000000000000000909c08a8000000000000000444a4e4e085000000000000000020202222042900000000000000000101011819480000000000000007878909010a00000000003e3e3e3e4848480e4c0001d1f1f1f1f1f232323230a230000c0e0f0f0f0f0f0f0f0f05120000101830303030404444542894000000000060a16161620220e4a00000000000000003050b0d04260000000000000000002040601930000000000000000141c3438109400000000000000000041010064c000000000000000000000030126000000000000000000000838112800000000000000010183048108c00000000000000000020e1a064800000000000000000000a1002240000000000000000287888a82118000000000082830505454601c840000e121e2020282a2c3030143c00002040c0d0d0f101516160a1f00000008383838607080a08849000000000000000041c24343c148800000000000000000000c100448000000000000000000000010126)
  | 5,3 => (56,139,70,0x3d43450346000000dce10108111c0003536373b3d0548b0ccd0d8e8f1081d200000035393b3f044900000000e4e9100d24000003a3f44450448000000d8f1050811240000000003d45024900000000011514092000000424646460446000000f50d0d0c111c0000000003e3e0248000000000000fc05240000000003f4602490000000000010405280000000000041014b00000000010118092c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4a024b0000000000011405300000000000043014d000000000105100934000000000003f014e000000000101180938000003e414647044d000000e4fd050811380000000000047014e0000000000000000000000000000048014b0000000000000000000000000000024014c00000000000000000000000000000250149000000a8acb4cc11180000025262b2e0447000000000098b00920000000000002d01490000000000a0ac09240000000000029014a0000000000009c052c0000000002222024b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098b0092c000000000002b014c000000000000ac0534000000000262d024d000000000000b405380000000002e2e024e000000a4a4a4bc1134000002626262a044e00000000009c9c0938000000000272f024d000000a8acc0d8112c0000027282d32044c00000000a0c8cc0d30000002d313337044ba8c0c8d8e0e5001d240002f31353637054b000000a8b0d0d41134000000027292f034f)
  | 6,1 => (9,95,102,0x640464000000000000000001a1a021a000000000000000068686c0c6c00000000000001b1b1b1b041c000000000068686c6c707018700000000001a1a1a1a1c1d061d00000000006c6c6c6c6c741878000000000001c1c1c1c1e051e0000000000000070747474107c000000000001d1d1e1e1e051f000000000078787878787818780000000001e1f1f1f1f1f061f0000000000747c808080801880000000000000020202020042100000000000000848484841084000000000000020212122042200000000000000008080880c8c0000000000000212121230423000000000000008484888810900000000000000202223230424000000000078848c8c8c8c188c0000000001f1f22242424062400000000008080808c90901894000000000002121232325052500000000000000008484900c9800000000000000022222503260000000000008c8c8c9494149400000000000000000232302260000000000000000005890089800000000000001518242404250000000000588c8c8c8c8c188c000000000161920242424062400000000005c68787c9494189400000000000001b2025250426000000000000006080989810980000000000000171a26270427000000000000000060949c0ca00000000000000181b22230428000000000000006470808c10a400000000000001a1d24270429000000000068749494a0a018a00000000001b1e2525292906290000000000707c8ca0a4a418a800000000000262628282a052a00000000000000749898a410ac000000000001c1f27272a052b0000000000749ca0a0a8a818a80000000001d2027282828062b0000000078849ca4a4a4a41cac000001f25282929292929082a888898a0a0a0a0a0a0a0a02ca22232326262929292929290b2984008c8c8c9ca4a4a4a4a42ca800000000027272828282a062a00000000000000009898a40cac00000000000000023272a032b0000000000009090a0a8a814a8000000000000000252828032b00000000000000000000a404ac000000000000000002929022a0000000000009898a0a0a014a0000000000000000252525032900000000000000009898980ca4000000000002626262626052800000000949494949494941c9a3232323232323232323230b2380589090909090909090902c900001717171717171717170925000000000054545458585818940000000000000001416160326000000000000000050505c0c98000000000001111151515052500000000000000004848480c980000000000000000000120126000000000000000000444c089400000000000101212151805230000000000000000444c580c9000000000000000011131403240000000000004448505064148c0000000121315161a1d1d07214c4c50506c6c6c6c70706c2c7911114141414141a1a1a170b1f00004848484c4c4c4c50502480000000000001113131311052200000000000000004444440c9000000000000000000000f0127)
  | 6,2 => (56,140,62,0x114051c00043434646044600f10d0d1110151fa3d41424445064800f90d0d151815200000043444603490000010911180d2403f434545470548000000011118092400000000045014900000001191809200464646464605460000011d1d1c0d1c0000000474702480000000119180924000000044490249000000010520092800000004246024b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4b024b000000012120093000000004949024d00000001252809340000000484a024e0000011925280d380434749494b054d000000000128053800000000000000000000000000000000000000004a014b0000000000d40530000000000000000000000000000000000000000035014900d0d8d8e0f0151800000353639034700000000d4dc092000000003536024900000000d8d8092400000003737024a00000000d0d0092c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4f4092c0000000373e024c00000000d8ec093400000003939024d00000000e0e0093800000383838034e00e4e4e4e4e4153400000003939024e0000000000e805380000000393b024d00e0e8e8f100152c00000393b3d034c000000e4ecf00d300393a3c3c41054be8ecf4f90914192803b3b3c3c43054c0000e4e4f0f011380000000003a0150)
  | 7,1 => (58,144,71,0x2280a28000000000434502460000008888888c088c00010d11111514151c00021a1a2a32302a3c141444646464607460000008a8e8e8e088e00000000011d1c092000000000023240124000000000044470249000000000000900292000000000121200920000000000232301248000000000474702490000008e8e8e8e0891191919191919181d180000023a3a3a38223800000000048480248000000000000900292000000000125240924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4b024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135340934000000000002580a700000000004c4c024e00000098989898089b2d2d2d2d2d2d2c1d2c000000026262601a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3f3f0349808080808080800e8c000000fcfcfcfc111c0000000001f9f812400000000000040014900000000007c7c049200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202001258000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008484049a0000000000010c053800000000021a1812700000044444444044d8a8a8a8a8a8a8a0e960000011111111011300000000002222012680000000004545024d00000000008686049c0000000000010c05380000000002223812680000000004345024e00000000008888049c0000011111111811362a2a2a2a3a52503a580004545464848054c00008c8c8e8e900a98000001151d1d1c113800000000023240128000000000000460152)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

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
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_1 : Holds (everyFrom (RO 2 2) 19 13 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_append 19 (every_zero (RO 2 2)) v_2_2_0.out rfl) v_2_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_1 : Holds (everyFrom (RO 2 3) 38 20 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_append 38 (every_zero (RO 2 3)) v_2_3_0.out rfl) v_2_3_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 69 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 69 20 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 89 rfl
    (every_append 89 (every_append 69 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 127 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 127 5 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 132 rfl
    (every_append 132 (every_append 127 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)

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
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_1 : Holds (everyFrom (RO 3 0) 10 6 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_append 10 (every_zero (RO 3 0)) v_3_0_0.out rfl) v_3_0_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_1 : Holds (everyFrom (RO 3 1) 10 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_2 : Holds (everyFrom (RO 3 1) 20 12 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_append 20 (every_append 10 (every_zero (RO 3 1)) v_3_1_0.out rfl) v_3_1_1.out rfl) v_3_1_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (RO 3 2) 21 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_2 : Holds (everyFrom (RO 3 2) 30 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_3 : Holds (everyFrom (RO 3 2) 37 24 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 61 rfl
    (every_append 61 (every_append 37 (every_append 30 (every_append 21 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl) v_3_2_2.out rfl) v_3_2_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 38 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 46 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_3 : Holds (everyFrom (RO 3 3) 56 36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_4 : Holds (everyFrom (RO 3 3) 92 7 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 99 rfl
    (every_append 99 (every_append 92 (every_append 56 (every_append 46 (every_append 38 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl) v_3_3_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 116 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 116 33 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_append 116 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_1 : Holds (everyFrom (RO 4 0) 12 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_2 : Holds (everyFrom (RO 4 0) 23 9 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_append 23 (every_append 12 (every_zero (RO 4 0)) v_4_0_0.out rfl) v_4_0_1.out rfl) v_4_0_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 21 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_2 : Holds (everyFrom (RO 4 1) 29 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_3 : Holds (everyFrom (RO 4 1) 44 15 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 59 rfl
    (every_append 59 (every_append 44 (every_append 29 (every_append 21 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl) v_4_1_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 39 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 39 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 62 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 85 4 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 89 rfl
    (every_append 89 (every_append 85 (every_append 62 (every_append 39 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 121 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 121 10 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_append 121 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 17 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 29 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 37 24 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 61 rfl
    (every_append 61 (every_append 37 (every_append 29 (every_append 17 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 42 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 52 31 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 83 12 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 95 rfl
    (every_append 95 (every_append 83 (every_append 52 (every_append 42 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 139 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 139 rfl
    (every_append 139 (every_zero (RO 5 2)) v_5_2_0.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 42 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 57 34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 91 4 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 95 rfl
    (every_append 95 (every_append 91 (every_append 57 (every_append 42 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 140 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 140 rfl
    (every_append 140 (every_zero (RO 6 1)) v_6_1_0.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 144 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 144 rfl
    (every_append 144 (every_zero (RO 7 0)) v_7_0_0.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7

end St0

namespace B151

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 181 | 3 => 209 | 4 => 179 | 5 => 194 | 6 => 195 | 7 => 201 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 33 | 3 => 54 | 4 => 86 | 5 => 108 | 6 => 127 | 7 => 139 | 8 => 151 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 154 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 3 (cut r) 151 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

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

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 33)

theorem comp2 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 54)

theorem comp3 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 54 from rfl] at h
  exact h

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 54) (Nat.pow 2 86)

theorem comp4 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 54 from rfl, show cb 4 = 86 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 33) (Nat.pow 2 54) (Nat.pow 2 86) (Nat.pow 2 108)

theorem comp5 {A : Finset ℕ} (c : Ctx A 154 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 33 from rfl, show cb 3 = 54 from rfl, show cb 4 = 86 from rfl, show cb 5 = 108 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 154 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_144 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c rej_144_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c rej_144_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_144_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c rej_144_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_144_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_144_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_144_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_144_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_139_c0 : Holds (levelK K4 (Nat.pow 2 108) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_139_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_139 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 108 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c rej_145_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_145_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c5 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c7 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_c8 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_145 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c rej_145_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_145_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        have ha : a = 139 := by omega
        subst ha
        exact rej_145_139 c hst
      ·
        exact R5 c rej_145_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c rej_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_145_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_145_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c6 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_141_c0 : Holds (levelK K4 (Nat.pow 2 108) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_141_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_141 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 108 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c rej_146_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_146_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c8 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_c9 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_146 {A : Finset ℕ} (c : Ctx A 154 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 154)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c rej_146_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_146_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_146_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_146_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c rej_146_c6.out (by omega) (by omega) hf hst
        ·
          have ha : a = 141 := by omega
          subst ha
          exact rej_146_141 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c rej_146_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_146_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_146_c9.out (by omega) (by omega) hf hst

theorem slice_144 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 154) (h154 : 154 ∈ A) (h151 : 151 ∈ A)
    (hcA : 144 ∈ A) (hsec : ∀ x ∈ A, 151 < x → x = 154)
    (hmaxc : ∀ x ∈ A, 144 < x → x = 154 ∨ x = 151) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_154_151_c (st := St0.stages) (cut := cut) (cb := cb) (cval := 144)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_144 c)
    A hA h154 h151 hcA hsec hmaxc hcard

theorem slice_145 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 154) (h154 : 154 ∈ A) (h151 : 151 ∈ A)
    (hcA : 145 ∈ A) (hsec : ∀ x ∈ A, 151 < x → x = 154)
    (hmaxc : ∀ x ∈ A, 145 < x → x = 154 ∨ x = 151) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_154_151_c (st := St0.stages) (cut := cut) (cb := cb) (cval := 145)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_145 c)
    A hA h154 h151 hcA hsec hmaxc hcard

theorem slice_146 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 154) (h154 : 154 ∈ A) (h151 : 151 ∈ A)
    (hcA : 146 ∈ A) (hsec : ∀ x ∈ A, 151 < x → x = 154)
    (hmaxc : ∀ x ∈ A, 146 < x → x = 154 ∨ x = 151) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_154_151_c (st := St0.stages) (cut := cut) (cb := cb) (cval := 146)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_146 c)
    A hA h154 h151 hcA hsec hmaxc hcard

end B151

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro A hA h154 h151 hsec hex hmax146 hcard _ _ _
  by_cases h146 : 146 ∈ A
  · exact OMA.SumDistinct9.B151.slice_146 A hA h154 h151 h146 hsec hmax146 hcard
  · by_cases h145 : 145 ∈ A
    · refine OMA.SumDistinct9.B151.slice_145 A hA h154 h151 h145 hsec (fun x hx hgt => ?_) hcard
      by_cases hx146 : x = 146
      · exact (h146 (hx146 ▸ hx)).elim
      · exact hmax146 x hx (by omega)
    · obtain ⟨c, hcA, hc1, hc2⟩ := hex
      have hc144 : c = 144 := by
        by_contra hne
        have : c = 145 ∨ c = 146 := by omega
        rcases this with rfl | rfl <;> contradiction
      subst hc144
      refine OMA.SumDistinct9.B151.slice_144 A hA h154 h151 hcA hsec (fun x hx hgt => ?_) hcard
      by_cases hx146 : x = 146
      · exact (h146 (hx146 ▸ hx)).elim
      · by_cases hx145 : x = 145
        · exact (h145 (hx145 ▸ hx)).elim
        · exact hmax146 x hx (by omega)
