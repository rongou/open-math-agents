import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1

/-! Proof of Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H2.R1.H1:
nine-element subsets of [1, 160] with maximum 160, second-largest element 152, and
third-largest element in 128..143 have a subset-sum collision.

Engine reuse: the rank/envelope bounds, St0 certified table for N = 160, and the
free-mask kernel search engine are reused from sibling proof H4.R1.H3.R1.H2 (credit:
J. P. Grossman, VashaTS, alanglinais7, Neno73 and upstream PR #75236 authors).
New here: the balanced search certificates for b = 152, third element in 128..143,
and the closing slice theorem. -/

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
  | 2,1 => (1,8,112,0x10101010105010000000000010202020202020702000000020202020202020202090300000000000000000000000301030101010101010101010101010c0400000002020202020202020209040000020202020202020202020a03)
  | 2,2 => (1,16,112,0x1010103010000000000000001010202020502000000000000000000020202030300000000000000000000000000000000000000000101010101040604000000000000010101020202060500000000000000000202020304060000000000000000000003040206000000000000000101010104050700000000010202020202020408070002020202020202020202050b0600000000000000000000000301070101010101010101010101010c0700000002010102020202020209060000020202020202020202020a04)
  | 2,3 => (1,32,112,0x10102010000000000000000000002020202000000000000000000000202020300000000000000000000000000000000000000000000000000010105000000000000000000010205030500000000000000000002020303060000000000000000000000040107000000000000000001010104040800000000000101010202020607080000000000000002020203060509000000000000000000000304020a000000000000000101010406050a000000000000000002020204040b000000000000000002020202040b000000000000000000000609020a000000000001010001010407070b000000000000000102020205050c000000000000020202030303060c000000000000000000030304030d000000000000000101010405050d000000000000010202020506060c000000000000000202020306050d000000000000000000030306030d000000000001010101040406070c0001020202020202040404070b0a0002020202020202020202050b0b000000000000000000000003010b0100000001010101010101010c0a00000001010102020202020209080000020202020202020202020a05)
  | 2,4 => (1,58,104,0x20202060000000000000000000004010700000000000000000001050208000000000000000001020503090000000000000000020203030a0000000000000000000408020a0000000000000000010408030b0000000000000000010206030c0000000000000000000204020d0000000000000000030307030d0000000000000001010406040e0000000000000000020204030f0000000000000000020202030f0000000000000000000000000000000000000000000001070210000000000000010205090d050f000000000000020203070c0510000000000000000004070a031100000000000000010405080412000000000000000205050604120000000000000000030307031300000000000000000103060314000000000000000004050903140000000000000000020206031500000000000000020206090415000000000000000407080c0414000000000000010405080a051500000000000202020505090616000000020202030303070b081600000000000003030407090517000000000101010404070807170000000002020205060a0b07160000000000000103050709051700000000000003030606080517000000010101040406060608160000020202040404070b0d09140000000002020202050b0c071500000000000000000006090216000000000000000104070a0416000000000000000102050804170000000000000003030306041700000000000303030404040616000000000000010103030505170000000000000001020506041700000000000000020306070416000000000003040404070806140000000000000002040508041500000000000001020405080515000000000001020205050806140000000000030303060608061201010101040404060606090b0f01020202020202040404070b1002000100010202020202050b100000000000000000000003010f0000000000000001010101040d0000000000010202020202060a00000000000202020202020606)
  | 2,5 => (7,89,104,0x5011e0000000000000000050507031e0000000000000002040509041f0000000000020203070a0b061f00000000000407080a0d0d061e0000000001040507080c0d071f0000000000020505060c0d06200000000000000303070b0d052100000000000002060b0c0d05210000000000000404080c0d0522000000000000020206090d05230000000000000004080a0d0423000000000000000407080c04240000000000000203070a0a05240000000000000307080a0d0523000000000000000506080d042400000000000000020406090425000000000000000305070d042500000000000000010309090426000000000000010507080a05260000000003030606080808072500000000010104040606060726000000000002020204040706260000000000000202050c0d05250000000000000a0d0d0d0d0523000000000001070d0d0d0d062400000000000005090d0d0d052500000000000003060c0d0d052600000000000005090d0d0d052600000000000004080a0d0d05270000000000000505060a0d052800000000000003060a0d0d05280000000000000101080a0d0529000000000000000308090c0429000000000000030609090a0528000000000000010407070b0529000000000000000203050a042a000000000000000003080d032a000000000000000001030a032b000000000000000000050c022b0000000000000004090c0d042a000000000000000005090d032b000000000000000006060a032b0000000000000406080d0d052a000000030407080c0d0d0d0828000000000304080c0d0d0d072900000000000305090c0d0d062a00000000020206090a0d0d072a0000000000000407080c0c052b00000000000305070a0a0d062b00000001050508080b0c0d082a0000000303030606060a0d082b0000030303040404080c0c092b000000030305070a0a0c0d082a0000040508080a0c0d0d0d092800000002060606090a0d0d082900000100000405080b0d0d092900000002050609090c0c0d08280000000707070a0a0c0c0c0826050508080a0a0a0d0d0d0d0b23000006060608080b0d0d0d09240000040404060606090d0d092500000002040404070a0d0d08250000000000000002050b0c0426000000000000000000060902260000000000000004040a0d0425000000000000000005080b032600000000000000000306090326000000000000000404040704250000000000000403050505052300000000000000000303060324000000000000000000030702240000000000000003020708042300000000000000000508090321000000000005060606090a061e000000000000000306070a041f0000000000000003050708041f000000000000000205070a041e0000000001000404070708071c0000000202020505050503081a0000000000000003030303041c0000000000000000000101021f)
  | 2,6 => (44,129,96,0xd0d0d03460000000000000d0d0d0d044700000000000d0d0d0d0d0548000000000d0d0d0d0d0d064900000a0d0d0d0d0d0d0d08490007080c0d0d0d0d0d0d094a0505050a0d0d0d0d0d0d0a4b0303090b0d0d0d0d0d0d0a4b0101050a0b0d0d0d0d0d0a4c000304080b0b0c0d0d0d094c010209090a0d0d0d0d0d0a4b000003070b0d0d0d0d0d084c000000010a0d0d0d0d0d074d000000010c0d0d0d0d0d074d00000000000d0d0d0d0d054e000000000c0c0d0d0d0d064e000000000c0d0d0d0d0d064d00000000000c0d0d0d0d054e00000000000d0d0d0d0d054e000000010d0d0d0d0d0d074d010c0d0d0d0d0d0d0d0d0a4b0000000d0d0d0d0d0d0d074c00000000000d0d0d0d0d054d00000000000d0d0d0d0d054d0000000000000d0d0d0d044e0000000000000d0d0d0d044e00000000000d0d0d0d0d054d0000000000000d0d0d0d044e0000000000000d0d0d0d044e00000000000d0d0d0d0d054d0000000d0d0d0d0d0d0d074b0000000d0d0d0d0d0d0d074c000001010d0d0d0d0d0d084c00000c0c0c0d0d0d0d0d084b00000c0c0c0d0d0d0d0d08490a0d0d0d0d0d0d0d0d0d0a46000b0d0d0d0d0d0d0d0d09470000030d0d0d0d0d0d0d08480000030a0d0d0d0d0d0d0849000000010d0d0d0d0d0d074900000000000d0d0d0d0d054a00000000000d0d0d0d0d054b00000000000d0d0d0d0d054b0000000000000d0d0d0d044c0000000000070d0d0d0d054c000000000d0d0d0d0d0d064b00000000000d0d0d0d0d054c0000000000000d0d0d0d044d00000000000d0d0d0d0d054d0000000000000c0d0d0d044e000000000000030a0d0d044e00000000000a0d0d0d0d054d000000000000020d0d0d044e000000000000030d0d0d044e000000000101010d0d0d064d000000000101010d0d0d064b000000000000000c0c0d034c0000000000000000000d014d00000000000000000d0d024d0000000000000000000d014e0000000000000000000d014e00000000000000000d0d024d0000000000000000000d014e0000000000000000000d014e00000000000000000d0d024d0000000000000d0d0d0d044b000000000000000d0d0d034c00000000000000000d0d024c00000000000000010c0d034b00000000000c0d0d0d0d054900000d0d0d0d0d0d0d0d08460000010d0d0d0d0d0d0d0847000000010d0d0d0d0d0d074800000001010d0d0d0d0d074800000000000d0d0d0d0d054900000000010c0d0d0d0d0649000000030c0d0d0d0d0d074800000002060a0d0d0d0d074900000304040b0c0d0d0d084901020205090a0d0d0d0d0a4800000203080c0c0d0d0d08480000000002040a0a0d0d064a00000000000003080808044c00000000000000010506034e000000000000000000030150)
  | 2,7 => (168,169,24,0xd01a0)
  | 3,1 => (1,16,120,0x1010201000000000000000000010102020402000000000000000000020203030403000000000000000101030303030604000000000000010404040404040704000000000002040404040404050805000000000303030303030303050906000000000000000000000004060206000000000001010101010101050807000000000001010102020202060807000000000101030303030306060906000000000000020303030303030707000000000101040404040404040907000000040404040404040404040a06030303030303030303030303030d04)
  | 3,2 => (1,32,120,0x1010100000000000000000000000202020200000000000000000000020303030300000000000000000001020303040400000000000000000000030404030500000000000000000003040405040500000000000000000000030306030600000000000000000000000006010700000000000000000000010105030800000000000000000001020208040800000000000000000001030307040900000000000000000000030404030a00000000000000000103040509050a00000000000000000002050506040b00000000000000000305060609050b00000000000000040506060a0a060a00000000000001010507070707070b00000000000101020206070708080c00000000000202030306060809080c00000000010103030303030709090d00000000010404040404040709090d0000020404040404040404080a0b0c000003030303030303030305090b0d00000000000000000000040408030d000000010001010101010505090a0c00000000010202020206060909090a00000000010003030303030606090b00000000000001030303030303070b00000000000104040404040404080a000000040404040404040404040a08030303030303030303030303030d05)
  | 3,3 => (1,62,128,0x20103000000000000000000000000010302040000000000000000000000000304020500000000000000000000000104040306000000000000000000000003030603060000000000000000000000000007010700000000000000000000000001070208000000000000000000000000020602090000000000000000000000000103020a000000000000000000000000040a020a0000000000000000000000000509020b0000000000000000000000000506020c0000000000000000000000000006010d000000000000000000000002070c030d0000000000000000000000000809020e0000000000000000000000000509020f000000000000000000000004070b030f000000000000000000000104090904100000000000000000000005080a0b0410000000000000000505060a0b0e0f070f00000000000003050606090b0b0c081000000000000000040506060a0a0d0711000000000000000103060707070d07120000000000000001050707080c0f0712000000000000000103060608090f0713000000000000000102030307090d0714000000000000000204040407090f0714000000000000000003030404040a0615000000000000000000030303090d051500000000000000000000060a0c1204140000000000000000000105070b110515000000000000000000010206060c0516000000000000000001020303090f0616000000000000000000000004080c0317000000000000000000000505090904170000000000000000000406060e1205160000000000000000000000070b0f03170000000000000000000007080b0c04170000000000000001050808090f1207160000000000000806090c0f0f13130814000000000000020609090c0c101008150000000000000003070709090d0d0716000000000000010404080a0a0a0a081600000000000000040505090a0a0b07170000000000000505060609090b0c0817000000000304060606060a0a0c0d0a160000000001010505070707070b0d0a170000000001020206060707070b0d0a170000000002030306060608080b0d0a160101020303030307070808080c0e0e14000000020403040404070707090d0b15000000020304040404040406080c0b15000002030202020303030307070b0c14000000000000000003040408080c06120000000000010105050509090c0c090f00000000000000020202060609090710000000000000000000020303060605100000000000000000000203030303050f0000000000000004040404040404070d00000000040204040404040404040a0a0000000000030303030303030303090a)
  | 3,4 => (10,101,136,0x20116000000000000000000000002090d1104150000000000000000000002090c0f10051600000000000000000002080b0b0c10061700000000000000000004060a0a0d120618000000000000000000020607070d1106190000000000000000010306080c0f130719000000000000000000010608090f13061a000000000000000000000307090d10051b00000000000000000000020407090f051c000000000000000000000304040b13051c000000000000000000000003030a10041d000000000000000000000000000710021e000000000000000000000000070d13031e000000000000000000000001060a10041f000000000000000000000103090d0f051f0000000000000000000205080e1619061e000000000000000000000305091419051f0000000000000000000000030610160420000000000000000000000000040b1303210000000000000000000000000a12180321000000000000000000000000090d150322000000000000000000000000000e120223000000000000000000000000030e0f032300000000000000000000000000000c012400000000000000000000000000051402240000000000000000000000080f191e04230000000000000000000000070e151b04240000000000000000000000020b1217042500000000000000000000000a0b14150425000000000000000000000000020a120326000000000000000000000000060d13032600000000000000000000070d12151a052500000000000000000000070d1215170526000000000000000004070a0d13151807260000000000000004090d0d1415181b0825000000000306090c121216181c1f1f0b2300000000000309090d121417191c1f0a2400000000000000060e12121518191c082500000000000000030f0f10131518180826000000000000000d0f101013151516082600000000000000000e0f1010141417072700000000000000000b0c1011111117072800000000000000000a0f111112161907280000000000000000000c101012131706290000000000000000070d0d111113190729000000000000080c0d0e0e1215191c0928000000000000070a0c0d0e0e14161b09290000000000000607090d0d0d121619092a00000000000002080a0a0a1014161b092a000000000000000405090b0e101117082b0000000000000003060b0b0e101418082b000000000002060a0a0b0d1114161b0a2a0000000000040607070a0c0c0f11170a2b0000000102050606070b0b0c0c0c120c2b0000010201020507080b0b0b0f15170d2a0000000306060808080c0e14181a1f0c28000000000000040707070d1315191d092900000000000000010205080e12141a082a00000000000000000203090d0f151b072a0000000000000000000004080c1218052b0000000000000000000005060d0b13052b0000000000000000010506080e141a072a000000000000000000010205070c13062b0000000000000000000000010a1014042b00000000000000000000050d0d1111052a0000000000000000040a080e121a1e07280000000000000000000004040a101705290000000000000000000000041011180429000000000000000000010610111415062800000000000000010d0e1112151b18082600000000010b090f121218181b1f1f0b2300000000000004080c121218181c1c092400000000000002060a0d1212151619092500000000000002080c0f0f1212161609250000000000000004050c0c0f0d131108260000000000000000060a0a0c0c10100726000000000000000407070b0d0d0d0d082500000000000000000508080c0d0d0e072600000000000000020309090c0c0e0e082600000000000000090909090d0d0f10082500000000030708090a0a0a0e0e10110b230000000000050509090a0a0b0b0f110a24000000000004050609090b0b0b0f110a240000000004050606080a0a0b0b0f110b2300000400040607070a0a0a0c0c0f110d2101050506070707070b0b0c0c0c0d0a0f1e000002030606060508080a0b0b0a040d1f0000000000030003030507070708040a2100000000000000000001030404040406230000000000000000000000000002020226)
  | 3,5 => (57,149,120,0x1f1f1f03410000000000000000001f1f1f1f044200000000000000001b1f1f1f1f05430000000000000015171d1f1f1f06440000000000121215191d1f1f1f0844000000000d111112181a1f1f1f0945000000090c0c0d1115191c1f1f0a4600020608090c0d14161a1f1f1f0c460000010406090a1214151b1f1f0b470000000307080a1214181c1f1f0a4700020305080e1115181a1f1f1f0c460000000003090b0b0b151b1f1f0947000000000004080a0a0c0e171f084800000000000307070a0b151c1f08480000000000000606070a0a191f074900000000000004060707151c1f0749000000000102060608081e1f1f0948000000000001030607071b1f1f0849000000000001030307181e1f1f084900000000010204081b1d1f1f1f09480000000205051c1f1f1f1f1f1f0a46000000000404051d1f1f1f1f1f094700000000040404051c1e1f1f1f09480000000000010105051b1f1f1f08490000000000000202061e1f1f1f07490000000000000101031b1f1f1f074a00000000000101010206071f1f084b00000000000002020304191f1f074b00000000000000020203051e1f064c00000000000000000203031d1f054c000000000000000000041f1f1f044b000000000000000000011d1f1f044c00000000000000000000021f1f034d000000000000000000011d1f1f044d0000000000000000000000001f014e00000000000000000000001f1f024e00000000000000000000001f1f024d0000000000000000000000001d014e0000000000000000000000001e014e00000000000000000000001f1f024d0000000000000000001f1f1f1f044b0000000000000000001f1f1f1f044c000000000000000000001f1f1f034d0000000000000000001f1f1f1f044d000000000000000000001f1f1f034e000000000000000000001f1f1f034e0000000000000000001f1f1f1f044d00000000000000000000001f1f024e00000000000000000000001f1f024e000000000000000000001f1f1f034d00000000000000001f1f1f1f1f054b00000000000000001f1f1f1f1f054c00000000000000001f1f1f1f1f054c0000000000001f1f1f1f1f1f1f074b000000001f1f1f1f1f1f1f1f1f0949011f1f1f1f1f1f1f1f1f1f1f1f0d4600021f1f1f1f1f1f1f1f1f1f1f0c470000001f1f1f1f1f1f1f1f1f1f0a4800000000001f1f1f1f1f1f1f1f0849000000001f1f1f1f1f1f1f1f1f09490000000000021e1f1f1f1f1f1f084a0000000000001d1f1f1f1f1f1f074b0000000000021e1f1f1f1f1f1f084b0000000000001b1f1f1f1f1f1f074c0000000000021c1c1d1f1f1f1f084c00000000011a1c1d1d1f1f1f1f094b0000000000061b1c1d1d1f1f1f084c00000000000018191d1e1e1e1f074d000000000000041c1e1e1f1f1f074d00000000000001191d1d1f1f1f074e000000000000041a1a1e1e1f1f074e0000000001031a1b1b1b1f1f1f094d000000000000021a1b1b1f1f1f074e000000000000031a1a1d1f1f1f074e000000000204171b1d1e1f1f1f094d00000107181c1c1e1f1f1f1f1f0b4b000000041818191c1e1f1f1f1f0a4c00000001171719191d1e1f1f1f0a4d000000030a1818191b1f1f1f1f0a4d000000000615151819191f1f1f094e000000030a141518181c1f1f1f0a4e00000811131515171b1f1f1f1f0b4d000000040a141414161c1f1f1f0a4e00000005070a0e11171a1c1d1f0a4e000003070b0d1517181c1f1f1f0b4d0000040a0b0d1516191b1e1f1f0b4d0000000005090b12131617191d094f000000000003060a0e1213131608510000000000000005070d0e0e120653000000000000000002060a0d0d05550000000000000000000002080a0357000000000000000000000000040159)
  | 3,6 => (203,204,24,0x1f01a0)
  | 4,1 => (1,32,208,0x10101000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000002030303030000000000000000000000000000000000000000000304040304000000000000000000000000000000000000000000010404030500000000000000000000000000000000000000000405050504050000000000000000000000000000000000000104050506060606000000000000000000000000000000000000030404060607060700000000000000000000000000000000000304050507070707080000000000000000000000000000010405050606070708080a080000000000000000000000000000000204040606060608090909000000000000000000000000000000000203050707070709080a00000000000000000000000000000000010306070708080a080a000000000000000000000000000000000000040606080909060b000000000000000000000000000000010101040407090a0a090b00000000000000000000000000000000000005080a0a0a0a060a0000000000000000000000000000000001010106090b0b0b080b0000000000000000000000000000000001010202070a0b0b080c0000000000000000000000000000000001030303080a0a0c080c00000000000000000000000000000000000404040408080b070d00000000000000000000000000000000040404040404090c080d0000000000000000000000000001050303040505050a0c0c0b0c000000000000000000000000000002010204050606060a0a0a0d00000000000000000000000000000203060606060606060b0a0d000000000000000000000000020404060707070707070b0b0c0c0000000000000000000304060707070707070707070a0a0a0f0a0000000000000000000304060606060606060606060606060f0b000000000000000104050606070707070707070707070707110b000000000203030306070707070707070707070707070707140a00000000030606060606060606060606060606060606060614080404040404030202040404040404040404040404040404041805)
  | 4,2 => (1,60,176,0x3010500000000000000000000000000000000000002050206000000000000000000000000000000000000050602060000000000000000000000000000000000030607030700000000000000000000000000000000000406080308000000000000000000000000000000000406070804090000000000000000000000000000000003060609040a000000000000000000000000000003040607090a060a000000000000000000000000000000050507080b050b000000000000000000000000000000010506090b050c000000000000000000000000000000000304090a040d0000000000000000000000000000000000080b0d030d0000000000000000000000000000000001060a0c040e000000000000000000000000000000000102080c040f0000000000000000000000000000000003080d0e040f0000000000000000000000000000000004040a0d041000000000000000000000000000000005050a0a0e0510000000000000000000000000010506060e0f0f0f080f000000000000000000000000000606070c0f1010071000000000000000000000000000020407080e1010071100000000000000000000000000000004080c0e0f051200000000000000000000000000000008080c0d120512000000000000000000000000000000060709091105130000000000000000000000000000000203070a0f051400000000000000000000000000000003070b0b13051400000000000000000000000000000003070a0c110515000000000000000000000000000001090b0c0d13061500000000000000000000000006090c0c0d1114140814000000000000000000000006090b0b0d0d0d1212091500000000000000000001070a0b0b0c0c0d0d0e0e0b1600000000000000000303080a0a0c0c0c0c0e0f140c16000000000000000000040408080b0d0d0d0d0f100b17000000000000000000040404090a0d0d0d0e10140b1700000000000000010505050a0c0c0c0e0e1013150d16000000000000000302050606070a0d0d0d0f0f110d1700000000000000000100020506090c0d0e0e10130c17000000000000000200000003090b0c0e0f0f14140d160000000000000000070707080a0a0f10101414140c1400000000000000000001010206060b0e101010100b150000000000000000000000000207070c0f11111108160000000000000000000000000308080d101111120816000000000000000000000000060808090e1010120817000000000000000000000203070709090e0e11120a1700000000000000000000020508080a0a0f1111130a16000000000000000000000000030608090b0f0f1208170000000000000000000000000000060a0a0b0e110617000000000000000000000000030808090a0a0f1208160000000000000000000000030508080b0b101212091400000000000000000000000004020407090c10100815000000000000000000000000010305050a0a0c0e0815000000000000000000000104040606060a0a0a0f0a14000000000000000203060606060606060b0b0f0f0d1200000000020404060707070707070b0b0b0e0e0e100f00000000000304060707070707070707070a0a0a0f1000000000000304060606060606060606060606060f100000000104040403060707070707070707070707110f0203030202070700000000000307070707070707140d0006000000000000000606060606060606060606130a00000000000404040000040400040404040404030f06)
  | 4,3 => (6,92,160,0x12011c000000000000000000000000000000101318031c00000000000000000000000000000f121318041d00000000000000000000000000060a0f1315051e000000000000000000000001080d1113151b071e000000000000000000000107090d0f131519081f00000000000000000003060909111314151c091f000000000000000002060a0f1213151b1d1e0a1e000000000000000000050a0b101314171b1c091f00000000000000000001060c11121415171809200000000000000000000002050d131315161908210000000000000000000002040f131417191f08210000000000000000000000030d111217181b0722000000000000000000000000040d0e16181b0623000000000000000000000000050f1416191f0623000000000000000000000000000c1015181b0524000000000000000000000000090d1316191d062400000000000000000000000b0f131519202207230000000000000000000000000b0f11181c1e062400000000000000000000000000040b151b1d0525000000000000000000000000020411171b1f062500000000000000000000000000020915171b052600000000000000000000000000010d12192005260000000000000000000000000d12171c21220625000000000000000000000000011013181d1e0626000000000000000000000000011014181d2106260000000000000000000000101414191d1e220725000000000000000a101015151a1a1e2323230b2300000000000000010c0c111516161e1f1f1f0b24000000000000000001080d1616171c1f20200a250000000000000000000005071417181e2020082600000000000000000002060e14181c1e1f22092600000000000000000000030a0a18181c1d2208270000000000000000000000000516171819210628000000000000000000000001061216181f220728000000000000000000000000020e0f151b2106290000000000000000000000000a0b121a1f2006290000000000000000000000040d181a1e20250728000000000000000000000000090f181a1c24062900000000000000000000000000090f181b20052a00000000000000000000000005090d161a22062a0000000000000000000000000005090e131b052b00000000000000000000000000020a0e191e052b000000000000000000000001050a141a1d25072a00000000000000000000000005080e16161e062b000000000000000000000002070b11141c21072b00000000000000000001070c0e10181d1f24092a00000000000001080a0e1116191d1f2326260c28000000000000020408090f1216171d1f24240c29000000000000000204060c0f1113191d1e200b2a0000000000000002050b0d0f1317191a1e200b2a000000000000000006070b0f121317171a1c0a2b0000000000000405070d11111313131718180c2b0000000003070d1011111212131314141e230e2a000000000303090e10101212121214151a1f0e2b00000000030a0a0d0d111313131315161a1b0e2b0000000307040a0f0d0d1013141416171f230f2a0003020b0b040a0d11141415171b1d1f22241128010000000000050a101313141517191b1e201229000000000000000c101110131415171a1a1c0b2900000000000000060a0d1414141616181e210b28000000000000000a0a0d1115171a1d1d22220b2600000000040a0a11141618181d1e1e2222220e2300000000000003040b0b1014191a1a1e1e1e0c24000000000000000000070c0c1114161a1a1a092500000000000000000000000c101416161616072500000000000000000000000d0d101316171707260000000000000000000009090e0f131717180826000000000000000000000a0f0f1416181819082500000000000000000000000f0f10141717190726000000000000000000000d0e0f101515171908260000000000000000090a0b0e1010141518190a25000000000000000000000f0f0f111618181a0823000000000000000000000505030711121619082400000000000000000000000000070d1215180524000000000000000000000000000b1011141705230000000000000000000000080b041010151807210000000000000000000005090e1111161818081e000000000000000000000405080a0f111616081f000000000000000000000002050b0d101214071f00000000000000000000040509090e0e1012081e00000000000000000005050a0a0a0e0e0e0c091c00000000000004030606060a0a08080c0d030c1a000000000000000000030606060606040a03091c00000000000000000000000000030406070305200000000000000000000000000000000002020222)
  | 4,4 => (44,131,128,0x383b02490000000000000000002e34383b3b05480000000000272c3234393b3b3b3b0946000000002426282e3233393b3b3b0a47000000202223282c2e2f353b3b3b0b4800001a1b202026282b2c3337383b0c491316171b1c242627282f3435383b0e490d11151718212526282c303135380e4a090b11131418222326282c2f31340e4b000b0d0f12181a2427282b2d2f300d4b0000090b10101617252628292b2c0c4c0003070c0c1013172727292a2d370d4c0305080a10131527282b2d333b3b0e4b000004060c0d1114262b2c2f383b0c4c00000004060a0d1215292a2d33390b4d0000000004060b13282a2d2f33360a4d00000000000004091128292e2f32084e000000000000000c14142d2f323a074e000000000000050d102d30363b3b084d0000000000000006090f2e32363b074e0000000000000000080d2f32373a064e00000000000000002b2e33363b3b064d000000000000092f3237393b3b3b084b000000000000020a2f3335393b3b084c0000000000000000070c2f333a3b064d0000000000000000060e2d34383a064d000000000000000000070b303436054e000000000000000001060933353b064e0000000000000005070932373b3b074d000000000000000103070933383b074e0000000000000000030409323438064e000000000000000002082f333b3b064d00000000000003082f34393b3b3b084b00000000000000030a30353a3b3b074c00000000000000020a2e31363b3b074c000000000000040a0d3236383b3b084b00000000050a0c3234363b3b3b3b0a4902090b2c323237373b3b3b3b3b3b0e460005060b2e2e333338383b3b3b3b0d47000304060e2a2f2f3434383b3b3b0d48000003040c0d0e0f2f30343939390c49000003080c0d0d2b2c2c343535350c4900000306080d0d2c2c2d323536360c4a0000000505090d0e1e2d2e3236360b4b0000050506090e0f0f2e2e3335380c4b0000060606070f0f102e2e2f33380c4c0000020202070b0c2c2d2e2f37380c4c0000000307070c0c112d3537383b0b4b00000000030308080d0d3035363b0a4c000000000000040409090f303239084d000000000000000507092f31363b074d00000000000000000305092e3137064e000000000000000000050a0d3139054e000000000000000001060b31383b064d00000000000000000002070c3338054e00000000000000000000080c3339044e0000000000000000030709323738064d0000000000000003083234383a3b074b000000000000000004093234363b064c000000000000000000060832353a054d000000000000000005070b30343b064d00000000000000000103070e2d35064e00000000000000000001080c2f34054e00000000000000000206080c3139064d0000000000000000000204090c32054e0000000000000000000005080d10044e00000000000000000104090c2e33064d0000000000000005090d2c32353b074b0000000000000000050b0e2b2e36064c0000000000000001090c0e27272f074c000000000000090c0d12132a3237084b00000005080c0e1113283035373b0b4902080e111226292e3135373b3b3b0e4600030c0f1015272a2e2f35373b3b0d470000080e10131426282b313336380c4800040e1112141424282b2f2f34380d4800000f101213151624252b2b30320c49000b0c0e101314172123292c2e300d49070a0c0f131518192327282a30320e4803060a0b0f1315161a2324262a2e0e49000306070c131415171f202425280d4a0000000304080f1013151b1b20210b4c000000000000060c0d0f1318191b084e000000000000000208090d13151707500000000000000000000207090f140552000000000000000000000003070d035400000000000000000000000000030156)
  | 4,5 => (174,175,24,0x3b01a0)
  | 5,1 => (1,59,224,0x30106000000000000000000000000000000000000000000000004060603060000000000000000000000000000000000000000000000040707030700000000000000000000000000000000000000000000000505080308000000000000000000000000000000000000000000000003080903090000000000000000000000000000000000000000000000050909030a00000000000000000000000000000000000000000005090a0a0a050a00000000000000000000000000000000000000000106070a0b0b060b0000000000000000000000000000000000000000000507090b0c050c0000000000000000000000000000000000000000000307080c0c050d000000000000000000000000000000000000000000060a0c0d0d050d00000000000000000000000000000000000000000004080b0d0e050e00000000000000000000000000000000000000000005070a0c0e050f000000000000000000000000000000000000000105070b0d0d0f070f000000000000000000000000000000000000000004090a0e0e0e061000000000000000000000000000000000000004050a0e0e0f0f0f081000000000000000000000000000000000050a0c0e0f0f0f0f0f0f0a0f000000000000000000000000000000000005090b0e1010101010091000000000000000000000000000000000000004060c0f0f10101108110000000000000000000000000000000000000005090d0d0f0f11071200000000000000000000000000000000000000040a0b0d0f12120712000000000000000000000000000000000000000005090b0c1013061300000000000000000000000000000000000000000005090c0e1305140000000000000000000000000000000000000000010c0d101214061400000000000000000000000000000000000000080c0d0d11131307150000000000000000000000000000000003080b0d0d0e101214140a15000000000000000000000000000003090c0c0e0e0f11141414140c14000000000000000000000000000001040b0e0e0f0f10121515150c1500000000000000000000000000010202070c0d0f1011111415150d1600000000000000000000000203030303070a0f0f1012121414160f160000000000000000000001030304040404080c0d0f1212121215101700000000000000000002020404050505050a0a0e111313131316111700000000000000000202050505050505050b0f1213131414161612160000000000000000000204060606060606060c1012121414141411170000000000000000000505060606070707070c0f101215151515111700000000000002030505050708080808080d0d111415151515151416000000000000030406080808080808080e121414141414141414141400000000000000000104050508090909090f12121515151515151215000000000000000000000304050607090a0a0e0f1215151515151016000000000000000000030000060406090a0a0a0f131314141416111600000000000000000000000001000105050a0b0b1010121212150e1700000000000000000000000000000202050b0b0b0b0f0f0f13160c170000000000000000000000000000020a0a080a0a0a0a101416160c16000000000000000000000000000000000504080b0b0b0b1114140a1700000000000000000000000000000000010808090c0c0c1111150a170000000000000000000000000000030404070b0c0c0c0c1215150c16000000000000000000000000000406060a0c0c0d0d12121414140d1400000000000000000000000000000303090b0d0d0d0d0d1111110c15000000000000000000000000000000000b040b0c0c0c0c0c0c120a1500000000000000000000000000000006090c0d0d0d0d0d0d12120b14000000000000000000000000040d0d0d0d0d0d0d0d0d0d1111110e120000000000000000080808080c0c0c0c0c0c0c0c0c0c0f0f0f0f120f00000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f10000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b10100000000000000003040b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b130f0000000000000202050a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a140d0000000002050808080708080808080808080808080808080808160a03000000050000000505050505050505050505050505050505051a06)
  | 5,2 => (3,91,208,0x15011c000000000000000000000000000000000000000000001519021d000000000000000000000000000000000000000000070f15031e00000000000000000000000000000000000000060f13171b051e000000000000000000000000000000000000060d0e121417061f000000000000000000000000000000000005090e1214191d071f000000000000000000000000000000050d0d11191d1e1e1e091e000000000000000000000000000003090b0b151a1b1e1f1f0a1f000000000000000000000000000002090a0c12191b1d1f1f0a20000000000000000000000000000002050a0d0d171b1b1e1e0a210000000000000000000000000000030b0b0e141a1c1c1c210a2100000000000000000000000000000407070c0f181a1b1d200a220000000000000000000000000000000305090e14181b1d1e092300000000000000000000000000000003050d1015191c1f2209230000000000000000000000000000000304080e11181a1e2009240000000000000000000000000000000005091115171b20220824000000000000000000000000000000061012121c20202323092300000000000000000000000000000006060c0e191e202121092400000000000000000000000000000001010709141a1c2022092500000000000000000000000000000000040609151a202223082500000000000000000000000000000000000006091a1f21230626000000000000000000000000000000000000011a1c1f212306260000000000000000000000000000000000161a1c20222224072500000000000000000000000000000000000005171d2121230626000000000000000000000000000000000001181d1e22222207260000000000000000000000000000000018191e222223232308250000000000000000000000000014191e20222323232323230b23000000000000000000000000000014191d1f2224242424240a2400000000000000000000000000000514181a2023232424240a250000000000000000000000000000000313191d212123232309260000000000000000000000000000010714181e1e212121260a2600000000000000000000000000000007091319191e1e1e25092700000000000000000000000000000008080a141919191923092800000000000000000000000000010404090c151a1a1a20270b2800000000000000000000000000000002040b1115181a1b250929000000000000000000000000000000020a0c1014161c222709290000000000000000000000000001010b0b11111c1d2528280b2800000000000000000000000000000102020c0c151b2226260a2900000000000000000000000000000002020a0a10181b2123092a00000000000000000000000000000303090b0b13171d1e280a2a0000000000000000000000000000000000030b0e15191f25072b000000000000000000000000000000000000041016192028062b000000000000000000000000000000000308131720252729082a000000000000000000000000000000000104041417202426082b00000000000000000000000000000000000207191d1f2127072b00000000000000000000000000000002040a151e20242828092a0000000000000000000000000002050d1d1f1f25252828280b280000000000000000000000000000060b0e1c1e20202525250a290000000000000000000000000000040a0f0f171d202020200a2a0000000000000000000000000003080d0d131c1d212121270b2a0000000000000000000000000002060c0d141b1d1f2121220b2b00000000000000000000000000050c1414191d1d202022270b2b000000000000000000000009141414161c1e1e1e212226280d2a00000000000000000000050e101014151a1c1d1f1f2121230e2b0000000000000000000c0c0f0f1115181a1b1e1e1f1f22260f2b0000000000000c0d0d0d0d10101416191b1c1e1e1e212427122a0000080b0d0d0e0e0e0e11111616161c1c1c1f1f222527271628000303090c0c0e0e0f0f0f0f111111171b1d1d1d20202222172900000000020c0c0f0f0f0f0f0f0f12151a1a1d1e1e202023142900000000000c0e10100f1010101016161a1c1d1e1e1e24241328000000000f0f101010111111111617191c1f1f1f1f24242414260c0d0f0e0f1111121212121517171d1f1f1f1f1f232323231823000000000d0e10120f1111121212181c1e1e1e1e1e1e1e1e1424000000000000000c0c0f0f12131313161c1a1f1f1f1f1f1f112500000000000000000c0c0f0f0f141416161b1f1f1f1f1f201025000000000000000000000c0c0c13141414181d1d1e1e1e200e260000000000000000000000000f0f14141419191c1c1c1f200c26000000000000000000000c0c0f0f1414141919191d1f1f210e250000000000000000000000000c0c0f0f141414141a1d1d200c26000000000000000000000000000c0c0c151515151a1a1c1f0b2600000000000000000000000000000c131515151518191d200a250000000000000000000000000000000e111111141a1e20200923000000000000000000000000000000000c111112131a1e1e0824000000000000000000000000000000000c0c0d1213191b1c0824000000000000000000000000000007080a0d0f141419191d0a230000000000000000000000020b0b0b0b11101012141a1d1d0d2100000000000000000000000c0c0c10111113151a1a1c1c1c0d1e0000000000000000000000000b0b0b0c0c101115151919190c1f00000000000000000000000000000c080d0d1111121414160a1f000000000000000000000000000008080d0c0d11111111170a1e000000000000000000000000000b0c0c0c0c0c0c121217170b1c00000000000000000000090c0d0d0d0d0d0d1212121516140e1900000000000000000d030c0d0d0d0d0d0d0d111011110f0c1017000000000000000000000002080c0c0b0c090c0c0c0c0c0c0d1900000000000000000000000000000a040a08080a08080a0a0a1b000000000000000000000000000000000b05060b0808030b081d00000000000000000000000000000000000003040b04060306200000000000000000000000000000000000000000000000010122)
  | 5,3 => (39,129,128,0x4646024600000000000000000000004343430347000000000000000000003d3e3e3e04480000000000000000003a3b3e3f3f05490000000000000032393b3d3f3f4607490000000000002c2d373b3b3e3e41084a00000000002b2b2d343a3c3c3c41094b0000002427272c2f383a3b3d40460b4b00001e1f2325272e3438393c3e410c4c15191a1e23252d2f3337393d40440e4c14192324242e2e34343b3e3f44490e4b00001e1f2425252f2f353d3d3f440c4c000000191f25252d2d303b3b3e430b4d0000141a26262c2e2e363a3a3f460c4d00000000212121212e3138383d410a4e000000001c1e1e212133393c3f420a4e00001719191d1e1e363a3c3d46490c4d00000016161819191f373a3b41440b4e000011111116161a1a363b3f42450c4e0e0e0e1111171719383a3e4047490e4d000e0e1216183739394244474a4a0d4b000000000f1517191d3e424245450a4c0000000000001214183b40404343084d0000000000000f14163c3e414144084d0000000000000c0e10153c3e3f3f084e00000000000000000d153a3a4046064e000000000000000013193e414647064d00000000000000000016393f4142054e00000000000000000d173e404247064e0000000000000000163e40424547064d000000000000133a3e4042464648084b0000000000001016163b3f414143084c0000000000000f11173a40404246084c000000000c0c10173b3f3f4145450a4b000a0a0d15163b3c4040404646460d490b1016373c4040414141464646460e4600000f19373c3e404141414141410c470000001118373b3d4042424242420b480000000b121b36383e41414242420b4900000000121c373b3f3f414141440a490000000000141b363c3c3f3f3f44094a00000000000e151937373c3c3c43094b000000000010181a373737374144094b00000000000c1315193838383e43094c000000000b1012141936383941420a4c000000001011191a1c393e4042470a4b00000000000f141a1a1a393d3f46094c00000000000e111b1b1b1b383a42094d00000000000f1616161b1b393d44094d00000000000e13131316161c373e094e000000000e1111111313171b36400a4e0000001010101111141a1c3740470b4d00000010101010101215171b3a410b4e00001111111111111214161b39430c4e0c0c0c0c1111111212161b3c42470e4d000c0c0c12121216173c3d4548480d4b000000000d0d111313173b4246460a4c0000000000000c101212183b4143084d0000000000000f111113173c3c42084d0000000000000a0c0c101214183f084e00000000000000000b0d1012143c064e00000000000000000b1012143b45064d000000000000000000101113193c054e00000000000000000b0c1114393f064e00000000000000000c1218183d45064d000000000000131314163d424446084b0000000000000e111114163c3e43084c0000000000000f0f1212173a3e40084c000000000d0d10101435393b3d430a4b0008080b0e1019191b3a3c4044440d49090b1214181a393b3b41414444440e4600000d1013171c38383c3c4141410c470000000e1117181b3339393a3c3c0b480000090c1516181c34343539393b0c4800000000101316191f31313434360a490000000011151a1a2124313131310a4900000c1318181c2424262c2c383e0c480000000f1417172225252d2d33390b4900000e1315151d23232d2d2e33340c49090e1314171e1e24242e2e2f393e0e480e1215191b1f23252d2f3438393d0e470000111416191a1e242b2d2f33340c490000000c121517181a23262b2b2e0b4b000000000011161616181e252727094d00000000000011141417171b2526084f000000000000000c1313151719200751000000000000000000131314171805530000000000000000000014141415045500000000000000000000000f0f0f03570000000000000000000000000c0c0259)
  | 5,4 => (167,168,24,0x5201a0)
  | 6,1 => (4,94,240,0x1a011a00000000000000000000000000000000000000000000000000001a1b021b00000000000000000000000000000000000000000000000000171a1b031c000000000000000000000000000000000000000000000011181b1c1c051c0000000000000000000000000000000000000000000009101a1a1c1d061d000000000000000000000000000000000000000000070b181b1b1b1d071e00000000000000000000000000000000000000080a1219191c1c1c1e091e0000000000000000000000000000000000000508101518191c1d1d1d0a1f000000000000000000000000000000000308101617191c1d1d1e1e1e0c1f00000000000000000000000000020511151517191b1d1e1e1e1e1e1e0f1e0000000000000000000000000002060a12121618181a1d1f1f1f1f1f0f1f000000000000000000000000000304070707171717191b1e1e1f1f200f2000000000000000000000000000000305050514171818181c1c1e20200e21000000000000000000000000000304040404171818191919202121210f2100000000000000000000000000000404040404161819191a1f2121220e22000000000000000000000000000005050505050515181a1a1d2020220e2300000000000000000000000000000000040404041619191a1d2121230c23000000000000000000000000000000000000040404171719212122220a24000000000000000000000000000000000000050505141e20202223230a2400000000000000000000000000000000030305051d1d1e21232323230c2300000000000000000000000000000000000003060a12121f222424240a24000000000000000000000000000000000000030407070a1c202324240a2500000000000000000000000000000000000003050507141b212323250a25000000000000000000000000000000000000030404060a17212121240a26000000000000000000000000000000000000040405071222222222250a26000000000000000000000000000000000505050720202323232325250c2500000000000000000000000000000000000005080c232323232323230a26000000000000000000000000000000000005060922242424242424240b26000000000000000000000000000000000609222324242424242424240c2500000000000000000000000000061e202222232323232323232323230f2300000000000000000000000000070b1c1e1e212424242424242424240f240000000000000000000000000008090c0c0c1e2222242424252525250f250000000000000000000000000002080a0a0a191f1f222222252525250f260000000000000000000000000008090909091c1d1d1f1f21242426260f26000000000000000000000000000209090909091b1d1e1e1e1e2326270f2700000000000000000000000000000a0a0a0a0a0a1a1d1f1f1f1f25270e2800000000000000000000000000040404090909091b1e1e1f222526280f280000000000000000000000000000000003030909091c1c1e1e2327270c290000000000000000000000000000000000030a0a0a191c1c222728280b290000000000000000000000000000000008080a0a161a1c25282828280c28000000000000000000000000000000000202080b0f171d24272929290c2900000000000000000000000000000000000008090c0c0f25252829290a2a000000000000000000000000000000000002080a0a0c23262628282a0b2a0000000000000000000000000000000000000809090b2324262626290a2b00000000000000000000000000000000000209090a0c23272727272a0b2b000000000000000000000000000000000a0a0a0c1823252528282a2a0c2a0000000000000000000000000000000004040a0d11202222272828280c2b00000000000000000000000000000000000a0b0e191f2223272929290b2b000000000000000000000000000000040b0e1a2021232627292929290d2a000000000000000000000000000b0f1b1f1f212325272828282828280f28000000000000000000000000000c141c2020222224242929292929290f2900000000000000000000000000111b1c2021212323232729292929290f2a00000000000000000000000f0f171b1e1e222424242427272828282a112a00000000000000000000090e0e0f181b1c2023242424242426262629122b0000000000000000000008090e1018181d212323232323232323272a122b000000000000000000000a101212191e212124242424242424282a2a122a000000000000000000000a0e1010121a1e1e22242424242425252828122b00000000000000000000080a0f10131a1a1f22222323232525252529122b0000000000000000000009101314141b1f1f21212124262626262929122a000000000000000010111513151b1b1e1e1e222526262626262828281428000000000000000011151115130f151a1a1a1f2325252525252525251429000000000000000b1114120d14141414081b20232325262626262626152900000000000015120c150500020415150720202426262526262626261628000000070c160000000000000103051c21242424252525252525252519260800000000000000000001061d2121232323232323232323232323231c2300000000000000000000000204041d20202024242424242424242424112400000000000000000000000001010409091c21242424242424242424102500000000000000000000000000010505061d212123232323232323250f250000000000000000000000000000020202051b1d20202021212121240e26000000000000000000000000000000000202171c1c1c1e1e1e1e22250c26000000000000000000000000000000000308160a111a1a1a1f2325250c250000000000000000000000000000000001040606140c0c141b2023230c260000000000000000000000000000000001031507090915151c2020240c260000000000000000000000000000011602050716161616081c2124240e25000000000000000000000101010205161616160616161d2121232323122300000000000000000000000002021717171703171717041d1d20202010240000000000000000000000011701010101171717021717051c1c1c211124000000000000000000000000000000000000000002160516161d2121082300000000000000000000000000000000000003041717171d1d2020200a210000000000000000000000000000001717170317171c1c1c1e1e1e1e0d1e0000000000000000000000000000000000000016031616161a1a1a1a091f0000000000000000000000000000000000000014041414141414141b091f00000000000000000000000000000000000001151515151515151b1b0a1e000000000000000000000000000000151504151515151515151a1a1a0d1c000000000000000000000000001414011405141414141414141414180f1c000000000000000000000000000000001202021212121212121212120c1e000000000000000000000000000000000001010f07070f0f0f0f0a0f0b2000000000000000000000000000000000000000000204041010100210082200000000000000000000000000000000000000000000000210101002052500000000000000000000000000000000000000000000000f0f0f010f0526)
  | 6,2 => (46,133,136,0x4545470348000000000000000000000044444446044900000000000000000040414445454506490000000000003e3f4144454546464609480000393d3d3f4143454646464646460d46002e323a3a3e4040424547474747470e472b2c2f2f2f3f3f3f414346464747470f48252b2d2d2d3c3f40404044444646460f492b2c2c2c2c3f4040414141444444490f49252c2c2c2c2c3e40414141414141480f4a002d2d2d2d2d2d3d404242424242460e4b272727272c2c2c3e4141424242434a0f4b232323232626262c3f3f41414144480f4c00000022222226263c3f3f3f44454a0c4c000000002222272b2b3c4345484b4b0b4b0000000000002329292b4145454949094c000000000000002323252945464646084d0000000000001f1f2123434646474b094d0000000000000000001f2245454748064e00000000000000000000204646484b054e000000000000000000222446484a4c064d0000000000000000001e2023474749064e000000000000000000001f4646484a054e000000000000000000464647474b4b064d0000000000001f45454648484b4b4b094b000000000000002525254648484848084c000000000000002121214447494949084d0000000000001e1e1e21214849494a094d0000000000000000001e1e2248484a064e000000000000000000001f4646494a054e00000000000000000020224749494b064d0000000000000000001d1f2147474a064e000000000000000000001e46464649054e00000000000000000021444447474a064d0000000000001e4545454548484a4a094b000000000000002323464646464848084c000000000000202046464646464646094c000000001e1e2145474747474747470b4b0000001f24454647474747474747470c492141434545464646464646464646460f461f263f4141444747474747474747470f4700232c2c2c414545474747474747470e480021282828284242454545464646460e492025252525272735424244444444490f490023232323242424272741414141480e4a00222222222222222424283d3d3d460e4b2222222222222222222528282a434a0f4b2323232323232323232324242628480f4c00000022222222222222222324454a0c4c000000002222222222222224484b4b0b4b000000000000232323232323234949094c000000000000002121232323234646084d0000000000001f1f2121242424244b094d0000000000000000001f2222252548064e00000000000000000000202323234b054e0000000000000000001f2222484a4c064d0000000000000000001e2020224749064e000000000000000000001f2023234a054e0000000000000000001f2121474b4b064d0000000000001f20202148484b4b4b094b000000000000002020202225484848084c000000000000002121212123444444084d0000000000001e1e1e21212324244a094d0000000000000000001e1e22222323064e000000000000000000001f2123234a054e00000000000000000020222246494b064d0000000000000000001d1f21234547064e000000000000000000001e21232349054e00000000000000000021222424474a064d0000000000001e2223232646484a4a094b000000000000002323232440444646084c00000000000020202424283e404046094c000000001e1e2124262d3e3e4247470b4b0000001f24252a2a2a2d43434747470c4921252828282a2a3d434343464646460f461f2627272728282b3d3d3d424242420f4700232727272727292c3c3c3c3c3c3c0e4821282828282828292b3d3d3d3d3d440f482025252528282829292a3d3d3d3d3e0f4923232325252929292a2d3c3c3c3e440f49222222232326282a2a2a3a3a3a3d3e0f4a002222222222242729292b2f2f373b0e4c00002323232323232426282a2c2c300d4e000000000000232323242425282a2b0950000000000000000000242424252829065200000000000000000000002325252504540000000000000000000000002224240356)
  | 6,3 => (178,179,24,0x6901a0)
  | 7,1 => (51,140,136,0x464602470000000000000000000044464646460546000000000000000000424245474747064700000000000000004343434346474707480000000000003c3c4344444446464809480000000000393939444444444444470a490000003939393939454545454545480c493a3a3a3a3a3a3a46464646464648480f483838383838383838383939464646460f490000373737373737373747474747470d490000373737373737374747474747470d483838383838383838464646464646460f463535353737373737384747474747470f470000003434373737374848484848480c480000000000344848484848484848480a490000000000353549494949494949490a4900000000003333354949494949494a0a4a00000000000000333648484848484a084b00000000000000344949494949494b084b000000000000003335353536364a4a084c0000000000000034343434344a4b4b084c00000000003434343434344b4b4b4b0a4b0000000000353535353535354c4c4c0a4c000000000000000034343434344c4c074d000000000000000000343434344b4d064d00000000000000000000353535354c054e000000000000000000333335354a4d064e000000000000000000334a4b4b4d4d064d00000000000000000000344b4b4b4b054e00000000000000000033354c4c4c4c064e000000000000000034344c4c4c4c4c074d00000000003434344b4b4b4b4b4b4b0a4b0000000000353535354c4c4c4c4c4c0a4c0000000000000035354a4c4c4c4c4c084d0000000000000036364a4a4b4b4b4d084d00000000000000353737374949494c084e000000000000003638383838384a4d084e0000000000363737373737374b4d4d0a4d000000000037373737373737374b4b0a4e00000000004848484848484848484c0a4e000000494949494949494949494c4c0c4d4949494949494949494949494b4b4b0f4b4848484848484848484848484848480f4c0000004949494949494949494949490c4c0000000037373737374049494949490b4b0000003737373737373737373737370c493838383838383838383838383838380f463535353737373737373737373737370f470000003434373737373737373737370c480000000000343838383838383838380a490000000000353549494949494949490a4900000000003333354949494949494a0a4a00000000000000333648484848484a084b00000000000000343737374949494b084b000000000000003335353536364a4a084c000000000000003434343434364b4b084c00000000003434343434344b4b4b4b0a4b0000000000353535353535354c4c4c0a4c000000000000000034343434344c4c074d000000000000000000343434344b4d064d00000000000000000000353535354c054e00000000000000000033333535364d064e00000000000000000033364b4b4d4d064d00000000000000000000344b4b4b4b054e00000000000000000033354c4c4c4c064e000000000000000034344c4c4c4c4c074d00000000003434344b4b4b4b4b4b4b0a4b0000000000353535354c4c4c4c4c4c0a4c000000000000003535364c4c4c4c4c084d0000000000000036364a4a4b4b4b4d084d00000000000000353737373737374c084e000000000000003638383838384a4d084e0000000000363737373737374b4d4d0a4d000000000037373737373737374b4b0a4e00000000003838383838383838384c0a4e000000383838383838494949494c4c0c4d3939393939394849494949494b4b4b0f4b3a3a3a3a3a3a3a48484848484848480f4c0000393939393939494949494949490d4c0000393939393949494949494949490d4b3a3a3a3a47474848484848484848480f4938383a3a3a3a3a3a464646464646460f4a000000383b3b3b3b3b3b47474747470c4c0000000000393c3c3c3c3c3c4747470a4e000000000000383a3a3c3c3c3d44440950000000000000000039393a3d3d3d3d07520000000000000000003939393b3e3e0654000000000000000000003a3a3a3a3c0556000000000000000000000000003a3a0258)
  | 7,2 => (190,191,24,0x8001a0)
  | 8,1 => (178,179,24,0x8f01a0)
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
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 77 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 77 12 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 89 rfl
    (every_append 89 (every_append 77 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 101 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 101 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_2 : Holds (everyFrom (RO 2 5) 122 7 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 129 rfl
    (every_append 129 (every_append 122 (every_append 101 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl) v_2_5_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 169 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 169 rfl
    (every_append 169 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 43 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 60 41 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 60 (every_append 43 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 65 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 65 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 77 47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 124 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_4 : Holds (everyFrom (RO 3 4) 138 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_5 : Holds (everyFrom (RO 3 4) 145 4 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_append 145 (every_append 138 (every_append 124 (every_append 77 (every_append 65 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl) v_3_4_5.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 26 34 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 26 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 34 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 41 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 70 22 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 70 (every_append 41 (every_append 34 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 50 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 56 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 84 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_4 : Holds (everyFrom (RO 4 3) 103 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_5 : Holds (everyFrom (RO 4 3) 118 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_6 : Holds (everyFrom (RO 4 3) 122 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_7 : Holds (everyFrom (RO 4 3) 128 3 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_append 128 (every_append 122 (every_append 118 (every_append 103 (every_append 84 (every_append 56 (every_append 50 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl) v_4_3_4.out rfl) v_4_3_5.out rfl) v_4_3_6.out rfl) v_4_3_7.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 175 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 175 rfl
    (every_append 175 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 19 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 25 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 30 29 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 59 rfl
    (every_append 59 (every_append 30 (every_append 25 (every_append 19 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 24 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 30 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 33 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 36 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 47 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_6 : Holds (everyFrom (RO 5 1) 66 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_7 : Holds (everyFrom (RO 5 1) 83 8 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 91 rfl
    (every_append 91 (every_append 83 (every_append 66 (every_append 47 (every_append 36 (every_append 33 (every_append 30 (every_append 24 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 44 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 49 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 58 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_4 : Holds (everyFrom (RO 5 2) 74 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_5 : Holds (everyFrom (RO 5 2) 84 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_6 : Holds (everyFrom (RO 5 2) 107 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_7 : Holds (everyFrom (RO 5 2) 113 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_8 : Holds (everyFrom (RO 5 2) 118 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_9 : Holds (everyFrom (RO 5 2) 125 4 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 129 rfl
    (every_append 129 (every_append 125 (every_append 118 (every_append 113 (every_append 107 (every_append 84 (every_append 74 (every_append 58 (every_append 49 (every_append 44 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl) v_5_2_4.out rfl) v_5_2_5.out rfl) v_5_2_6.out rfl) v_5_2_7.out rfl) v_5_2_8.out rfl) v_5_2_9.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 168 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 168 rfl
    (every_append 168 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 19 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 28 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 32 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 35 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 38 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_6 : Holds (everyFrom (RO 6 0) 41 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_7 : Holds (everyFrom (RO 6 0) 47 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_8 : Holds (everyFrom (RO 6 0) 56 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_9 : Holds (everyFrom (RO 6 0) 62 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_10 : Holds (everyFrom (RO 6 0) 72 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_11 : Holds (everyFrom (RO 6 0) 80 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_12 : Holds (everyFrom (RO 6 0) 85 9 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_append 85 (every_append 80 (every_append 72 (every_append 62 (every_append 56 (every_append 47 (every_append 41 (every_append 38 (every_append 35 (every_append 32 (every_append 28 (every_append 19 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl) v_6_0_8.out rfl) v_6_0_9.out rfl) v_6_0_10.out rfl) v_6_0_11.out rfl) v_6_0_12.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 51 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 55 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 69 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_4 : Holds (everyFrom (RO 6 1) 86 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_5 : Holds (everyFrom (RO 6 1) 96 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_6 : Holds (everyFrom (RO 6 1) 118 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_7 : Holds (everyFrom (RO 6 1) 122 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_8 : Holds (everyFrom (RO 6 1) 125 8 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 133 rfl
    (every_append 133 (every_append 125 (every_append 122 (every_append 118 (every_append 96 (every_append 86 (every_append 69 (every_append 55 (every_append 51 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl) v_6_1_5.out rfl) v_6_1_6.out rfl) v_6_1_7.out rfl) v_6_1_8.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 179 rfl
    (every_append 179 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 57 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 57 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 62 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_3 : Holds (everyFrom (RO 7 0) 70 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_4 : Holds (everyFrom (RO 7 0) 94 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_5 : Holds (everyFrom (RO 7 0) 103 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_6 : Holds (everyFrom (RO 7 0) 121 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_7 : Holds (everyFrom (RO 7 0) 129 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_8 : Holds (everyFrom (RO 7 0) 133 7 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_append 133 (every_append 129 (every_append 121 (every_append 103 (every_append 94 (every_append 70 (every_append 62 (every_append 57 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl) v_7_0_4.out rfl) v_7_0_5.out rfl) v_7_0_6.out rfl) v_7_0_7.out rfl) v_7_0_8.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 191 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 191 rfl
    (every_append 191 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

namespace N160

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 168 | 3 => 203 | 4 => 174 | 5 => 167 | 6 => 178 | 7 => 190 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 13 | 3 => 31 | 4 => 59 | 5 => 82 | 6 => 105 | 7 => 128 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 160 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 13)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 13) (Nat.pow 2 31)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82) (Nat.pow 2 105)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl, show cb 6 = 105 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 0) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82) (Nat.pow 2 105) (Nat.pow 2 128)

theorem comp7 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl, show cb 6 = 105 from rfl, show cb 7 = 128 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))



set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r108_110 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r110_112 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r112_113 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r115_116 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r119_121 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_124_r82_113 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 113) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_124_r113_124 : Holds (levelK K4 (Nat.pow 2 113) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_126_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_126_r124_126 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_128_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r116_118 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r118_120 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r120_122 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r122_124 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_129_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r108_110 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r110_112 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r121_123 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_128_r82_125 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_128_r125_128 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_130_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r116_118 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r122_124 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_131_r130_131 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r108_110 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r110_112 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_112_r82_109 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 109) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 112)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_112_r109_112 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 112)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r115_116 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_120_r82_118 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 118) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_120_r118_120 : Holds (levelK K4 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r123_125 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_128_r82_116 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 116) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_128_r116_128 : Holds (levelK K4 (Nat.pow 2 116) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_130_r82_126 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_130_r126_130 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_132_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r114_115 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r115_117 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r117_119 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r119_121 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r124_126 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r130_131 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_133_r132_133 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r108_110 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r110_112 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_116_r82_114 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 114) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 116)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_116_r114_116 : Holds (levelK K4 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 116)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_124_r82_120 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_124_r120_124 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r125_127 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_128_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_128_r124_128 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_130_r82_121 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_130_r121_130 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_132_r82_128 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_132_r128_132 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_134_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r105_110 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r110_113 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r115_117 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r126_128 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r130_131 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r132_133 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_135_r134_135 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r108_111 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r111_112 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r112_113 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r115_116 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_120_r82_102 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 102) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_120_r102_116 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 116) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_120_r116_120 : Holds (levelK K4 (Nat.pow 2 116) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_124_r82_120 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_124_r120_124 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r127_129 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_130_r82_127 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_130_r127_130 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_132_r82_120 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_132_r120_132 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_134_r82_127 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_134_r127_134 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_136_r135_136 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r116_118 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r118_120 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_122_r82_121 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 122)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_122_r121_122 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 122)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r128_130 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r130_131 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r132_133 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_133_r82_132 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_133_r132_133 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_134_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_134_r133_134 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_r135_136 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_136_r82_135 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_137_136_r135_136 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r108_111 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r111_113 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r115_116 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_124_r82_115 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 115) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_124_r115_124 : Holds (levelK K4 (Nat.pow 2 115) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_128_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_128_r124_128 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r129_131 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_132_r82_122 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 122) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_132_r122_132 : Holds (levelK K4 (Nat.pow 2 122) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_134_r82_123 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 123) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_134_r123_134 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_r135_136 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_136_r82_126 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_136_r126_136 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_137_r82_136 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_138_137_r136_137 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r105_110 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r110_113 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r113_116 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r116_118 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_126_r82_125 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_126_r125_126 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r130_132 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r132_133 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_134_r82_129 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_134_r129_134 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_135_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_135_r133_135 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_136_r82_135 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_136_r135_136 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_137_r82_135 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_137_r135_137 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_138_r82_134 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_138_r134_138 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r108_110 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r110_112 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r112_113 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r115_117 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_120_r82_107 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 107) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_120_r107_120 : Holds (levelK K4 (Nat.pow 2 107) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 120)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_124_r82_120 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_124_r120_124 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_128_r82_109 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 109) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_128_r109_124 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_128_r124_128 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_130_r82_126 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_130_r126_130 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_r131_133 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_133_r82_131 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_133_r131_133 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_134_r82_128 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_134_r128_134 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_135_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_135_r133_135 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_136_r82_113 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 113) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_136_r113_127 : Holds (levelK K4 (Nat.pow 2 113) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_136_r127_136 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_137_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_137_r133_137 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_138_r82_128 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_138_r128_138 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_139_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_139_r133_139 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r112_114 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r114_116 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r116_118 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r118_120 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r120_122 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r126_127 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_130_r82_121 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_130_r121_130 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r132_134 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_134_r82_132 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_134_r132_134 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r135_136 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_r136_137 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_137_r82_131 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_137_r131_137 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_138_r82_131 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_138_r131_138 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_139_r82_136 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_139_r136_139 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_140_r82_131 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_140_r131_140 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r105_108 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r108_111 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r111_113 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r113_115 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r115_116 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r116_117 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r117_118 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r118_119 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r119_120 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r120_121 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_124_r82_115 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 115) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_124_r115_124 : Holds (levelK K4 (Nat.pow 2 115) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 124)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_126_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_126_r124_126 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_128_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_128_r124_128 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_130_r82_127 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_130_r127_130 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_132_r82_112 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 112) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_132_r112_127 : Holds (levelK K4 (Nat.pow 2 112) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_132_r127_132 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_r133_135 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_135_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_135_r133_135 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_136_r82_127 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_136_r127_136 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_137_r82_133 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_137_r133_137 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_138_r82_124 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_138_r124_138 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_139_r82_136 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_139_r136_139 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_140_r82_120 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 120) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_140_r120_137 : Holds (levelK K4 (Nat.pow 2 120) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_140_r137_140 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_141_r82_135 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_141_r135_141 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r105_109 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r109_112 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r112_115 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r115_117 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r117_119 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r119_121 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r121_122 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r122_123 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r123_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r124_125 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r125_126 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_126_r82_125 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_126_r125_126 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r127_128 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r128_129 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r129_130 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r130_131 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r131_132 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r132_133 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r133_134 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_134_r82_119 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 119) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_134_r119_134 : Holds (levelK K4 (Nat.pow 2 119) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_r135_136 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_136_r82_134 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_136_r134_136 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_137_r82_136 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_137_r136_137 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_138_r82_134 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_138_r134_138 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_139_r82_129 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_139_r129_139 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_140_r82_130 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_140_r130_140 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_141_r82_136 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_141_r136_141 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_142_r82_129 : Holds (levelK K4 (Nat.pow 2 82) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_142_r129_142 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b152_128_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with low | high
  ·
    exact R4 c b152_128_124_r82_113.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_128_124_r113_124.out (by omega) (by omega) hf hst

theorem b152_128_126 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) (Nat.pow 2 126)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_128_126_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_128_126_r124_126.out (by omega) (by omega) hf hst

theorem b152_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 128 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 118 with low | high
  ·
    rcases Nat.lt_or_ge a 113 with low | high
    ·
      rcases Nat.lt_or_ge a 110 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_128_r105_108.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r108_110.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 112 with low | high
        ·
          exact R5 c b152_128_r110_112.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r112_113.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 116 with low | high
      ·
        rcases Nat.lt_or_ge a 115 with low | high
        ·
          exact R5 c b152_128_r113_115.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r115_116.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 117 with low | high
        ·
          exact R5 c b152_128_r116_117.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r117_118.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 123 with low | high
    ·
      rcases Nat.lt_or_ge a 121 with low | high
      ·
        rcases Nat.lt_or_ge a 119 with low | high
        ·
          exact R5 c b152_128_r118_119.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r119_121.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with low | high
        ·
          exact R5 c b152_128_r121_122.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_128_r122_123.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with low | high
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_128_r123_124.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 124 := by omega
          exact b152_128_124 c hst
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_128_r125_126.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with low | high
          ·
            obtain rfl : a = 126 := by omega
            exact b152_128_126 c hst
          ·
            exact R5 c b152_128_r127_128.out (by omega) (by omega) hf hst

theorem b152_129 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 129 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 129)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    rcases Nat.lt_or_ge a 114 with low | high
    ·
      rcases Nat.lt_or_ge a 109 with low | high
      ·
        exact R5 c b152_129_r105_109.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 112 with low | high
        ·
          exact R5 c b152_129_r109_112.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_129_r112_114.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 116 with low | high
      ·
        exact R5 c b152_129_r114_116.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_129_r116_118.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_129_r118_120.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with low | high
    ·
      rcases Nat.lt_or_ge a 122 with low | high
      ·
        exact R5 c b152_129_r120_122.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_129_r122_124.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_129_r124_125.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with low | high
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_129_r125_126.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_129_r126_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with low | high
        ·
          exact R5 c b152_129_r127_128.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_129_r128_129.out (by omega) (by omega) hf hst

theorem b152_130_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with low | high
  ·
    exact R4 c b152_130_128_r82_125.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_130_128_r125_128.out (by omega) (by omega) hf hst

theorem b152_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 130 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    rcases Nat.lt_or_ge a 114 with low | high
    ·
      rcases Nat.lt_or_ge a 110 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_130_r105_108.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r108_110.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 112 with low | high
        ·
          exact R5 c b152_130_r110_112.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r112_114.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with low | high
      ·
        rcases Nat.lt_or_ge a 116 with low | high
        ·
          exact R5 c b152_130_r114_116.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r116_117.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_130_r117_118.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with low | high
          ·
            exact R5 c b152_130_r118_119.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_130_r119_120.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 125 with low | high
    ·
      rcases Nat.lt_or_ge a 123 with low | high
      ·
        rcases Nat.lt_or_ge a 121 with low | high
        ·
          exact R5 c b152_130_r120_121.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r121_123.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_130_r123_124.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r124_125.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 127 with low | high
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_130_r125_126.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_130_r126_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with low | high
        ·
          exact R5 c b152_130_r127_128.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 129 with low | high
          ·
            obtain rfl : a = 128 := by omega
            exact b152_130_128 c hst
          ·
            exact R5 c b152_130_r129_130.out (by omega) (by omega) hf hst

theorem b152_131 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 131 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with low | high
  ·
    rcases Nat.lt_or_ge a 116 with low | high
    ·
      rcases Nat.lt_or_ge a 112 with low | high
      ·
        rcases Nat.lt_or_ge a 109 with low | high
        ·
          exact R5 c b152_131_r105_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r109_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 114 with low | high
        ·
          exact R5 c b152_131_r112_114.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r114_116.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with low | high
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_131_r116_118.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r118_119.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with low | high
        ·
          exact R5 c b152_131_r119_120.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r120_121.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 126 with low | high
    ·
      rcases Nat.lt_or_ge a 124 with low | high
      ·
        rcases Nat.lt_or_ge a 122 with low | high
        ·
          exact R5 c b152_131_r121_122.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r122_124.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with low | high
        ·
          exact R5 c b152_131_r124_125.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r125_126.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with low | high
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          exact R5 c b152_131_r126_127.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_131_r127_128.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with low | high
        ·
          exact R5 c b152_131_r128_129.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with low | high
          ·
            exact R5 c b152_131_r129_130.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_131_r130_131.out (by omega) (by omega) hf hst

theorem b152_132_112 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 112 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 112)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 109 with low | high
  ·
    exact R4 c b152_132_112_r82_109.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_132_112_r109_112.out (by omega) (by omega) hf hst

theorem b152_132_120 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 120 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 120)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 118 with low | high
  ·
    exact R4 c b152_132_120_r82_118.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_132_120_r118_120.out (by omega) (by omega) hf hst

theorem b152_132_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 116 with low | high
  ·
    exact R4 c b152_132_128_r82_116.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_132_128_r116_128.out (by omega) (by omega) hf hst

theorem b152_132_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with low | high
  ·
    exact R4 c b152_132_130_r82_126.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_132_130_r126_130.out (by omega) (by omega) hf hst

theorem b152_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    rcases Nat.lt_or_ge a 115 with low | high
    ·
      rcases Nat.lt_or_ge a 110 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_132_r105_108.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_132_r108_110.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 112 with low | high
        ·
          exact R5 c b152_132_r110_112.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 113 with low | high
          ·
            obtain rfl : a = 112 := by omega
            exact b152_132_112 c hst
          ·
            exact R5 c b152_132_r113_115.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with low | high
      ·
        rcases Nat.lt_or_ge a 116 with low | high
        ·
          exact R5 c b152_132_r115_116.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_132_r116_117.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_132_r117_118.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with low | high
          ·
            exact R5 c b152_132_r118_119.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_132_r119_120.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 126 with low | high
    ·
      rcases Nat.lt_or_ge a 122 with low | high
      ·
        rcases Nat.lt_or_ge a 121 with low | high
        ·
          obtain rfl : a = 120 := by omega
          exact b152_132_120 c hst
        ·
          exact R5 c b152_132_r121_122.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          exact R5 c b152_132_r122_123.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with low | high
          ·
            exact R5 c b152_132_r123_125.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_132_r125_126.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with low | high
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          exact R5 c b152_132_r126_127.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with low | high
          ·
            exact R5 c b152_132_r127_128.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 128 := by omega
            exact b152_132_128 c hst
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          exact R5 c b152_132_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with low | high
          ·
            obtain rfl : a = 130 := by omega
            exact b152_132_130 c hst
          ·
            exact R5 c b152_132_r131_132.out (by omega) (by omega) hf hst

theorem b152_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with low | high
  ·
    rcases Nat.lt_or_ge a 115 with low | high
    ·
      rcases Nat.lt_or_ge a 112 with low | high
      ·
        rcases Nat.lt_or_ge a 109 with low | high
        ·
          exact R5 c b152_133_r105_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r109_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 114 with low | high
        ·
          exact R5 c b152_133_r112_114.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r114_115.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with low | high
      ·
        rcases Nat.lt_or_ge a 117 with low | high
        ·
          exact R5 c b152_133_r115_117.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r117_119.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with low | high
        ·
          exact R5 c b152_133_r119_121.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with low | high
          ·
            exact R5 c b152_133_r121_122.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_133_r122_123.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with low | high
    ·
      rcases Nat.lt_or_ge a 126 with low | high
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_133_r123_124.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r124_126.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          exact R5 c b152_133_r126_127.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r127_128.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with low | high
      ·
        rcases Nat.lt_or_ge a 129 with low | high
        ·
          exact R5 c b152_133_r128_129.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_133_r129_130.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with low | high
        ·
          exact R5 c b152_133_r130_131.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with low | high
          ·
            exact R5 c b152_133_r131_132.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_133_r132_133.out (by omega) (by omega) hf hst

theorem b152_134_116 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 116 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 116)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with low | high
  ·
    exact R4 c b152_134_116_r82_114.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_134_116_r114_116.out (by omega) (by omega) hf hst

theorem b152_134_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    exact R4 c b152_134_124_r82_120.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_134_124_r120_124.out (by omega) (by omega) hf hst

theorem b152_134_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_134_128_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_134_128_r124_128.out (by omega) (by omega) hf hst

theorem b152_134_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with low | high
  ·
    exact R4 c b152_134_130_r82_121.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_134_130_r121_130.out (by omega) (by omega) hf hst

theorem b152_134_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with low | high
  ·
    exact R4 c b152_134_132_r82_128.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_134_132_r128_132.out (by omega) (by omega) hf hst

theorem b152_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with low | high
  ·
    rcases Nat.lt_or_ge a 116 with low | high
    ·
      rcases Nat.lt_or_ge a 110 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_134_r105_108.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_134_r108_110.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 112 with low | high
        ·
          exact R5 c b152_134_r110_112.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 114 with low | high
          ·
            exact R5 c b152_134_r112_114.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_134_r114_116.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with low | high
      ·
        rcases Nat.lt_or_ge a 117 with low | high
        ·
          obtain rfl : a = 116 := by omega
          exact b152_134_116 c hst
        ·
          rcases Nat.lt_or_ge a 118 with low | high
          ·
            exact R5 c b152_134_r117_118.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_134_r118_119.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with low | high
        ·
          exact R5 c b152_134_r119_120.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            exact R5 c b152_134_r120_121.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_134_r121_122.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 128 with low | high
    ·
      rcases Nat.lt_or_ge a 124 with low | high
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          exact R5 c b152_134_r122_123.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_134_r123_124.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with low | high
        ·
          obtain rfl : a = 124 := by omega
          exact b152_134_124 c hst
        ·
          rcases Nat.lt_or_ge a 127 with low | high
          ·
            exact R5 c b152_134_r125_127.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_134_r127_128.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with low | high
      ·
        rcases Nat.lt_or_ge a 129 with low | high
        ·
          obtain rfl : a = 128 := by omega
          exact b152_134_128 c hst
        ·
          rcases Nat.lt_or_ge a 130 with low | high
          ·
            exact R5 c b152_134_r129_130.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 130 := by omega
            exact b152_134_130 c hst
      ·
        rcases Nat.lt_or_ge a 132 with low | high
        ·
          exact R5 c b152_134_r131_132.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with low | high
          ·
            obtain rfl : a = 132 := by omega
            exact b152_134_132 c hst
          ·
            exact R5 c b152_134_r133_134.out (by omega) (by omega) hf hst

theorem b152_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with low | high
  ·
    rcases Nat.lt_or_ge a 118 with low | high
    ·
      rcases Nat.lt_or_ge a 113 with low | high
      ·
        rcases Nat.lt_or_ge a 110 with low | high
        ·
          exact R5 c b152_135_r105_110.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_135_r110_113.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 115 with low | high
        ·
          exact R5 c b152_135_r113_115.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 117 with low | high
          ·
            exact R5 c b152_135_r115_117.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_135_r117_118.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with low | high
      ·
        rcases Nat.lt_or_ge a 119 with low | high
        ·
          exact R5 c b152_135_r118_119.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_135_r119_120.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with low | high
        ·
          exact R5 c b152_135_r120_121.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with low | high
          ·
            exact R5 c b152_135_r121_122.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_135_r122_123.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with low | high
    ·
      rcases Nat.lt_or_ge a 125 with low | high
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_135_r123_124.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_135_r124_125.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_135_r125_126.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with low | high
          ·
            exact R5 c b152_135_r126_128.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_135_r128_129.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with low | high
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          exact R5 c b152_135_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with low | high
          ·
            exact R5 c b152_135_r130_131.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_135_r131_132.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with low | high
        ·
          exact R5 c b152_135_r132_133.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with low | high
          ·
            exact R5 c b152_135_r133_134.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_135_r134_135.out (by omega) (by omega) hf hst

theorem b152_136_120 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 120 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 120)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 102 with low | high
  ·
    exact R4 c b152_136_120_r82_102.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with low | high
    ·
      exact R4 c b152_136_120_r102_116.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_136_120_r116_120.out (by omega) (by omega) hf hst

theorem b152_136_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    exact R4 c b152_136_124_r82_120.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_136_124_r120_124.out (by omega) (by omega) hf hst

theorem b152_136_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with low | high
  ·
    exact R4 c b152_136_130_r82_127.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_136_130_r127_130.out (by omega) (by omega) hf hst

theorem b152_136_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    exact R4 c b152_136_132_r82_120.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_136_132_r120_132.out (by omega) (by omega) hf hst

theorem b152_136_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with low | high
  ·
    exact R4 c b152_136_134_r82_127.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_136_134_r127_134.out (by omega) (by omega) hf hst

theorem b152_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with low | high
  ·
    rcases Nat.lt_or_ge a 116 with low | high
    ·
      rcases Nat.lt_or_ge a 112 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_136_r105_108.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 111 with low | high
          ·
            exact R5 c b152_136_r108_111.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_136_r111_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 113 with low | high
        ·
          exact R5 c b152_136_r112_113.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 115 with low | high
          ·
            exact R5 c b152_136_r113_115.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_136_r115_116.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with low | high
      ·
        rcases Nat.lt_or_ge a 117 with low | high
        ·
          exact R5 c b152_136_r116_117.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 118 with low | high
          ·
            exact R5 c b152_136_r117_118.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_136_r118_119.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with low | high
        ·
          exact R5 c b152_136_r119_120.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            obtain rfl : a = 120 := by omega
            exact b152_136_120 c hst
          ·
            exact R5 c b152_136_r121_122.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with low | high
    ·
      rcases Nat.lt_or_ge a 125 with low | high
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          exact R5 c b152_136_r122_123.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with low | high
          ·
            exact R5 c b152_136_r123_124.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 124 := by omega
            exact b152_136_124 c hst
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_136_r125_126.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with low | high
          ·
            exact R5 c b152_136_r126_127.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_136_r127_129.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with low | high
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          exact R5 c b152_136_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with low | high
          ·
            obtain rfl : a = 130 := by omega
            exact b152_136_130 c hst
          ·
            exact R5 c b152_136_r131_132.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with low | high
        ·
          rcases Nat.lt_or_ge a 133 with low | high
          ·
            obtain rfl : a = 132 := by omega
            exact b152_136_132 c hst
          ·
            exact R5 c b152_136_r133_134.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            obtain rfl : a = 134 := by omega
            exact b152_136_134 c hst
          ·
            exact R5 c b152_136_r135_136.out (by omega) (by omega) hf hst

theorem b152_137_122 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 122 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 122)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with low | high
  ·
    exact R4 c b152_137_122_r82_121.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_137_122_r121_122.out (by omega) (by omega) hf hst

theorem b152_137_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with low | high
  ·
    exact R4 c b152_137_133_r82_132.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_137_133_r132_133.out (by omega) (by omega) hf hst

theorem b152_137_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_137_134_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_137_134_r133_134.out (by omega) (by omega) hf hst

theorem b152_137_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with low | high
  ·
    exact R4 c b152_137_136_r82_135.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_137_136_r135_136.out (by omega) (by omega) hf hst

theorem b152_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with low | high
  ·
    rcases Nat.lt_or_ge a 118 with low | high
    ·
      rcases Nat.lt_or_ge a 112 with low | high
      ·
        rcases Nat.lt_or_ge a 109 with low | high
        ·
          exact R5 c b152_137_r105_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_137_r109_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 114 with low | high
        ·
          exact R5 c b152_137_r112_114.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 116 with low | high
          ·
            exact R5 c b152_137_r114_116.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_137_r116_118.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 122 with low | high
      ·
        rcases Nat.lt_or_ge a 120 with low | high
        ·
          exact R5 c b152_137_r118_120.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            exact R5 c b152_137_r120_121.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_137_r121_122.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          obtain rfl : a = 122 := by omega
          exact b152_137_122 c hst
        ·
          rcases Nat.lt_or_ge a 124 with low | high
          ·
            exact R5 c b152_137_r123_124.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_137_r124_125.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with low | high
    ·
      rcases Nat.lt_or_ge a 127 with low | high
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_137_r125_126.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_137_r126_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with low | high
        ·
          exact R5 c b152_137_r127_128.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with low | high
          ·
            exact R5 c b152_137_r128_130.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_137_r130_131.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with low | high
      ·
        rcases Nat.lt_or_ge a 132 with low | high
        ·
          exact R5 c b152_137_r131_132.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with low | high
          ·
            exact R5 c b152_137_r132_133.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 133 := by omega
            exact b152_137_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with low | high
        ·
          obtain rfl : a = 134 := by omega
          exact b152_137_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with low | high
          ·
            exact R5 c b152_137_r135_136.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 136 := by omega
            exact b152_137_136 c hst

theorem b152_138_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 115 with low | high
  ·
    exact R4 c b152_138_124_r82_115.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_124_r115_124.out (by omega) (by omega) hf hst

theorem b152_138_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_138_128_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_128_r124_128.out (by omega) (by omega) hf hst

theorem b152_138_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with low | high
  ·
    exact R4 c b152_138_132_r82_122.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_132_r122_132.out (by omega) (by omega) hf hst

theorem b152_138_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with low | high
  ·
    exact R4 c b152_138_134_r82_123.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_134_r123_134.out (by omega) (by omega) hf hst

theorem b152_138_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with low | high
  ·
    exact R4 c b152_138_136_r82_126.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_136_r126_136.out (by omega) (by omega) hf hst

theorem b152_138_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    exact R4 c b152_138_137_r82_136.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_138_137_r136_137.out (by omega) (by omega) hf hst

theorem b152_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    rcases Nat.lt_or_ge a 117 with low | high
    ·
      rcases Nat.lt_or_ge a 113 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_138_r105_108.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 111 with low | high
          ·
            exact R5 c b152_138_r108_111.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r111_113.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 115 with low | high
        ·
          exact R5 c b152_138_r113_115.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 116 with low | high
          ·
            exact R5 c b152_138_r115_116.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r116_117.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with low | high
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_138_r117_118.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with low | high
          ·
            exact R5 c b152_138_r118_119.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r119_120.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with low | high
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            exact R5 c b152_138_r120_121.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r121_122.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with low | high
          ·
            exact R5 c b152_138_r122_123.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r123_124.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with low | high
    ·
      rcases Nat.lt_or_ge a 127 with low | high
      ·
        rcases Nat.lt_or_ge a 125 with low | high
        ·
          obtain rfl : a = 124 := by omega
          exact b152_138_124 c hst
        ·
          rcases Nat.lt_or_ge a 126 with low | high
          ·
            exact R5 c b152_138_r125_126.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_138_r126_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with low | high
        ·
          exact R5 c b152_138_r127_128.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 129 with low | high
          ·
            obtain rfl : a = 128 := by omega
            exact b152_138_128 c hst
          ·
            exact R5 c b152_138_r129_131.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with low | high
      ·
        rcases Nat.lt_or_ge a 132 with low | high
        ·
          exact R5 c b152_138_r131_132.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with low | high
          ·
            obtain rfl : a = 132 := by omega
            exact b152_138_132 c hst
          ·
            exact R5 c b152_138_r133_134.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with low | high
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            obtain rfl : a = 134 := by omega
            exact b152_138_134 c hst
          ·
            exact R5 c b152_138_r135_136.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with low | high
          ·
            obtain rfl : a = 136 := by omega
            exact b152_138_136 c hst
          ·
            obtain rfl : a = 137 := by omega
            exact b152_138_137 c hst

theorem b152_139_126 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 126)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with low | high
  ·
    exact R4 c b152_139_126_r82_125.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_126_r125_126.out (by omega) (by omega) hf hst

theorem b152_139_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with low | high
  ·
    exact R4 c b152_139_134_r82_129.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_134_r129_134.out (by omega) (by omega) hf hst

theorem b152_139_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_139_135_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_135_r133_135.out (by omega) (by omega) hf hst

theorem b152_139_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with low | high
  ·
    exact R4 c b152_139_136_r82_135.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_136_r135_136.out (by omega) (by omega) hf hst

theorem b152_139_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with low | high
  ·
    exact R4 c b152_139_137_r82_135.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_137_r135_137.out (by omega) (by omega) hf hst

theorem b152_139_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with low | high
  ·
    exact R4 c b152_139_138_r82_134.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_139_138_r134_138.out (by omega) (by omega) hf hst

theorem b152_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with low | high
  ·
    rcases Nat.lt_or_ge a 120 with low | high
    ·
      rcases Nat.lt_or_ge a 116 with low | high
      ·
        rcases Nat.lt_or_ge a 110 with low | high
        ·
          exact R5 c b152_139_r105_110.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 113 with low | high
          ·
            exact R5 c b152_139_r110_113.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r113_116.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with low | high
        ·
          exact R5 c b152_139_r116_118.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with low | high
          ·
            exact R5 c b152_139_r118_119.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r119_120.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with low | high
      ·
        rcases Nat.lt_or_ge a 121 with low | high
        ·
          exact R5 c b152_139_r120_121.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with low | high
          ·
            exact R5 c b152_139_r121_122.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r122_123.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          exact R5 c b152_139_r123_124.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with low | high
          ·
            exact R5 c b152_139_r124_125.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r125_126.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with low | high
    ·
      rcases Nat.lt_or_ge a 129 with low | high
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          obtain rfl : a = 126 := by omega
          exact b152_139_126 c hst
        ·
          rcases Nat.lt_or_ge a 128 with low | high
          ·
            exact R5 c b152_139_r127_128.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r128_129.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          exact R5 c b152_139_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with low | high
          ·
            exact R5 c b152_139_r130_132.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_139_r132_133.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with low | high
      ·
        rcases Nat.lt_or_ge a 134 with low | high
        ·
          exact R5 c b152_139_r133_134.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            obtain rfl : a = 134 := by omega
            exact b152_139_134 c hst
          ·
            obtain rfl : a = 135 := by omega
            exact b152_139_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with low | high
        ·
          obtain rfl : a = 136 := by omega
          exact b152_139_136 c hst
        ·
          rcases Nat.lt_or_ge a 138 with low | high
          ·
            obtain rfl : a = 137 := by omega
            exact b152_139_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact b152_139_138 c hst

theorem b152_140_120 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 120 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 120)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 107 with low | high
  ·
    exact R4 c b152_140_120_r82_107.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_120_r107_120.out (by omega) (by omega) hf hst

theorem b152_140_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    exact R4 c b152_140_124_r82_120.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_124_r120_124.out (by omega) (by omega) hf hst

theorem b152_140_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 109 with low | high
  ·
    exact R4 c b152_140_128_r82_109.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 124 with low | high
    ·
      exact R4 c b152_140_128_r109_124.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_140_128_r124_128.out (by omega) (by omega) hf hst

theorem b152_140_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with low | high
  ·
    exact R4 c b152_140_130_r82_126.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_130_r126_130.out (by omega) (by omega) hf hst

theorem b152_140_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with low | high
  ·
    exact R4 c b152_140_133_r82_131.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_133_r131_133.out (by omega) (by omega) hf hst

theorem b152_140_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with low | high
  ·
    exact R4 c b152_140_134_r82_128.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_134_r128_134.out (by omega) (by omega) hf hst

theorem b152_140_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_140_135_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_135_r133_135.out (by omega) (by omega) hf hst

theorem b152_140_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with low | high
  ·
    exact R4 c b152_140_136_r82_113.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 127 with low | high
    ·
      exact R4 c b152_140_136_r113_127.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_140_136_r127_136.out (by omega) (by omega) hf hst

theorem b152_140_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_140_137_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_137_r133_137.out (by omega) (by omega) hf hst

theorem b152_140_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with low | high
  ·
    exact R4 c b152_140_138_r82_128.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_138_r128_138.out (by omega) (by omega) hf hst

theorem b152_140_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_140_139_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_140_139_r133_139.out (by omega) (by omega) hf hst

theorem b152_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with low | high
  ·
    rcases Nat.lt_or_ge a 118 with low | high
    ·
      rcases Nat.lt_or_ge a 112 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_140_r105_108.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 110 with low | high
          ·
            exact R5 c b152_140_r108_110.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_140_r110_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 115 with low | high
        ·
          rcases Nat.lt_or_ge a 113 with low | high
          ·
            exact R5 c b152_140_r112_113.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_140_r113_115.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 117 with low | high
          ·
            exact R5 c b152_140_r115_117.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_140_r117_118.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with low | high
      ·
        rcases Nat.lt_or_ge a 119 with low | high
        ·
          exact R5 c b152_140_r118_119.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 120 with low | high
          ·
            exact R5 c b152_140_r119_120.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 120 := by omega
            exact b152_140_120 c hst
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          rcases Nat.lt_or_ge a 122 with low | high
          ·
            exact R5 c b152_140_r121_122.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_140_r122_123.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with low | high
          ·
            exact R5 c b152_140_r123_124.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 124 := by omega
            exact b152_140_124 c hst
  ·
    rcases Nat.lt_or_ge a 133 with low | high
    ·
      rcases Nat.lt_or_ge a 128 with low | high
      ·
        rcases Nat.lt_or_ge a 126 with low | high
        ·
          exact R5 c b152_140_r125_126.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with low | high
          ·
            exact R5 c b152_140_r126_127.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_140_r127_128.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          rcases Nat.lt_or_ge a 129 with low | high
          ·
            obtain rfl : a = 128 := by omega
            exact b152_140_128 c hst
          ·
            exact R5 c b152_140_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with low | high
          ·
            obtain rfl : a = 130 := by omega
            exact b152_140_130 c hst
          ·
            exact R5 c b152_140_r131_133.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with low | high
      ·
        rcases Nat.lt_or_ge a 134 with low | high
        ·
          obtain rfl : a = 133 := by omega
          exact b152_140_133 c hst
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            obtain rfl : a = 134 := by omega
            exact b152_140_134 c hst
          ·
            obtain rfl : a = 135 := by omega
            exact b152_140_135 c hst
      ·
        rcases Nat.lt_or_ge a 138 with low | high
        ·
          rcases Nat.lt_or_ge a 137 with low | high
          ·
            obtain rfl : a = 136 := by omega
            exact b152_140_136 c hst
          ·
            obtain rfl : a = 137 := by omega
            exact b152_140_137 c hst
        ·
          rcases Nat.lt_or_ge a 139 with low | high
          ·
            obtain rfl : a = 138 := by omega
            exact b152_140_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b152_140_139 c hst

theorem b152_141_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with low | high
  ·
    exact R4 c b152_141_130_r82_121.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_130_r121_130.out (by omega) (by omega) hf hst

theorem b152_141_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with low | high
  ·
    exact R4 c b152_141_134_r82_132.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_134_r132_134.out (by omega) (by omega) hf hst

theorem b152_141_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with low | high
  ·
    exact R4 c b152_141_137_r82_131.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_137_r131_137.out (by omega) (by omega) hf hst

theorem b152_141_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with low | high
  ·
    exact R4 c b152_141_138_r82_131.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_138_r131_138.out (by omega) (by omega) hf hst

theorem b152_141_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    exact R4 c b152_141_139_r82_136.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_139_r136_139.out (by omega) (by omega) hf hst

theorem b152_141_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with low | high
  ·
    exact R4 c b152_141_140_r82_131.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_141_140_r131_140.out (by omega) (by omega) hf hst

theorem b152_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with low | high
  ·
    rcases Nat.lt_or_ge a 120 with low | high
    ·
      rcases Nat.lt_or_ge a 114 with low | high
      ·
        rcases Nat.lt_or_ge a 109 with low | high
        ·
          exact R5 c b152_141_r105_109.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 112 with low | high
          ·
            exact R5 c b152_141_r109_112.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r112_114.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 116 with low | high
        ·
          exact R5 c b152_141_r114_116.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 118 with low | high
          ·
            exact R5 c b152_141_r116_118.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r118_120.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 124 with low | high
      ·
        rcases Nat.lt_or_ge a 122 with low | high
        ·
          exact R5 c b152_141_r120_122.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with low | high
          ·
            exact R5 c b152_141_r122_123.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r123_124.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with low | high
        ·
          exact R5 c b152_141_r124_125.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with low | high
          ·
            exact R5 c b152_141_r125_126.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r126_127.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with low | high
    ·
      rcases Nat.lt_or_ge a 130 with low | high
      ·
        rcases Nat.lt_or_ge a 128 with low | high
        ·
          exact R5 c b152_141_r127_128.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 129 with low | high
          ·
            exact R5 c b152_141_r128_129.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r129_130.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with low | high
        ·
          obtain rfl : a = 130 := by omega
          exact b152_141_130 c hst
        ·
          rcases Nat.lt_or_ge a 132 with low | high
          ·
            exact R5 c b152_141_r131_132.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r132_134.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with low | high
      ·
        rcases Nat.lt_or_ge a 135 with low | high
        ·
          obtain rfl : a = 134 := by omega
          exact b152_141_134 c hst
        ·
          rcases Nat.lt_or_ge a 136 with low | high
          ·
            exact R5 c b152_141_r135_136.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_141_r136_137.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with low | high
        ·
          rcases Nat.lt_or_ge a 138 with low | high
          ·
            obtain rfl : a = 137 := by omega
            exact b152_141_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact b152_141_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with low | high
          ·
            obtain rfl : a = 139 := by omega
            exact b152_141_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b152_141_140 c hst

theorem b152_142_124 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 124 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 124)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 115 with low | high
  ·
    exact R4 c b152_142_124_r82_115.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_124_r115_124.out (by omega) (by omega) hf hst

theorem b152_142_126 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 126)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_142_126_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_126_r124_126.out (by omega) (by omega) hf hst

theorem b152_142_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_142_128_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_128_r124_128.out (by omega) (by omega) hf hst

theorem b152_142_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with low | high
  ·
    exact R4 c b152_142_130_r82_127.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_130_r127_130.out (by omega) (by omega) hf hst

theorem b152_142_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 112 with low | high
  ·
    exact R4 c b152_142_132_r82_112.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 127 with low | high
    ·
      exact R4 c b152_142_132_r112_127.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_142_132_r127_132.out (by omega) (by omega) hf hst

theorem b152_142_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_142_135_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_135_r133_135.out (by omega) (by omega) hf hst

theorem b152_142_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with low | high
  ·
    exact R4 c b152_142_136_r82_127.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_136_r127_136.out (by omega) (by omega) hf hst

theorem b152_142_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with low | high
  ·
    exact R4 c b152_142_137_r82_133.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_137_r133_137.out (by omega) (by omega) hf hst

theorem b152_142_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with low | high
  ·
    exact R4 c b152_142_138_r82_124.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_138_r124_138.out (by omega) (by omega) hf hst

theorem b152_142_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    exact R4 c b152_142_139_r82_136.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_139_r136_139.out (by omega) (by omega) hf hst

theorem b152_142_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 120 with low | high
  ·
    exact R4 c b152_142_140_r82_120.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with low | high
    ·
      exact R4 c b152_142_140_r120_137.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_142_140_r137_140.out (by omega) (by omega) hf hst

theorem b152_142_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with low | high
  ·
    exact R4 c b152_142_141_r82_135.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_142_141_r135_141.out (by omega) (by omega) hf hst

theorem b152_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with low | high
  ·
    rcases Nat.lt_or_ge a 118 with low | high
    ·
      rcases Nat.lt_or_ge a 113 with low | high
      ·
        rcases Nat.lt_or_ge a 108 with low | high
        ·
          exact R5 c b152_142_r105_108.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 111 with low | high
          ·
            exact R5 c b152_142_r108_111.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r111_113.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 116 with low | high
        ·
          rcases Nat.lt_or_ge a 115 with low | high
          ·
            exact R5 c b152_142_r113_115.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r115_116.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 117 with low | high
          ·
            exact R5 c b152_142_r116_117.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r117_118.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 122 with low | high
      ·
        rcases Nat.lt_or_ge a 120 with low | high
        ·
          rcases Nat.lt_or_ge a 119 with low | high
          ·
            exact R5 c b152_142_r118_119.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r119_120.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            exact R5 c b152_142_r120_121.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r121_122.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with low | high
        ·
          rcases Nat.lt_or_ge a 123 with low | high
          ·
            exact R5 c b152_142_r122_123.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_142_r123_124.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with low | high
          ·
            obtain rfl : a = 124 := by omega
            exact b152_142_124 c hst
          ·
            exact R5 c b152_142_r125_126.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with low | high
    ·
      rcases Nat.lt_or_ge a 129 with low | high
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          obtain rfl : a = 126 := by omega
          exact b152_142_126 c hst
        ·
          rcases Nat.lt_or_ge a 128 with low | high
          ·
            exact R5 c b152_142_r127_128.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 128 := by omega
            exact b152_142_128 c hst
      ·
        rcases Nat.lt_or_ge a 131 with low | high
        ·
          rcases Nat.lt_or_ge a 130 with low | high
          ·
            exact R5 c b152_142_r129_130.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 130 := by omega
            exact b152_142_130 c hst
        ·
          rcases Nat.lt_or_ge a 132 with low | high
          ·
            exact R5 c b152_142_r131_132.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 132 := by omega
            exact b152_142_132 c hst
    ·
      rcases Nat.lt_or_ge a 138 with low | high
      ·
        rcases Nat.lt_or_ge a 136 with low | high
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            exact R5 c b152_142_r133_135.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 135 := by omega
            exact b152_142_135 c hst
        ·
          rcases Nat.lt_or_ge a 137 with low | high
          ·
            obtain rfl : a = 136 := by omega
            exact b152_142_136 c hst
          ·
            obtain rfl : a = 137 := by omega
            exact b152_142_137 c hst
      ·
        rcases Nat.lt_or_ge a 140 with low | high
        ·
          rcases Nat.lt_or_ge a 139 with low | high
          ·
            obtain rfl : a = 138 := by omega
            exact b152_142_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b152_142_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with low | high
          ·
            obtain rfl : a = 140 := by omega
            exact b152_142_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact b152_142_141 c hst

theorem b152_143_126 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 126)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with low | high
  ·
    exact R4 c b152_143_126_r82_125.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_126_r125_126.out (by omega) (by omega) hf hst

theorem b152_143_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 119 with low | high
  ·
    exact R4 c b152_143_134_r82_119.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_134_r119_134.out (by omega) (by omega) hf hst

theorem b152_143_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with low | high
  ·
    exact R4 c b152_143_136_r82_134.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_136_r134_136.out (by omega) (by omega) hf hst

theorem b152_143_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    exact R4 c b152_143_137_r82_136.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_137_r136_137.out (by omega) (by omega) hf hst

theorem b152_143_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with low | high
  ·
    exact R4 c b152_143_138_r82_134.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_138_r134_138.out (by omega) (by omega) hf hst

theorem b152_143_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with low | high
  ·
    exact R4 c b152_143_139_r82_129.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_139_r129_139.out (by omega) (by omega) hf hst

theorem b152_143_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with low | high
  ·
    exact R4 c b152_143_140_r82_130.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_140_r130_140.out (by omega) (by omega) hf hst

theorem b152_143_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    exact R4 c b152_143_141_r82_136.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_141_r136_141.out (by omega) (by omega) hf hst

theorem b152_143_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 82 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with low | high
  ·
    exact R4 c b152_143_142_r82_129.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_143_142_r129_142.out (by omega) (by omega) hf hst

theorem b152_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with low | high
  ·
    rcases Nat.lt_or_ge a 122 with low | high
    ·
      rcases Nat.lt_or_ge a 115 with low | high
      ·
        rcases Nat.lt_or_ge a 109 with low | high
        ·
          exact R5 c b152_143_r105_109.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 112 with low | high
          ·
            exact R5 c b152_143_r109_112.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r112_115.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 119 with low | high
        ·
          rcases Nat.lt_or_ge a 117 with low | high
          ·
            exact R5 c b152_143_r115_117.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r117_119.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with low | high
          ·
            exact R5 c b152_143_r119_121.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r121_122.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with low | high
      ·
        rcases Nat.lt_or_ge a 123 with low | high
        ·
          exact R5 c b152_143_r122_123.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with low | high
          ·
            exact R5 c b152_143_r123_124.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r124_125.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with low | high
        ·
          rcases Nat.lt_or_ge a 126 with low | high
          ·
            exact R5 c b152_143_r125_126.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 126 := by omega
            exact b152_143_126 c hst
        ·
          rcases Nat.lt_or_ge a 128 with low | high
          ·
            exact R5 c b152_143_r127_128.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r128_129.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with low | high
    ·
      rcases Nat.lt_or_ge a 132 with low | high
      ·
        rcases Nat.lt_or_ge a 130 with low | high
        ·
          exact R5 c b152_143_r129_130.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with low | high
          ·
            exact R5 c b152_143_r130_131.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r131_132.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with low | high
        ·
          rcases Nat.lt_or_ge a 133 with low | high
          ·
            exact R5 c b152_143_r132_133.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_143_r133_134.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with low | high
          ·
            obtain rfl : a = 134 := by omega
            exact b152_143_134 c hst
          ·
            exact R5 c b152_143_r135_136.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with low | high
      ·
        rcases Nat.lt_or_ge a 137 with low | high
        ·
          obtain rfl : a = 136 := by omega
          exact b152_143_136 c hst
        ·
          rcases Nat.lt_or_ge a 138 with low | high
          ·
            obtain rfl : a = 137 := by omega
            exact b152_143_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact b152_143_138 c hst
      ·
        rcases Nat.lt_or_ge a 141 with low | high
        ·
          rcases Nat.lt_or_ge a 140 with low | high
          ·
            obtain rfl : a = 139 := by omega
            exact b152_143_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b152_143_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with low | high
          ·
            obtain rfl : a = 141 := by omega
            exact b152_143_141 c hst
          ·
            obtain rfl : a = 142 := by omega
            exact b152_143_142 c hst


theorem slice_152_128_143 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 152)
    (hhi : ∀ x ∈ C, x ≤ 143) :
    ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hne
  have hx0_1 : 1 ≤ x0 := (Finset.mem_Ico.mp (hsub hx0)).1
  obtain ⟨a, c, haC, _, h1, hf, hst⟩ := slice_core (by decide) cut_le St0.verified cert 1 1
    (fun r _ _ => Or.inl (le_refl _)) 152 C (by decide) hC hsub (by decide) ⟨x0, hx0, hx0_1⟩ hno
  have h1 : 128 ≤ a := h1
  have h2 : a ≤ 143 := hhi a haC
  rcases Nat.lt_or_ge a 136 with low | high
  ·
    rcases Nat.lt_or_ge a 132 with low | high
    ·
      rcases Nat.lt_or_ge a 130 with low | high
      ·
        rcases Nat.lt_or_ge a 129 with low | high
        ·
          obtain rfl : a = 128 := by omega
          exact b152_128 c hst
        ·
          obtain rfl : a = 129 := by omega
          exact b152_129 c hst
      ·
        rcases Nat.lt_or_ge a 131 with low | high
        ·
          obtain rfl : a = 130 := by omega
          exact b152_130 c hst
        ·
          obtain rfl : a = 131 := by omega
          exact b152_131 c hst
    ·
      rcases Nat.lt_or_ge a 134 with low | high
      ·
        rcases Nat.lt_or_ge a 133 with low | high
        ·
          obtain rfl : a = 132 := by omega
          exact b152_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact b152_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with low | high
        ·
          obtain rfl : a = 134 := by omega
          exact b152_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact b152_135 c hst
  ·
    rcases Nat.lt_or_ge a 140 with low | high
    ·
      rcases Nat.lt_or_ge a 138 with low | high
      ·
        rcases Nat.lt_or_ge a 137 with low | high
        ·
          obtain rfl : a = 136 := by omega
          exact b152_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact b152_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with low | high
        ·
          obtain rfl : a = 138 := by omega
          exact b152_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact b152_139 c hst
    ·
      rcases Nat.lt_or_ge a 142 with low | high
      ·
        rcases Nat.lt_or_ge a 141 with low | high
        ·
          obtain rfl : a = 140 := by omega
          exact b152_140 c hst
        ·
          obtain rfl : a = 141 := by omega
          exact b152_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with low | high
        ·
          obtain rfl : a = 142 := by omega
          exact b152_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact b152_143 c hst

end N160
end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro A hA h160 hbA hle hcap hcard _ _ _
  let D := A.erase 160
  let C := D.erase 152
  have hb_er : 152 ∈ D := Finset.mem_erase.mpr ⟨by decide, hbA⟩
  have hD : D.card = 8 := by
    dsimp [D]
    rw [Finset.card_erase_of_mem h160, hcard]
  have hC : C.card = 7 := by
    dsimp [C]
    rw [Finset.card_erase_of_mem hb_er, hD]
  have hCs : C ⊆ Finset.Ico 1 152 := by
    intro x hx
    obtain ⟨hxb, hxD⟩ := Finset.mem_erase.mp hx
    have hxA : x ∈ A := Finset.mem_of_mem_erase hxD
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp (hA hxA)).1, lt_of_le_of_ne (hle x hxD) hxb⟩
  have hhi : ∀ x ∈ C, x ≤ 143 := by
    intro x hx
    obtain ⟨hxb, hxD⟩ := Finset.mem_erase.mp hx
    obtain ⟨hx160, hxA⟩ := Finset.mem_erase.mp hxD
    by_contra hgt
    rcases hcap x hxA (by omega) with rfl | rfl
    · exact hx160 rfl
    · exact hxb rfl
  have heq : insert 160 (insert 152 C) = A := by
    dsimp [C, D]
    rw [Finset.insert_erase hb_er, Finset.insert_erase h160]
  simpa only [heq] using OMA.SumDistinct9.N160.slice_152_128_143 C hC hCs hhi
