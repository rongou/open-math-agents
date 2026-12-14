import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1

/-! The rank envelopes and the free-mask search build on the accepted certificates
for Erdos 1 by @alanglinais7. The second-largest value supplies a narrower rank
window, and each search interval is checked individually by Lean. -/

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



namespace N156

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,281,0x40404040404040404040404040404040404040404040404600400000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101012202)
  | 1,2 => (1,8,281,0x40404040404040404040404040404040444040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101130300000000000000000000000000000000000000000000000000000000000000000100818000000000000000000040404040404040404040404040404040404040404040404601000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101012203)
  | 1,3 => (1,16,281,0x4040404040404040404040404043804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010110030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040c4810000000000000000000000000000000000000000000000000000000000000000004020a000000000000000000000000000000000001010101010101010101010101010101100600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404441c000000000000000000000000000000000000000000000000000000000000000004020e000000000000000000000000010101010101010101010101010101010101010103150600000000000000000000000000000000000000000000000000000000000000000100838000000000000000000040404040404040404040404040404040404040404040404601c00000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101012204)
  | 1,4 => (1,32,281,0x404040c0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010503000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040404040404041c14000000000000000000000000000000000000000000000000000000000000000008020a0000000000000000000000000000000000000000000000010101010101010101030a0600000000000000000000000000000000000000000000000000000000000000000100838000000000000000000000000000000000000000000040404040404040404040404302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010a090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040404040404040404040c34280000000000000000000000000000000000000000000000000000000000000000040216000000000000000000000000000000000001010101010101010101010101010101100b00000000000000000000000000000000000000000000000000000000000000020301050000000000000000000000000000004040404040404040404040404040404040c144c2c0000000000000000000000000000000000000000000000000000000000000004080418000000000000000000000000000000000001010101010101010101010101010103100c000000000000000000000000000000000000000000000000000000000000000001008680000000000000000000000000000000000000404040404040404040404040404043c340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101110d0000000000000000000000000000000000000000000000000000000000000000010086800000000000000000000000000000000040404040404040404040404040404040c44300000000000000000000000000000000000000000000000000000000000040404080814000000000000000000000000010101010101010101010101010101010101010103150b00000000000000000000000000000000000000000000000000000000000000000100858000000000000000000040404040404040404040404040404040404040404040404602800000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101012205)
  | 1,5 => (1,60,281,0x40414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010502060000000000000000000000000000000000000000000000000000000000000000020083800000000000000000000000000000000000000000000000000000000000000040c08200000000000000000000000000000000000000000000000000000000000000000040212000000000000000000000000000000000000000000000000000000000000000001010a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004042c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101020d0000000000000000000000000000000000000000000000000000000000000000020086800000000000000000000000000000000000000000000000000000000000000040c0838000000000000000000000000000000000000000000000000000000000000000004021e000000000000000000000000000000000000000000000000000000000000010101030f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040c0c40000000000000000000000000000000000000000000000000000000000000080c14061e000000000000000000000000000000000000000000000000000000000001030509041000000000000000000000000000000000000000000000000000000000000001020401888000000000000000000000000000000000000000000000000000000000004040414104800000000000000000000000000000000000000000000000000000000000000080c04240000000000000000000000000000000000000000000000000000010101010103050713000000000000000000000000000000000000000000000000000000000000000102010a000000000000000000000000000000000000000000000000004040404040404040c2450000000000000000000000000000000000000000000000000000000000000000004022a0000000000000000000000000000000000000000000101010101010101010101010c1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040404040404285400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101030616000000000000000000000000000000000000000000000000000000000000000001008b8000000000000000000000000000000000000000000000000000000000404040404145c00000000000000000000000000000000000000000000000000000000000000080c042c0000000000000000000000000000000000000000000000000000010101010103050717000000000000000000000000000000000000000000000000000000000000010102018b80000000000000000000000000000000000000000040404040404040404040c0c0c34580000000000000000000000000000000000000000000000000000000404040810140c280000000000000000000000000000000101010101010101010101010101010307091215000000000000000000000000000000000000000000000000000000000000000203010b00000000000000000000000000004040404040404040404040404040404040c141c505800000000000000000000000000000000000000000000000000000000000004080c062e0000000000000000000000000000000000000101010101010101010101010103050f17000000000000000000000000000000000000000000000000000000000001010102020b000000000000000000000000000000000000000000404040404040404040404040c345c000000000000000000000000000000000000000000000000000000000000000004022e0000000000000000000000000000000000000001010101010101010101010101010e16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404044454000000000000000000000000000000000000000000000000000000000000000004022a00000000000000000000000000000000010101010101010101010101010101010311140000000000000000000000000000000000000000000000000000000000010101010209000000000000000000000000004040404040404040404040404040404040c0c0c14543c0000000000000000000000000000000000000000000000000000000000040404080820000000000000000000000000010101010101010101010101010101010101010103151000000000000000000000000000000000000000000000000000000000000000000100878000000000000000000040404040404040404040404040404040404040404040404603400000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101012206)
  | 1,6 => (1,101,177,0x203010b0000000000000000000000000000000040c14243014540000000000000000000000000000000004081016082c000000000000000000000000000000000001070c03170000000000000000000000000000000000000305010c00000000000000000000000000000000000040c1c0c640000000000000000000000000000000000080c0e06320000000000000000000000000000000001030507041a0000000000000000000000000000000000010203018d800000000000000000000000000000000000404140c70000000000000000000000000000000000000080c04380000000000000000000000000000000000000305021d0000000000000000000000000000000000000001008f0000000000000000000000000000000000000040c08780000000000000000000000000000000000000004023e0000000000000000000000000000000000000001011f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010090800000000000000000000000000000000000000040488000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040c90000000000000000000000000000000000004040a064600000000000000000000000000000000010103050424000000000000000000000000000000000001010281928000000000000000000000000000000040404141c14940000000000000000000000000000000000000408044c00000000000000000000000000000000000101050326000000000000000000000000000000000000010201128000000000000000000000000000000000000040c08980000000000000000000000000000000000000408044c000000000000000000000000000000010102050905250000000000000000000000000000000203850607029180000000000000000000000000000040c18282c341890000000000000000000000000000000060a0e141c0a4a000000000000000000000000000001030305090d062600000000000000000000000000000101028406080313000000000000000000000000000040404141c2c341c9c00000000000000000000000000000000080c10140850000000000000000000000000000000030507090d0528000000000000000000000000000000000102030502148000000000000000000000000000000040c0c0c1c14a400000000000000000000000000000404040810140c500000000000000000000000000000010101030709062900000000000000000000000000000000000002030115000000000000000000000000000040404040c141c1ca8000000000000000000000000000000000004080c06560000000000000000000000000101010101010305082b000000000000000000000000000000000101010202150000000000000000000000000040404040404040c20ac0000000000000000000000000000000000000004025600000000000000000101010101010101010101010c2a000000000000000000000000000000000000000000000000000000000000000000404040404040404040428a4000000000000000000000000000000000000000000000000000000000000000000000000000101010103052a000000000000000000000000000000000000000100958000000000000000000000000000000040404040414ac000000000000000000000000000000000000060604540000000000000000000000000001010101010303072b00000000000000000000000000000000000101018195800000000000000000000000000000404040c0c0c18a800000000000000000000000000000404040406060c50000000000000000000000000000101010101030307290000000000000000000000000000000000018181819480000000000000000000000000404040c0c0c0c0c20a00000000000000000000000000404060406060606104c0000000000000001010102030303030303040c0f0d2300000000000000000000010101010181818206070512000000000000004040404040404040c0c0c0c242c389400000000000000000000000000040404040814180e4a00000001010101010101010101010101010107091126000000000000000000000000000000000000020301134040404040404040404040404040404040c141c2454940000000000000000000000000000000002080c10084c00000000000001010101010101010101010305070e26000000000000000000000000000000010101010202928000000000000000404040404040404040c0c0c14348c0000000000000000000000000000000004040408084800000000000000000000010101010101010101030a2400000000000000000000000000000000000000010091800000000000000040404040404040404040404043484000000000000000000000000000000000000000000000000000101010101010101010101010101010101111f0000000000000000000000000000000000000001008f80000000000000404040404040404040404040408387800000000000000000000000000000000040404040839000000010101010101010101010101010303030315190000000000000000000000010101010101018181848a800040404040404040404040404040404040c0c0c4c580000000000000000000000000000000004040404082c0001010101010101010101010101010101010101131500000000000000000000000000000000000000008089800040404040404040404040404040404040404044c540000000000000000000000000000000000000000000000000000010101010101010101010101010101011019)
  | 1,7 => (27,160,97,0xd013c00000000000000070909019e00000000000003444444c10f4000000000010181c20240a7c000000000507090b0e10063f00000001020405070788839f80000000000141c2c384415000000000000000408141e088200000000000103070c0f05410000000000000102050702210000000000000080c242c11080000000000040e0008080a82000000000000000303030342000000000000020202020221800000000000c0c0c0c141510000000000404060c0c0c0c88000000000101050505050645000000000000020303030223000000000000c1414141415180000000000000004080a068e0000000000000000020302480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004029600000000000000000303024c0000000000000001010101a6800000000000c0c0c0c0c1534000000000404040404040c9c000000000101010303030650000000000000000001010129000000000000000000004055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c092c0000000000000008181c06980000000000000002090b034d0000000000000002050601a6800000000000000041c240d380000000000000000080c049c00000000000003050709044d0000000000000082030402270000000000000040c141c11380000000000000000040404a1000101000000000303050b4b00000000000000810102022600000000004040404040c193000000000000000000004029600010101000001010101094c000000000000000000000000000000000000000000004054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c18e0000000000606060606060c7400000000030303030303063c00000000018181818181831f000000000040c0c0c0c0c1900000000000000040404040884000000000101010101010644000000000000000000000000000000000000004040404112000000000000000000000000000000000000000000101024c)
  | 2,1 => (1,8,153,0x4040404040404040424040000000000020404040404040404040404180400000202020202020202020202020202020f0300000000000000000000000000000000018081c040404040404040404040404040404040448120202040404040404040404040404040404240801020202020202020202020202020202021103)
  | 2,2 => (1,16,153,0x404040c0400000000000000000000000000000204040604000000000000000000000000000000020202030000000000000000000000000000000000000000000000000000000000000000004040410101000000000000000000000000002020404040a0a000000000000000000000000000102020304060000000000000000000000000000000182010300000000000000004040404040404040410281c00000000020404040404040404040404081a0e0202020202020202020202020202020205110600000000000000000000000000000000018083c0404040404040404040404040404040404481e0202040404040404040404040404040404240c01020202020202020202020202020202021104)
  | 2,3 => (1,32,153,0x40404000000000000000000000000000000000402040000000000000000000000000000000002010300000000000000000000000000000000000000000000000000000000000000000000000040414000000000000000000000000000000040a040a0000000000000000000000000000000203020600000000000000000000000000000000020083800000000000000000000000000000404100c20000000000000000000000000000404040c08100000000000000000000000000002020306040900000000000000000000000000000001820105000000000000000000000000000000408180c28000000000000000000000000000002020806160000000000000000000000000000010202030b000000000000000000000000000000030481050000000000000000000000000000004101c0c2c000000000000000000000000000404040a08180000000000000000000000010202030303060c000000000000000000000000000001818201868000000000000000000000000040404101414340000000000000000000000020204040a0c0c180000000000000000000000010202020306060d00000000000000000000000000000181830186800000000000404040404040404041010183030000204040404040404040404040808080e20140202020202020202020202020202020205110b00000000000000000000000000000000018085c0404040404040404040404040404040404482a0202040404040404040404040404040404241001020202020202020202020202020202021105)
  | 2,4 => (1,57,153,0x18083800000000000000000000000000000004140820000000000000000000000000000000040a04120000000000000000000000000000000203020a0000000000000000000000000000000204010500000000000000000000000000000000414082c000000000000000000000000000000020a04180000000000000000000000000000000003010d000000000000000000000000000000010301068000000000000000000000000000000041008380000000000000000000000000000000204041e0000000000000000000000000000000102020f0000000000000000000000000000000000000000000000000000000000000000000000418084000000000000000000000000000020a101a081e000000000000000000000000000003070a0310000000000000000000000000000001838401888000000000000000000000000000004141c0c480000000000000000000000000000040a0c0624000000000000000000000000000000030702130000000000000000000000000000000103010a000000000000000000000000000000414200c50000000000000000000000000000000040c042a000000000000000000000000000002060903150000000000000000000000000002038406020a00000000000000000000000000410142030145400000000000000000000000204040a0a120c2c000000000000000000000000030303070c05160000000000000000000000000181018304828b8000000000000000000000004000c101420185c00000000000000000000000002040a0c180a2c000000000000000000000000000001030803170000000000000000000000000000010284018b8000000000000000000000000000c141818105800000000000000000000020206080e14200e28000000000000000000000000010204090c05150000000000000000000000000000000304810b00000000000000000000000000004101c2810580000000000000000000000000002040a10082e000000000000000000000000010303030605170000000000000000000000010181820202030b000000000000000000000000404040c1014185c0000000000000000000002020204040a0c0e2e000000000000000000000001020303050706160000000000000000000080810182020384040a0000000000000000000040404081010142020540000000000000000000002020404080a100e2a00000000000000000001020202020505080814000000000000000000000001818183030403090000404040404040404040c101014181824403c000204040404040404040404040608080a20200202020202020202020202020202020205111000000000000000000000000000000000018087c040000040400040404040404040404040448360000040404040404040404040404040404241401020202020202020202020202020202021106)
  | 2,5 => (5,89,89,0x5808f00000000000000c24380c780000000000000a1018063e000000000003070a0b041f00000001838405880a030f000000000101c203444147c0000000002060a141c0a4000000000000003080c032100000000000182850682108000000000000041c300c88000000000000000210044600000000000000030a022300000000000000000300920000000000000000014049000000000000004101a064600000000000003060c03240000000000000001840112800000000000000142c089400000000000000000c024c000000000000000002012600000000000000008401128000000000000000014049800000000000000000a024c00000000000000070d0225000000000285078a0c0291800000004182838485c189000000002080e1a20280c4a000000000104080d1105260000000001828507088293000000000000014303c0c9c000000000000000a18045000000000000002090d03280000000000000000040094800000000000000001404a4000000000000020e14065000000000000001050b03290000000000000000840115000000000000000102808a800000000000000000c0256000000000000000005012b00000000000000838681950000000000000000c2408ac000000000000020a140656000000000003090d10042a00000002840607880a031400000000c203034405018a4000000040a12181a220c540000010206090a0e14072a0000000002038406088295800000010141c28283818ac0004080a0e10161c28105400020303050606080e082b00808081018202848704958000408080c101c202c20a8020204060c10121818125000000103030405050707290000810101818202828414c040404080c0c14182828a002020404060a121818124d02030707090d0d0d110a23000101828303040407041200000080c0c1014182c1c9400020202040608101c104a00000000000102050904260000000000000002848113000000000040c1420341494000000000202060c100a4c0000000000020305080426000000000101820203829280004040c1010141414208c000002040404080a0c0e48000102020203030507082400808081018181828384918040404080c0c141c1c2486020406080a0c0c1214143c00010103040506070a081f000081010182028385040fc0404080c0c10181c28287a0202040808080e0e1414390202020202050505040a1b000000000000018181018e80000040404040404041c7c0000000002040404020a420000000000000202010323)
  | 2,6 => (45,134,76,0x18014900000000013191e03480000000000f141a034900000000014171b0349000000d12171a1b054801217181b1f24280746d101417181b212508470060d111314181d0749000000a0e0e1115054b00000000000070c024d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e024800000000000161a02490000000001013180349000000c1114181e054800000060a0e12180549000000a0b0f13180549006080a0e111115074800306080c0c0e120749000030407080a0b064b000000000000708024d000000000000004014f)
  | 3,1 => (1,16,225,0x4040804000000000000000000000000000000000000000000000000020404040000000000000000000000000000000000000000000000010203030300000000000000000000000000000000000000000000000181818182000000000000000000000000000000000000000000808101010101810000000000000000000000000000000000000000408080808080a0e0a00000000000000000000000000000000010303030303030303050a060000000000000000000000000000000000000000000000000203010300000000000000000000000000404040404040404040404040414381c000000000000000000040404040404040404040404040404040c220e0000000000020202020202020202020202020203030303030606150600000081010101010101010101010101010101818181818181818c03c0404040404040404040404040404040808080c101010101010106c1c0000000000000000000202020202020808080808080808080808220c00000000000000000101010102020303030303030303030303031204)
  | 3,2 => (1,32,225,0x4040400000000000000000000000000000000000000000000000000040204000000000000000000000000000000000000000000000000020302030000000000000000000000000000000000000000000000010181818200000000000000000000000000000000000000000000000080c100c14000000000000000000000000000000000000000000000406080a080a0000000000000000000000000000000000000000000000020306030600000000000000000000000000000000000000000000000000030083800000000000000000000000000000000000000000000000404140c2000000000000000000000000000000000000000000000000404100610000000000000000000000000000000000000000000000001030703090000000000000000000000000000000000000000000000000182010500000000000000000000000000000000000000000000000040c140c28000000000000000000000000000000000000000000000004060c06160000000000000000000000000000000000000000000002030406040b000000000000000000000000000000000000000001018203048503050000000000000000000000000000000000000000004080c1c1c1c182c00000000000000000000000000000000000000000002060c0e100a180000000000000000000000000000000000000000020306060809060c0000000000000000000000000000000000000000018181818384830680000000000000000000000000000000000000808101010101c2420340000000000000000000000000000000004080808080808081014141800000000000000000000000000000103030303030303030305090c0d000000000000000000000000000000000000000000000002020401868000000000000000000000404040404040404040404040414141c4030000000000000040404040404040404040404040404040c0c101228140000000000020202020202020202020202020203030303030606150b00000081010101010101010101010101010101818181818181818c05c0404040404040404040404040404040808080c101010101010106c280000000000000000000202020202020808080808080808080808221000000000000000000101010102020303030303030303030303031205)
  | 3,3 => (1,59,225,0x2020c00000000000000000000000000000000000000000000000002060206000000000000000000000000000000000000000000000000000380838000000000000000000000000000000000000000000000000041c0820000000000000000000000000000000000000000000000000000c02120000000000000000000000000000000000000000000000000103020a0000000000000000000000000000000000000000000000000205010500000000000000000000000000000000000000000000000000c24082c000000000000000000000000000000000000000000000000000a02180000000000000000000000000000000000000000000000000001010d000000000000000000000000000000000000000000000000000380868000000000000000000000000000000000000000000000000001004380000000000000000000000000000000000000000000000000004021e0000000000000000000000000000000000000000000000000106020f000000000000000000000000000000000000000000000000000200880000000000000000000000000000000000000000000000000041c084000000000000000000000000000000000000000000000000c161e061e000000000000000000000000000000000000000000000004090c03100000000000000000000000000000000000000000000000020406818880000000000000000000000000000000000000000000000181c340c480000000000000000000000000000000000000000020c0e10181e0c24000000000000000000000000000000000000000203050608090f07130000000000000000000000000000000000000001018181830486838a000000000000000000000000000000000000000080c10101c243c1c5000000000000000000000000000000000000000000406080808140c2a000000000000000000000000000000000000000000010203090d05150000000000000000000000000000000000000000000003050609020a000000000000000000000000000000000000000000004141c2c44145400000000000000000000000000000000000000000004040c0c180a2c000000000000000000000000000000000000000001010203090f06160000000000000000000000000000000000000000000000010386018b80000000000000000000000000000000000000000000004101824105c00000000000000000000000000000000000000000002040810180a2c000000000000000000000000000000000000000000000002050903170000000000000000000000000000000000000000000001028405820b80000000000000000000000000000000000000000080c18242c381858000000000000000000000000000000000004060a0c10161a2226122800000000000000000000000000000000000102040607090b0e1009150000000000000000000000000000000000000081828303848606840b000000000000000000000000000000000000004081014182828282058000000000000000000000000000000000000000002080c1014160c2e0000000000000000000000000000000000000001030506080b0c07170000000000000000000000000000000000000081028304850606840b00000000000000000000000000000000000000008081c1c1c2c341c5c00000000000000000000000000000000000000040c0e0e0e161a0e2e0000000000000000000000000000000000020306050608080b0d09160000000000000000000000000000000181818183838404040607058a00000000000000000000000000000000808101010101c1c1c24342c5400000000000000000000000000000004080808080808080c1018162a000000000000000000000000010303030303030303030307070b0e14000000000000000000000000000000000000000002020204040503090000000000000040404040400000004040404040c141424242430503c000000000000040404000000000000000404020404040a0c101228200000000000020200000000000000000100010102030303030606151000000081000000000000000000000000808081818181818181818c07c0000000000000000000000000004040808080c101010101010106c340000000000000000000202020202020806080808080808080808221400000000000000000001010101010203030303030303030303031107)
  | 3,4 => (9,100,114,0xd011500000000000000000000020400858000000000000000000050a130317000000000000000000c20344c1060000000000000000003070c120419000000000000000041c2c3c581464000000000000000105090f16051a0000000000000000008203450106c000000000000000000030910031c0000000000000000000102c580c70000000000000000000020a11031d0000000000000000000001c400878000000000000000000070d13031e00000000000000000001428400c7c000000000000000001050d0f041f0000000000000000824385870147800000000000000000409151a041f00000000000000000000c28540c8000000000000000000000080f022100000000000000000000c28400c8400000000000000000000070d02220000000000000000000000824088c000000000000000000000309022300000000000000000000000140490000000000000000000000108022400000000000000000000824380c8c00000000000000000000060b02240000000000000000000000c28089400000000000000000001060c03250000000000000000000000c28089800000000000000000000040b022600000000000000000001c30400c9400000000000000000003090d032600000000000000000000c28380c980000000000000000050c10170425000000000000824384c6470881c8c000000000000040c10161a1f0624000000000000008243440606818940000000000000003080c131905260000000000000001028384c5814980000000000000000070c11160427000000000000000000828385410a00000000000000000070e13190428000000000000000001434485c10a400000000000000030b0f1318052900000000000042030405064701ca000000000000003090e12161c0629000000000000000183044586814a8000000000000040a1014161b062a00000000000000c283840445c18ac0000000000030b0b0e101418072b00000001424282c344450586c24a8000000060707090c0c0f1114092b00004181c1c1c2828283030482cae02030405060608090a0e15190d2a000000c14181824385060688028a0000000000004060d1315191f0729000000000000008203844506818a800000000000002070c0f151d062a0000000000000000c2430486014ac0000000000000000030a0d13042b000000000000000001430486810a8000000000000000003060c12042b000000000000000080c24385014ac000000000000000001060c0f042a0000000000000000c1c2c384414a0000000000000000003060a0e0429000000000000000000818283810a4000000000000000306090d0f052800000000004101820282c384820980002040708090c0f1114181f0b23000000000081824303c444c68209000000000000105090d0f1013072500000000000041424303c404c1c940000000000000104080c0f10062600000000000000000102438401098000000000000000002060c0d042500000000000000000001028380c98000000000000000001050b0f0426000000000000000000818303c10940000000000000003070c0f1105230000000000000000414283c441490000000000000000106090d10052400000000000000c1c282c3c44188c000000020607090a0c0c0f11092100810141c1c2c2c30303040483078000003050608080b0b0b07110a1f000000c0c1c1c1c2000002840287c010404040400000007090b0f0c1e008101000000000101818182830780001030000000000030201030b20)
  | 3,5 => (50,150,76,0x260142000000022272b320441000001d21252b310542000151b1e242930064300e13171a1f252c0744c0f12161b201f240844000090d111a191d064600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002501490000000001e262c0348000000000171f27034900000000e161e2804490000000151b27290448000121a2626363c06460000b0019002f370647000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b014e0000000151f2327044d9151a1e21242727084bb1116191d202124084c0070c121518181b074e000050b1013131606500000005090f101105520000000000000000000000000000000000000000000000000002a014800000000000272f02480000000001822280349000000011131f2504490000000121c242c0448000000000151b23034900000000e141c220449)
  | 4,1 => (1,32,178,0x10101000000000000000000000000000000000000004080808000000000000000000000000000000000000010302030000000000000000000000000000000000000040c081000000000000000000000000000000000000001040205000000000000000000000000000000000001414140c14000000000000000000000000000000010405060605060000000000000000000000000000000101418181c141c00000000000000000000000000000505050707070608000000000000000000000000404101818181c20202420000000000000000000000000000104060606080907090000000000000000000000000000008141c1c1c241828000000000000000000000000000003030608080a060a0000000000000000000000000000000040c182024142c000000000000000000000000000000010407090a050b00000000000000000000000000000081424282828182800000000000000000000000001010104070a0b0b080b00000000000000000000000000000080818202c2c183000000000000000000000000000000203080a0a0c060c00000000000000000000000000000040c1020202c1834000000000000000000000000000002040404090c060d0000000000000000000000000081014141428303020300000000000000000000000000405060606060a0a080d0000000000000000000000808181818181818182c28340000000000000001030707070707070707070b0b0d0c0000000041c1c1c1c1c1c1c1c1c1c1c1c1c28282844280005050505060606060606060606060606060606130b00004081c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c4c2c0000000305070507060405040407070707070707110a000140c0c140c0c101018181818181818181818184c2302020303040404040404040404040404040404041505)
  | 4,2 => (1,58,163,0x501060000000000000000000000000000000000a0e040e0000000000000000000000000000000001820082000000000000000000000000000000000830401848000000000000000000000000000000010609030a00000000000000000000000000000020e121408140000000000000000000000000000000041c2c0c2c00000000000000000000000000000000018581060000000000000000000000000000000000308020d0000000000000000000000000000000040e18061a00000000000000000000000000000000414280c380000000000000000000000000000000002040107800000000000000000000000000000001060c030f0000000000000000000000000000000000c14042000000000000000000000000000000000c18380c4000000000000000000000000000020406078782878000000000000000000000000000204080f10051000000000000000000000000000000040e18200822000000000000000000000000000000418283c104800000000000000000000000000000184068902090000000000000000000000000000001050910041300000000000000000000000000000000a141c0628000000000000000000000000000000c242c4c1050000000000000000000000000000001858608820a8000000000000000000000000000b0c0c0d1305150000000000000000000000c1418181a22282810280000000000000000000082c2c2c34343448482454000000000000000000038385060606068707048b00000000000000000000306080a0c0c0e0f140916000000000000000000000040c1610121a1e20102e0000000000000000000041818181824384050245c00000000000000008101800103858708098a858b00000000000000000000000000005080b0d1105170000000000000000000000000000408101c260a2e0000000000000000000000000041028383c5018580000000000000000000001030506080a0a0a040a000000000000000000000030407080f1010100815000000000000000000000000608101a1c22220e2c00000000000000000000000081c2c384444481c58000000000000000000000080820406878809040b800000000000000000000000205090b0e11120717000000000000000000000080a10141e222226102c00000000000000000000000000c242c3c3c48185c000000000000000000000000010385058708830b800000000000000000000010205090a0a0f1108160000000000000000000040c1010161620242412280000000000000000000000c101024243040402054000000000000000000010202828285050607048a800000000000000000405060606060a0a0a0f0a140000000000004040c0c0c0c0c0c0c16161a1e1a24000040c1c1c1c1c1c1c1c1c1c2c2c2c343438443c0000838383838383838383838383838505050888505050506060606060606060606050606060613102040e040a0a04060e060606060a0c0e0e0e0e261e00004080808080c101010101c1c1c1c1c1c1c4434000101818182020303030303030303030303088520303040404040404040404040404040404041306)
  | 4,3 => (5,92,90,0x12011c0000000000000444c6c0c7000000000000a0d1319041d0000000001018344c54147800000000060c10151b051e00000000008283c5464147c00000003090e11151d061f0041828384c546c74782478000103080913131b1c081f0000000101424385c6018800000000000030b14190421000000000001840647c10840000000000000b161b032200000000000000c38680c8c00000000000006131c0323000000000000000245c0890000000000000010c16032400000000000103c6880108c00000000000109151d042400000000000000c38640c940000000000030a131c0425000000000001018345410980000000000020a0f130426000000000182c3c5c74149400000000000709101a0426000000000001c3c54641098000000080d11151a200625010243444586878848c248c0005090e12181b1f1f08240000c1c3c4850607c8020940000050e0e0f131a200726000000000183c5878881498000000000004111b20042700000000000001848700ca00000000000000a161d032800000000000000838640ca400000000000008131b0329000000000042c587c9414a00000000000040e192004290000000000000284c700ca800000000000b0d151d042a000000000001c2c486010ac0000000005070e1419052b00000000c2c4050708818a800000000070c11161e052b00000000c203c506c8418ac0001020e10171d1f25082a028405864747c8c989824a008101216171d1f242409290084448484c6474788024a81010121317191a1e20092a00c4048484c5c5c687024ae1108111313131717180a2b040483c40404850606c24a8000a0b0b0d10101316082b0000000282c343c485018ac0000010a0c0f0f1315072a0082834343c4448505c24a00009090a0c0d0f10130829000000000242834344014a400000000000a0b0e11042800000000428343c444c1898020a0d0e0f11161f22092300024242830384c6874209000000000090a0f16180525000000000143438545814940000000001060d13170526000000000082c384c5c149800000004090f131519062500000000008243c4450149800000000030b0d101305260000000142834384448189401080a0a0c0e101317092300018181c20283034482090000000000707090b0e0524000000000001c20303c108c00000001080a0d0f110621004202428303c506060247800050506090b0e1616081f0000000101824404850187c00000006080e0e1012061e004142828283838384c247000040606060a0a0a08081d00000041818181818181c7c000000000004070705042100000000000041c1c10108c0000000000000005030226)
  | 4,4 => (47,136,85,0x323a02480000000000014981b01a4800000008c94b0c8d015240003a42525c6474800e90000001d1f2a2c333a06490000c8c9113169c1e03a4dc7c0080b8d0dced0c252004e58606872768286108e000002127292e2f39064a00000000e8f92951582a6000000000000007c840938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1f0123000000000000ccf0f00d1c00000000052566c700890000001b23272c343806480000000109194981902a4800000007c94b0b8c0152400036463c505460640e900000000002426282e0449000000b0d9111941503248000305060788484941d28000000000262e383a089800000000000000015014e)
  | 5,1 => (1,61,233,0x80820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002060206000000000000000000000000000000000000000000000000008303818380000000000000000000000000000000000000000000000000818200c200000000000000000000000000000000000000000000000000410120612000000000000000000000000000000000000000000000001050909040a0000000000000000000000000000000000000000000003048505050285000000000000000000000000000000000000000000000001820282c102c000000000000000000000000000000000000000000000002081218081800000000000000000000000000000000000000000000000204090a040d000000000000000000000000000000000000000000000002038586820680000000000000000000000000000000000000000000000000c20300c3800000000000000000000000000000000000000000000000002101a061e000000000000000000000000000000000000000000000001070d0f040f0000000000000000000000000000000000000000000000000386070188000000000000000000000000000000000000000000000001c343c3c1040000000000000000000000000000000000000000000121c1e1e1e1e0c1e00000000000000000000000000000000000000000000070e0f1010051000000000000000000000000000000000000000000000010385070882888000000000000000000000000000000000000000000000c1c24383c14480000000000000000000000000000000000000000000208121820240c240000000000000000000000000000000000000000000004080b11130513000000000000000000000000000000000000000000000284868889828a00000000000000000000000000000000000000000041838444848501c5000000000000000000000000000000000000000000c1822242426260e2a000000000000000000000000000000000000070b0f0f1111121414091500000000000000000000000000000002838607878787888a0a0a0a060a000000000000000000000000000000004182c38383838404c545454305400000000000000000000000000000000040c1214141a1e22282a2a162c0000000000000000000000000000000003060606090e12121314160b1600000000000000000000000000000000000081010406870707890a850b800000000000000000000000000000000000000101c283038484c58205c000000000000000000000000000000000004080c161a2026282c2c142c00000000000000000000000000000000000102040a080c101214140a17000000000000000000000000000000000000810083058789098a8a850b80000000000000000000000000000000000001028383c445054545424580000000000000000000000000000000610181a1c1e22282828282818280000000000000000000000000000000308080a09090c11151515150c1500000000000000000000000000000001030384038384860a0a8a8a860b0000000000000000000000000000000140c18181818244040505058305800000000000000000000000000000004000000040a0c141a22242a182e000000000000000000000000000000000000000002070a0e0f13160717000000000000000000000000000000000000000183850508098a8b040b0000000000000000000000000000000000000000410182c2c3c4c50205c00000000000000000000000000000000000000000612181820222a0e2e00000000000000000000000000000000000001090c0c0c0c12151509160000000000000000000000000000000184860686868689090a0a0a060a00000000000000000000000000000000c282c30343434343444444430540000000000000000000000000000061212121818181818181818241a2a000000000000000000000000000606090a0d0d0d0d0d0d0d0d12120e14000000000000000000008281828586868686868686868686888888890900000000000000000142428303030303030303030302c303c3c3c3c4c3c0000000000000000000610141414140e140c0a140e0e14121414142420000000000000000004090b0b0b000000000303030305090b0b0b0b13100000000000000104858580000000000000000202838585858585858a8780000000018280000000000000000000004142428282828282828285c360e000000000000000000000000040c0e10101010100e101010101038140000000000000000000202050303050404050505050505050505051206)
  | 5,2 => (8,95,116,0x1719021900000000000000000000f161a031a000000000000000000e13181a041b0000000000000000d11131819051c00000000000090b0e13161a1c071c00000000000040a0c0e12171b071d000000000000205070c10171c071e0000000000002040a10161c1d071e000000000000000050e161b1d051f0000000000000030d15191d1d061f0000000000008131a1d1e1e1e071e00000000000050b131a1c1e1f071f0000000000002060e10161b1f0720000000000000003090f12181e06210000000000001060e10151c2107210000000000000030d0e131a200622000000000000000010911171e0523000000000000000060c131b220523000000000000000040a1117200524000000000000000081014171d052400000000000080e14141a2023072300000000000090d0f14151d2107240000000000007070c1114161f07250000000000008080c101119210725000000000000303090909101f072600000000000000003030913200526000000000000001060b19222406250000000000000000007121f230426000000000000000020a1820220526000000000000003101b212323062500000000004131d22232323230823000000000020a121b22232424082400000000000070e14191e222407250000000000002091116191e23072600000000001070e12151c212608260000000000000071011171e250627000000000000000030c13192205280000000000000010b101820240628000000000000000090e151a2205290000000000000030d15191c220629000000000020d13191a1f25280828000000000000e1214191b22250729000000000000c0c1116191d23072a000000000040d0d11141a1e27082a0000000000508080f13181c25082b00000000000060d10171c2026072b0000000000611151b1f252729082a000000000061014191e202426082b0000000000e13191d1f1f2127082b0000008121a1d1e1e202428280a2a712181d1e1e1f1f25252828280d28013171b1b1d1d1e20202525250c2901113181b1b17171c202020200c2a912171a0f1414181a212121270d2aa0e1006080e0e0e11171a21220d2b00000000000050911181e2227072b0000000000000051420222528062a0000000000000000006152023042b0000000000000000005152126042b00000000000000207121a2027062a000000000000002060c151f240628000000000000000000409121e042900000000000000000040a121f042900000000000000103090d151f062800000000000080a13191d21240726000030a0e161a1a1e1e2123230b2300000070c1115151a1b1c1e1e0a240000002070d121217191b1e1f0a250000004080d0e1616181a1f200a2500000000107070b0f15171e200926000000000000001080f161d2006260000000000000030d181c1f2106250000000000000000003101c2004260000000000000000004101c1f0426000000000000000030d161c2005250000000000000000208101b2005230000000000000000000020d1d03240000000000000000000030d1c0324000000000000000000608111d04230000000000001080c14181c1d072100000050a0f131319191c1c1c0a1e0000000050c10101415171919091f0000002060b0c1011121414160a1f0000308090c0d0d11111111170b1e1030a0c0c0c0c0c0c0c1212170d1d0000000030d0d0d0b0c000c0d091f00000000000020d000000000b0721)
  | 5,3 => (49,142,102,0x400146000000000000000000e0fc091c000000000000033373a40044700000000a8c4dcdcf50d141d1800000002c303237384042074700000000a8a8bcd0dce4f41d200000000002b2b2f2f333506490000000000008c9898b0b01530000000000000000002323024e00000000000000000111140920000000000000000003d3f0249000000000000000000e5140924000000000000033394545044800000000000000010909180d2000000000000000000003c014a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0f0092c0000000002b333c404444064998a0c4d4eced05051111102d180282b3438383c3c3f41410a470094a8b8cccce0e40000f029200252b303034000000383b0a48008890a80000000000ccd429240000000000000002b3131034900000000000000b0b0e0f81120000000000000000002c380249000000000000000000c8d00924000000000000000002c2d024a)
  | 6,1 => (5,91,94,0x7004700000000000000001a1c021d000000000000006468740c78000000000131a1b1c1e051e0000000000506c747474147c00000141c1c1c1e1e1e071f545c60647478787878782878f11161718181b1c1d1f0a1f0000404444545870748020800000000000f151a1c20052100000000004c5460748414840000000000d10151d220522000000000000003868880c8c0000000000000131a230323000000000000003450880c900000000000000141c2303240000000000545c64788c148c0000000000f12171f240524000000000000004074900c940000000000000151d250325000000000000003c78900c9800000000000001f202503260000000000647c8488941494000000000111f20212305260000000000648088889014980000019212121232324072568707478888c8c8c8c8c288d4161b1d2021222424240a240000546474787c8894942094000000000141a202425052600000000006074889498149800000000012181f25270527000000000000004c889c0ca0000000000000018222803280000000000000048709c0ca4000000000000019212803290000000000687c909ca014a0000000000141a2127290529000000000000005490a40ca800000000000001a242a032a00000000000000508ca40cac000000000000024252a032b0000000000789098a0a814a80000000001624252728052b000000000078949ca0a414ac000001e262626292929072a7c84889ca0a0a0a0a0a028a191c20262929292929290a290000688c9ca4a4a4a4a420a80001f2327272828282a082a000064849090989498a420ac000232323232323272a082b907474848c8c90a0a8a828a8000001b1d2324242528072b0000006474888c8c94a41cac000191c1e2020202529082a60646464708094a0a0a028a0000000016191d1d212506290000000000005464849810a400000000014171a22260528000000505864747480941c9931414151a1d202323230a2300000048586c6c7c8c901c9000000001214171c2124062500000000484c60788c9418940000000001117191f240526000000000058606480941498000000013171b2024250625000000004c506070808c189800000141415191c1f2407260000505454646c74889020953141416191d212323230a230000000044586868748018900000000000010141c21042400000000003c48587484148c000000f11161a1a1d200721383c3c485c68747878782878000000d111617171a1a071f000000343c485050506c1c7c0000d0e131415151b1b081e3048505454545468686828700001113141414141414081e0000000038484848484818800000000000e0f0f0f0f05220000000000003c404040109000000000000000010100226)
  | 6,2 => (48,135,94,0x45014900000000000001090d180d240000000003c424445470548000000000001090d111811240000000003c434545450549000000011111111919181923d3f40414546464646460a46dce4f8fd010109090d14291c000383939000000004208480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004646024600000000000000010908091c0000000000000003c3c0248000000000000ececf5101120000000000003a3c3d3e04490000000000e4ecf0f91015240000000003a3d3e434505480000000000dcecf4f4fc152400000373738393b3e4307490000dce0e0e0e0000108212000036373700000000400848)
  | 7,1 => (48,144,95,0x88028a00000000000000010d140918000000000002222222302230000000000424444444505470000000000848488888c0a8e00000001050515191918191800000212121222223a203a38000404042424244444308480000868686868686848410900000010d0d0d0d0d0d0c1d2800000000020a080002402a48000000000000045484803480000000000000086868a069200000000000000010d1c0924000000000000022a3a381a4000000004346464646460646000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002223812600000000000047474748044b000000008a8c8c8e90900c9311191919191919191918291a1212323a3a3a3a3a3238524424644474547474700470a4886868a888a8a008c8c90149000010d0d0c000111111c2124000000000000000222401248000000000000046484803480000000000000086868c06920000000000000000010c052800000000000000000000000000000000000000000460147)
  | 8,1 => (178,179,24,0x8f019c)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_1_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩
theorem layer1_1 : verifyStage (stages 1 1) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 1) (F 1 0) 4 rfl (every_append 4 (every_zero (RO 1 0)) v1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_2_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩
theorem layer1_2 : verifyStage (stages 1 2) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 2) (F 1 1) 8 rfl (every_append 8 (every_zero (RO 1 1)) v1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_3_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer1_3 : verifyStage (stages 1 3) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 3) (F 1 2) 16 rfl (every_append 16 (every_zero (RO 1 2)) v1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_4_0 : Holds (everyFrom (RO 1 3) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer1_4 : verifyStage (stages 1 4) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 4) (F 1 3) 32 rfl (every_append 32 (every_zero (RO 1 3)) v1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_5_0 : Holds (everyFrom (RO 1 4) 0 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_5_21 : Holds (everyFrom (RO 1 4) 21 39 = true) := ⟨by decide +kernel⟩
theorem layer1_5 : verifyStage (stages 1 5) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 5) (F 1 4) 60 rfl (every_append 60 (every_append 21 (every_zero (RO 1 4)) v1_5_0.out rfl) v1_5_21.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_6_0 : Holds (everyFrom (RO 1 5) 0 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_6_23 : Holds (everyFrom (RO 1 5) 23 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_6_45 : Holds (everyFrom (RO 1 5) 45 56 = true) := ⟨by decide +kernel⟩
theorem layer1_6 : verifyStage (stages 1 6) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 6) (F 1 5) 101 rfl (every_append 101 (every_append 45 (every_append 23 (every_zero (RO 1 5)) v1_6_0.out rfl) v1_6_23.out rfl) v1_6_45.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_7_0 : Holds (everyFrom (RO 1 6) 0 105 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v1_7_105 : Holds (everyFrom (RO 1 6) 105 55 = true) := ⟨by decide +kernel⟩
theorem layer1_7 : verifyStage (stages 1 7) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 7) (F 1 6) 160 rfl (every_append 160 (every_append 105 (every_zero (RO 1 6)) v1_7_0.out rfl) v1_7_105.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_1_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem layer2_1 : verifyStage (stages 2 1) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 1) (F 2 0) 8 rfl (every_append 8 (every_zero (RO 2 0)) v2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_2_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer2_2 : verifyStage (stages 2 2) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 2) (F 2 1) 16 rfl (every_append 16 (every_zero (RO 2 1)) v2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_3_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer2_3 : verifyStage (stages 2 3) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 3) (F 2 2) 32 rfl (every_append 32 (every_zero (RO 2 2)) v2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_4_0 : Holds (everyFrom (RO 2 3) 0 57 = true) := ⟨by decide +kernel⟩
theorem layer2_4 : verifyStage (stages 2 4) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 4) (F 2 3) 57 rfl (every_append 57 (every_zero (RO 2 3)) v2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_5_0 : Holds (everyFrom (RO 2 4) 0 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_5_38 : Holds (everyFrom (RO 2 4) 38 51 = true) := ⟨by decide +kernel⟩
theorem layer2_5 : verifyStage (stages 2 5) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 5) (F 2 4) 89 rfl (every_append 89 (every_append 38 (every_zero (RO 2 4)) v2_5_0.out rfl) v2_5_38.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v2_6_0 : Holds (everyFrom (RO 2 5) 0 134 = true) := ⟨by decide +kernel⟩
theorem layer2_6 : verifyStage (stages 2 6) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 6) (F 2 5) 134 rfl (every_append 134 (every_zero (RO 2 5)) v2_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_1_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem layer3_1 : verifyStage (stages 3 1) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 1) (F 3 0) 16 rfl (every_append 16 (every_zero (RO 3 0)) v3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_2_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer3_2 : verifyStage (stages 3 2) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 2) (F 3 1) 32 rfl (every_append 32 (every_zero (RO 3 1)) v3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_3_0 : Holds (everyFrom (RO 3 2) 0 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_3_37 : Holds (everyFrom (RO 3 2) 37 22 = true) := ⟨by decide +kernel⟩
theorem layer3_3 : verifyStage (stages 3 3) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 3) (F 3 2) 59 rfl (every_append 59 (every_append 37 (every_zero (RO 3 2)) v3_3_0.out rfl) v3_3_37.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_0 : Holds (everyFrom (RO 3 3) 0 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_46 : Holds (everyFrom (RO 3 3) 46 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_4_89 : Holds (everyFrom (RO 3 3) 89 11 = true) := ⟨by decide +kernel⟩
theorem layer3_4 : verifyStage (stages 3 4) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 4) (F 3 3) 100 rfl (every_append 100 (every_append 89 (every_append 46 (every_zero (RO 3 3)) v3_4_0.out rfl) v3_4_46.out rfl) v3_4_89.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_5_0 : Holds (everyFrom (RO 3 4) 0 146 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v3_5_146 : Holds (everyFrom (RO 3 4) 146 4 = true) := ⟨by decide +kernel⟩
theorem layer3_5 : verifyStage (stages 3 5) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 5) (F 3 4) 150 rfl (every_append 150 (every_append 146 (every_zero (RO 3 4)) v3_5_0.out rfl) v3_5_146.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_1_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩
theorem layer4_1 : verifyStage (stages 4 1) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 1) (F 4 0) 32 rfl (every_append 32 (every_zero (RO 4 0)) v4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_2_0 : Holds (everyFrom (RO 4 1) 0 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_2_30 : Holds (everyFrom (RO 4 1) 30 28 = true) := ⟨by decide +kernel⟩
theorem layer4_2 : verifyStage (stages 4 2) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 2) (F 4 1) 58 rfl (every_append 58 (every_append 30 (every_zero (RO 4 1)) v4_2_0.out rfl) v4_2_30.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_0 : Holds (everyFrom (RO 4 2) 0 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_41 : Holds (everyFrom (RO 4 2) 41 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_3_77 : Holds (everyFrom (RO 4 2) 77 15 = true) := ⟨by decide +kernel⟩
theorem layer4_3 : verifyStage (stages 4 3) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 3) (F 4 2) 92 rfl (every_append 92 (every_append 77 (every_append 41 (every_zero (RO 4 2)) v4_3_0.out rfl) v4_3_41.out rfl) v4_3_77.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_4_0 : Holds (everyFrom (RO 4 3) 0 134 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v4_4_134 : Holds (everyFrom (RO 4 3) 134 2 = true) := ⟨by decide +kernel⟩
theorem layer4_4 : verifyStage (stages 4 4) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 4) (F 4 3) 136 rfl (every_append 136 (every_append 134 (every_zero (RO 4 3)) v4_4_0.out rfl) v4_4_134.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_1_0 : Holds (everyFrom (RO 5 0) 0 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_1_22 : Holds (everyFrom (RO 5 0) 22 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_1_47 : Holds (everyFrom (RO 5 0) 47 14 = true) := ⟨by decide +kernel⟩
theorem layer5_1 : verifyStage (stages 5 1) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 1) (F 5 0) 61 rfl (every_append 61 (every_append 47 (every_append 22 (every_zero (RO 5 0)) v5_1_0.out rfl) v5_1_22.out rfl) v5_1_47.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_0 : Holds (everyFrom (RO 5 1) 0 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_41 : Holds (everyFrom (RO 5 1) 41 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_54 : Holds (everyFrom (RO 5 1) 54 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_2_80 : Holds (everyFrom (RO 5 1) 80 15 = true) := ⟨by decide +kernel⟩
theorem layer5_2 : verifyStage (stages 5 2) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 2) (F 5 1) 95 rfl (every_append 95 (every_append 80 (every_append 54 (every_append 41 (every_zero (RO 5 1)) v5_2_0.out rfl) v5_2_41.out rfl) v5_2_54.out rfl) v5_2_80.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_3_0 : Holds (everyFrom (RO 5 2) 0 139 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v5_3_139 : Holds (everyFrom (RO 5 2) 139 3 = true) := ⟨by decide +kernel⟩
theorem layer5_3 : verifyStage (stages 5 3) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 3) (F 5 2) 142 rfl (every_append 142 (every_append 139 (every_zero (RO 5 2)) v5_3_0.out rfl) v5_3_139.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_0 : Holds (everyFrom (RO 6 0) 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_40 : Holds (everyFrom (RO 6 0) 40 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_1_74 : Holds (everyFrom (RO 6 0) 74 17 = true) := ⟨by decide +kernel⟩
theorem layer6_1 : verifyStage (stages 6 1) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 1) (F 6 0) 91 rfl (every_append 91 (every_append 74 (every_append 40 (every_zero (RO 6 0)) v6_1_0.out rfl) v6_1_40.out rfl) v6_1_74.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v6_2_0 : Holds (everyFrom (RO 6 1) 0 135 = true) := ⟨by decide +kernel⟩
theorem layer6_2 : verifyStage (stages 6 2) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 2) (F 6 1) 135 rfl (every_append 135 (every_zero (RO 6 1)) v6_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v7_1_0 : Holds (everyFrom (RO 7 0) 0 137 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v7_1_137 : Holds (everyFrom (RO 7 0) 137 7 = true) := ⟨by decide +kernel⟩
theorem layer7_1 : verifyStage (stages 7 1) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 1) (F 7 0) 144 rfl (every_append 144 (every_append 137 (every_zero (RO 7 0)) v7_1_0.out rfl) v7_1_137.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v8_1_0 : Holds (everyFrom (RO 8 0) 0 179 = true) := ⟨by decide +kernel⟩
theorem layer8_1 : verifyStage (stages 8 1) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 1) (F 8 0) 179 rfl (every_append 179 (every_zero (RO 8 0)) v8_1_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer1_1
  · exact layer1_2
  · exact layer1_3
  · exact layer1_4
  · exact layer1_5
  · exact layer1_6
  · exact layer1_7
  · rfl

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer2_1
  · exact layer2_2
  · exact layer2_3
  · exact layer2_4
  · exact layer2_5
  · exact layer2_6
  · rfl
  · rfl

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer3_1
  · exact layer3_2
  · exact layer3_3
  · exact layer3_4
  · exact layer3_5
  · rfl
  · rfl
  · rfl

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer4_1
  · exact layer4_2
  · exact layer4_3
  · exact layer4_4
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer5_1
  · exact layer5_2
  · exact layer5_3
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer6_1
  · exact layer6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact layer8_1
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

def rb : ℕ → ℕ → ℕ
  | 143, 1 => 19
  | 143, 2 => 66
  | 143, 3 => 100
  | 143, 4 => 125
  | 143, 5 => 137
  | 143, 6 => 140
  | 143, 7 => 142
  | 143, 8 => 143
  | 144, 1 => 17
  | 144, 2 => 62
  | 144, 3 => 94
  | 144, 4 => 119
  | 144, 5 => 134
  | 144, 6 => 136
  | 144, 7 => 141
  | 144, 8 => 144
  | 145, 1 => 14
  | 145, 2 => 53
  | 145, 3 => 80
  | 145, 4 => 108
  | 145, 5 => 125
  | 145, 6 => 131
  | 145, 7 => 141
  | 145, 8 => 145
  | 146, 1 => 11
  | 146, 2 => 48
  | 146, 3 => 72
  | 146, 4 => 100
  | 146, 5 => 118
  | 146, 6 => 131
  | 146, 7 => 141
  | 146, 8 => 146
  | 147, 1 => 8
  | 147, 2 => 43
  | 147, 3 => 65
  | 147, 4 => 96
  | 147, 5 => 113
  | 147, 6 => 130
  | 147, 7 => 139
  | 147, 8 => 147
  | 148, 1 => 6
  | 148, 2 => 39
  | 148, 3 => 58
  | 148, 4 => 92
  | 148, 5 => 112
  | 148, 6 => 129
  | 148, 7 => 138
  | 148, 8 => 148
  | 149, 1 => 5
  | 149, 2 => 37
  | 149, 3 => 54
  | 149, 4 => 88
  | 149, 5 => 110
  | 149, 6 => 128
  | 149, 7 => 138
  | 149, 8 => 149
  | 150, 1 => 4
  | 150, 2 => 34
  | 150, 3 => 53
  | 150, 4 => 85
  | 150, 5 => 107
  | 150, 6 => 125
  | 150, 7 => 137
  | 150, 8 => 150
  | 151, 1 => 3
  | 151, 2 => 31
  | 151, 3 => 51
  | 151, 4 => 81
  | 151, 5 => 106
  | 151, 6 => 125
  | 151, 7 => 137
  | 151, 8 => 151
  | 152, 1 => 3
  | 152, 2 => 30
  | 152, 3 => 48
  | 152, 4 => 79
  | 152, 5 => 103
  | 152, 6 => 124
  | 152, 7 => 136
  | 152, 8 => 152
  | _, _ => 0

def cutAb : ℕ → ℕ → ℕ
  | 143, 1 => 221
  | 143, 2 => 182
  | 143, 3 => 182
  | 143, 4 => 185
  | 143, 5 => 187
  | 143, 6 => 187
  | 143, 7 => 180
  | 144, 1 => 221
  | 144, 2 => 182
  | 144, 3 => 182
  | 144, 4 => 183
  | 144, 5 => 186
  | 144, 6 => 186
  | 144, 7 => 184
  | 145, 1 => 222
  | 145, 2 => 183
  | 145, 3 => 184
  | 145, 4 => 183
  | 145, 5 => 184
  | 145, 6 => 179
  | 145, 7 => 184
  | 146, 1 => 221
  | 146, 2 => 183
  | 146, 3 => 182
  | 146, 4 => 182
  | 146, 5 => 182
  | 146, 6 => 182
  | 146, 7 => 184
  | 147, 1 => 218
  | 147, 2 => 182
  | 147, 3 => 183
  | 147, 4 => 186
  | 147, 5 => 181
  | 147, 6 => 182
  | 147, 7 => 183
  | 148, 1 => 202
  | 148, 2 => 181
  | 148, 3 => 182
  | 148, 4 => 185
  | 148, 5 => 195
  | 148, 6 => 183
  | 148, 7 => 198
  | 149, 1 => 201
  | 149, 2 => 179
  | 149, 3 => 207
  | 149, 4 => 184
  | 149, 5 => 194
  | 149, 6 => 185
  | 149, 7 => 199
  | 150, 1 => 206
  | 150, 2 => 175
  | 150, 3 => 208
  | 150, 4 => 187
  | 150, 5 => 196
  | 150, 6 => 179
  | 150, 7 => 192
  | 151, 1 => 135
  | 151, 2 => 174
  | 151, 3 => 207
  | 151, 4 => 177
  | 151, 5 => 194
  | 151, 6 => 179
  | 151, 7 => 193
  | 152, 1 => 135
  | 152, 2 => 176
  | 152, 3 => 207
  | 152, 4 => 178
  | 152, 5 => 192
  | 152, 6 => 179
  | 152, 7 => 195
  | _, _ => 0

/-- The two translates of the eight-element set share a window of width `b`.
The second translate ends only `156 - b` below the first translate's starting point. -/
def bellAb (r b m : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 i + max i (expand 8 j) ≤ m + 156 then
      let lo0 := max (expand 8 i - i) (b - (i-j))
      let lo1 := max (expand 8 j) (i - (156-b)) - j
      if lo0 + lo1 ≤ b then
        minFrom (fun d => certified stages r (8-r) i d +
          certified stages r (8-r) j (b-d)) lo0 (b-lo1+1-lo0)
      else 512
    else 512) (m-256) (m/2+1-(m-256))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab143 : Holds (every (fun k => decide (rb 143 (k+1) ≤ bellAb (k+1) 143 (cutAb 143 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab144 : Holds (every (fun k => decide (rb 144 (k+1) ≤ bellAb (k+1) 144 (cutAb 144 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab145 : Holds (every (fun k => decide (rb 145 (k+1) ≤ bellAb (k+1) 145 (cutAb 145 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab146 : Holds (every (fun k => decide (rb 146 (k+1) ≤ bellAb (k+1) 146 (cutAb 146 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab147 : Holds (every (fun k => decide (rb 147 (k+1) ≤ bellAb (k+1) 147 (cutAb 147 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab148 : Holds (every (fun k => decide (rb 148 (k+1) ≤ bellAb (k+1) 148 (cutAb 148 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab149 : Holds (every (fun k => decide (rb 149 (k+1) ≤ bellAb (k+1) 149 (cutAb 149 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab150 : Holds (every (fun k => decide (rb 150 (k+1) ≤ bellAb (k+1) 150 (cutAb 150 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab151 : Holds (every (fun k => decide (rb 151 (k+1) ≤ bellAb (k+1) 151 (cutAb 151 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rab152 : Holds (every (fun k => decide (rb 152 (k+1) ≤ bellAb (k+1) 152 (cutAb 152 (k+1)))) 7 = true) := ⟨by decide +kernel⟩
theorem boundAb_certified {b r : ℕ} (hb1 : 143 ≤ b) (hb2 : b ≤ 152)
    (hr1 : 1 ≤ r) (hr7 : r ≤ 7) : rb b r ≤ bellAb r b (cutAb b r) := by
  have he : (r-1)+1 = r := by omega
  have hk : r-1 < 7 := by omega
  interval_cases b
  · have h := every_spec rab143.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab144.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab145.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab146.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab147.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab148.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab149.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab150.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab151.out hk
    rw [he] at h
    exact of_decide_eq_true h
  · have h := every_spec rab152.out hk
    rw [he] at h
    exact of_decide_eq_true h

theorem distinct_subset {A B : Finset ℕ} {N : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hBA : B ⊆ A) :
    Erdos1.IsSumDistinctSet B N := by
  refine ⟨hBA.trans h.1, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
  apply Subtype.ext
  have hEq := @h.2
    ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ heq
  exact congrArg (fun U : ↥A.powerset => U.val) hEq

theorem bound_ab_on_subset {A B : Finset ℕ} {b : ℕ}
    (h : Erdos1.IsSumDistinctSet A 156) (hc : A.card = 9) (ha_mem : 156 ∈ A)
    (hb1 : 143 ≤ b) (hb2 : b ≤ 152)
    (hb_all : ∀ x ∈ A.erase 156, x ≤ b) (hB : B ⊆ A.erase 156)
    (hne : B.Nonempty) (hr7 : B.card ≤ 7) :
    rb b B.card ≤ B.max' hne := by
  let r := B.card
  have hr1 : 1 ≤ r := card_pos.mpr hne
  have hr7' : r ≤ 7 := hr7
  let m := cutAb b r
  have hm512 : m ≤ 512 := by
    dsimp [m]
    interval_cases b <;> interval_cases r <;> decide
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm512)
  let A' := A.erase 156
  have hA' := distinct_subset h (erase_subset 156 A)
  have ha' : (156 : ℕ) ∉ A' := notMem_erase 156 A
  have hins : insert 156 A' = A := insert_erase ha_mem
  have hcA' : A'.card = 8 := by simp [A', card_erase_of_mem ha_mem, hc]
  have hsplit : ∀ s : ℤ, rank A s = rank A' s + rank A' (s - 156) := by
    intro s
    rw [← hins, rank_insert ha']
    norm_num
  let i := rank A' t
  let j := rank A' (t - 156)
  have hi256 : i ≤ 256 := by
    have hle := rank_le A' t
    rw [hcA'] at hle
    exact hle
  have hji : j ≤ i := rank_mono A' (by omega)
  have hij : i + j = m := (hsplit t).symm.trans ht
  have hga0 : expand 8 i ≤ rank A' (t + (156 : ℕ)) := by
    have h0 := growth A' 156 (fun x hx ↦ (mem_Icc.mp (h.1 (mem_of_mem_erase hx))).2) (by omega) t
    rwa [hcA'] at h0
  have hga1 : expand 8 j ≤ i := by
    have h1 := growth A' 156 (fun x hx ↦ (mem_Icc.mp (h.1 (mem_of_mem_erase hx))).2) (by omega) (t - 156)
    rwa [hcA', show t - (156 : ℤ) + (156 : ℕ) = t by omega] at h1
  have hw_a : expand 8 i + max i (expand 8 j) ≤ m + 156 := by
    rw [max_eq_left hga1]
    have hwin := window h t 156
    rw [hsplit (t + (156 : ℕ)), ht, show t + (156 : ℕ) - 156 = t by omega] at hwin
    exact (Nat.add_le_add_right hga0 i).trans hwin
  let i' := rank A' (t + b)
  let j' := rank A' (t + b - 156)
  have hgb0 : expand 8 i ≤ i' := by
    have h0 := growth A' b hb_all (by omega) t
    rwa [hcA'] at h0
  have hgb1 : expand 8 j ≤ j' := by
    have h1 := growth A' b hb_all (by omega) (t - 156)
    rwa [hcA', show t - (156 : ℤ) + b = t + b - 156 by ring] at h1
  have hi' : i ≤ i' := rank_mono A' (by omega)
  have hj' : j ≤ j' := rank_mono A' (by omega)
  have hj'i : j' ≤ i := rank_mono A' (by omega)
  have hgap : i ≤ j' + (156-b) := by
    have hw := window hA' (t + b - 156) (156-b)
    rwa [show t + (b : ℤ) - 156 + ((156-b : ℕ) : ℤ) = t by omega] at hw
  have hw_b : i' + j' ≤ i + j + b := by
    have hwin := window h t b
    rwa [hsplit (t+b), ht, ← hij] at hwin
  let d1 := j'-j
  let d0 := b-d1
  let lo0 := max (expand 8 i - i) (b-(i-j))
  let lo1 := max (expand 8 j) (i-(156-b))-j
  have hd1 : d1 ≤ b := by dsimp [d1]; omega
  have hd0lo : lo0 ≤ d0 := by dsimp [lo0, d0, d1]; omega
  have hd1lo : lo1 ≤ d1 := by dsimp [lo1, d1]; omega
  have hlo : lo0 + lo1 ≤ b := by dsimp [d0] at hd0lo; omega
  let P' := A' \ B
  have hU' : P' ∪ B = A' := sdiff_union_of_subset hB
  have hP'card : P'.card = 8-r := by rw [card_sdiff_of_subset hB, hcA']
  let w := B.max' hne
  have hw_le_b : w ≤ b := hb_all w (hB (max'_mem B hne))
  have hP'_le_b : ∀ x ∈ P', x ≤ b := fun x hx ↦ hb_all x (mem_sdiff.mp hx).1
  have he0 := envelope_sound P' B disjoint_sdiff_self_left r w b rfl (by omega)
    (fun x hx ↦ le_max' B x hx) hw_le_b hP'_le_b (by rw [hU', hcA']; decide) t d0
    (by rw [hU']; change i' ≤ i + d0; dsimp [d0, d1]; omega)
  have he1 := envelope_sound P' B disjoint_sdiff_self_left r w b rfl (by omega)
    (fun x hx ↦ le_max' B x hx) hw_le_b hP'_le_b (by rw [hU', hcA']; decide) (t-156) (b-d0)
    (by rw [hU', show t - (156 : ℤ) + b = t + b - 156 by ring]
        change j' ≤ j + (b-d0)
        dsimp [d0, d1]
        omega)
  rw [hU', hP'card] at he0 he1
  rw [show t - (156 : ℤ) + w = t + w - 156 by ring] at he1
  have hc0 := certified_le stages r (8-r) i d0 (by omega) (verified r hr1 (by omega))
  have hc1 := certified_le stages r (8-r) j (b-d0) (by omega) (verified r hr1 (by omega))
  have hw_w : rank A' (t + w) + rank A' (t + w - 156) ≤ i + j + w := by
    have hwin := window h t w
    rwa [hsplit (t+w), ht, ← hij] at hwin
  have hsum_le_w : certified stages r (8-r) i d0 + certified stages r (8-r) j (b-d0) ≤ w := by
    change envelope r (8-r) i d0 + i ≤ rank A' (t + w) at he0
    change envelope r (8-r) j (b-d0) + j ≤ rank A' (t + w - 156) at he1
    omega
  have hbell_le : bellAb r b m ≤ w := by
    unfold bellAb
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    rw [show m-j = i by omega, if_pos hw_a]
    change (if lo0 + lo1 ≤ b then minFrom _ lo0 (b-lo1+1-lo0) else 512) ≤ w
    rw [if_pos hlo]
    exact (minFrom_le _ _ _ d0 hd0lo (by dsimp [d0]; omega)).trans hsum_le_w
  exact (boundAb_certified hb1 hb2 hr1 hr7).trans hbell_le
noncomputable def five (b : ℕ) : ℕ → ℕ → Bool → Bool :=
  k5 (2 ^ rb b 1) (2 ^ rb b 2) (2 ^ rb b 3) (2 ^ rb b 4) (2 ^ rb b 5)

theorem five_complete {A : Finset ℕ} {b : ℕ} (c : Ctx A 156 (rb b)) :
    Complete A 5 (five b) := k5_complete c

def afterMax : ℕ := fcommon F0 (2 ^ 156)
def afterTwo (b : ℕ) : ℕ := fcommon afterMax (2 ^ b)
def afterThree (b a : ℕ) : ℕ := fcommon (afterTwo b) (2 ^ a)

def Between (p : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → p n

theorem one {p : ℕ → Prop} {n : ℕ} (h : p n) : Between p n (n + 1) := by
  intro j hj hlt
  obtain rfl : j = n := by omega
  exact h

theorem join {p : ℕ → Prop} {lo mid hi : ℕ}
    (left : Between p lo mid) (right : Between p mid hi) : Between p lo hi := by
  intro j hj hlt
  rcases lt_or_ge j mid with h | h
  · exact left j hj h
  · exact right j h hlt

def RejectFourth (b a d : ℕ) : Prop :=
  ∀ A, Ctx A 156 (rb b) → (afterThree b a).testBit (1450+d) = true →
    ¬ St A 5 d (fcommon (afterThree b a) (2 ^ d))

noncomputable def checkFourth (b a lo hi : ℕ) : Bool :=
  levelK (five b) (2 ^ lo) (2 ^ hi) (afterThree b a) false

theorem fourth {b a lo hi : ℕ} (h : checkFourth b a lo hi = false) :
    Between (RejectFourth b a) lo hi := by
  intro d hlo hhi A c hbit hst
  have e := range_true (five_complete c) (k5_mono _ _ _ _ _) hlo hhi hbit hst false
  exact Bool.false_ne_true (h.symm.trans e)

def RejectThird (b a : ℕ) : Prop := ∀ A, Ctx A 156 (rb b) → ¬ St A 6 a (afterThree b a)

theorem third {b a : ℕ} (h : Between (RejectFourth b a) (rb b 6) a) : RejectThird b a := by
  intro A c hs
  obtain ⟨d, hlo, hhi, hbit, hst⟩ := st_step c (j := 5) (by decide) hs
  exact h d hlo hhi A c hbit hst

def RejectSecond (b : ℕ) : Prop := ∀ A, Ctx A 156 (rb b) → ¬ St A 7 b (afterTwo b)

theorem second {b : ℕ} (h : Between (RejectThird b) (rb b 7) b) : RejectSecond b := by
  intro A c hs
  obtain ⟨a, hlo, hhi, _, hst⟩ := st_step c (j := 6) (by decide) hs
  exact h a hlo hhi A c hst
/-- The global certificate is needed only to locate the second-largest element. -/
theorem second_ge_min {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A 156)
    (hc : A.card = 9) (hm : 156 ∈ A) (hne : (A.erase 156).Nonempty) :
    143 ≤ (A.erase 156).max' hne := by
  let B := A.erase 156
  have hB : B ⊆ A := erase_subset 156 A
  have hcB : B.card = 8 := by rw [card_erase_of_mem hm, hc]
  obtain ⟨t, ht⟩ := exists_rank h (m := 178) (by rw [hc]; decide)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 1 := by rw [card_sdiff_of_subset hB, hc, hcB]
  let w := B.max' hne
  have hwM : w ≤ 156 := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left 8 w 156 hcB (by decide)
    (fun x hx ↦ le_max' B x hx) hwM
    (fun _ hx ↦ (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU, hc]) t 156
    (by rw [hU]; exact window h t 156)
  rw [hU, hp, ht] at hh
  have hw := window h t w
  rw [ht] at hw
  have htab := certified_le stages 8 1 178 156 (by decide) verified_8
  have hcert : 143 ≤ certified stages 8 1 178 156 := by decide +kernel
  change 143 ≤ w
  omega

theorem rank_context {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A 156)
    (hc : A.card = 9) (hm : 156 ∈ A) (hne : (A.erase 156).Nonempty)
    {b : ℕ} (hb : (A.erase 156).max' hne = b) (hb1 : 143 ≤ b) (hb2 : b ≤ 152) :
    Ctx A 156 (rb b) := by
  refine ⟨h, hc, by decide, ?_⟩
  intro B hBA hneB h8
  have h1 : 1 ≤ B.card := card_pos.mpr hneB
  have hbound : rb b B.card ≤ b := by interval_cases b <;> interval_cases B.card <;> decide
  by_cases hmB : 156 ∈ B
  · exact hbound.trans (hb2.trans ((by decide : 152 ≤ 156).trans (le_max' B 156 hmB)))
  have hsub : B ⊆ A.erase 156 := fun x hx =>
    mem_erase.mpr ⟨fun he => hmB (he ▸ hx), hBA hx⟩
  by_cases he : B.card = 8
  · have hc' : (A.erase 156).card = 8 := by rw [card_erase_of_mem hm, hc]
    have heq : B = A.erase 156 := eq_of_subset_of_card_le hsub (by omega)
    have hbB : b ∈ B := by
      rw [heq, ← hb]
      exact max'_mem _ _
    exact hbound.trans (le_max' B b hbB)
  · exact bound_ab_on_subset h hc hm hb1 hb2
      (fun x hx => hb ▸ le_max' (A.erase 156) x hx) hsub hneB (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c143_142_140 : Holds (checkFourth 143 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_143_142 : RejectThird 143 142 :=
  third (fourth c143_142_140.out)

theorem second_143 : RejectSecond 143 :=
  second (one third_143_142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_141_136 : Holds (checkFourth 144 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_141_139 : Holds (checkFourth 144 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_144_141 : RejectThird 144 141 :=
  third (join (fourth c144_141_136.out) (fourth c144_141_139.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_142_136 : Holds (checkFourth 144 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_142_139 : Holds (checkFourth 144 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_144_142 : RejectThird 144 142 :=
  third (join (fourth c144_142_136.out) (fourth c144_142_139.out))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_143_136 : Holds (checkFourth 144 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_143_139 : Holds (checkFourth 144 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c144_143_142 : Holds (checkFourth 144 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_144_143 : RejectThird 144 143 :=
  third (join (fourth c144_143_136.out) (join (fourth c144_143_139.out) (fourth c144_143_142.out)))

theorem second_144 : RejectSecond 144 :=
  second (join (one third_144_141) (join (one third_144_142) (one third_144_143)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_141_131 : Holds (checkFourth 145 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_141_134 : Holds (checkFourth 145 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_141_137 : Holds (checkFourth 145 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_141_140 : Holds (checkFourth 145 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_145_141 : RejectThird 145 141 :=
  third (join (join (fourth c145_141_131.out) (fourth c145_141_134.out)) (join (fourth c145_141_137.out) (fourth c145_141_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_142_131 : Holds (checkFourth 145 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_142_134 : Holds (checkFourth 145 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_142_137 : Holds (checkFourth 145 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_142_140 : Holds (checkFourth 145 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_145_142 : RejectThird 145 142 :=
  third (join (join (fourth c145_142_131.out) (fourth c145_142_134.out)) (join (fourth c145_142_137.out) (fourth c145_142_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_143_131 : Holds (checkFourth 145 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_143_134 : Holds (checkFourth 145 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_143_137 : Holds (checkFourth 145 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_143_140 : Holds (checkFourth 145 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_145_143 : RejectThird 145 143 :=
  third (join (join (fourth c145_143_131.out) (fourth c145_143_134.out)) (join (fourth c145_143_137.out) (fourth c145_143_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_144_131 : Holds (checkFourth 145 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_144_134 : Holds (checkFourth 145 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_144_137 : Holds (checkFourth 145 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_144_140 : Holds (checkFourth 145 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c145_144_143 : Holds (checkFourth 145 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_145_144 : RejectThird 145 144 :=
  third (join (join (fourth c145_144_131.out) (fourth c145_144_134.out)) (join (fourth c145_144_137.out) (join (fourth c145_144_140.out) (fourth c145_144_143.out))))

theorem second_145 : RejectSecond 145 :=
  second (join (join (one third_145_141) (one third_145_142)) (join (one third_145_143) (one third_145_144)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_141_131 : Holds (checkFourth 146 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_141_134 : Holds (checkFourth 146 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_141_137 : Holds (checkFourth 146 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_141_140 : Holds (checkFourth 146 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_146_141 : RejectThird 146 141 :=
  third (join (join (fourth c146_141_131.out) (fourth c146_141_134.out)) (join (fourth c146_141_137.out) (fourth c146_141_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_142_131 : Holds (checkFourth 146 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_142_134 : Holds (checkFourth 146 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_142_137 : Holds (checkFourth 146 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_142_140 : Holds (checkFourth 146 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_146_142 : RejectThird 146 142 :=
  third (join (join (fourth c146_142_131.out) (fourth c146_142_134.out)) (join (fourth c146_142_137.out) (fourth c146_142_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_143_131 : Holds (checkFourth 146 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_143_134 : Holds (checkFourth 146 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_143_137 : Holds (checkFourth 146 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_143_140 : Holds (checkFourth 146 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_146_143 : RejectThird 146 143 :=
  third (join (join (fourth c146_143_131.out) (fourth c146_143_134.out)) (join (fourth c146_143_137.out) (fourth c146_143_140.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_144_131 : Holds (checkFourth 146 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_144_134 : Holds (checkFourth 146 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_144_137 : Holds (checkFourth 146 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_144_140 : Holds (checkFourth 146 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_144_143 : Holds (checkFourth 146 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_146_144 : RejectThird 146 144 :=
  third (join (join (fourth c146_144_131.out) (fourth c146_144_134.out)) (join (fourth c146_144_137.out) (join (fourth c146_144_140.out) (fourth c146_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_145_131 : Holds (checkFourth 146 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_145_134 : Holds (checkFourth 146 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_145_137 : Holds (checkFourth 146 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_145_140 : Holds (checkFourth 146 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c146_145_143 : Holds (checkFourth 146 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_146_145 : RejectThird 146 145 :=
  third (join (join (fourth c146_145_131.out) (fourth c146_145_134.out)) (join (fourth c146_145_137.out) (join (fourth c146_145_140.out) (fourth c146_145_143.out))))

theorem second_146 : RejectSecond 146 :=
  second (join (join (one third_146_141) (one third_146_142)) (join (one third_146_143) (join (one third_146_144) (one third_146_145))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_139_130 : Holds (checkFourth 147 139 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_139_133 : Holds (checkFourth 147 139 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_139_136 : Holds (checkFourth 147 139 136 139 = false) := ⟨by decide +kernel⟩
theorem third_147_139 : RejectThird 147 139 :=
  third (join (fourth c147_139_130.out) (join (fourth c147_139_133.out) (fourth c147_139_136.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_140_130 : Holds (checkFourth 147 140 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_140_133 : Holds (checkFourth 147 140 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_140_136 : Holds (checkFourth 147 140 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_140_139 : Holds (checkFourth 147 140 139 140 = false) := ⟨by decide +kernel⟩
theorem third_147_140 : RejectThird 147 140 :=
  third (join (join (fourth c147_140_130.out) (fourth c147_140_133.out)) (join (fourth c147_140_136.out) (fourth c147_140_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_141_130 : Holds (checkFourth 147 141 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_141_133 : Holds (checkFourth 147 141 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_141_136 : Holds (checkFourth 147 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_141_139 : Holds (checkFourth 147 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_147_141 : RejectThird 147 141 :=
  third (join (join (fourth c147_141_130.out) (fourth c147_141_133.out)) (join (fourth c147_141_136.out) (fourth c147_141_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_142_130 : Holds (checkFourth 147 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_142_133 : Holds (checkFourth 147 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_142_136 : Holds (checkFourth 147 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_142_139 : Holds (checkFourth 147 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_147_142 : RejectThird 147 142 :=
  third (join (join (fourth c147_142_130.out) (fourth c147_142_133.out)) (join (fourth c147_142_136.out) (fourth c147_142_139.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_143_130 : Holds (checkFourth 147 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_143_133 : Holds (checkFourth 147 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_143_136 : Holds (checkFourth 147 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_143_139 : Holds (checkFourth 147 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_143_142 : Holds (checkFourth 147 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_147_143 : RejectThird 147 143 :=
  third (join (join (fourth c147_143_130.out) (fourth c147_143_133.out)) (join (fourth c147_143_136.out) (join (fourth c147_143_139.out) (fourth c147_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_144_130 : Holds (checkFourth 147 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_144_133 : Holds (checkFourth 147 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_144_136 : Holds (checkFourth 147 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_144_139 : Holds (checkFourth 147 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_144_142 : Holds (checkFourth 147 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_147_144 : RejectThird 147 144 :=
  third (join (join (fourth c147_144_130.out) (fourth c147_144_133.out)) (join (fourth c147_144_136.out) (join (fourth c147_144_139.out) (fourth c147_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_145_130 : Holds (checkFourth 147 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_145_133 : Holds (checkFourth 147 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_145_136 : Holds (checkFourth 147 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_145_139 : Holds (checkFourth 147 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_145_142 : Holds (checkFourth 147 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_147_145 : RejectThird 147 145 :=
  third (join (join (fourth c147_145_130.out) (fourth c147_145_133.out)) (join (fourth c147_145_136.out) (join (fourth c147_145_139.out) (fourth c147_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_130 : Holds (checkFourth 147 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_133 : Holds (checkFourth 147 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_136 : Holds (checkFourth 147 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_139 : Holds (checkFourth 147 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_142 : Holds (checkFourth 147 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c147_146_145 : Holds (checkFourth 147 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_147_146 : RejectThird 147 146 :=
  third (join (join (fourth c147_146_130.out) (join (fourth c147_146_133.out) (fourth c147_146_136.out))) (join (fourth c147_146_139.out) (join (fourth c147_146_142.out) (fourth c147_146_145.out))))

theorem second_147 : RejectSecond 147 :=
  second (join (join (join (one third_147_139) (one third_147_140)) (join (one third_147_141) (one third_147_142))) (join (join (one third_147_143) (one third_147_144)) (join (one third_147_145) (one third_147_146))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_138_129 : Holds (checkFourth 148 138 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_138_132 : Holds (checkFourth 148 138 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_138_135 : Holds (checkFourth 148 138 135 138 = false) := ⟨by decide +kernel⟩
theorem third_148_138 : RejectThird 148 138 :=
  third (join (fourth c148_138_129.out) (join (fourth c148_138_132.out) (fourth c148_138_135.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_139_129 : Holds (checkFourth 148 139 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_139_132 : Holds (checkFourth 148 139 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_139_135 : Holds (checkFourth 148 139 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_139_138 : Holds (checkFourth 148 139 138 139 = false) := ⟨by decide +kernel⟩
theorem third_148_139 : RejectThird 148 139 :=
  third (join (join (fourth c148_139_129.out) (fourth c148_139_132.out)) (join (fourth c148_139_135.out) (fourth c148_139_138.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_140_129 : Holds (checkFourth 148 140 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_140_132 : Holds (checkFourth 148 140 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_140_135 : Holds (checkFourth 148 140 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_140_138 : Holds (checkFourth 148 140 138 140 = false) := ⟨by decide +kernel⟩
theorem third_148_140 : RejectThird 148 140 :=
  third (join (join (fourth c148_140_129.out) (fourth c148_140_132.out)) (join (fourth c148_140_135.out) (fourth c148_140_138.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_141_129 : Holds (checkFourth 148 141 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_141_132 : Holds (checkFourth 148 141 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_141_135 : Holds (checkFourth 148 141 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_141_138 : Holds (checkFourth 148 141 138 141 = false) := ⟨by decide +kernel⟩
theorem third_148_141 : RejectThird 148 141 :=
  third (join (join (fourth c148_141_129.out) (fourth c148_141_132.out)) (join (fourth c148_141_135.out) (fourth c148_141_138.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_142_129 : Holds (checkFourth 148 142 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_142_132 : Holds (checkFourth 148 142 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_142_135 : Holds (checkFourth 148 142 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_142_138 : Holds (checkFourth 148 142 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_142_141 : Holds (checkFourth 148 142 141 142 = false) := ⟨by decide +kernel⟩
theorem third_148_142 : RejectThird 148 142 :=
  third (join (join (fourth c148_142_129.out) (fourth c148_142_132.out)) (join (fourth c148_142_135.out) (join (fourth c148_142_138.out) (fourth c148_142_141.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_143_129 : Holds (checkFourth 148 143 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_143_132 : Holds (checkFourth 148 143 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_143_135 : Holds (checkFourth 148 143 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_143_138 : Holds (checkFourth 148 143 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_143_141 : Holds (checkFourth 148 143 141 143 = false) := ⟨by decide +kernel⟩
theorem third_148_143 : RejectThird 148 143 :=
  third (join (join (fourth c148_143_129.out) (fourth c148_143_132.out)) (join (fourth c148_143_135.out) (join (fourth c148_143_138.out) (fourth c148_143_141.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_144_129 : Holds (checkFourth 148 144 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_144_132 : Holds (checkFourth 148 144 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_144_135 : Holds (checkFourth 148 144 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_144_138 : Holds (checkFourth 148 144 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_144_141 : Holds (checkFourth 148 144 141 144 = false) := ⟨by decide +kernel⟩
theorem third_148_144 : RejectThird 148 144 :=
  third (join (join (fourth c148_144_129.out) (fourth c148_144_132.out)) (join (fourth c148_144_135.out) (join (fourth c148_144_138.out) (fourth c148_144_141.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_129 : Holds (checkFourth 148 145 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_132 : Holds (checkFourth 148 145 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_135 : Holds (checkFourth 148 145 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_138 : Holds (checkFourth 148 145 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_141 : Holds (checkFourth 148 145 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_145_144 : Holds (checkFourth 148 145 144 145 = false) := ⟨by decide +kernel⟩
theorem third_148_145 : RejectThird 148 145 :=
  third (join (join (fourth c148_145_129.out) (join (fourth c148_145_132.out) (fourth c148_145_135.out))) (join (fourth c148_145_138.out) (join (fourth c148_145_141.out) (fourth c148_145_144.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_129 : Holds (checkFourth 148 146 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_132 : Holds (checkFourth 148 146 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_135 : Holds (checkFourth 148 146 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_138 : Holds (checkFourth 148 146 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_141 : Holds (checkFourth 148 146 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_146_144 : Holds (checkFourth 148 146 144 146 = false) := ⟨by decide +kernel⟩
theorem third_148_146 : RejectThird 148 146 :=
  third (join (join (fourth c148_146_129.out) (join (fourth c148_146_132.out) (fourth c148_146_135.out))) (join (fourth c148_146_138.out) (join (fourth c148_146_141.out) (fourth c148_146_144.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_129 : Holds (checkFourth 148 147 129 132 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_132 : Holds (checkFourth 148 147 132 135 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_135 : Holds (checkFourth 148 147 135 138 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_138 : Holds (checkFourth 148 147 138 141 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_141 : Holds (checkFourth 148 147 141 144 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c148_147_144 : Holds (checkFourth 148 147 144 147 = false) := ⟨by decide +kernel⟩
theorem third_148_147 : RejectThird 148 147 :=
  third (join (join (fourth c148_147_129.out) (join (fourth c148_147_132.out) (fourth c148_147_135.out))) (join (fourth c148_147_138.out) (join (fourth c148_147_141.out) (fourth c148_147_144.out))))

theorem second_148 : RejectSecond 148 :=
  second (join (join (join (one third_148_138) (one third_148_139)) (join (one third_148_140) (join (one third_148_141) (one third_148_142)))) (join (join (one third_148_143) (one third_148_144)) (join (one third_148_145) (join (one third_148_146) (one third_148_147)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_138_128 : Holds (checkFourth 149 138 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_138_131 : Holds (checkFourth 149 138 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_138_134 : Holds (checkFourth 149 138 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_138_137 : Holds (checkFourth 149 138 137 138 = false) := ⟨by decide +kernel⟩
theorem third_149_138 : RejectThird 149 138 :=
  third (join (join (fourth c149_138_128.out) (fourth c149_138_131.out)) (join (fourth c149_138_134.out) (fourth c149_138_137.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_139_128 : Holds (checkFourth 149 139 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_139_131 : Holds (checkFourth 149 139 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_139_134 : Holds (checkFourth 149 139 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_139_137 : Holds (checkFourth 149 139 137 139 = false) := ⟨by decide +kernel⟩
theorem third_149_139 : RejectThird 149 139 :=
  third (join (join (fourth c149_139_128.out) (fourth c149_139_131.out)) (join (fourth c149_139_134.out) (fourth c149_139_137.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_140_128 : Holds (checkFourth 149 140 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_140_131 : Holds (checkFourth 149 140 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_140_134 : Holds (checkFourth 149 140 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_140_137 : Holds (checkFourth 149 140 137 140 = false) := ⟨by decide +kernel⟩
theorem third_149_140 : RejectThird 149 140 :=
  third (join (join (fourth c149_140_128.out) (fourth c149_140_131.out)) (join (fourth c149_140_134.out) (fourth c149_140_137.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_141_128 : Holds (checkFourth 149 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_141_131 : Holds (checkFourth 149 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_141_134 : Holds (checkFourth 149 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_141_137 : Holds (checkFourth 149 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_141_140 : Holds (checkFourth 149 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_149_141 : RejectThird 149 141 :=
  third (join (join (fourth c149_141_128.out) (fourth c149_141_131.out)) (join (fourth c149_141_134.out) (join (fourth c149_141_137.out) (fourth c149_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_142_128 : Holds (checkFourth 149 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_142_131 : Holds (checkFourth 149 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_142_134 : Holds (checkFourth 149 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_142_137 : Holds (checkFourth 149 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_142_140 : Holds (checkFourth 149 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_149_142 : RejectThird 149 142 :=
  third (join (join (fourth c149_142_128.out) (fourth c149_142_131.out)) (join (fourth c149_142_134.out) (join (fourth c149_142_137.out) (fourth c149_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_143_128 : Holds (checkFourth 149 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_143_131 : Holds (checkFourth 149 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_143_134 : Holds (checkFourth 149 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_143_137 : Holds (checkFourth 149 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_143_140 : Holds (checkFourth 149 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_149_143 : RejectThird 149 143 :=
  third (join (join (fourth c149_143_128.out) (fourth c149_143_131.out)) (join (fourth c149_143_134.out) (join (fourth c149_143_137.out) (fourth c149_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_128 : Holds (checkFourth 149 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_131 : Holds (checkFourth 149 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_134 : Holds (checkFourth 149 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_137 : Holds (checkFourth 149 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_140 : Holds (checkFourth 149 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_144_143 : Holds (checkFourth 149 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_149_144 : RejectThird 149 144 :=
  third (join (join (fourth c149_144_128.out) (join (fourth c149_144_131.out) (fourth c149_144_134.out))) (join (fourth c149_144_137.out) (join (fourth c149_144_140.out) (fourth c149_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_128 : Holds (checkFourth 149 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_131 : Holds (checkFourth 149 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_134 : Holds (checkFourth 149 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_137 : Holds (checkFourth 149 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_140 : Holds (checkFourth 149 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_145_143 : Holds (checkFourth 149 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_149_145 : RejectThird 149 145 :=
  third (join (join (fourth c149_145_128.out) (join (fourth c149_145_131.out) (fourth c149_145_134.out))) (join (fourth c149_145_137.out) (join (fourth c149_145_140.out) (fourth c149_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_128 : Holds (checkFourth 149 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_131 : Holds (checkFourth 149 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_134 : Holds (checkFourth 149 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_137 : Holds (checkFourth 149 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_140 : Holds (checkFourth 149 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_146_143 : Holds (checkFourth 149 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_149_146 : RejectThird 149 146 :=
  third (join (join (fourth c149_146_128.out) (join (fourth c149_146_131.out) (fourth c149_146_134.out))) (join (fourth c149_146_137.out) (join (fourth c149_146_140.out) (fourth c149_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_128 : Holds (checkFourth 149 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_131 : Holds (checkFourth 149 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_134 : Holds (checkFourth 149 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_137 : Holds (checkFourth 149 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_140 : Holds (checkFourth 149 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_143 : Holds (checkFourth 149 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_147_146 : Holds (checkFourth 149 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_149_147 : RejectThird 149 147 :=
  third (join (join (fourth c149_147_128.out) (join (fourth c149_147_131.out) (fourth c149_147_134.out))) (join (join (fourth c149_147_137.out) (fourth c149_147_140.out)) (join (fourth c149_147_143.out) (fourth c149_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_128 : Holds (checkFourth 149 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_131 : Holds (checkFourth 149 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_134 : Holds (checkFourth 149 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_137 : Holds (checkFourth 149 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_140 : Holds (checkFourth 149 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_143 : Holds (checkFourth 149 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c149_148_146 : Holds (checkFourth 149 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_149_148 : RejectThird 149 148 :=
  third (join (join (fourth c149_148_128.out) (join (fourth c149_148_131.out) (fourth c149_148_134.out))) (join (join (fourth c149_148_137.out) (fourth c149_148_140.out)) (join (fourth c149_148_143.out) (fourth c149_148_146.out))))

theorem second_149 : RejectSecond 149 :=
  second (join (join (join (one third_149_138) (one third_149_139)) (join (one third_149_140) (join (one third_149_141) (one third_149_142)))) (join (join (one third_149_143) (join (one third_149_144) (one third_149_145))) (join (one third_149_146) (join (one third_149_147) (one third_149_148)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_137_125 : Holds (checkFourth 150 137 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_137_128 : Holds (checkFourth 150 137 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_137_131 : Holds (checkFourth 150 137 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_137_134 : Holds (checkFourth 150 137 134 137 = false) := ⟨by decide +kernel⟩
theorem third_150_137 : RejectThird 150 137 :=
  third (join (join (fourth c150_137_125.out) (fourth c150_137_128.out)) (join (fourth c150_137_131.out) (fourth c150_137_134.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_138_125 : Holds (checkFourth 150 138 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_138_128 : Holds (checkFourth 150 138 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_138_131 : Holds (checkFourth 150 138 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_138_134 : Holds (checkFourth 150 138 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_138_137 : Holds (checkFourth 150 138 137 138 = false) := ⟨by decide +kernel⟩
theorem third_150_138 : RejectThird 150 138 :=
  third (join (join (fourth c150_138_125.out) (fourth c150_138_128.out)) (join (fourth c150_138_131.out) (join (fourth c150_138_134.out) (fourth c150_138_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_139_125 : Holds (checkFourth 150 139 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_139_128 : Holds (checkFourth 150 139 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_139_131 : Holds (checkFourth 150 139 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_139_134 : Holds (checkFourth 150 139 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_139_137 : Holds (checkFourth 150 139 137 139 = false) := ⟨by decide +kernel⟩
theorem third_150_139 : RejectThird 150 139 :=
  third (join (join (fourth c150_139_125.out) (fourth c150_139_128.out)) (join (fourth c150_139_131.out) (join (fourth c150_139_134.out) (fourth c150_139_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_140_125 : Holds (checkFourth 150 140 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_140_128 : Holds (checkFourth 150 140 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_140_131 : Holds (checkFourth 150 140 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_140_134 : Holds (checkFourth 150 140 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_140_137 : Holds (checkFourth 150 140 137 140 = false) := ⟨by decide +kernel⟩
theorem third_150_140 : RejectThird 150 140 :=
  third (join (join (fourth c150_140_125.out) (fourth c150_140_128.out)) (join (fourth c150_140_131.out) (join (fourth c150_140_134.out) (fourth c150_140_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_125 : Holds (checkFourth 150 141 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_128 : Holds (checkFourth 150 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_131 : Holds (checkFourth 150 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_134 : Holds (checkFourth 150 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_137 : Holds (checkFourth 150 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_141_140 : Holds (checkFourth 150 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_150_141 : RejectThird 150 141 :=
  third (join (join (fourth c150_141_125.out) (join (fourth c150_141_128.out) (fourth c150_141_131.out))) (join (fourth c150_141_134.out) (join (fourth c150_141_137.out) (fourth c150_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_125 : Holds (checkFourth 150 142 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_128 : Holds (checkFourth 150 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_131 : Holds (checkFourth 150 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_134 : Holds (checkFourth 150 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_137 : Holds (checkFourth 150 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_142_140 : Holds (checkFourth 150 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_150_142 : RejectThird 150 142 :=
  third (join (join (fourth c150_142_125.out) (join (fourth c150_142_128.out) (fourth c150_142_131.out))) (join (fourth c150_142_134.out) (join (fourth c150_142_137.out) (fourth c150_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_125 : Holds (checkFourth 150 143 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_128 : Holds (checkFourth 150 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_131 : Holds (checkFourth 150 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_134 : Holds (checkFourth 150 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_137 : Holds (checkFourth 150 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_143_140 : Holds (checkFourth 150 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_150_143 : RejectThird 150 143 :=
  third (join (join (fourth c150_143_125.out) (join (fourth c150_143_128.out) (fourth c150_143_131.out))) (join (fourth c150_143_134.out) (join (fourth c150_143_137.out) (fourth c150_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_125 : Holds (checkFourth 150 144 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_128 : Holds (checkFourth 150 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_131 : Holds (checkFourth 150 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_134 : Holds (checkFourth 150 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_137 : Holds (checkFourth 150 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_140 : Holds (checkFourth 150 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_144_143 : Holds (checkFourth 150 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_150_144 : RejectThird 150 144 :=
  third (join (join (fourth c150_144_125.out) (join (fourth c150_144_128.out) (fourth c150_144_131.out))) (join (join (fourth c150_144_134.out) (fourth c150_144_137.out)) (join (fourth c150_144_140.out) (fourth c150_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_125 : Holds (checkFourth 150 145 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_128 : Holds (checkFourth 150 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_131 : Holds (checkFourth 150 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_134 : Holds (checkFourth 150 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_137 : Holds (checkFourth 150 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_140 : Holds (checkFourth 150 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_145_143 : Holds (checkFourth 150 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_150_145 : RejectThird 150 145 :=
  third (join (join (fourth c150_145_125.out) (join (fourth c150_145_128.out) (fourth c150_145_131.out))) (join (join (fourth c150_145_134.out) (fourth c150_145_137.out)) (join (fourth c150_145_140.out) (fourth c150_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_125 : Holds (checkFourth 150 146 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_128 : Holds (checkFourth 150 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_131 : Holds (checkFourth 150 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_134 : Holds (checkFourth 150 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_137 : Holds (checkFourth 150 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_140 : Holds (checkFourth 150 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_146_143 : Holds (checkFourth 150 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_150_146 : RejectThird 150 146 :=
  third (join (join (fourth c150_146_125.out) (join (fourth c150_146_128.out) (fourth c150_146_131.out))) (join (join (fourth c150_146_134.out) (fourth c150_146_137.out)) (join (fourth c150_146_140.out) (fourth c150_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_125 : Holds (checkFourth 150 147 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_128 : Holds (checkFourth 150 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_131 : Holds (checkFourth 150 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_134 : Holds (checkFourth 150 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_137 : Holds (checkFourth 150 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_140 : Holds (checkFourth 150 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_143 : Holds (checkFourth 150 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_147_146 : Holds (checkFourth 150 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_150_147 : RejectThird 150 147 :=
  third (join (join (join (fourth c150_147_125.out) (fourth c150_147_128.out)) (join (fourth c150_147_131.out) (fourth c150_147_134.out))) (join (join (fourth c150_147_137.out) (fourth c150_147_140.out)) (join (fourth c150_147_143.out) (fourth c150_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_125 : Holds (checkFourth 150 148 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_128 : Holds (checkFourth 150 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_131 : Holds (checkFourth 150 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_134 : Holds (checkFourth 150 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_137 : Holds (checkFourth 150 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_140 : Holds (checkFourth 150 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_143 : Holds (checkFourth 150 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_148_146 : Holds (checkFourth 150 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_150_148 : RejectThird 150 148 :=
  third (join (join (join (fourth c150_148_125.out) (fourth c150_148_128.out)) (join (fourth c150_148_131.out) (fourth c150_148_134.out))) (join (join (fourth c150_148_137.out) (fourth c150_148_140.out)) (join (fourth c150_148_143.out) (fourth c150_148_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_125 : Holds (checkFourth 150 149 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_128 : Holds (checkFourth 150 149 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_131 : Holds (checkFourth 150 149 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_134 : Holds (checkFourth 150 149 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_137 : Holds (checkFourth 150 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_140 : Holds (checkFourth 150 149 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_143 : Holds (checkFourth 150 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c150_149_146 : Holds (checkFourth 150 149 146 149 = false) := ⟨by decide +kernel⟩
theorem third_150_149 : RejectThird 150 149 :=
  third (join (join (join (fourth c150_149_125.out) (fourth c150_149_128.out)) (join (fourth c150_149_131.out) (fourth c150_149_134.out))) (join (join (fourth c150_149_137.out) (fourth c150_149_140.out)) (join (fourth c150_149_143.out) (fourth c150_149_146.out))))

theorem second_150 : RejectSecond 150 :=
  second (join (join (join (one third_150_137) (join (one third_150_138) (one third_150_139))) (join (one third_150_140) (join (one third_150_141) (one third_150_142)))) (join (join (one third_150_143) (join (one third_150_144) (one third_150_145))) (join (join (one third_150_146) (one third_150_147)) (join (one third_150_148) (one third_150_149)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_137_125 : Holds (checkFourth 151 137 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_137_128 : Holds (checkFourth 151 137 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_137_131 : Holds (checkFourth 151 137 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_137_134 : Holds (checkFourth 151 137 134 137 = false) := ⟨by decide +kernel⟩
theorem third_151_137 : RejectThird 151 137 :=
  third (join (join (fourth c151_137_125.out) (fourth c151_137_128.out)) (join (fourth c151_137_131.out) (fourth c151_137_134.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_138_125 : Holds (checkFourth 151 138 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_138_128 : Holds (checkFourth 151 138 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_138_131 : Holds (checkFourth 151 138 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_138_134 : Holds (checkFourth 151 138 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_138_137 : Holds (checkFourth 151 138 137 138 = false) := ⟨by decide +kernel⟩
theorem third_151_138 : RejectThird 151 138 :=
  third (join (join (fourth c151_138_125.out) (fourth c151_138_128.out)) (join (fourth c151_138_131.out) (join (fourth c151_138_134.out) (fourth c151_138_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_139_125 : Holds (checkFourth 151 139 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_139_128 : Holds (checkFourth 151 139 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_139_131 : Holds (checkFourth 151 139 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_139_134 : Holds (checkFourth 151 139 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_139_137 : Holds (checkFourth 151 139 137 139 = false) := ⟨by decide +kernel⟩
theorem third_151_139 : RejectThird 151 139 :=
  third (join (join (fourth c151_139_125.out) (fourth c151_139_128.out)) (join (fourth c151_139_131.out) (join (fourth c151_139_134.out) (fourth c151_139_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_140_125 : Holds (checkFourth 151 140 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_140_128 : Holds (checkFourth 151 140 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_140_131 : Holds (checkFourth 151 140 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_140_134 : Holds (checkFourth 151 140 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_140_137 : Holds (checkFourth 151 140 137 140 = false) := ⟨by decide +kernel⟩
theorem third_151_140 : RejectThird 151 140 :=
  third (join (join (fourth c151_140_125.out) (fourth c151_140_128.out)) (join (fourth c151_140_131.out) (join (fourth c151_140_134.out) (fourth c151_140_137.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_125 : Holds (checkFourth 151 141 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_128 : Holds (checkFourth 151 141 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_131 : Holds (checkFourth 151 141 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_134 : Holds (checkFourth 151 141 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_137 : Holds (checkFourth 151 141 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_141_140 : Holds (checkFourth 151 141 140 141 = false) := ⟨by decide +kernel⟩
theorem third_151_141 : RejectThird 151 141 :=
  third (join (join (fourth c151_141_125.out) (join (fourth c151_141_128.out) (fourth c151_141_131.out))) (join (fourth c151_141_134.out) (join (fourth c151_141_137.out) (fourth c151_141_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_125 : Holds (checkFourth 151 142 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_128 : Holds (checkFourth 151 142 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_131 : Holds (checkFourth 151 142 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_134 : Holds (checkFourth 151 142 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_137 : Holds (checkFourth 151 142 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_142_140 : Holds (checkFourth 151 142 140 142 = false) := ⟨by decide +kernel⟩
theorem third_151_142 : RejectThird 151 142 :=
  third (join (join (fourth c151_142_125.out) (join (fourth c151_142_128.out) (fourth c151_142_131.out))) (join (fourth c151_142_134.out) (join (fourth c151_142_137.out) (fourth c151_142_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_125 : Holds (checkFourth 151 143 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_128 : Holds (checkFourth 151 143 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_131 : Holds (checkFourth 151 143 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_134 : Holds (checkFourth 151 143 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_137 : Holds (checkFourth 151 143 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_143_140 : Holds (checkFourth 151 143 140 143 = false) := ⟨by decide +kernel⟩
theorem third_151_143 : RejectThird 151 143 :=
  third (join (join (fourth c151_143_125.out) (join (fourth c151_143_128.out) (fourth c151_143_131.out))) (join (fourth c151_143_134.out) (join (fourth c151_143_137.out) (fourth c151_143_140.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_125 : Holds (checkFourth 151 144 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_128 : Holds (checkFourth 151 144 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_131 : Holds (checkFourth 151 144 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_134 : Holds (checkFourth 151 144 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_137 : Holds (checkFourth 151 144 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_140 : Holds (checkFourth 151 144 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_144_143 : Holds (checkFourth 151 144 143 144 = false) := ⟨by decide +kernel⟩
theorem third_151_144 : RejectThird 151 144 :=
  third (join (join (fourth c151_144_125.out) (join (fourth c151_144_128.out) (fourth c151_144_131.out))) (join (join (fourth c151_144_134.out) (fourth c151_144_137.out)) (join (fourth c151_144_140.out) (fourth c151_144_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_125 : Holds (checkFourth 151 145 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_128 : Holds (checkFourth 151 145 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_131 : Holds (checkFourth 151 145 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_134 : Holds (checkFourth 151 145 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_137 : Holds (checkFourth 151 145 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_140 : Holds (checkFourth 151 145 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_145_143 : Holds (checkFourth 151 145 143 145 = false) := ⟨by decide +kernel⟩
theorem third_151_145 : RejectThird 151 145 :=
  third (join (join (fourth c151_145_125.out) (join (fourth c151_145_128.out) (fourth c151_145_131.out))) (join (join (fourth c151_145_134.out) (fourth c151_145_137.out)) (join (fourth c151_145_140.out) (fourth c151_145_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_125 : Holds (checkFourth 151 146 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_128 : Holds (checkFourth 151 146 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_131 : Holds (checkFourth 151 146 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_134 : Holds (checkFourth 151 146 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_137 : Holds (checkFourth 151 146 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_140 : Holds (checkFourth 151 146 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_146_143 : Holds (checkFourth 151 146 143 146 = false) := ⟨by decide +kernel⟩
theorem third_151_146 : RejectThird 151 146 :=
  third (join (join (fourth c151_146_125.out) (join (fourth c151_146_128.out) (fourth c151_146_131.out))) (join (join (fourth c151_146_134.out) (fourth c151_146_137.out)) (join (fourth c151_146_140.out) (fourth c151_146_143.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_125 : Holds (checkFourth 151 147 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_128 : Holds (checkFourth 151 147 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_131 : Holds (checkFourth 151 147 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_134 : Holds (checkFourth 151 147 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_137 : Holds (checkFourth 151 147 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_140 : Holds (checkFourth 151 147 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_143 : Holds (checkFourth 151 147 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_147_146 : Holds (checkFourth 151 147 146 147 = false) := ⟨by decide +kernel⟩
theorem third_151_147 : RejectThird 151 147 :=
  third (join (join (join (fourth c151_147_125.out) (fourth c151_147_128.out)) (join (fourth c151_147_131.out) (fourth c151_147_134.out))) (join (join (fourth c151_147_137.out) (fourth c151_147_140.out)) (join (fourth c151_147_143.out) (fourth c151_147_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_125 : Holds (checkFourth 151 148 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_128 : Holds (checkFourth 151 148 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_131 : Holds (checkFourth 151 148 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_134 : Holds (checkFourth 151 148 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_137 : Holds (checkFourth 151 148 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_140 : Holds (checkFourth 151 148 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_143 : Holds (checkFourth 151 148 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_148_146 : Holds (checkFourth 151 148 146 148 = false) := ⟨by decide +kernel⟩
theorem third_151_148 : RejectThird 151 148 :=
  third (join (join (join (fourth c151_148_125.out) (fourth c151_148_128.out)) (join (fourth c151_148_131.out) (fourth c151_148_134.out))) (join (join (fourth c151_148_137.out) (fourth c151_148_140.out)) (join (fourth c151_148_143.out) (fourth c151_148_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_125 : Holds (checkFourth 151 149 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_128 : Holds (checkFourth 151 149 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_131 : Holds (checkFourth 151 149 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_134 : Holds (checkFourth 151 149 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_137 : Holds (checkFourth 151 149 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_140 : Holds (checkFourth 151 149 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_143 : Holds (checkFourth 151 149 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_149_146 : Holds (checkFourth 151 149 146 149 = false) := ⟨by decide +kernel⟩
theorem third_151_149 : RejectThird 151 149 :=
  third (join (join (join (fourth c151_149_125.out) (fourth c151_149_128.out)) (join (fourth c151_149_131.out) (fourth c151_149_134.out))) (join (join (fourth c151_149_137.out) (fourth c151_149_140.out)) (join (fourth c151_149_143.out) (fourth c151_149_146.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_125 : Holds (checkFourth 151 150 125 128 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_128 : Holds (checkFourth 151 150 128 131 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_131 : Holds (checkFourth 151 150 131 134 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_134 : Holds (checkFourth 151 150 134 137 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_137 : Holds (checkFourth 151 150 137 140 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_140 : Holds (checkFourth 151 150 140 143 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_143 : Holds (checkFourth 151 150 143 146 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_146 : Holds (checkFourth 151 150 146 149 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c151_150_149 : Holds (checkFourth 151 150 149 150 = false) := ⟨by decide +kernel⟩
theorem third_151_150 : RejectThird 151 150 :=
  third (join (join (join (fourth c151_150_125.out) (fourth c151_150_128.out)) (join (fourth c151_150_131.out) (fourth c151_150_134.out))) (join (join (fourth c151_150_137.out) (fourth c151_150_140.out)) (join (fourth c151_150_143.out) (join (fourth c151_150_146.out) (fourth c151_150_149.out)))))

theorem second_151 : RejectSecond 151 :=
  second (join (join (join (one third_151_137) (join (one third_151_138) (one third_151_139))) (join (join (one third_151_140) (one third_151_141)) (join (one third_151_142) (one third_151_143)))) (join (join (one third_151_144) (join (one third_151_145) (one third_151_146))) (join (join (one third_151_147) (one third_151_148)) (join (one third_151_149) (one third_151_150)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_136_124 : Holds (checkFourth 152 136 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_136_127 : Holds (checkFourth 152 136 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_136_130 : Holds (checkFourth 152 136 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_136_133 : Holds (checkFourth 152 136 133 136 = false) := ⟨by decide +kernel⟩
theorem third_152_136 : RejectThird 152 136 :=
  third (join (join (fourth c152_136_124.out) (fourth c152_136_127.out)) (join (fourth c152_136_130.out) (fourth c152_136_133.out)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_137_124 : Holds (checkFourth 152 137 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_137_127 : Holds (checkFourth 152 137 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_137_130 : Holds (checkFourth 152 137 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_137_133 : Holds (checkFourth 152 137 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_137_136 : Holds (checkFourth 152 137 136 137 = false) := ⟨by decide +kernel⟩
theorem third_152_137 : RejectThird 152 137 :=
  third (join (join (fourth c152_137_124.out) (fourth c152_137_127.out)) (join (fourth c152_137_130.out) (join (fourth c152_137_133.out) (fourth c152_137_136.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_138_124 : Holds (checkFourth 152 138 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_138_127 : Holds (checkFourth 152 138 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_138_130 : Holds (checkFourth 152 138 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_138_133 : Holds (checkFourth 152 138 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_138_136 : Holds (checkFourth 152 138 136 138 = false) := ⟨by decide +kernel⟩
theorem third_152_138 : RejectThird 152 138 :=
  third (join (join (fourth c152_138_124.out) (fourth c152_138_127.out)) (join (fourth c152_138_130.out) (join (fourth c152_138_133.out) (fourth c152_138_136.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_139_124 : Holds (checkFourth 152 139 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_139_127 : Holds (checkFourth 152 139 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_139_130 : Holds (checkFourth 152 139 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_139_133 : Holds (checkFourth 152 139 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_139_136 : Holds (checkFourth 152 139 136 139 = false) := ⟨by decide +kernel⟩
theorem third_152_139 : RejectThird 152 139 :=
  third (join (join (fourth c152_139_124.out) (fourth c152_139_127.out)) (join (fourth c152_139_130.out) (join (fourth c152_139_133.out) (fourth c152_139_136.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_124 : Holds (checkFourth 152 140 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_127 : Holds (checkFourth 152 140 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_130 : Holds (checkFourth 152 140 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_133 : Holds (checkFourth 152 140 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_136 : Holds (checkFourth 152 140 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_140_139 : Holds (checkFourth 152 140 139 140 = false) := ⟨by decide +kernel⟩
theorem third_152_140 : RejectThird 152 140 :=
  third (join (join (fourth c152_140_124.out) (join (fourth c152_140_127.out) (fourth c152_140_130.out))) (join (fourth c152_140_133.out) (join (fourth c152_140_136.out) (fourth c152_140_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_124 : Holds (checkFourth 152 141 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_127 : Holds (checkFourth 152 141 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_130 : Holds (checkFourth 152 141 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_133 : Holds (checkFourth 152 141 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_136 : Holds (checkFourth 152 141 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_141_139 : Holds (checkFourth 152 141 139 141 = false) := ⟨by decide +kernel⟩
theorem third_152_141 : RejectThird 152 141 :=
  third (join (join (fourth c152_141_124.out) (join (fourth c152_141_127.out) (fourth c152_141_130.out))) (join (fourth c152_141_133.out) (join (fourth c152_141_136.out) (fourth c152_141_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_124 : Holds (checkFourth 152 142 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_127 : Holds (checkFourth 152 142 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_130 : Holds (checkFourth 152 142 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_133 : Holds (checkFourth 152 142 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_136 : Holds (checkFourth 152 142 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_142_139 : Holds (checkFourth 152 142 139 142 = false) := ⟨by decide +kernel⟩
theorem third_152_142 : RejectThird 152 142 :=
  third (join (join (fourth c152_142_124.out) (join (fourth c152_142_127.out) (fourth c152_142_130.out))) (join (fourth c152_142_133.out) (join (fourth c152_142_136.out) (fourth c152_142_139.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_124 : Holds (checkFourth 152 143 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_127 : Holds (checkFourth 152 143 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_130 : Holds (checkFourth 152 143 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_133 : Holds (checkFourth 152 143 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_136 : Holds (checkFourth 152 143 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_139 : Holds (checkFourth 152 143 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_143_142 : Holds (checkFourth 152 143 142 143 = false) := ⟨by decide +kernel⟩
theorem third_152_143 : RejectThird 152 143 :=
  third (join (join (fourth c152_143_124.out) (join (fourth c152_143_127.out) (fourth c152_143_130.out))) (join (join (fourth c152_143_133.out) (fourth c152_143_136.out)) (join (fourth c152_143_139.out) (fourth c152_143_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_124 : Holds (checkFourth 152 144 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_127 : Holds (checkFourth 152 144 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_130 : Holds (checkFourth 152 144 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_133 : Holds (checkFourth 152 144 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_136 : Holds (checkFourth 152 144 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_139 : Holds (checkFourth 152 144 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_144_142 : Holds (checkFourth 152 144 142 144 = false) := ⟨by decide +kernel⟩
theorem third_152_144 : RejectThird 152 144 :=
  third (join (join (fourth c152_144_124.out) (join (fourth c152_144_127.out) (fourth c152_144_130.out))) (join (join (fourth c152_144_133.out) (fourth c152_144_136.out)) (join (fourth c152_144_139.out) (fourth c152_144_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_124 : Holds (checkFourth 152 145 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_127 : Holds (checkFourth 152 145 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_130 : Holds (checkFourth 152 145 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_133 : Holds (checkFourth 152 145 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_136 : Holds (checkFourth 152 145 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_139 : Holds (checkFourth 152 145 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_145_142 : Holds (checkFourth 152 145 142 145 = false) := ⟨by decide +kernel⟩
theorem third_152_145 : RejectThird 152 145 :=
  third (join (join (fourth c152_145_124.out) (join (fourth c152_145_127.out) (fourth c152_145_130.out))) (join (join (fourth c152_145_133.out) (fourth c152_145_136.out)) (join (fourth c152_145_139.out) (fourth c152_145_142.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_124 : Holds (checkFourth 152 146 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_127 : Holds (checkFourth 152 146 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_130 : Holds (checkFourth 152 146 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_133 : Holds (checkFourth 152 146 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_136 : Holds (checkFourth 152 146 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_139 : Holds (checkFourth 152 146 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_142 : Holds (checkFourth 152 146 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_146_145 : Holds (checkFourth 152 146 145 146 = false) := ⟨by decide +kernel⟩
theorem third_152_146 : RejectThird 152 146 :=
  third (join (join (join (fourth c152_146_124.out) (fourth c152_146_127.out)) (join (fourth c152_146_130.out) (fourth c152_146_133.out))) (join (join (fourth c152_146_136.out) (fourth c152_146_139.out)) (join (fourth c152_146_142.out) (fourth c152_146_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_124 : Holds (checkFourth 152 147 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_127 : Holds (checkFourth 152 147 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_130 : Holds (checkFourth 152 147 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_133 : Holds (checkFourth 152 147 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_136 : Holds (checkFourth 152 147 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_139 : Holds (checkFourth 152 147 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_142 : Holds (checkFourth 152 147 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_147_145 : Holds (checkFourth 152 147 145 147 = false) := ⟨by decide +kernel⟩
theorem third_152_147 : RejectThird 152 147 :=
  third (join (join (join (fourth c152_147_124.out) (fourth c152_147_127.out)) (join (fourth c152_147_130.out) (fourth c152_147_133.out))) (join (join (fourth c152_147_136.out) (fourth c152_147_139.out)) (join (fourth c152_147_142.out) (fourth c152_147_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_124 : Holds (checkFourth 152 148 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_127 : Holds (checkFourth 152 148 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_130 : Holds (checkFourth 152 148 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_133 : Holds (checkFourth 152 148 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_136 : Holds (checkFourth 152 148 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_139 : Holds (checkFourth 152 148 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_142 : Holds (checkFourth 152 148 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_148_145 : Holds (checkFourth 152 148 145 148 = false) := ⟨by decide +kernel⟩
theorem third_152_148 : RejectThird 152 148 :=
  third (join (join (join (fourth c152_148_124.out) (fourth c152_148_127.out)) (join (fourth c152_148_130.out) (fourth c152_148_133.out))) (join (join (fourth c152_148_136.out) (fourth c152_148_139.out)) (join (fourth c152_148_142.out) (fourth c152_148_145.out))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_124 : Holds (checkFourth 152 149 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_127 : Holds (checkFourth 152 149 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_130 : Holds (checkFourth 152 149 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_133 : Holds (checkFourth 152 149 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_136 : Holds (checkFourth 152 149 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_139 : Holds (checkFourth 152 149 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_142 : Holds (checkFourth 152 149 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_145 : Holds (checkFourth 152 149 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_149_148 : Holds (checkFourth 152 149 148 149 = false) := ⟨by decide +kernel⟩
theorem third_152_149 : RejectThird 152 149 :=
  third (join (join (join (fourth c152_149_124.out) (fourth c152_149_127.out)) (join (fourth c152_149_130.out) (fourth c152_149_133.out))) (join (join (fourth c152_149_136.out) (fourth c152_149_139.out)) (join (fourth c152_149_142.out) (join (fourth c152_149_145.out) (fourth c152_149_148.out)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_124 : Holds (checkFourth 152 150 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_127 : Holds (checkFourth 152 150 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_130 : Holds (checkFourth 152 150 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_133 : Holds (checkFourth 152 150 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_136 : Holds (checkFourth 152 150 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_139 : Holds (checkFourth 152 150 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_142 : Holds (checkFourth 152 150 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_145 : Holds (checkFourth 152 150 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_150_148 : Holds (checkFourth 152 150 148 150 = false) := ⟨by decide +kernel⟩
theorem third_152_150 : RejectThird 152 150 :=
  third (join (join (join (fourth c152_150_124.out) (fourth c152_150_127.out)) (join (fourth c152_150_130.out) (fourth c152_150_133.out))) (join (join (fourth c152_150_136.out) (fourth c152_150_139.out)) (join (fourth c152_150_142.out) (join (fourth c152_150_145.out) (fourth c152_150_148.out)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_124 : Holds (checkFourth 152 151 124 127 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_127 : Holds (checkFourth 152 151 127 130 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_130 : Holds (checkFourth 152 151 130 133 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_133 : Holds (checkFourth 152 151 133 136 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_136 : Holds (checkFourth 152 151 136 139 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_139 : Holds (checkFourth 152 151 139 142 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_142 : Holds (checkFourth 152 151 142 145 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_145 : Holds (checkFourth 152 151 145 148 = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c152_151_148 : Holds (checkFourth 152 151 148 151 = false) := ⟨by decide +kernel⟩
theorem third_152_151 : RejectThird 152 151 :=
  third (join (join (join (fourth c152_151_124.out) (fourth c152_151_127.out)) (join (fourth c152_151_130.out) (fourth c152_151_133.out))) (join (join (fourth c152_151_136.out) (fourth c152_151_139.out)) (join (fourth c152_151_142.out) (join (fourth c152_151_145.out) (fourth c152_151_148.out)))))

theorem second_152 : RejectSecond 152 :=
  second (join (join (join (join (one third_152_136) (one third_152_137)) (join (one third_152_138) (one third_152_139))) (join (join (one third_152_140) (one third_152_141)) (join (one third_152_142) (one third_152_143)))) (join (join (join (one third_152_144) (one third_152_145)) (join (one third_152_146) (one third_152_147))) (join (join (one third_152_148) (one third_152_149)) (join (one third_152_150) (one third_152_151)))))

theorem allSeconds : Between RejectSecond 143 153 :=
  (join (join (join (one second_143) (one second_144)) (join (one second_145) (join (one second_146) (one second_147)))) (join (join (one second_148) (one second_149)) (join (one second_150) (join (one second_151) (one second_152)))))

end N156
end OMA.SumDistinct9

open Finset OMA.SumDistinct9 OMA.SumDistinct9.N156 in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1.H3 := by
  classical
  intro A hA hmax hcap hcard _ _ _
  by_contra hno
  have hdistinct : Erdos1.IsSumDistinctSet A 156 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase 156).Nonempty := card_pos.mp (by rw [card_erase_of_mem hmax, hcard]; decide)
  let b := (A.erase 156).max' hne
  have hb : b ∈ A.erase 156 := max'_mem _ _
  have hb1 : 143 ≤ b := second_ge_min hdistinct hcard hmax hne
  have hb2 : b ≤ 152 := hcap b hb
  have ctx := rank_context hdistinct hcard hmax hne rfl hb1 hb2
  have hb156 : b ≠ 156 := (mem_erase.mp hb).1
  have st : St A 7 b (afterTwo b) := by
    refine ⟨(A.erase 156).erase b, {b, 156}, ?_,
      (erase_subset _ _).trans (erase_subset _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem hb, card_erase_of_mem hmax, hcard]
    · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hb, singleton_subset_iff.mpr hmax⟩
    · exact disjoint_left.mpr fun x hx hp =>
        (mem_insert.mp hp).elim (mem_erase.mp hx).1
          (fun hs => (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hs))
    · exact free_insert (free_insert free_empty (notMem_empty _)) (by simpa using hb156)
    · intro x hx
      exact lt_of_le_of_ne (le_max' _ x (mem_of_mem_erase hx)) (mem_erase.mp hx).1
  exact allSeconds b hb1 (by omega) A ctx st
