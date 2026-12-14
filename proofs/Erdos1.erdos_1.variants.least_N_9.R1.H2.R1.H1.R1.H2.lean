import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1

/-! Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

namespace OMA.SumDistinct9

open Finset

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

theorem every_append {p : ℕ → Bool} {a : ℕ} (n : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true := by decide +kernel) : every p (a+n) = true := by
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

theorem verifyStage_of_rows {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {n : ℕ}
    (h : every (rowOK s f) n = true) (hn : s.2.1 = n := by rfl) : verifyStage s f = true := by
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


/-! Fast search engine: free masks, raw kernel-accelerated Nat operations, and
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


structure Holds (P : Prop) : Type where out : P

/-- Every next element `a` in `[lo,hi)` is excluded. -/
def Cov (A : Finset ℕ) (j F lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → F.testBit (1450+a) = true → St A j a (fcommon F (Nat.pow 2 a)) → False

theorem cj {A : Finset ℕ} {j F l m h : ℕ} (x : Cov A j F l m) (y : Cov A j F m h) : Cov A j F l h :=
  fun a h1 h2 => (Nat.lt_or_ge a m).elim (x a h1) fun g => y a g h2

theorem cp {A : Finset ℕ} {j F p : ℕ} (h : ¬ St A j p (fcommon F (Nat.pow 2 p))) : Cov A j F p (p+1) :=
  fun a h1 h2 _ hst => h ((by omega : a = p) ▸ hst)

theorem nd {A : Finset ℕ} {N : ℕ} {cb : ℕ → ℕ} (c : Ctx A N cb) {j hi F : ℕ}
    (x : Cov A j F (cb (j+1)) hi) (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,97,0x40404040404041c04000000000000000000000001010101010101010101010b02)
  | 1,2 => (1,8,97,0x4040404040418040000000000000000000000000000000101010101010107030000000000000000000100818000000000404040404041810000000000000000000000001010101010101010101010b03)
  | 1,3 => (1,16,97,0x404080400000000000000000000000000000000000000000101020300000000000000000000000000000000000000004040c0c1000000000000000000004020a0000000000010101010105060000000000000000000000000000000040404040404041c1c00000000000000000004020e000000000101010101030606000000000000000000010083800000000000404040404141c000000000000000000000001010101010101010101010b04)
  | 1,4 => (1,32,97,0x40404000000000000000000000000000000000000000000010103000000000000000000000000000000000000000000004041400000000000000000008020a000000000000000101030306000000000000000000010083800000000000000000404082000000000000000000000000000000000000000000101020900000000000000000000000000000000000000000040c082800000000000000000004021600000000000000000101020b000000000000000002030105000000000000004040c14102c00000000000000000408041800000000000001010103040c000000000000000000010086800000000000004040404103400000000000000000000000000000001010101010101070d00000000000000000001008680000000000000404040c103000000000000004040408081400000000000000010103030b0000000000000000000100858000000000000040404041028000000000000000000000001010101010101010101010b05)
  | 1,5 => (3,58,49,0x410081800000008020e000001030208000000010084800000004042800000000000000000001010b000000000000000000004043400000008021a00000002010e000000000000000000004043c0000000000000000010302100002030481878040c14241040000408100622000001050212000002030109004040c14104c00000408042801010103041400000001008a800000004045400000000000000000001011500000000000000000040c085800000002022e00000001011700000203010b000000404085c00000000000000000203021601020405020a0000c1c240c540000080c042c01030507041600010203018bc04040c14145c04040408082c00010103031700000001008b804040404105800000000000000000001011b00000000000000000040c085004040404082502020305050f00000102010800000040c084000000004021e01010101040d)
  | 1,6 => (15,96,50,0x701190001018240c6401030509041a0000810200c6c00000105021c000001018087000000205021d00000000c047800000103021e000000000000000000000000000000000000000000000000000000000000000000000000000000000010048400000000000000000000000000000000000000000000000000000000000000000001018088c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080225020283034108c05080b0d0424000202c340c9400080b0d0326020283034109805070a0d042701018202c10a00007090d032800000142008a400020307032900810202810a000030709032900000101808a800030507032a0000810180cad01010305052b00808081010a800000103022b00000000804ac00000001012a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002012a00008080c0ca00000000201290000000000000000000000000000000018049807090d0d04230141c2c3410900305090b042500018282c0c9400000508022600000101808980205070904250000c18200c9801030505042680808081414950202030505230000008100890000001030224000000008048c000101010322)
  | 1,7 => (64,147,44,0xd01430000b0d024480a0c0d04445070a0d0445406080b0446007090d03460000508024700203070347204080a044600206080347000040602480000407024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0149d0d0d0d0446d0d0d0d0447d0d0d0d04480000d0d02490000d0d02490000d0d024a000000d014b0000d0d024b0000d0d024c0000d0d024cd0d0d0d044bd0d0d0d044cd0d0d0d044d0000d0d024d00000000000000000000000000d0d024d00000000000000000000000000609024d7090d0d044b5070b0d044c305090b044d0060a0b034d0000508024e0000406024e2050709044d0030608034e0010305034f00000020151)
  | 1,8 => (209,210,20,0xd0196)
  | 2,1 => (1,8,57,0x404040c04000004040406040102020202050300000000018081800000404040c100002040404080902020202020603)
  | 2,2 => (1,16,65,0x404080400000000040404040000000002020203000000000000000000000000004100810000000000404040a000000000203020600000000018201030000004040410101c000004040408080f0202020202050706000000000001808380000000404040c1c000000020404060c0102020202020604)
  | 2,3 => (1,32,65,0x404040000000000040204000000000002010300000000000000000000000000004041400000000040a040a000000000003010600000000000200838000000000410082000000004040c06100000000203060309000000000182010500000000410180c280000000004080416000000020202030b0000000003048105000000000101c082c00000000040a0418000000010303030c00000000000180868000000000c100834000002020a0c0818000000010306030d00000001818301868040404101018183004040808080e0c15000001020205070b00000000000180858000000000404082800000000020404100002020202020505)
  | 2,4 => (1,54,66,0x3010a00000000010200828000000000408020b00000000008180830000000000004010d00000000010200834000000000006010e00000000000000000000000000002010f0000000000000000000000000000701100000000142c380c3c00000003080c031000000000014240844000000000006011200000000000180448000000000005011300000000000080450000000000007011400000000000140454000000000009011500000001820300c5000000305080c04150000008141424105800000103070c041600000000814280c5c000003030608041700000101824301058000000030609031700000000c14200c5c000000060606031600c0c101c3440185000000005090e03150000000001424085800000002050a03160000000000c1c085c000000000305021700000000810100c58000000000003011700000000000000000000000000005011600000040c18201050000000000208021500000000414200c54000002050508041400c0c0c141820184a030405060609070f0000008081018104000000000000501100000000000004043c000000000101020d000000000040808280000020202020407)
  | 2,5 => (9,85,68,0x1014021e0000000081014031f0000000060d1103200000000040a0e03210000000080d1303210000000070b110322000000000080c0223000000000080c022300000000005090224000000000060b02240000000080c120323000000000090e0224000000000060a0225000000000070b02250000000000008012600000000000000000000000000000801250000000000000000000000000000060126000000000001201250000000141a1e0323000000012171c0324000000000131702250000000000f1302260000000090f1403260000000000013012700000000000000000000000000000801280000000000000000000000000000000000000000000000a012800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009012a000000000000000000000000000007012b000000000000f012a00000000c0f1303280000000070c1203290000000000b11022a0000000090d14032a0000000070c11032b00000070a0a0e042b30505080b0c13072a000000105080f042b000000005090f032b0000005080b0d042a505080b0b0d1107280000000060b0b0329000000000050b0229000000000050b022800000050b0c0c0426808080b0f1418072300000090d111604240000000050d1003250000000050d130325000000000050e022600000000000060126000000000000b012500000000000000000000000000000000000000000000005012500000000305050323000000000000000000000000000000000000000000000000000000000000000501210000000040609031e0000000000306021f000000000020a021f000000003060a031e0000003070708041c0000000010105031e)
  | 2,6 => (48,125,38,0x1f25024964748c0d292191d034b4c68780d2cf1519034c005468093151c20034b4860740d300151a024d48586c0d34f1317034e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8a8a80d1aa2a2a034700a8a809200192a02495468a80d240002a014a000000000000015014b0000000000000000000004054092c00011014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013171b03463c50600d1c0101502483448600d20a0e15034900405409251151b034830405c0d24d111803491c34440d280050b024c)
  | 2,7 => (172,173,22,0x2a0196)
  | 3,1 => (1,16,74,0x101020100000000000080808080000000000020302030000000000c0c0c0c1000000000030404030400000000c10101410140000000203030504060000000000010180818000000000101050307000000008080818101c000002030306060506000000c080c0c0c141c00000203030404050700c0404101010101c1a020303030303030804)
  | 3,2 => (1,32,73,0x4040400000000000404040400000000000003010300000000000001808200000000000001004140000000004080a060a00000000000306020600000000000003008380000000000041408200000000000041004100000000000030702090000000000018201050000000001014240c280000000000000c021600000000000609020b00000283030485028500000000008141c0c2c00000000020e10061800000005050609040c000000000183048186800000010101c241034000808080810140c1800000202030508050d0000000001820381868000000041014241030020404080c12120e1400000000030604030b000000000000818105800000000080c100c28000200060808080c11010302020003030805)
  | 3,3 => (2,58,66,0xc1808180000000000070107000000000001c04200000000000060109000000000000c042800000000040a020a0000000000c24082c000000000506020c0000000000010043400000000000b010d000000000001404380000000000000000000000000001c043c000000000000000000000000000280440000000080c0f030f00000001c20300c4000000006090c0311000000000182c0848000000060b0f0312000000018243c0c4c00000206090d041400010101c243c145000000003040a031500000000c20340c54000006090c1204140000004142440105400000000060b021600000000c24340c5800000003050b03170000000001c24085c000004060d1204160000000000024045c00000000000b011700000000c38480c58000c0e0f111305140000018182838105400000002040b0316000000000182808580000000003090217000000000202c085c000007080a0d0416000000c08182c105c000000060a0d0317000041c202c34145a070808080b0d071401014080c1c2818560000000202040715000000000101c085000000004070b0312010141c242c30183c000000000606021000000000000040440000000000002010f00000000008100834000003030403040a)
  | 3,4 => (13,95,60,0x15011900000000f16021a00000090d14031b00000050910031c00000040b14031c00000000810021d0000000060f021e00000060b11031e0000000080d021f0000000080d021f000000b1118031e00000060f17031f00000000d15022000000000c11022100000090d13032100000000a10022200000000810022300000000d0f02230000000000801240000000000d012400000000e1b02230000000001001240000000000000000000000000c012500000000000000000000000000000000000000011012500000000000000000000000000000000000000018012500000181d2203230000015181d032400000001018022500000000d13022600000080f15032600000000b130227000000009140228000000c13170328000000b0d14032900000000e1502290000011171b03280000010131a032900000001018022a0000010151c032a000000c1017032b000000f1418032b90d1114161b062a00b0c0e0f16052b600000a0c12062b000000d1318032aa0d1315181f062800a0e10151c052900000000e11022a00000000013012a0000000000e012b0000000000f012b00000000d13022a0000000000d012b0000000000d012b00000050d10032a0000d0b181d04280000000000000000000000000000000000000000c01280000000181d02260181818181e052300000121418032400000000b1102250000000000d01250000000000501260000000000701260000000040b02250000000000601260000000000701260000000070c0225000080b0d1104230000003060d03240000000090d022400000090c0f03230040a0c0f11052100002050a0b0422000000001040224)
  | 3,5 => (62,143,38,0x2a01468094a80d19b20260347007c98091dd242a0346607c980d1c0001e014800007c05200001b01490000780525a212503486074880d2400021014900008c052252b2f034684a4b80d1c00029014800000000000002a01490000000000000000000000090052c000000000000000000000024014b000000000000000000000006c0534000000000000054053901214034d343c440d3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4ccd40d1ae303203470000b4052000000000000009c052400000000000000000000001e014b0000000000000000000000078052c000000000000000000000018014d000000000000019014e5064840d353171d034e00007c053800021014d8094a80d2dd2128034c000090053400027014d00008c053800024014e708ca80d3581e25034e00708c0939c2227034d6074880d38000180150)
  | 3,6 => (204,205,23,0x420196)
  | 4,1 => (1,32,178,0x101010000000000000000000000000000000000000080808080000000000000000000000000000000000000203020300000000000000000000000000000000000000c10081000000000000000000000000000000000000103040305000000000000000000000000000000000041414141014000000000000000000000000000000000405060604060000000000000000000000000000000101014181c141c0000000000000000000000000000000206070707050800000000000000000000000000000181418182020182000000000000000000000000000050405060608090709000000000000000000000000000101818101c1c241c28000000000000000000000000000505060508080a070a00000000000000000000000000000001018182020142c000000000000000000000000000000030708090a050b0000000000000000000000000000010142028282818280000000000000000000000000000000507090a0b050b000000000000000000000000000000408141c202c18300000000000000000000000000002020103070a0c070c0000000000000000000000000000c00000c1420281c34000000000000000000000000000000010304080c050d000000000000000000000000000080810142430301c300000000000000000000000000000030506060a0a060d0000000000000000000000000081014141818182c20340000000000000000000002020405060506060a0b0a0c000000000000000000c101818141018181c282828302800000000000000000005050404030404040606060b0b000000000000000001810140c0800000810101014302c00000000000004040300000000000201030200060e0a00000001408000000000000000000000000141818442300000000000000000000000000000304040404041505)
  | 4,2 => (1,58,106,0x40502060000000000000000000141c081c000000000000000005060803080000000000000001410182010240000000000000000050609030a000000000000000101c24281028000000000000000005070b030b00000000000000000141c280c30000000000000000003070a030d000000000000000001c28340c34000000000000000005080b030e00000000000000000001824083c0000000000000000050b0d030f000000000000000001028340c400000000000000403080c0e051000000000000041028383c3c183c00000000000000070a0c0f04100000000000000000820283c1044000000000000000006090f0312000000000000000102034481048000000000000000307090f0413000000000000000001420340c500000000000000005090b13041400000000000000024283040105400000000000705090a0d1306150000000001c2428344450501c500000000000070c0d0d11120615000000000142c2c2c3038381c5800000000080a0a0b0b0e1307160000000042824202420283c205c00000308070506070a0f1309170081010100c0824203c48542c580002010000000504080e110a1700000000000000008203840105c00000000000005090b0f13051600000000818282c3c4850502050000000000004080c0f0f100615000000000000410203434341858000000000004080b070d0f06160000000000008141c0c1c2c185c000000000000000003080b0317000000000000000102430481058000000000000000007070c03170000000000000000014203c0c5c0000000000000103080c1105160000000000410282c3c48481c5000000000000005090b0f100515000000000000c14242830381854000000030505060a0a0a0f08140081008101814142424343c2c4a0403000305070a090a0d0e0c0f0080000000000000c1824242c400000000000000000020405031000000000000000000000c14083c0000000000000000000006010d000000000000000000c0c180c2800000000000000020304030408)
  | 4,3 => (10,88,84,0x151b021e00000000000121519031f00000000f1113151c051f0080d1012141a1c1e081e007090e0f1316191c081f000070b0d11131518072000000080c0e111318062100000000b0e11141a05210000000000b0d14160422000000000000c13140323000000000000f1117032300000000000000f1302240000000000000121702240000000000c12171a0423000000000000e13150324000000000000c12130325000000000000f1115032500000000000000e1102260000000000000101602260000000000d13181b0425000000000000f151903260000000000c12191f0426000000b1115191e2206250111114161a202222082300f0f101216181b1e082400b090c0e1215181b082500205060a0e11141908260000005070c11161a0626000000000060d12180427000000000000b0f150328000000000090c1117042800000000000000e1502290000000000000131702290000000000f1317240428000000000001113190329000000000000f1116032a0000000000a0d1218042a00000000000000d13022b00000000000001117022b0000000000d131824042a0000000000010141d032b0000000000e141a1e042b000000a10171a1d24062a01015181a1f2326260828d0f1014171c1f222409290080b1013191c1c20082a6080a111717181d1f092a000080f131515171c072b0000b11120f111515072b90f00000000101c1f092a0000000000000101c022b000000000000c1011032b00000000000001c1f022a000000000001c2024032800000000000001c1f0229000000000000f10140329000000000000e1316032800000000e1114171b0526e0d1013151b1c202009230090c0e11171a1a1c0824004070a0c10121617082500002080c0e1113130725000000004090d0d0f05260000000030307090e052600000000000080d0f0325000000000000000000000000000000000000000000000000000000000000000000000000000b0e1003230000000000000000c01240000000000000000c012400000000000070a0c0323000000000050b0f14042100004070e0f121517071e0000003060c0e1114061f0000003080a0e1112061f000000207080d0d10061f000000000030506070421)
  | 4,4 => (53,131,78,0xf00524000000034363b3f0448b0c4c8dce4f9010c211a82c2f31373a3d40084798a0acb4ccd8e4ec2122425282a2f3335390849000000a4b8c0d0e81524000000000002f33024a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003537024b000000c0ccd4e0f01526f2f3134383b3d3d0846acacb4c0d0d8e4e4211e626292b2f32343408488888909cacb8c0c021240000023272a2c2f0549000000000000a0a809280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0c0092c00000252b2f3136054998a8b0c0d4dce8ec211a426292c3234373908477c8894a0b8c0ccdc2121c1f2126282d2e330849000000008090a4ac112c000000000000023014d)
  | 4,5 => (183,184,23,0x5f0196)
  | 5,1 => (1,58,100,0x40106000000000000000000004010700000000000000000040802080000000000000000003070209000000000000000000006010a00000000000000000040a020a00000000000000001050a030b00000000000000000020a020c00000000000000000020a020d00000000000000003070d030d00000000000000004080c030e00000000000000000050b020f00000000000000002060a030f00000000000000000030e02100000000000000000f0f0f031000000000000000f0f0f0f040f00000000000000010101003100000000000000001010110311000000000000000000f1102120000000000000000f121203120000000000000000c12130313000000000000002090e13041400000000000000b10121404140000000000000091113130415000000000000c11131414051500000090c0f121011141408140000004090a100b0e12150815000000000070808080f1106160000000000500030a0c1406160000000000000000a0b110317000000000000003090c14041700000000000000c11131604160000000000000000c101403170000000000000090b0d150417000000000000a1515151505160000014141414141414140814000000f0f0f0f15151515081500000000000151015151505160000000000000141414160416000000000000000121215031700000000000000f0f131604170000000000000101416160416000000000000000111414031700000000000000c1111150417000000000000c0c1215150516000000d0d0d12121414140814000000d0d0d0d0d111111081500000000c0c0c0c0c0c120715000000d0d0d0d0d0a12120814d0d000000000d0d1111110b12000000c0c0c0c0f0f0f0f080f000000a0a0a0a0a0a0a0a08100000000000b0b0b0b0b0b06100000000000b000b0b0b0b060f000000000000a0a0a0a0a050d000000808080808080808080a0050000050505050505050a09)
  | 5,2 => (11,91,77,0xa8e010e00000000004c5c6c0c740000000141c2834083c00000000b111519041e00000000006090a018f800000002434444c107c000000014242c38083c0000000000d131d031f000000000050a0c01900000000000003c54088400000000018262a06420000000000a0e12032200000000000000580918000000000000034048c000000000000016024800000000000000f0124000000000068a8d019180000000003044600c90000000000001e2e044a0000000000e171f0325000000000070c0d0193000000003c4c5c6410980000000202c3034084a0000000000013150226000000000000811011300000000348c8c8c10940000000464646460846000000000241e24032400000000012121201928000000000008c8c089800000000042424c064c0000000001e1e2503270000000000000118094000000000000009c04a000000000000004a02520000000000000270129000000000129414019400000000008898980ca400000000000464604540000000001e1e28032a0000000000f0f928195800000005c7480a010ac0000000404a4e520854000000000202426032b00000000e8f90938215800000788090a0a014aba3e3e3e42484e50105181d181a1c1f1f25082900000000b8b8d100215000000000000646c08a800000000000000000000000000000000000000000000000000a110115000000000000006c04ac000000000002c380456000000011171a22042a00000000d0f909382140000000000006c8008a400000000000363a0452000000016181c200428000000b8d92121202937c7c7c7c8c8c8c8c208fc3c3c3c3c3c3c3c104800000001f1f1f1f0425000000000000f900112800000000000000000000000000000000000000000000000001f2102250000000000000100093000000000000707c0898000000032323a40084a00000001a1e20200423000000000000f0f01120000000000006c70089000000002832323a08460000014141a1d1d052188a8a8d0d0e0e0e040f3048485454646464207c000000024242428084200000000000000d0123)
  | 5,3 => (57,136,47,0x10805200001d9e8124b2363a3c04496672767a08900000d8e00924000199c0124b0323439044862727884088c0000dcf4091c000001d00a40000003101490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00a680000034014e00006a6a049cc0c0c0c01134018181801a5800000000000000000000000000000000000023232301a4c6464646044600008282048e000001080520000002100a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140534000001e00a70000393f024e68747a8a089af5091118112c0001f21812600003e40024c72767a860896e8f1011011280001c9d812600000034014e)
  | 5,4 => (192,193,23,0x760196)
  | 6,1 => (11,91,78,0x707008700000000001a1c1d031d000000006c6c6c74107800000001c1c1c1e041e00000000007474740c7c00000001d1e1e1e041f000000007878787810780000000001f1f1f031f00000000008080800c80000000000002020022100000000008484840c8400000000021212203220000000000000088048c000000000000023012300000000000000880490000000000000023012400000000008c8c8c0c8c000000000242424032400000000000090900894000000000232325032500000000008484900c980000000222222250426000000008c8c949410940000000000023230226000000000000909008980000000242424240425000000008c8c8c8c108c0000000001e242403240000000000747c900c94000000000001e230226000000000078848c0c980000000001f1f210327000000000000008004a00000000000000200128000000000000007c04a400000000000002001290000000000808c940ca00000000002121240329000000000000889008a8000000000222528032a00000000008c98a00cac000000024242628042b00000000949c9ca810a8000000000252628032b0000000090989ca410ac000002529292929052aa0a0a0a0a0a0a0a020a26262629282929290829000000009ca4a4a410a800000000000282a022a000000000000000000000000000000000000000000000000000a8a008a8000000000000027012b0000000000008c9808ac000000021242427042a000000008094a0a010a00000000000025250229000000000000989008a400000001f22262604280000007c94949494149a32323232323232308237c68686868686868209000000001818181804250000000000005c5c089400000000000000000000000000000000000000000000000000151502250000000000000050049800000000000141402260000000054545454109400000001515151604230000000000005858089000000000000151702240000000050585860108c0000015171919190521545c5c5c6060605c2079515151516161615081f000000005050505010840000000000000140123)
  | 6,2 => (57,136,47,0x118052000022230124c24244460449868a8a8e089000011118092400022a28124c546464604488c8c8c8c088c00011d1c091c000002380a40000004601490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002580a68000004a014e00008c92049d111d1d281134024252501a580000000000000000000000000000000000001c9c9d81a4b93c3c3f04460000747a048e000000e40520000001c00a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f40534000001e00a700003c3c024e7a7a7a7a089af4f4f4f8112c0001f1f012600003d3f024c787c7c800896f4fd050411280001e9f81260000003d014e)
  | 6,3 => (192,193,24,0x830196)
  | 7,1 => (59,139,39,0x8c8c048d1d1d1c0d1e323a381a4464648034888888e069200012005240002400a4000000000000008e029200011c05223232301a34747470347009090049001212009264a4a481a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a5a581a5804c4c024c009898049b2d2d340d364a4a601a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010915140d1a0a1a181a3804242024800848404930d0d0c0d24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011515140d2c023230126004646024d8e8e8e069b2121200d380002380a7000047014d000000000000011805380002300a6c74a4a034b8c909006991d1d200d323a3a381a6804848024f)
  | 7,2 => (197,198,24,0x8e0196)
  | 8,1 => (164,165,24,0x920196)
  | _,_ => (0,0,0,0)

set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r <;> refine verifiedLayers_intro _ _ fun k hk => ?_ <;> interval_cases k
  exacts [verifyStage_of_rows (every_append 4 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 96 (every_zero _)),
    verifyStage_of_rows (every_append 147 (every_zero _)),
    verifyStage_of_rows (every_append 210 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 54 (every_zero _)),
    verifyStage_of_rows (every_append 85 (every_zero _)),
    verifyStage_of_rows (every_append 125 (every_zero _)),
    verifyStage_of_rows (every_append 173 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 95 (every_zero _)),
    verifyStage_of_rows (every_append 143 (every_zero _)),
    verifyStage_of_rows (every_append 205 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 23 (every_append 65 (every_zero _))),
    verifyStage_of_rows (every_append 131 (every_zero _)),
    verifyStage_of_rows (every_append 184 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 91 (every_zero _)),
    verifyStage_of_rows (every_append 136 (every_zero _)),
    verifyStage_of_rows (every_append 193 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 91 (every_zero _)),
    verifyStage_of_rows (every_append 136 (every_zero _)),
    verifyStage_of_rows (every_append 193 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 139 (every_zero _)),
    verifyStage_of_rows (every_append 198 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 165 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl]

end St0

namespace St1

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,65,0x4040404100400000000000000010101010101010702)
  | 1,2 => (1,8,65,0x404040410040000000000000000000000010101030300000000000100818000004040404101000000000000000010101010101010703)
  | 1,3 => (1,16,65,0x40404000000000000000000000000000101030000000000000000000000000040c0810000000000004020a000001010101040600000000000000000000000000404081c000000000004020e000000010103030600000000000100838000004040404101c00000000000000010101010101010704)
  | 1,4 => (1,32,65,0x4040400000000000000000000000000010103000000000000000000000000000040414000000000008020a0000000001030206000000000001008380000000000040420000000000000000000000000000101090000000000000000000000000000c04280000000000000000000000000101020b00000000020301050000000040c140c2c0000000004080418000000010103030c0000000000010086800000404040410340000000000000000000000000001010d0000000000010086800000000040c08300000000404080614000000000103020b00000000000100858000004040404102800000000000000010000010101010705)
  | 1,5 => (3,58,42,0x10402060000010041c000003010800000080424000000000000000000000000000000000000000000000000000000000080434000000000000000000000000001010f00000000000000004011001018240c3c0305090310000101c0844010105031200010180848010305031300008100850010103031400000080454000001011500000000000000001011500000000000000000000000000000000000001011700008100858000003011700000000000000303021681020241051030709041500010180859030507041600810180c5c010305031700808100c5800010302170000008045d0101010416000000000000000000000000000000000000030114000000c0448030305030f0000810084000010302100000008043d010101040d)
  | 1,6 => (15,97,51,0x2008c0000004070219000080c1006320000c14240c6800000203810d800000105021c00000040c04380000004140874000000000000000000001011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404980000010201128000000030126000000002024c00000102408960304848482919040909090524008121212084a010242424109a0304848482931030509090527004080c12085000c14242410a0000002048114800030307032900408101208500040c1c2410a4000002030115001030507042a00004080c0656000040c140cac000101020195000000103022b000000004025600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030128000000c0c044d41c242424148c03040484821200305090904250080c1212084a000001c2408980000020301130030507090425000080c10064c0000c141c0c980000018301128000303050323000000408044800000040c08900000000100918000001010223)
  | 1,7 => (65,148,52,0x901420000009090243000090909034440609090905441030509090545002040609044600305090904460000002090247000000305024700004060903460000103090347000000204024800000030302480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909024990909090905469090909090547909090909054800009090903490000909090349000090909034a000000909024b000090909034b000090909034c000090909034c909090909054b909090909054c909090909054d000090909034d000000009014e000000009014e000090909034d000000009014e000000009014e000060609034d507090909054b006080909044c003050909044d004060909044d000000709024e000000406024e003050709044d000040608034e000000305024f)
  | 1,8 => (209,210,20,0x90197)
  | 2,1 => (1,8,73,0x40408040000000404040408040101020202020207030000000000000180818000404040404041810000004040404040a09010202020202020803)
  | 2,2 => (1,16,81,0x4040804000000000000040404040000000000010202030300000000000000000000000000000000404100c100000000000000404040a0000000000000203020600000000000001820103000000000000404100c1c00000004040404080a0f010202020202020509060000000000000001808380000040004040404181c00000004040404040a0c01010202020202020804)
  | 2,3 => (1,32,81,0x40404000000000000000402040000000000000002010300000000000000000000000000000000000040414000000000000040a040a0000000000000203020600000000000000020083800000000000000100420000000000004040c06100000000000020306030900000000000001820105000000000000410180c28000000000004040806160000000001020202040b000000000000030481050000000000004101c0c2c000000000004040a06180000000000000203020c00000000000001820106800000000000410140c340000000404040a0c0a180000000000010306030d00000000000181830186800000004041010181430040404040808080e10150102010101020205090b000000000000000180858000000000404040410280000000004040404081001010102020202020805)
  | 2,4 => (1,54,81,0x3010a0000000000000204010500000000000001020082c000000000000040c04180000000000000005010d0000000000010204018680000000000000c1808380000000000000008021e0000000000000002010f000000000000000000000000000000000041c084000000000040a161c081e000000000003090c03100000000000000385010880000000000000c180848000000000000080c0424000000000000000601130000000000000001808a000000000000010240850000000000000040c042a000000000000050902150000000001830406020a0000000000c0c1c3010540000000000000a12042c000000000203070c04160000000001820385020b80000000410101c20145c000002040a0c12180c2c000000010104070905170000000000020284018b80000000c0c181818145800000606080e1a200c280000000002050a0e04150000000000000304810b0000000000410182810580000000000040810062e000000000000020402170000000000000102010b00000000000000014045c000000000000080a042e000000000002040603160000000202020384028a00000000000040c200c540000000000000810042a000000000103050804140000000181830304028900410100c18181824203c040200000404060a102100000000000001030910000000000000000080878000000000000000404340000000000020404061400000000010202020406)
  | 2,5 => (8,82,83,0x78090800000000000b0f1303210000000000810182408440000000000018283c0c8c000000000283850702118000000000005070b03240000000000000101c0448000000000182c3850108c000000000003858801920000000000000080d02250000000000a0c141c084a000000000001018280c98000000000000030481130000000000005060803250000000000000080a044c000000000000000180498000000000000070a011280000000011141a1d04230000000001a243036084800000000000304c580c94000000000005880a0193000000000070b1014042600000000000001a28044e0000000000000003804a0000000000000038501140000000000000000000000000000000000000c025200000000000001c2808a00000000000000104011480000000000000002012a000000000000000080254000000000000000000000000000000000000000000000000000000080f022a0000000000000001802560000000000000182808ac000000000000058781150000000000a0d1014042800000000012121a280852000000000001030400ca8000000000004868801950000000000000080c022b0000000000000121c04560000000001c2c384c10a80000000002028507821580000000004080c10042b000000a0e14141a1c0c55014181c242834405024a00000000183040607029480000000005070c0d042900000000a0a0e161c0a50000000c1c24303030189a8304040406080a0c8491800000006090c121505240000000000a0e1820084a00000000014142c40109400000000000004858113000000000000005080226000000000000a0a0e064a000000000000000140498000000000000000000000000000000000000000000000000000000000a02460000000000000000000000000000000000000000000000000000000000000000000000000000a10044200000001418181c2814780000000000000183010f80000000000000205021f00000000000000012023c000000000001418280c700000010282840404030c80000000002020505041a)
  | 2,6 => (42,118,46,0x8405300001a1f024d506070841134e12161b044e004c5c700d39115171b044d3044505c11380001418024e0000586c093561b1e26044b445864741130000161a024d0000546409340001116024e000044540938e111516044d343c485011380000013014e0000000000000000014014b0000000000000000010014c0000000000000000026014998989898111a62626260447000098980920000002601490000989809240000026014a00000070052c0001a1c024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002830092c000000a014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058052c00000000000000000480530000000000000000004c05252141719044640445460111c000111502480000405409200000d11024900003040092490d1015044800202c400d240000b100249000038480920f12151a04462c3c4454111c00a0f1303472c405060111850a0e12044700001c3009240000005014b)
  | 2,7 => (159,160,22,0x260197)
  | 3,1 => (1,16,74,0x10102010000000000008080808000000000203030303000000000080c0c0c1000000000040404030400000000c10101410140000020202030505060000000000010180818000000000101050307000000008080818101c00000303030606050600000080c0c0c0c141c0003010304040406070080410101010101c1a030203030303030804)
  | 3,2 => (1,32,74,0x10101000000000000008040800000000000003010300000000000000c04100000000000040402050000000000c10140c14000000000003060206000000000000018041c0000000000010502080000000000808200c20000000000003070209000000000001010082800000000000509020a0000000001014180c2c00000000000609020b000001018182828142800000000060707030b0000000001c1c200c3000000005050809040c0000000000c1c240c3400000004040709040d0000c1010102028183002000203030508070d0000000000c10200c3400000001050509040c0040808141824241c2800000003010506040b00000000000040c082c00000000040304030a00004080c1010101822020202000303030805)
  | 3,3 => (2,59,67,0x30106000000000060c040c000000000001c041c000000000003808400000000000050109000000000000602140000000001028082800000000018481058000000000005010c000000000000e021a0000000001430083400000000000300870000000000003010f0000000000010021e000000000001804400000000000070088000000a0b0e0f040f00000000c1618062000000001824340c4400000001030581890000005070b0f0412000000a10121e082600000081824341050000202038487828a000000203040a0415000000006101a062a00000182430481050000000830508020a800000004060c0316000000006101e062c00000000c182c0c5c000000000484810b8000000060e120316000000000141c042e00000002028300c5c000000038708818b0000a0e0f131305140000012121e20082a000000018202c0c58000000020385018b000000003060b03170000000041016062e000001c1c2c341058000002030486020b8000003060b0d0417004080e10161a0c2d0182020202c381c51020301828385838aa00000203050807150000000060c1206280000008202030104800828384858603078000003000808041000000000002060420000000000000c043c00000000018201068000202040404050a)
  | 3,4 => (12,95,67,0x3c58086400000004878a818d0000005080d13041b00000000c121e0638000000010284c0c70000000000488010e800000000070e021e00000000a1420063c0000000002030087c000000000406810f800000609111c041e00000000c2234063e0000000143c540c8000000003058781908000000070d150321000000000142604440000000002040088c000000000405811180000000000070124000000000002a02480000000005478088c00000000000a8092000000000000000000000000000016024a00000000000000000000000000000000000000000000150125000000000000000000000000000048049800000000000f8092800001d1e212204230000026283c3c084800000002c48680c9400000004068a819300000000b1016032600000000c1c2e064e000000000385008a000000006098c019400000000b101303290000000101e2a0652000003c485c7010a0000005080a0d821480000000a131a032a0000016222c36085400000203c445810ac000006078a0c0215f0a0d1114161b072ac1016181c222c0e56018182028304818ac00038487098c029560a0d13151a20072800c161a222c380c5200814242c445018a800000384888a02150000000000d11022b00000000014220456000001824444c10a800000000038781158000000000710022b00000000022220454000002844507810a000000000088a0114800000000111402290000000222228065000000000064680898000a0d0d8f0f82918000011111b1b042400000000e2228064a000000000444408940000000000850113000000000020a02260000000001016044a000000000002004980000000000028093000000000080e0225000000e141a220846000001010243c109000000002050701920000005090e11042320a0e14181e220e420000c1c28302c1484000000018283819180000000000020125)
  | 3,5 => (61,144,46,0x2b014500008ca00919a1f2328044654687c90111c01b1f2303475c7488a411192181d250447000054740920000191f02480000506c0924000171d024948687c9411212171c2004490000708409240001f2202487c90a4f01119b20282e044700008ca4092000000250149000088a409240000026014a00000080052c0001e22024b0000000000000000000000000007888092c000001c014c0000006405340001519024d0000004c05380001014024e0000444809340000000000000000000000000000000000000000f0052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00527c3c3c3c0446a8acf0f0111c000282c0248000000a40524000232702490000008c05280000020014b00006878092c000000000000000000000000001a1e024b0000007005300000016014d00004c6809340000017014e00004c640938e141c21044d004c60740d380001a1d024e00006c800935c20252a044b5c7488a811300001f25024d000084a009340001d23024e00007c9c093971f242a044d4c687c9411380191d21034e6074889c11354191d22044e00005064094000000110152)
  | 3,6 => (204,205,22,0x3c0197)
  | 4,1 => (1,32,131,0x404040000000000000000000000000101010100000000000000000000000000203020300000000000000000000000000608040800000000000000000000000000c100814000000000000000000000002028281828000000000000000000000004060603060000000000000000000000a0c0c0e080e00000000000000000001414181c1c14200000000000000002828282838404038400000000000000005050505050809070900000000000000000000a0a0c0c120a14000000000000000000018181c202814280000000000000000000003028484820580000000000000000000305090a0a050b000000000000000000a0c121414140c1400000000000000000000c1424242c142c000000000000000000000284848582060000000000000000000000304090c040c00000000000000000000000080c16061a0000000000000000000001010243010340000000000000001018282850606038600000000000000000040606060a0a060d0000000000000040a0c0c0c0c0c14101a00000000004081c1810101418282c283000000183020202010283030505050605000000204030400000002040506060c0b00006080a00000000000006060a0c1a170100000000000000000000814181c3c2800000000000000000000018283030204000000000000000010404040304030705)
  | 4,2 => (1,58,114,0x5060206000000000000000000000181c081c00000000000000000005070803080000000000000000000141c200c24000000000000000000040408030a00000000000000000001824280c2800000000000000000005070b030b00000000000000000001020240c30000000000000000000000609020d00000000000000000001428340c3400000000000000000004090c030e0000000000000000000002034083c000000000000000000050a0e030f00000000000000000000020380840000000000000000000080b0d0310000000000000000041830383c143c000000000000000001090b10041000000000000000000001428400c4400000000000000000005090c0312000000000000000000c242c4810480000000000000000010709110413000000000000000000814243810500000000000000000080a0b130414000000000000000041c2c3044145400000000000001060c0c0d13061500000000004202c30344450502050000000000207090a0b0d101208150000000000c1024202828303820580000000009050808080a0d11081600000000000001814101c243c185c000000000004000002060a12071700000000000000010203444541458000000000000000202070b100517000000000000000000024344c0c5c00000000000000080a0d14130516000000000181c3038384c4c50205000000000000308090a0e0e0f07150000000000000000014142c381058000000000000000000050c11031600000000000000000000418340c5c000000000000000000040a110317000000000000000000c24384c105800000000000000000001080f031700000000000000000001828400c5c000000000000000306090e1105160000000000014182c2c4048481c500000000000010307090c1010071500000000000000c1428282838185400000000030606060606090c08140000814180800000018202c3c2c4a0000000000000608080c0d0d0d0f0000000000000000000141c200c40000000000000000000020206031000000000000000000000000000000000000000000000000000006010d00000000000000000000c14180c280000000000000000010303030409)
  | 4,3 => (11,91,92,0x131b021c0000000000000111319031d000000000000c0f1315041e0000000090a0d11151a061e000000000080b0f1318051f000000000000f12141a041f00000000d1012181c1e061e00000000b0d1014181b061f000000000000c101317042000000000000000c0f15032100000000000000e1218032100000000000000c101403220000000000000000e12022300000000000000c0f1403230000000000000000d1002240000000000000000f12022400000000000000f1621032300000000000000e1317032400000000000000d1115032500000000000000f141b032500000000000000d12170326000000000000c0e1521042600000000a0c11161b200625000000000090c1017190526000000000000c11182004260000000000013191b20042500000001211141d2023062300000000e0a1014191d06240000000000000101519032500000000000000a111703260000000000006101521042600000000000000e1218032700000000000000a0f16032800000000000000b132103280000000000000000f15022900000000000000011160229000000000000d13182504280000000000000111521032900000000000000d1318032a0000000000009101621042a00000000000000e1218032b000000000000a0f1519042b00000000a0c11161a21062a000000004061014151d062b000000000070d131a21052b00000000e10181d1f25062ab0e1116191d1e2225260a28000101216171a1e1f2308290000a12111116171a1d082a0060e0000001315191d092a0000000000000000015012b0000000000000000e11022b000000000000000181a022a0000000000000000015012b000000000000000090b022b0000000000000070b10032a000000003070c101d23062800000000000030c0f16042900000000000000e0f15032900000000000000b171a03280000000071016171b20062600610121718181b1d210923000090d12111316161808240000009080a0d0d1113072500000000000080a0e0f0425000000000000000000b0126000000000000000000000000000000000000000c0f0225000000000000000000d012600000000000000000000000000000000000000000401250000000000000040d120323000000000000000020e0224000000000000000000801240000000000000000d110223000000000030b0d1214052100004090c1010141718081e000000409090c101315071f00000000003080b0f0f052000000000000000006080222)
  | 4,4 => (56,135,62,0x350149000000b0c4d00d265292d32373d06488490a0acccdc1924000262d343904490000c0d8dcf41122c33353b40420646a0b0c4d8ecfc191c0000031343903480000000000d805240000000003201490000000000b40528000000000000000000000000000000000000000000000000000000000000000000000002f014b0000000000b40530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033014b0000000000c405300000000000000000000000000000000000000000000000000000000000000000000000032014d0000000000c405380000000002d014e000000a0b4c00d36427292e3333064b808c94a8bcbc19300000026292b034c00000000acbc092c000002f31340349acacc0d4dce8191a7272c3133360647000000a8b4c80d200000000002d01490000000000a4052400000000028014a000000000000000000000000000000000000000000000000000000000000000000000000a4052c00000000027014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4052c0000000002b014c000000000000000000000000000000000000000000000000000000000000000000000000b4053400000000028014e000000000090053800000212629034d6c7c90a4b8c8192d81a1f25272e064c0000748c90a8113000021262d34044b8c9cbcc8d8e41925d23282d3135064a00000098a4b80d3000000000025014e)
  | 4,5 => (190,191,23,0x5a0197)
  | 5,1 => (1,58,148,0x1030206000000000000000000000000000010307030700000000000000000000000000000020702080000000000000000000000000000002080209000000000000000000000000000010307030a000000000000000000000000000020409030a00000000000000000000000000002040a030b00000000000000000000000000003050b030c00000000000000000000000000004060a030d00000000000000000000000000105070a040d00000000000000000000000000000030c020e000000000000000000000000000000309020f00000000000000000000000000000060f020f00000000000000000000000000000070e0210000000000000000000000000000000f0f0210000000000000000000000000f0f0f0f0f050f000000000000000000000001010101010051000000000000000000000000000f101111041100000000000000000000000000a0c111104120000000000000000000000009090f121205120000000000000000000000007070c1213051300000000000000000000000000a1011130414000000000000000000000090b121212140614000000000000000000002051112121213071500000000000000000020c0f101111111408150000000000000090a0a0c0e10121214140a14000000000000000070709090b11121213091500000000000000000000006080c0f1113061600000000000000000000000090a0c121405160000000000000000000000007080a0d1505170000000000000000000000005070b0e160517000000000000000000000010a0c141616061600000000000000000000001090a0c1414061700000000000000000000204090b0b1515071700000000000000000020a0a1015151515081600000000000000e1210101014141414140a140000000000000000f12121515151515150915000000000000000000000131515151515061600000000000000000000000101014141605160000000000000000000000010121212150517000000000000000000000000f0f0f131605170000000000000000000000a0a1014161606160000000000000000000000b0b0b111414061700000000000000000000c0c0c0c1111150717000000000000000000c0c0c0c0c121515081600000000000000d0d0d0d0d12121414140a140000000000000000d0d0d0d0d0d11111109150000000000000000c0c0c0c0c0c0c0c120915000000000000d0d0d0d0d0d0d0d0d12120b14000000d0d0d0d0d00030d050d0d1111110e12c0c0c00000000000c0c0c0c0c0f0f0f0f110f000000000000000000a0a0a0a0a0a0a0a081000000000000000000000b0b0b0b0b0b0b071000000000000000000000b0b0b0b0b0b0b070f000000000000000000a0a000a0a0a0a0a080d000000000000000000808080808080808080a0000000000000000005050505050505050809)
  | 5,2 => (11,94,93,0x540468000000000000000283404360000000000000131519031c00000000006080a0b0c828e0000000000242c3c48641474000000000000c162428083c00000000003050d131b051e0000000000000050a0b018f800000000000003c4c600c7c00000000018222a2e380a3c0000000000a0c101517051f000000000000386080b02100000000000001018345c1084000000000000016243006420000000000000000f190222000000000000000068a0111800000000000003044580c8c0000000000000001e2a044800000000000000e151d0324000000000070b0d0e0e829180000000003c44545c681490000000000001822262a084a000000000090b0d121a0525000000000000000050901130000000000000000004004980000000000000002648044a0000000000000000a2302260000000000000000011009300000000000000008c8c08940000000003c464646460a460000000002424242424052400000000000119212120212800000000000787c7c8c1098000000000000042424c064c0000000000000001e2502270000000000000000c9181140000000000000068809c0ca0000000000000000364a045200000000000001c222703290000000000e0e92941402940000000000747088989814a40000000000030364246085400000000011181c1e28052a00000000000000f0f928195800000000000007c80a00cac0000000003c404a4e520a540000000001d1e202426052b000000b0c0c8f8f90938395800058787878787c84a020aba3c3c2a323c3c485050145001b000000161a1f23250929000000000000a8d0f10021500000000004854646c8414a80000000000000242c3806560000000000000000019012b0000000000000000c1101150000000000000000446408ac000000000000000003802560000000000000001a22022a000000000090e0f909382940000000000005c68708010a4000000000282a2e363a0a52000000f10141616161607280000787878f8f921212041300007c7c7c7c8c8c8c8c208c0000000003c3c3c3c3c0a48000000000001f1f1f1f04250000000000f8f8f8f900292800000000000007878800c980000000000000000040024c0000000000000001f2102250000000000000000e9001130000000000000000007c04980000000000000003a40044a000000000141a1e20200523000000000000a8d8f0f021200000000004c4c646c701490000002020282832323a0e4600011111414141a1d1d082100008888a8a8d0d0e0e040f8000000030484854546418840000000001a1a1a24240a460000000000000000d0d0225)
  | 5,3 => (59,140,55,0x40014700727a7e80088cc8d0e0e8f4151c0179a1b1c02242c2e30353d05480000005a6a049200000000cc0524000001b2001240000002d370249000000006c0292000000cce4092181b1b1d2082a3002f31373a0447005858606e089000a8a8b4d4112400000159801248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8c4093401818181882258030303030044c0062626262089ab0b0b0b0c4153400000001600a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c029305191919181518020a0a0a08223804242424204480082848484089200000105100924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000848e049a00f5152120112c01da12323022600383b4143044d62707878840a9a000000e4fc093800000001e00a70000003b45024d0000006478049c00000000fc0538000001ea28126b53d424446054b0074787c860898d4e0e8f9001530019199a9c822700000000320150)
  | 5,4 => (198,199,23,0x720197)
  | 6,1 => (11,92,86,0x1b011c0000000000006c70700c700000000001a1a1c1d041d000000006c6c6c6c74147800000001c1c1c1c1e051e000000000070747474107c00000001d1d1e1e1e051f00000000787878787814780000000001f1f1f1f041f00000000008080808010800000000000020202003210000000000848484841084000000000202121220422000000000000008088088c000000000000021230223000000000000008888089000000000000002323022400000000008c8c8c8c108c0000000002224242404240000000000008c90900c940000000002123232504250000000000848484901098000000022222222250526000000008c8c8c949414940000000000023232303260000000000009090900c98000000024242424240525000000008c8c8c8c8c148c0000000001a24242404240000000000647490901094000000000001a2323032600000000006880849810980000000001b1f1f21042700000000000000708008a000000000000001c210228000000000000006c7c08a400000000000001c270229000000000070888c9410a00000000001d2123250429000000000000788c980ca80000000001e242728042a00000000007c9498a010ac00000002024242628052b0000000084949c9ca814a800000000021262728042b0000000080909ca0a414ac00000212929292929062a98a0a0a0a0a0a0a0a024a2326262628292929290929008c8c009ca4a4a4a420a80000000000028282a032a0000000000000000a404ac00000000000000029012b000000000000a0a8a80ca800000000000002427022b0000000000008c8c980cac00000002121242427052a000000008094a0a0a014a00000000000020232503290000000000008498980ca400000001f1f26262605280000007c9494949494189a3232323232323231e09237c846464646464646424900000000161717171705250000000000005458580c9400000000000000015012600000000000000005804980000000000013141403250000000000000048480898000000000001212120326000000004c4c4c4c4c14940000000131313141405230000000000005050500c90000000000001315150324000000004850505868148c00000131517171b1b06214c5458585858686860247931414141415161515091f00000000484c4c504c1484000000000000012130223)
  | 6,2 => (57,136,55,0x11518092000021a22301a4be4242444605497e868a8a8e0a9000011111180d2400022a2a281a4c54546464605488c8c8c8c8c0a8c00011d1d1c0d1c0000023a38124000000464602490000000092029200000000000000000000000000000000000000000000000000000000000000128053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009602960000000000000000000000000000000000000000000000000000000000000012805380000024a58126800000474a024e00008c8c92069d11111d1d28153402424252502258000000048014c0000000000000000000000e4052c01b9b9c9c8224b73a3a3d3d05460000707676068e000000dce80920000001b1c0124800000003701490000000000000000000000000000000000000000000000000000000000000006c0298000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037014b00000000000000000000000000000000000000000000000000000000000000070029c000000ecec0934000001d1d012700003a3a3a034e76767676760a9aecececf0f0152c0001e1e1e01a600003b3d3d034c7478787c840a96ecf4fcfd0c15280001d9e9f01a60000003b3c024e)
  | 6,3 => (192,193,24,0x810197)
  | 7,1 => (55,134,71,0x1200524000002323242402240000464646464605498e8e8e8e8e8e8e0e931d1d1d1d1d1d1c1d22323232323232303a300004747474747054700000090909090089000000121212120112400000000024a4812480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4c024d00000092969696089600000121212120113000024a4a4a4a482a649494949494949074b008a8a8a9090900c93111111111111101d18000222222222202a38000004545454504480000008484848808920000000001050409240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002222012680000045454545044b0000008a8a8a8a08980001191919191815323a3a3a3a3a3a383a5c646464646464607498c8c8c8c8c8c8c0e9000011d1d1d1d1c15280000022a2a3a3822600000000000045014e)
  | 7,2 => (188,189,24,0x8d0197)
  | 8,1 => (164,165,24,0x920197)
  | _,_ => (0,0,0,0)

set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r <;> refine verifiedLayers_intro _ _ fun k hk => ?_ <;> interval_cases k
  exacts [verifyStage_of_rows (every_append 4 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 97 (every_zero _)),
    verifyStage_of_rows (every_append 148 (every_zero _)),
    verifyStage_of_rows (every_append 210 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 54 (every_zero _)),
    verifyStage_of_rows (every_append 82 (every_zero _)),
    verifyStage_of_rows (every_append 118 (every_zero _)),
    verifyStage_of_rows (every_append 160 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 59 (every_zero _)),
    verifyStage_of_rows (every_append 95 (every_zero _)),
    verifyStage_of_rows (every_append 144 (every_zero _)),
    verifyStage_of_rows (every_append 205 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 12 (every_append 79 (every_zero _))),
    verifyStage_of_rows (every_append 135 (every_zero _)),
    verifyStage_of_rows (every_append 191 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 19 (every_append 75 (every_zero _))),
    verifyStage_of_rows (every_append 140 (every_zero _)),
    verifyStage_of_rows (every_append 199 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 17 (every_append 75 (every_zero _))),
    verifyStage_of_rows (every_append 136 (every_zero _)),
    verifyStage_of_rows (every_append 193 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 134 (every_zero _)),
    verifyStage_of_rows (every_append 189 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 165 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl]

end St1

namespace N150

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 172 | 3 => 204 | 4 => 183 | 5 => 192 | 6 => 192 | 7 => 197 | 8 => 164 | _ => 0

def cb : ℕ → ℕ
  | 1 => 13 | 2 => 42 | 3 => 66 | 4 => 95 | 5 => 118 | 6 => 131 | 7 => 142 | 8 => 146 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 150 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95)

theorem comp4 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 150 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95) (Nat.pow 2 118)

theorem comp5 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 150 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

abbrev m (a b : ℕ) : ℕ := fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 a)) (Nat.pow 2 b)

set_option maxHeartbeats 0 in
def r_146_142 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 142 (m 146 142)) :=
  ⟨nd c (cj (cj (cj (R5 c 131 133) (R5 c 133 134)) (cj (cp (nd c (cj (R4 c 118 132) (R4 c 132 134)))) (R5 c 135 136))) (cj (cj (R5 c 136 137) (R5 c 137 139)) (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 118 137) (R4 c 137 140)))) (R5 c 141 142)))))⟩

def r_146_143 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 143 (m 146 143)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 140)) (cj (R5 c 140 141) (cj (R5 c 141 142) (R5 c 142 143))))⟩

set_option maxHeartbeats 0 in
def r_146_144 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 144 (m 146 144)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 138) (R5 c 138 141))) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 118 132) (cj (R4 c 132 139) (R4 c 139 142))))) (R5 c 143 144))))⟩

def r_146_145 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 145 (m 146 145)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 142))) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145))))⟩

def r_147_142 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 142 (m 147 142)) :=
  ⟨nd c (cj (cj (R5 c 131 135) (R5 c 135 137)) (cj (R5 c 137 140) (R5 c 140 142)))⟩

def r_147_143 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 143 (m 147 143)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 138)) (cj (R5 c 138 141) (R5 c 141 143)))⟩

set_option maxHeartbeats 0 in
def r_147_144 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 144 (m 147 144)) :=
  ⟨nd c (cj (cj (cj (R5 c 131 134) (R5 c 134 136)) (cj (R5 c 136 138) (cp (nd c (cj (R4 c 118 137) (R4 c 137 138)))))) (cj (cj (R5 c 139 140) (R5 c 140 142)) (cj (R5 c 142 143) (R5 c 143 144))))⟩

def r_147_145 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 145 (m 147 145)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 139)) (cj (R5 c 139 141) (cj (R5 c 141 144) (R5 c 144 145))))⟩

def r_147_146 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 146 (m 147 146)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 141))) (cj (cj (R5 c 141 142) (R5 c 142 144)) (cj (R5 c 144 145) (R5 c 145 146))))⟩

def r_148_142 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 142 (m 148 142)) :=
  ⟨nd c (cj (cj (R5 c 131 134) (R5 c 134 136)) (cj (R5 c 136 138) (cj (R5 c 138 141) (R5 c 141 142))))⟩

def r_148_143 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 143 (m 148 143)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 138)) (cj (R5 c 138 140) (R5 c 140 143)))⟩

def r_148_144 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 144 (m 148 144)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 138)) (cj (R5 c 138 140) (cj (cp (nd c (cj (R4 c 118 139) (R4 c 139 140)))) (R5 c 141 144))))⟩

def r_148_145 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 145 (m 148 145)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 141))) (cj (R5 c 141 142) (cj (R5 c 142 144) (R5 c 144 145))))⟩

set_option maxHeartbeats 0 in
def r_148_146 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 146 (m 148 146)) :=
  ⟨nd c (cj (cj (cj (R5 c 131 133) (cj (R5 c 133 135) (R5 c 135 136))) (cj (R5 c 136 137) (cj (R5 c 137 138) (R5 c 138 139)))) (cj (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 118 137) (R4 c 137 140)))) (R5 c 141 142))) (cj (cp (nd c (cj (R4 c 118 132) (cj (R4 c 132 136) (R4 c 136 142))))) (cj (R5 c 143 145) (cp (nd c (cj (R4 c 118 142) (R4 c 142 145))))))))⟩

set_option maxHeartbeats 0 in
def r_148_147 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 147 (m 148 147)) :=
  ⟨nd c (cj (cj (R5 c 131 137) (cj (R5 c 137 140) (R5 c 140 142))) (cj (R5 c 142 144) (cj (R5 c 144 146) (cp (nd c (cj (R4 c 118 135) (cj (R4 c 135 142) (R4 c 142 146))))))))⟩

def r_149_142 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 142 (m 149 142)) :=
  ⟨nd c (cj (cj (R5 c 131 135) (R5 c 135 138)) (cj (R5 c 138 140) (R5 c 140 142)))⟩

def r_149_143 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 143 (m 149 143)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 138)) (cj (R5 c 138 140) (R5 c 140 143)))⟩

def r_149_144 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 144 (m 149 144)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 138) (R5 c 138 139))) (cj (R5 c 139 140) (cj (R5 c 140 142) (R5 c 142 144))))⟩

def r_149_145 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 145 (m 149 145)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (R5 c 136 139)) (cj (R5 c 139 141) (cj (R5 c 141 142) (R5 c 142 145))))⟩

def r_149_146 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 146 (m 149 146)) :=
  ⟨nd c (cj (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 141))) (cj (cj (R5 c 141 142) (R5 c 142 143)) (cj (R5 c 143 144) (R5 c 144 146))))⟩

def r_149_147 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 147 (m 149 147)) :=
  ⟨nd c (cj (cj (R5 c 131 137) (cj (R5 c 137 140) (R5 c 140 143))) (cj (R5 c 143 144) (cj (R5 c 144 145) (R5 c 145 147))))⟩

set_option maxHeartbeats 0 in
def r_149_148 {A : Finset ℕ} (c : Ctx A 150 cb) : Holds (¬ St A 6 148 (m 149 148)) :=
  ⟨nd c (cj (cj (cj (R5 c 131 134) (cj (R5 c 134 136) (R5 c 136 137))) (cj (cj (R5 c 137 138) (R5 c 138 139)) (cj (R5 c 139 140) (R5 c 140 141)))) (cj (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144))) (cj (cj (R5 c 144 145) (cp (nd c (cj (R4 c 118 142) (R4 c 142 145))))) (cj (cp (nd c (cj (R4 c 118 135) (cj (R4 c 135 143) (R4 c 143 146))))) (R5 c 147 148)))))⟩

theorem r {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 8 150 (fcommon F0 (Nat.pow 2 150)) :=
  nd c (cj (cj (cp (nd c (cj (cj (cp (r_146_142 c).out) (cp (r_146_143 c).out)) (cj (cp (r_146_144 c).out) (cp (r_146_145 c).out))))) (cp (nd c (cj (cj (cp (r_147_142 c).out) (cp (r_147_143 c).out)) (cj (cp (r_147_144 c).out) (cj (cp (r_147_145 c).out) (cp (r_147_146 c).out))))))) (cj (cp (nd c (cj (cj (cp (r_148_142 c).out) (cj (cp (r_148_143 c).out) (cp (r_148_144 c).out))) (cj (cp (r_148_145 c).out) (cj (cp (r_148_146 c).out) (cp (r_148_147 c).out)))))) (cp (nd c (cj (cj (cp (r_149_142 c).out) (cj (cp (r_149_143 c).out) (cp (r_149_144 c).out))) (cj (cj (cp (r_149_145 c).out) (cp (r_149_146 c).out)) (cj (cp (r_149_147 c).out) (cp (r_149_148 c).out))))))))

theorem collide (b : ℕ) (C : Finset ℕ) (hba : b < 150) (hC : C.card = 7)
    (hsub : C ⊆ Finset.Ico 1 b) (h8 : 143 ≤ b) (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 150 (insert b C), ∃ T ⊆ insert 150 (insert b C), S ≠ T ∧ S.sum id = T.sum id :=
  collision_fast (by decide) cut_le St0.verified cert 128 143 sb_ok (fun _ c => r c)
    b C hba hC hsub h8 h7

end N150

namespace N151

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 159 | 3 => 204 | 4 => 190 | 5 => 198 | 6 => 192 | 7 => 188 | 8 => 164 | _ => 0

def cb : ℕ → ℕ
  | 1 => 9 | 2 => 38 | 3 => 60 | 4 => 90 | 5 => 114 | 6 => 129 | 7 => 141 | 8 => 146 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St1.stages r (9-r) (cut r) 151 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90)

theorem comp4 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 151 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90) (Nat.pow 2 114)

theorem comp5 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl, show cb 5 = 114 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 151 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

abbrev m (a b : ℕ) : ℕ := fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 a)) (Nat.pow 2 b)

set_option maxHeartbeats 0 in
def r_146_141 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 141 (m 146 141)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 131) (R5 c 131 132)) (cj (R5 c 132 134) (R5 c 134 135))) (cj (cj (R5 c 135 137) (R5 c 137 138)) (cj (R5 c 138 139) (cj (R5 c 139 140) (R5 c 140 141)))))⟩

def r_146_142 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 142 (m 146 142)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 135) (R5 c 135 138))) (cj (R5 c 138 139) (cj (R5 c 139 141) (R5 c 141 142))))⟩

def r_146_143 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 143 (m 146 143)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 135) (R5 c 135 137))) (cj (cj (R5 c 137 140) (R5 c 140 141)) (cj (R5 c 141 142) (R5 c 142 143))))⟩

def r_146_144 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 144 (m 146 144)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 136) (R5 c 136 138))) (cj (cj (R5 c 138 141) (R5 c 141 142)) (cj (R5 c 142 143) (R5 c 143 144))))⟩

set_option maxHeartbeats 0 in
def r_146_145 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 145 (m 146 145)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 139))) (cj (cj (R5 c 139 141) (R5 c 141 142)) (cj (R5 c 142 144) (cp (nd c (cj (R4 c 114 142) (R4 c 142 144)))))))⟩

def r_147_141 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 141 (m 147 141)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (R5 c 133 135)) (cj (R5 c 135 138) (cj (R5 c 138 140) (R5 c 140 141))))⟩

def r_147_142 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 142 (m 147 142)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 135) (R5 c 135 137))) (cj (R5 c 137 139) (cj (R5 c 139 141) (R5 c 141 142))))⟩

set_option maxHeartbeats 0 in
def r_147_143 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 143 (m 147 143)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 132) (R5 c 132 134)) (cj (R5 c 134 135) (cj (cp (nd c (cj (R4 c 114 134) (R4 c 134 135)))) (R5 c 136 137)))) (cj (cj (R5 c 137 138) (R5 c 138 140)) (cj (R5 c 140 141) (cj (R5 c 141 142) (R5 c 142 143)))))⟩

set_option maxHeartbeats 0 in
def r_147_144 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 144 (m 147 144)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 137) (R5 c 137 138))) (cj (cj (R5 c 138 141) (R5 c 141 142)) (cj (R5 c 142 143) (cp (nd c (cj (R4 c 114 142) (R4 c 142 143)))))))⟩

set_option maxHeartbeats 0 in
def r_147_145 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 145 (m 147 145)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 139))) (cj (cj (R5 c 139 142) (R5 c 142 143)) (cj (cp (nd c (cj (R4 c 114 134) (R4 c 134 143)))) (R5 c 144 145))))⟩

set_option maxHeartbeats 0 in
def r_147_146 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 146 (m 147 146)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 140))) (cj (cj (R5 c 140 141) (R5 c 141 143)) (cj (cp (nd c (cj (R4 c 114 141) (R4 c 141 143)))) (cj (R5 c 144 145) (cp (nd c (cj (R4 c 114 143) (R4 c 143 145))))))))⟩

def r_148_141 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 141 (m 148 141)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (R5 c 133 135)) (cj (R5 c 135 137) (cj (R5 c 137 140) (R5 c 140 141))))⟩

def r_148_142 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 142 (m 148 142)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 137) (cj (R5 c 137 140) (R5 c 140 142))))⟩

def r_148_143 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 143 (m 148 143)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 136) (R5 c 136 138))) (cj (R5 c 138 139) (cj (R5 c 139 142) (R5 c 142 143))))⟩

def r_148_144 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 144 (m 148 144)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 136) (R5 c 136 138))) (cj (cj (R5 c 138 140) (R5 c 140 142)) (cj (R5 c 142 143) (R5 c 143 144))))⟩

set_option maxHeartbeats 0 in
def r_148_145 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 145 (m 148 145)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 131) (cj (R5 c 131 133) (R5 c 133 135))) (cj (R5 c 135 136) (cj (R5 c 136 137) (R5 c 137 138)))) (cj (cj (R5 c 138 139) (cj (cp (nd c (cj (R4 c 114 128) (cj (R4 c 128 138) (R4 c 138 139))))) (R5 c 140 141))) (cj (R5 c 141 143) (cj (R5 c 143 144) (cp (nd c (cj (R4 c 114 143) (R4 c 143 144))))))))⟩

set_option maxHeartbeats 0 in
def r_148_146 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 146 (m 148 146)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 140))) (cj (cj (R5 c 140 141) (R5 c 141 142)) (cj (R5 c 142 144) (cj (R5 c 144 145) (cp (nd c (cj (R4 c 114 144) (R4 c 144 145))))))))⟩

set_option maxHeartbeats 0 in
def r_148_147 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 147 (m 148 147)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 140))) (cj (cj (R5 c 140 141) (R5 c 141 143)) (cj (R5 c 143 145) (cj (R5 c 145 146) (cp (nd c (cj (R4 c 114 141) (R4 c 141 146))))))))⟩

def r_149_141 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 141 (m 149 141)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (R5 c 133 135)) (cj (R5 c 135 137) (cj (R5 c 137 140) (R5 c 140 141))))⟩

def r_149_142 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 142 (m 149 142)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (R5 c 133 135)) (cj (R5 c 135 137) (cj (R5 c 137 139) (R5 c 139 142))))⟩

def r_149_143 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 143 (m 149 143)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 136) (R5 c 136 138))) (cj (R5 c 138 140) (cj (R5 c 140 142) (R5 c 142 143))))⟩

set_option maxHeartbeats 0 in
def r_149_144 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 144 (m 149 144)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 134) (R5 c 134 137)) (cj (R5 c 137 138) (R5 c 138 139))) (cj (cj (R5 c 139 140) (R5 c 140 141)) (cj (R5 c 141 143) (R5 c 143 144))))⟩

def r_149_145 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 145 (m 149 145)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 139))) (cj (cj (R5 c 139 141) (R5 c 141 142)) (cj (R5 c 142 144) (R5 c 144 145))))⟩

set_option maxHeartbeats 0 in
def r_149_146 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 146 (m 149 146)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 139) (R5 c 139 141))) (cj (cj (R5 c 141 142) (R5 c 142 143)) (cj (cp (nd c (cj (R4 c 114 142) (R4 c 142 143)))) (R5 c 144 146))))⟩

set_option maxHeartbeats 0 in
def r_149_147 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 147 (m 149 147)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 132) (cj (R5 c 132 134) (R5 c 134 135))) (cj (cj (R5 c 135 136) (R5 c 136 137)) (cj (R5 c 137 138) (R5 c 138 139)))) (cj (cj (cj (R5 c 139 140) (R5 c 140 141)) (cj (R5 c 141 142) (R5 c 142 143))) (cj (cj (cp (nd c (cj (R4 c 114 134) (cj (R4 c 134 142) (R4 c 142 143))))) (cp (nd c (cj (R4 c 114 143) (R4 c 143 144))))) (cj (R5 c 145 146) (cp (nd c (cj (R4 c 114 141) (R4 c 141 146))))))))⟩

set_option maxHeartbeats 0 in
def r_149_148 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 148 (m 149 148)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 134) (R5 c 134 137)) (cj (R5 c 137 140) (R5 c 140 142))) (cj (cj (R5 c 142 144) (R5 c 144 145)) (cj (R5 c 145 147) (cp (nd c (cj (R4 c 114 131) (cj (R4 c 131 141) (R4 c 141 147))))))))⟩

def r_150_141 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 141 (m 150 141)) :=
  ⟨nd c (cj (cj (R5 c 129 132) (R5 c 132 135)) (cj (R5 c 135 137) (cj (R5 c 137 139) (R5 c 139 141))))⟩

def r_150_142 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 142 (m 150 142)) :=
  ⟨nd c (cj (cj (R5 c 129 133) (cj (R5 c 133 135) (R5 c 135 137))) (cj (R5 c 137 139) (cj (R5 c 139 140) (R5 c 140 142))))⟩

def r_150_143 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 143 (m 150 143)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 136) (R5 c 136 137))) (cj (R5 c 137 139) (cj (R5 c 139 141) (R5 c 141 143))))⟩

def r_150_144 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 144 (m 150 144)) :=
  ⟨nd c (cj (cj (R5 c 129 134) (cj (R5 c 134 137) (R5 c 137 138))) (cj (cj (R5 c 138 139) (R5 c 139 141)) (cj (R5 c 141 142) (R5 c 142 144))))⟩

set_option maxHeartbeats 0 in
def r_150_145 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 145 (m 150 145)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 139))) (cj (cj (R5 c 139 140) (R5 c 140 141)) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 145)))))⟩

set_option maxHeartbeats 0 in
def r_150_146 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 146 (m 150 146)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 140))) (cj (cj (R5 c 140 141) (R5 c 141 142)) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 146)))))⟩

set_option maxHeartbeats 0 in
def r_150_147 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 147 (m 150 147)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 133) (R5 c 133 136)) (cj (R5 c 136 138) (R5 c 138 140))) (cj (cj (R5 c 140 142) (R5 c 142 143)) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 114 142) (R4 c 142 144)))) (R5 c 145 147)))))⟩

set_option maxHeartbeats 0 in
def r_150_148 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 148 (m 150 148)) :=
  ⟨nd c (cj (cj (cj (R5 c 129 134) (R5 c 134 137)) (cj (R5 c 137 139) (R5 c 139 141))) (cj (cj (R5 c 141 143) (R5 c 143 145)) (cj (R5 c 145 146) (cj (cp (nd c (cj (R4 c 114 140) (R4 c 140 146)))) (R5 c 147 148)))))⟩

set_option maxHeartbeats 0 in
def r_150_149 {A : Finset ℕ} (c : Ctx A 151 cb) : Holds (¬ St A 6 149 (m 150 149)) :=
  ⟨nd c (cj (cj (cj (cj (R5 c 129 131) (R5 c 131 133)) (cj (R5 c 133 134) (R5 c 134 135))) (cj (cj (R5 c 135 136) (R5 c 136 137)) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140))))) (cj (cj (cj (R5 c 140 141) (R5 c 141 142)) (cj (cp (nd c (cj (R4 c 114 139) (R4 c 139 142)))) (cp (nd c (cj (R4 c 114 140) (R4 c 140 143)))))) (cj (cj (cp (nd c (cj (R4 c 114 140) (R4 c 140 144)))) (R5 c 145 146)) (cj (cp (nd c (cj (R4 c 114 141) (R4 c 141 146)))) (cj (cp (nd c (cj (cj (R4 c 114 131) (R4 c 131 141)) (cj (R4 c 141 144) (R4 c 144 147))))) (R5 c 148 149))))))⟩

theorem r {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 8 151 (fcommon F0 (Nat.pow 2 151)) :=
  nd c (cj (cj (cp (nd c (cj (cj (cp (r_146_141 c).out) (cp (r_146_142 c).out)) (cj (cp (r_146_143 c).out) (cj (cp (r_146_144 c).out) (cp (r_146_145 c).out)))))) (cp (nd c (cj (cj (cp (r_147_141 c).out) (cj (cp (r_147_142 c).out) (cp (r_147_143 c).out))) (cj (cp (r_147_144 c).out) (cj (cp (r_147_145 c).out) (cp (r_147_146 c).out))))))) (cj (cp (nd c (cj (cj (cp (r_148_141 c).out) (cj (cp (r_148_142 c).out) (cp (r_148_143 c).out))) (cj (cj (cp (r_148_144 c).out) (cp (r_148_145 c).out)) (cj (cp (r_148_146 c).out) (cp (r_148_147 c).out)))))) (cj (cp (nd c (cj (cj (cj (cp (r_149_141 c).out) (cp (r_149_142 c).out)) (cj (cp (r_149_143 c).out) (cp (r_149_144 c).out))) (cj (cj (cp (r_149_145 c).out) (cp (r_149_146 c).out)) (cj (cp (r_149_147 c).out) (cp (r_149_148 c).out)))))) (cp (nd c (cj (cj (cj (cp (r_150_141 c).out) (cp (r_150_142 c).out)) (cj (cp (r_150_143 c).out) (cp (r_150_144 c).out))) (cj (cj (cp (r_150_145 c).out) (cp (r_150_146 c).out)) (cj (cp (r_150_147 c).out) (cj (cp (r_150_148 c).out) (cp (r_150_149 c).out))))))))))

theorem collide (b : ℕ) (C : Finset ℕ) (hba : b < 151) (hC : C.card = 7)
    (hsub : C ⊆ Finset.Ico 1 b) (h8 : 143 ≤ b) (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 151 (insert b C), ∃ T ⊆ insert 151 (insert b C), S ≠ T ∧ S.sum id = T.sum id :=
  collision_fast (by decide) cut_le St1.verified cert 128 143 sb_ok (fun _ c => r c)
    b C hba hC hsub h8 h7

end N151

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1.H2 := by
  intro a b C h1 h2 hb hba hC hsub hx _ _
  interval_cases a
  · exact OMA.SumDistinct9.N150.collide b C hba hC hsub hb hx
  · exact OMA.SumDistinct9.N151.collide b C hba hC hsub hb hx
