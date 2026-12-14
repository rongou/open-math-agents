import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H4_R1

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

def stageRow (s : ℕ × ℕ × List ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else s.2.2.getD (m-s.1) 0

def lookup (s : ℕ × ℕ × List ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × List ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × List ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows {s : ℕ × ℕ × List ℕ} {f : ℕ → ℕ → ℕ} {n : ℕ}
    (h : every (rowOK s f) n = true) (hn : s.2.1 = n := by rfl) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × List ℕ} {f : ℕ → ℕ → ℕ}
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


def certified (st : ℕ → ℕ → ℕ × ℕ × List ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × List ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × List ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × List ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × List ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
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
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × List ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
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
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × List ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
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

def stages : ℕ → ℕ → ℕ × ℕ × List ℕ
  | 1,8 => (1,2,[0x1019d])
  | 1,k => if 1 ≤ k ∧ k ≤ 7 then (1,2,[((((1 <<< 1192) - 1) / 255) <<< 16) + 0x9501 + k]) else (0,0,[])
  | 2,1 => (1,8,[0x2020202020202020803,0x20202020202020704,0x10101010101010704,0x30103,0x10102020202020703,0x102020202020602,0x10101010401])
  | 2,2 => (1,16,[0x2010202020202020804,0x20202020202020706,0x10101010101010707,0x30107,0x101020202020202050906,0x10202020202040707,0x1010101040507,0x3040206,0x202030306,0x10202020405,0x1010101040504,0,0x102020303,0x102020302,0x101010301])
  | 2,3 => (1,32,[0x2020202020505,0x20101010102020708,0x1010101040a,0x3010b,0x10102000202020205090b,0x10202020202040404070a0a,0x1010101040406070c,0x30306030d,0x2020306040d,0x2020506040c,0x1000405040d,0x20204030d,0x2030303040c,0x1020205040c,0x10001010407060b,0x609020a,0x1020202040b,0x20204030b,0x1010406040a,0x304020a,0x20203060409,0x20202060408,0x101040308,0x40107,0x202030306,0x102050305,0x10105,0,0x2020203,0x2020202,0x10101])
  | 2,4 => (1,57,[0x2020202020506,0x202020a,0x10101030d,0x3010f,0x202050310,0x10000000102030404060a10,0x1010101020404060606090b0f,0x303030506080612,0x201020505080614,0x2020405080515,0x10305080415,0x2040407080514,0x2070216,0x40117,0x3030217,0x30404040416,0x20303060417,0x20205080417,0x104070a0416,0x6090216,0x202050b0e0515,0x2040404070d100714,0x104040606060616,0x3030606080517,0x20205080a0517,0x1020506090c0616,0x40407080417,0x20204070a0517,0x1030303070c0616,0x102020505090616,0x10405080c0515,0x407080c0414,0x106080315,0x2060215,0x5090214,0x2070214,0x203060313,0x20405060412,0x305080312,0x3070a0311,0x3090c0310,0x2050b0e040f,0x1070210,0,0x20202030f,0x20204030f,0x406020e,0x20408030d,0x206020d,0x206020c,0x10408030b,0x408020a,0x20203030a,0x2040209,0x1050208,0x30107])
  | 2,5 => (8,88,[0x30202031d,0x10205050404061b,0x30304070709061c,0x304060709051e,0x3040709041f,0x40608031f,0x40606090a051e,0x90121,0,0x1020224,0x30124,0x40504050423,0x304070325,0x206090326,0x4090226,0x205090d0425,0x6090226,0x3090b0326,0x204080e130525,0x3040404090e100725,0x2020406080a0c13130924,0x2040406080a0a0d0f13130b23,0x204040609090b0c0c0926,0x408070b0b0d0628,0x205070a0e0d0629,0x30509090d100629,0x40407090b0d10130828,0x30509090d0d062a,0x2030304080c0f072b,0x203030506060a0e082b,0x2040508080b0d0f082a,0x204060a0a0e062b,0x406080c10052b,0x6090a0e12052a,0x3090c0d10052a,0x50b0d10130529,0x5060c0f10130628,0x50c0e032a,0x50a022b,0x20d022b,0x1050f032a,0x3012b,0x5012b,0x10508032a,0x20406032a,0x1030407090529,0x3040607090a0628,0x306080c0429,0x305090e0429,0x205080d100528,0x2060b0f0428,0xa10130327,0x2080d13130526,0x3050b0f130526,0x2050b0e13130625,0x60d1313130524,0xa101313130523,0x50c130325,0x304070326,0x405060326,0x4040808080525,0x8080a0326,0x3090b0326,0x6080b0d0425,0x4070a0d0425,0x3060b0c100524,0x5090c0e130523,0x3060b0f0424,0x206080c0424,0x6080a0e0423,0x2060a0e0423,0x4070c100422,0x2070a0e130521,0x203060b0f0521,0x404060d100520,0x30507080e13061f,0x306080a0e13061e,0x307090b041f,0x2060a031f,0x206021e])
  | 2,6 => (45,129,[0x204024f,0x40607034d,0x2030608090d064b,0x305070a0b0e110749,0x20507090b0e10130848,0x7090a0d13130649,0x4090b0c0f130649,0x80c0e1313130648,0x60a1313130549,0xa0c13130449,0x60a131313130648,0x9131313130548,0x90c131313130647,0x80c0e131313130746,0x90b13130449,0x6070a034b,0x13014c,0x13014c,0x13014b,0,0,0,0,0,0,0xa014d,0x6070a034d,0x4060607070b064c,0x6070709090b064b,0x609090c044d,0x70b13034e,0x80b13034e,0xb1313034d,0x50a13034e,0x1313024e,0x1313024d,0x131313034d,0x131313034c,0x13131313044b,0x131313034c,0x131313034c,0x13131313044b,0x13131313044b,0x13131313044a,0x1313131313130649,0x13131313130549,0x90e13131313130748,0x8131313131313130847,0x80b131313131313130946,0x80c131313130649,0x70a0a0d1313064b,0x80a0a0c0c0d13074c,0x80c0c0d0d0f064c,0x90c0d131313064b,0x9131313044d,0x1313024e,0x1313024e,0x13131313044d,0x1313024e,0x1313024e,0x13131313044d,0x1313131313054d,0x1313131313054c,0x131313131313064b,0x90c0d131313064d,0x80a131313054e,0x5070b131313064e,0x70a13131313064d,0xa131313044e,0x90d1313044e,0x70913131313064d,0x90d131313054d,0x5070b13131313074c,0x407080a0f13131313094b,0x6090a0c131313074c,0x305080a0c0e111313094c,0x20508090c0e101313130a4b,0x60a0b0d10111313084b,0xc0d0f13131313074a,0xf11131313130649,0x131313130449,0x1313130348,0x13130247,0x130146])
  | 2,7 => (169,170,[0x13019d])
  | 3,1 => (1,16,[0x2030303030303030303030b04,0x2040404040404040806,0x10303040404040707,0x203030303030607,0x102030306060606,0x20202060407,0x101050307,0x4060206,0x20203030303050706,0x20203030404050705,0x103040404040604,0x303030304,0x203030303,0x2020202,0x1010201])
  | 3,2 => (1,32,[0x30202030303030303030a05,0x1020403040404040808,0x20204040404060a,0x20103030303060b,0x203030606050b,0x1010206060909070a,0x101050509050c,0x40408030d,0x20203020303030509090d,0x202030304040404080a0a0c,0x103020304040709080d,0x20303030709060d,0x2020306060809070c,0x20205070708060c,0x10407070707060b,0x30606060a0a060a,0x3050609040b,0x40506030b,0x1040509040a,0x304020a,0x3070209,0x202080308,0x1050208,0x60107,0x303060306,0x30404050405,0x104040305,0x203030304,0x3030203,0x2020202,0x1010201])
  | 3,3 => (1,61,[0x202010202050a,0x10303040404060a,0x10101030304060d,0x3030303040f,0x10306060410,0x1040509090510,0x30408080a0c060f,0x3040407070b0612,0x20102020202030306060a0b14,0x203030304040406080b0a15,0x2030404070606090b0915,0x2020306070808080c0e0a14,0x10305050608080b0c0916,0x4040606070b0d0717,0x50607070a0d0617,0x205060a0a0c0d0716,0x1020406060b0c0717,0x205040809090b0717,0x30304070a0a0a0a0816,0x2040808090d0d0716,0x508080b0c10100715,0x5090b0e0f12130714,0x407090e110516,0x6080b0c0417,0x60b0f0317,0x2060e120416,0x306090317,0x3080b0317,0x203090f0416,0x205060c0416,0x5070a110415,0x60a0c120414,0x303090d0415,0x3030304040a0615,0x3040407090f0614,0x202030307090d0714,0x203060608090f0713,0x40506080c0f0612,0x40607070d0512,0x405050a0a0d0611,0x30405080b0b0c0710,0x4060a0b0e0f060f,0x3080a0e0410,0x30409090410,0x306090c040f,0x20809030f,0x709020e,0x70c020d,0x7010d,0x6010c,0x309020b,0x40a020a,0x3010a,0x60109,0x1070208,0x70107,0x303060306,0x3040206,0x4040205,0x30104])
  | 3,4 => (11,100,[0x203030325,0x2050605030523,0x20407080908080721,0x303040507090a0c0c0a080b1f,0x3060809080a0b0e0f0921,0x304090a0b0f0f0723,0x105070a0d100624,0x508090e100524,0x305080d0e0f110723,0x206090e0f0525,0x5000305090e0626,0x507090b090a0626,0x505070a0b0d0d0c0825,0x406090b0c0f100726,0x4090a0e0f13120726,0x80c0e111113150725,0x4090e0f121415180825,0x4090b111115181a1a0924,0x405070a0f131418191c1e0b23,0x70a0b0c1114180726,0x70e1013100528,0x70e13160429,0xa11160329,0xa11191b0428,0x70c10032a,0x60d12032b,0x20404050d13062b,0x4050808081318072a,0x305080a0c11062b,0x4080a1012052b,0x10003080a0d121c082a,0x10305080b0e1118082a,0x506090b0e11161d0829,0x20000020506080b0e1216191f0d28,0x2020405050607090a0e15190c2a,0x40406050709090b0b0b120b2b,0x50607070a0b0c0e0f160a2b,0x405090a0b0d1012151b0a2a,0x606090b0e101418082b,0x6080a0c101116072b,0x607080a1013161b082a,0x6090c0c11161a072a,0x1080c0d0e14161c0829,0x90b0d0e1115191c0828,0x80b101013190629,0xb0c1012170529,0x30c0c1016190628,0x20b0c0e11170628,0x10b0d0d1212170727,0xb0d0e111415160726,0xc10121518190626,0xa0a111316181a1b0825,0x90b1013161a1a1c1f0924,0x7090c0d1112191c1e20210b23,0xb0d1014141b200725,0xc111316170526,0x1017190326,0xd11171c0425,0xd140226,0xc100226,0xb11150325,0xb12150325,0xf151b0324,0xa12171e0423,0xc140224,0x80124,0x90d0223,0xf0123,0xd130222,0x912180321,0x50a120321,0x60e140320,0x509131a041f,0x5090d151b051e,0x2070c0f041f,0x40a10031f,0x40d13031e,0x610021e,0x3030a0f041d,0x303040a12051c,0x4050910041c,0x7090d13041b,0x407090f15051a,0x406080c0f160619,0x606070c120519,0x50a090d120518,0x80a0c100417,0xa0e100316,0xa100215])
  | 3,5 => (59,149,[0x80157,0x80a0e0355,0x90b0e11130553,0xa0e0f1315150651,0x70b0f121518191b084f,0xa0d121417191b1e25094d,0xa0d1014161a1a1d084e,0xd0e1013171b1e25084e,0xc101113171b1d2525094d,0xb0f1415181a2525084e,0xc111617171a1c25084e,0xb101417181a1e2525094d,0xe12161b1b1e2525084d,0x1014191c1c252525084c,0xf16191b1e20252525094b,0xd12171b1e2025074d,0xd10151b1f25064e,0xe1112191f25064e,0xd0f12151b2525074d,0xe0f13161925064e,0x121316191c054e,0xf1415171c25064d,0x121516181e054d,0x101316191b20064c,0xf1616191b1d21074b,0xf14191a2525064c,0x10131a252525064c,0x151825252525064b,0x132525252525064b,0x252525252525064a,0x252525252525250749,0x132525252525250749,0x25252525252525250848,0x2525252525252525250947,0x25252525252525252525250b46,0x252525252525250749,0x2525252525054b,0x252525034c,0x252525034c,0x25252525044b,0x25014d,0,0,0x25014d,0x2525024e,0x2525024e,0x252525034d,0x252525034d,0x252525034c,0x25252525044b,0x2525024d,0,0,0,0,0,0x1225024d,0x25014d,0x2525024c,0x122525034b,0xd1025034c,0xb1215034c,0xb0c111625054b,0x4080a0c0f0f1625084b,0x50a0c0f12152525084a,0x70d0f10132525250849,0x90e10111625250749,0x90c0f12132525250848,0xc0f1216172525250847,0xa10131618252525250946,0x60c13141725250748,0x60a101518250649,0x5070a0e1318250749,0x5070a0c0f1625250848,0x9090c1115250649,0x70a0a0f13170649,0x70b0d0e11151a0748,0x90b0e0e0f14190748,0xb0d1011161a250747,0x80a0e1214151925250946,0x70a0e12151718250847,0x80b0b0f1115181b250947,0x70a0c0e1113181b25250a46,0xa0c0d1013161a1e250946,0x10101216171b25250845,0x1214171a1c25250744,0x171b1d25250544,0x1d2525250443,0x2525250342,0x25250241])
  | 3,6 => (205,206,[0x25019d])
  | 4,1 => (1,32,[0x30302020200000000000000000202020203030404040404041905,0x205040504010000000000000103060405060606061508,0x10406050603020000010101010506060607120a,0x10303040606070504030303030505060707120b,0x305050606060504050405060606060f0b,0x204040607070607070707070a0a0a0f0a,0x10404050706070607070b0b0c0c,0x103030506060606060b0a0d,0x20203050506060a0a090d,0x3010204040505090c0c0a0c,0x20203030404090b080d,0x202020407080b070d,0x2030307090a0c070c,0x20206080a0b060c,0x10105080a0b0b070b,0x4070a0a0a0a060a,0x40406090a0a060b,0x20606080909060b,0x205060608080a070a,0x1040707070709070a,0x5050606060608090809,0x505040707070708080908,0x5060606060707070808,0x40505050606070707,0x405050606060606,0x4050505050505,0x304040305,0x304040304,0x202030303,0x2020202,0x10101])
  | 4,2 => (1,60,[0x1000104040404030806,0x30506050505060a,0x1010303050607070d,0x10301020000000000000000000204050606120f,0x204020200000000000204060506060f10,0x102030603030207030305070909090f10,0x4040505060505070708080b0e0e0d0f0f,0x1030505060606060a0a0e0e0c12,0x102040506060a0a0a0d0a14,0x40405090a0c0e0715,0x20307090b0e0f0715,0x106080a0b0e12120814,0x709090a0e110616,0x2070a0b0d110617,0x3080a0c0f120617,0x609090d0f10120716,0x4050b0c0f110617,0x406090b10100617,0x106080a0f10120716,0x204080b0f10110716,0x4050a0b0c1010100815,0x9090a0d0f0f1414140914,0x308090d0f0f14140816,0x10301000004070a0b0d10130c17,0x3020303020708080c0d0f110c17,0x40203060707080b0c1013150c16,0x30303070709090b0d0e140b17,0x3060709080b0b0c0e100a17,0x609090b0b0b0c0e0f140a16,0x2060809090c0b0c0c0e0e0b16,0x5080a0a0b0b0d0d0d11120b15,0x30809090c0c0d1114140a14,0x203080a0c0c0d130815,0x307090a0c100615,0x40a0a0b120514,0x6070a0e0414,0x2070809100513,0x5070b0d110512,0x5080d0f0412,0x405090e100511,0x40405080c0f100710,0x4060b0f0f0f060f,0x303070e0e0510,0x303090e0410,0x3070d0e040f,0x2070d030f,0x4090c030e,0x60b0d030d,0x304090a040d,0x406090b040c,0x506080b040b,0x507090a040a,0x40609030a,0x50607080409,0x40607080408,0x406070307,0x304060306,0x4050206,0x30105])
  | 4,3 => (7,91,[0x2030222,0x3040405050520,0x30505060a0a0708081d,0x40405070a090e0e0e0f0a1c,0x608080b0c0f11071e,0x40a0b0e0e10061f,0x305070b0e1112071f,0x80a0b0d121315071e,0xc0e0e0e0e120621,0xc0f1012160523,0xf1012180424,0xc0f1013170524,0xa0f10121616180723,0xb0f1013160525,0xa0b0f10140526,0x60a0d0f10140626,0x60a0d0e1316160725,0x4050a0e1111160726,0x506080d1214150726,0x50a0c0f1516160725,0xc0e0f111518180725,0x10121616171a1a1c0824,0x161616181c1c2121210923,0x1314181c1c22220726,0x1416171c210528,0x101316181c0529,0x304040c0f101416191c0a29,0x604070b0f101216161821230c28,0x707030404080c0b0e10131418210e2a,0x70a0808070b0b0f101416170c2b,0x2090e0b0a0b0d0f1113161a0c2b,0x506080a0e0f0e0e111214141a1d0e2a,0x90c0e0f10111113131518180c2b,0x1040b0c0e1112131717191b0c2b,0x409090d0f0f1317191a1c1e0c2a,0x8090b0f111113181c1d1f0b2a,0x90a0c0e1015161b1d22220b29,0x7090d0f1315191d2126260b28,0x70e0e10151a1b25082a,0x80c1113191b062b,0x60a0f12161b062b,0x80b11181921062a,0xf11171b042b,0xa111318042b,0xa0f14181b052a,0xd13181b042a,0x80b0f171b1f0629,0xa0e181a1f220628,0xb171b1e0429,0xb0f181f0429,0xc0c171d210528,0xf0c0f181f0528,0xb0c110f171b1f0727,0xb0e0e1215191f220826,0xe0f1111171a1f0726,0x7080711111115181b1f0a25,0x70b0a101316181c1c1f0a24,0xb0e111216181b2222230a23,0xb0e12151822220725,0xc0e1518220526,0x90f13181b0526,0xc111821220525,0x90f18210426,0xf171b0326,0x80a11171f0525,0x90e18190425,0x90b171b1e0524,0x90c0f1820220623,0xa0d10181d0524,0xa11171b0424,0x8080d12171f0623,0x7080a1015180623,0x70a0e12171b0622,0x8090c1113171f0721,0x707080c111313180821,0x606090c0d101516180920,0x606090e0f11151a1c091f,0x606080d0f11141a1d1e0a1e,0x708090f1214151d081f,0x60b0d11121519071f,0xa0e1214151b061e,0xc101315041e,0xe1117031d,0x1018021c])
  | 4,4 => (47,131,[0xc0e0253,0xf1012160451,0xb0e101314181c074f,0xa0b0e101414171c1e1f0a4d,0xd0e0f121616181d2122240b4b,0xe111114191a1c202525282c0c49,0xe101215181d1e2024292a2b0c49,0x101216181b1f2124262b2d0b49,0x1213181c1f2225282a2e300b48,0x1516171c2022252a2c2e2f0b48,0x191a1d212326292c2e31320b47,0x131a1d202225292c2e3032340c46,0xd12171b1f2126292c300a49,0x11151c1e21272a074b,0x141a1e2024054c,0x151b1f2227054c,0x1b2023272c054b,0x171f23034d,0x12151c034e,0x181f024e,0x1b1e25034d,0x171b20034e,0x181b20034e,0x15181d2126054d,0x1a1d2227044d,0x1b1e21262b054c,0x1f21252a2d054b,0x1d2224034d,0x181c22034e,0x1d21024e,0x1e2326034d,0x1b24024e,0x191d23034e,0x15191d2227054d,0x171a1e2227054d,0x141b1e23262a064c,0x16191b1e2327292c084b,0x1316161c1c1f202729094c,0xe111116181a1f1f2224290b4c,0x121414181c1d212126272b0b4b,0x1516161c2020232528290a4b,0x1518181b21212225282b2d0b4a,0x16181b1e212222282b2b2e0b49,0x1a1b1e202323272d2d2e0a49,0x181c1d222226272b2f2f310b48,0x1a1f212424292b2d3232350b47,0x1a1c232427272d2d304343430c46,0x171a1c2025282a2d43430a49,0x191d2025282f43074b,0x1c2125292c054c,0x1c21262a2e054c,0x20262a4343054b,0x1f2843034d,0x1d2025034e,0x2226024e,0x21272b034d,0x1f2126034e,0x16191e2224054e,0x181d222528054d,0x1c212629044d,0x1d22262b2e054c,0x23282b4343054b,0x23282c034d,0x1e2528034e,0x242b024e,0x272e31034d,0x20242c034e,0x171c202328054e,0x1c2124282e054d,0x1f2325292f054d,0x191c2225272e32074c,0x13171a1d2224282c31360a4b,0xf111315171a1e21232629300c4c,0x111215171a1d202226292a0b4c,0x141517191e2123272c2d2e0b4b,0x1315191b1e2124272b30310b4b,0x16181d1f2224282b2d31330b4a,0x18191a1f2325262b2e3133350c49,0x171b1e1e2327292a2f3232350c49,0x1f2122262b2d2d313435360b48,0x2425272c2f2f333538390a47,0x272b2f3033353843430946,0x2d313334430548,0x35370249])
  | 4,5 => (177,178,[0x43019d])
  | 5,1 => (1,62,[0x303040405050608,0x20000000000000000000000000000000305060707150a,0x100000000010708000000000000000002040304040408170d,0x402030500060608080002020204040406090708140f,0x300000005050606060608080808040506060707090a1610,0x2050103040707080608080a0908080808090a0a0a1510,0x20404010606070b080908080a0a0a0b090a0b0b0c0e0f0f180f,0x40604050807080b0a0b0b0a0b0c0c0c0b0e0f1312,0x40606090908090b0c0b0b0d0d110e0f14,0x709090a0b090b0b0c0c0c120c15,0x409090b0c0c0d0d1111110b15,0x10407090a0d0c10121314140c14,0x20200000000000000000305070c0c0c1013141316,0x30304000000000000000306080c0e10131117,0x203050500000000020306070b0c0f121017,0x103060605030203060607090d0d12141016,0x103040606060507090a0e0f0f100e17,0x3020305070707080b0e0f10110d17,0x20204050708080c0c0c0d1013120e16,0x1030808090d0d0d0d0f0f11150d16,0x10305090c0d0f1112101212150d15,0x20101010407090d10111212131314141014,0x101010207090c1110121315150d16,0x20002020101060a0a12111313150e17,0x405000202010102070a0c0c121313131017,0x4040503030303070a0c0d13121315161016,0x10404050308080a0b0c0d1313140e17,0x10404070b0a0c0c100e12140c17,0x203080a0e0e0f10101314150c16,0x202080a0e0e0f100f1314150c16,0x1070a0e0e0f0f0f101313150c15,0x60a0d0e0f0f0f11131414140c14,0x5080d0f0f11111314140a15,0x707080c10111213130915,0x6060708080c10101212140b14,0x709080a0e101011130914,0x60a0d0f0f1112130813,0x80b0d101012120712,0xa0b0c0e10110612,0x90b0d0e0f110611,0x7080b0d0d0e0f100810,0x7070a0c0c0c0d0f0f090f,0x90a0b0c0d0f0610,0x8080c0c0e0510,0x707090a0c0e060f,0x50507080a0b0e070f,0x6070708090a0c0e080e,0x606080a0b0d0d070d,0x7070b0b0c050d,0x607070b0c050c,0x607090b0b050b,0x607090a0a050a,0x5050809040a,0x50507090409,0x5050707080508,0x40507070407,0x606060306,0x304050306,0x104050305,0x3040204,0x30103])
  | 5,2 => (6,96,[0x20127,0x304030325,0x20400000004070705050a23,0x40604040406080a0a09090b21,0x709060607090a0b0b0b0c120c1f,0x4090909090c0c0c0f0f0f11150d1e,0x7080a0a0b0f11111313150b1f,0x408090b0e0e14141717180b1f,0x20307090b0f101217191a1a1b0d1e,0x5080a0b0e1013171b0921,0x4080a0c1010140723,0x303080b0e11130724,0x60203060a0c0f12150924,0x7090a0b0a0c1014151c0a23,0x70b0b0d0f0f13140825,0x607090c0f0f11140826,0x5000000000008090b0e1212150d26,0x908030305070b0c0e121616180d25,0x70a0c0b09090b0d0f1015180c26,0x90c0d0e100d0e111314170b26,0x5080c0e0f121414131416171f0d25,0x7090b0d1012161618171718190d25,0x5090b0c0e141617181a1c1c1c1c0e24,0x7090b0d0e1114171a1f1f202123210f23,0x50509090b0f101615181a1d21230e26,0x7070a0b0f12151317181c1f0c28,0x70a0c11141517151b1d0a29,0xa0e111415191c1d1d0929,0x800000000000000000000000c0e1114171c1c1f20211628,0x4070804000000000000000e0f101315171b1f20142a,0x307090909000000070e100f131415171a1f122b,0x4080b0c0c0b090808100f151616181c1d112b,0x4060a0e0e100d0d0b14121718191b1f21112a,0x103060b0f131319111014161a1b1c20102b,0x2040b0e10161418191617181c1d1e0f2b,0x3090d13151917171a1a1b1c1d1e220f2a,0x409111618191a191a1d1e1f20200e2a,0xb0d12171a1a1d1d1e20202523240e29,0xb0c0e0f13161b1c1e1e1f24252727281028,0xb0c0d0f0f121519181c1d1f2325280f2a,0xe0f101212171a191d1f21260c2b,0x121216171a191b1f21250a2b,0x81618181b1d1e2124260a2a,0x40609141a1a1d1e1f240a2b,0x6090d161b1b1f22082b,0x80b1016181d1e25082a,0x8090e13171d1e21082a,0xa0d11161d1e1f220829,0xd1013171d1f22240828,0x80f1213181d1f0729,0xa0e1215171d0629,0x5070e0f13161d200828,0x7090f1215151d0728,0xe0c12151d1e1f0727,0xc0d0e1010151d1e1f220a26,0xe0e10141214191f220926,0xc0f1012171717181d240a25,0xc0d0f1115161a1d1d1b1e200c24,0xb0b0c0e0d121616191d1c1c1e20230f23,0xc0c0c0c0e0e1213181a1b1d1e230e25,0xd0d0c0d0e111317191b1c1e0c26,0xc0f0f101113191b1d1e0a26,0xb0f111116171a1d1e230a25,0xd131618191b230726,0xb0d12191d1e1f0726,0xc0b0c0e15181d1f230925,0xb0d0f0f17181d1f0825,0xa0b0b0f131d1e1f200924,0xa0b0b0e151d1f22230923,0x90a0d101d1e1f0724,0xa0c10131d1f0624,0x90b0f14151d1f0723,0x8090f12151d1e0723,0x808091214171d1f0822,0x80e141417191f0721,0x8091113151d1e0721,0x707070d1315171d1f0920,0x608091014171a1b1f091f,0x607080d0d1316181a1d1e0b1e,0x6080c0e101416191a091f,0x7080e101215181d081f,0x505080b10121516191d0a1e,0x40406080e131415181a0a1e,0x4050b0f141515191b091d,0x40a0e1116171a1c081c,0xd0f10131819061c,0x1214141519051b,0x1415161a041a,0x1516190319,0x150119])
  | 5,3 => (51,137,[0x1f0155,0x1c21230353,0x202425280451,0x1f252629292a064f,0x1e1f2326272a2d2d33094d,0x212225282a2e2f3036380a4b,0x20242528292b2f3235393a3d0c49,0x20202325272b2c2e3336373c3d3e3f0f47,0x1f1f1f2222262a2b2f303337393d3e0f49,0x21212125262a2e2f3334373a0c4b,0x24242425272d323338390a4c,0x232425292a3036373a094c,0x202324282a2c33393a3b0a4b,0x2224242a2d313a074d,0x2527272c30054e,0x222728292f054e,0x262a2b2f34054d,0x26282c2f044e,0x20252b2b30054e,0x242a2d2d34054d,0x282c3132044d,0x282c323436054c,0x2b2e343639054b,0x2b2f33034d,0x242731034e,0x292e024e,0x272d32034d,0x22252e034e,0x202225272c054e,0x2526292b31054d,0x28282b2f044d,0x272a2c2e33054c,0x2b2d2f3136054b,0x272a3132044c,0x2627292e35054c,0x28292a3236054b,0x262b2c2d35054b,0x25292b2d2e3035074a,0x2425262a2d2e313134360a49,0x2728292d31313434350949,0x25282b2c3134343535350a48,0x2526292c2d303434343535350c47,0x24252529292c3030333435373737390f46,0x232525252728292c2c3033333737380f49,0x2727272828282c2f303336370c4b,0x27272728282b303134370a4c,0x2728282b2b2f333435094c,0x26282b2b2e2f323637380a4b,0x272c2e2f313337074d,0x272f303136054e,0x262a323334054e,0x272e333536054d,0x2a2b3235044e,0x262b2d2f31054e,0x292e303235054d,0x2d313434044d,0x2b31333637054c,0x3035373a3c054b,0x2e373a034d,0x2a2f35034e,0x2e33024e,0x2b3538034d,0x292d31034e,0x2326282e31054e,0x26282a3034054d,0x2a2b3034044d,0x282f2f3238054c,0x2c3131373c054b,0x2d303436044c,0x282d313236054c,0x2d3334353a054b,0x2c30353537054b,0x222b2f3238383a074a,0x2122232930323438393c0a49,0x2225262c32333738390949,0x2324292a2f35373838380a48,0x222528292d2e3236373b3b3b0c47,0x1e1f2325292c2d3132363a3a3d3d3d0f46,0x1d1e1f202526292e30313537393c3c0f48,0x1f2223272a2d31333437383c0c49,0x24262c2d2e3234373a3b0a49,0x292f2f323536393d3e0948,0x32333336373d0649,0x3437383c0449,0x393b400348,0x3d0148])
  | 5,4 => (187,188,[0x5c019d])
  | 6,1 => (6,97,[0x101010032a,0xf0f0f0f0f0f0628,0x121212121212120726,0x1414141414141414140924,0x151515151515151515151515150d22,0x151515151515151515151515151515151020,0x1414141414141414141414141414141b101f,0x16161616161616161616161a1a1a1a0f1f,0x1717171717171717171c1c1c1e1e1e1e101e,0x171717171717171d1d2020200c21,0x161616161616161d21210a23,0x1717171717171c1c1c210a24,0x171717171d1d2020200924,0x161616161d21212323230a23,0x16161616161c1c2124240a25,0x1515151515151c2020240a26,0x14141414141b2023230926,0x16161a1a1a1a1f2325250a25,0x17171c1c1c1e1e1e1e22250b26,0x171717171d1d20202021212121240e26,0x16161616161d212123232323232323251025,0x17171c1c1c212424242424242424240f25,0x1d1d201220242424242424242424240f24,0x1d2121232323232323232323232323231023,0x1517171925252525252525250c26,0x171826262626262626260a28,0x121618182626262626260a29,0x1717171a25252525250929,0x171919191c26262528280a28,0x101619191a1a1d2224290a2a,0x151517181a1a1c1c1f260a2b,0x130000000017171919191c1e22240e2b,0x121212191e00001218181d1f1f1f232628112a,0x1218181d21151516181c1f202020270f2b,0x11151c1c202319191c1e1e202020230f2b,0x10141c1f1f221d1f1f1f1f1f1f1f2427102a,0x14181f2121232321212121222225280f2a,0x131a1e212222232326222224242627291029,0x171d20222222222628282627272828281028,0x1b21212121252829292929290c2a,0x1c2121242427292929290a2b,0x171b20242626282828280a2b,0x1a1f2326272728282a2a0a2a,0x17191c2224252727272a0a2b,0x181b1b212425262626290a2b,0x2221212325262628282a0a2a,0x242423242525282929092a,0x2424242424272929290929,0x232323232326282828280a28,0x24242525252728280829,0x152626262627270729,0x26262626262626280828,0x252525252525270728,0x26261b261e1e2626270927,0x2626261f1f21262626260a26,0x2525222222232325250926,0x2222242424242425250925,0x242424242424242424240a24,0x232323232323232323230a23,0x2424242424242424240925,0x40422242424242424240a26,0x8080a2323232323230926,0x80e0e101122232324240a25,0x7070c101012121322240a26,0x70b0b121212121414180a26,0x61111111113161619190a25,0x510111215191919190925,0x50f10181818181a1d0924,0x4080f0f171818191c200a23,0x30e0e0f1617191b0824,0x30d0e0f1616180724,0x2060d0f151516170823,0x30c0e0e1415150723,0x202070d0d0e1416160922,0x206060d0d0d131515160a21,0x10c0c0c0c0e1414150921,0x10b0c0d10141414160920,0x40b0b131313131518091f,0x10a0c0c12131314171b0a1e,0x50b0e0e12121416081f,0x4040b0d0d11131316091f,0x20a0a0d0d0d121515150a1e,0x1050c0c0c0e121414150a1e,0x10b0b0c1111141414160a1d,0x20b0b131313131519091c,0x40c0e12131417071c,0x7111113161a061b,0x811131919051a,0xe1515190419,0x12180219,0x180118])
  | 6,2 => (54,140,[0x33350255,0x2e323536360553,0x3134363636360651,0x35353535393c3d074f,0x353538383b3d3d3d3d094d,0x383a3a3c3c3c3c4343470a4b,0x3a3b3b3c3c3e3e4247470a4b,0x35393b3b3b3e3e4040460a4c,0x3a3a3a3d3d40444646094c,0x3a3c3c3c3f4346484a4a0a4b,0x393c3c3d3d4045474a094d,0x38383a3b3d3d3f3f41490a4e,0x3a3a3c3c3c3f404547094e,0x3b3b3c3e3e4046494b094d,0x3b3b3e3f3f404a074e,0x3a3a3d3f3f3f46074e,0x393c3e3e3e3e4a074d,0x3d3e3e444444064d,0x3d3d4444484848074c,0x3e4348484b4b4b074b,0x3d3f474b4b054d,0x3c3e43454a054e,0x3e444749044e,0x3e484a4c044d,0x3d444b034e,0x3c48024e,0x42424b034d,0x3b414646044d,0x3b454949044c,0x3a41484b4b054b,0x393939454a054c,0x38383838383f48074c,0x3737373737434a074b,0x383d3d3d3d46064b,0x3e3e4141414148074a,0x424244444444490749,0x454545464646460749,0x4545474747474747470948,0x4747474747474747470947,0x464646464646464646460a46,0x47474747474747470849,0x4547474747474747084b,0x464646464646064c,0x2b2b2b2b2b2b064c,0x2a2a2a2a2a2a2a2c084b,0x2a2a2a2a2a2a2a2a084d,0x2b2b2b2b2b2b2b2b2b2b0a4e,0x2a2a2a2a2a2a2a2a2a094e,0x2a2a2a2a2a2a2a2c2c094d,0x2b2b2b2b2c2c2c074e,0x282d2d2d2d2f2f074e,0x29303030303333074d,0x2b3434343439064d,0x272e3a3a3a3a3a074c,0x29323939393939074b,0x272c383838054d,0x2626293037054e,0x28282c36044e,0x2b2b3036044d,0x262f2f034e,0x2935024e,0x262d34034d,0x25272933044d,0x282a2d33044c,0x272c2e3335054b,0x26262a3234054c,0x26262629292e33074c,0x2929292d2d3434074b,0x2d2d2d333334064b,0x27333333333538074a,0x2b3232323437370749,0x273132323336360749,0x26282b3133333536360948,0x2a2c313235353537370947,0x283032323434363739390a46,0x272a2c3134343535380948,0x2727292b2e32353535370a49,0x2b2b2d3134343737370949,0x2b31313333363636383c0a48,0x2a2a2f333335353636370a49,0x2a2e2e353535353737390a49,0x343434343639393c3c0948,0x3435383c3c3c3c0748,0x3b3b3b3b3d400647,0x3b3b3c3f430546,0x3c3e0247])
  | 6,3 => (193,194,[0x71019d])
  | 7,1 => (49,134,[0x3c0154,0x3c3c3e3e0452,0x3e3e3e3e3e0550,0x3d3d3d3d3d3d3d074e,0x3d3d3d3d3d3d3d3d3d3e0a4c,0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e0e4a,0x3d3d3d3d3d3d3d3d3d3d3d3d3d3f420f48,0x3c3c3c3c3c3c3c3c3c3c3d3d3e410e48,0x3c3c3c3c3c3c3c3c3c3c3e3e40400e47,0x3b3b3b3b3b3b3b3b3b3b3d404040400f46,0x3a3b3b3b3b3b3b3b3b3c3f0b49,0x3a3c3c3c3c3c3c3c084b,0x393b3b3b3b3b3b074c,0x3a3a3b3b3b3b064c,0x39393a3c3c3c3d074b,0x393939393b3e064d,0x3838383a044e,0x383839034e,0x3739393b044d,0x383b024e,0x373a024e,0x37373939044d,0x393939034d,0x38383838044c,0x383838383839064b,0x393939393939064d,0x38383838044e,0x383838034e,0x37393939044d,0x383b024e,0x373a024e,0x3737393d044d,0x39393c034d,0x383c3c3c044c,0x38383b3b3b3b064b,0x3939393b3b3b3b074c,0x3c3c3c3c3c3c064c,0x3b3b3b3b3b3b3b074b,0x3b3b3b3b3b3b3b3b084b,0x3c3c3c3c3c3c3c3c3c3c3c0b4a,0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e0f49,0x3d3d3d3d3d3d3d3d3d3d3d3d3d3d0e49,0x3c3c3c3c3c3c3c484848484848480e48,0x47474747474747474747474747470e47,0x4646464646464646464646464646460f46,0x48484848484848484848480b49,0x4949494949494949084b,0x49494949494949074c,0x484848484848064c,0x494949494b4b4b074b,0x494949494c4c064d,0x4848484c044e,0x484b4b034e,0x474b4d4d044d,0x4a4d024e,0x494c024e,0x4b4b4b4d044d,0x4c4c4c034d,0x4c4c4c4c044c,0x4b4b4b4b4b4b064b,0x4b4c4c4c4c4c064d,0x4c4c4c4c044e,0x4b4b4b034e,0x4b4b4d4d044d,0x4a4d024e,0x494c024e,0x494b4b4d044d,0x4b4c4c034d,0x4a4c4c4c044c,0x46494b4b4b4b064b,0x474848484a4b4b074c,0x494949494a4a064c,0x4949494949494b074b,0x484848484848484a084b,0x454849494949494949494a0b4a,0x4444444447494949494949494949490f49,0x44444646484848484848484848480e49,0x43464747484848484848484848480e48,0x4245474747474747474747474747470f47,0x46464646464646464646464646460e46,0x464747474747474747470a48,0x474747474747470749,0x46464646460549,0x464648480448,0x480149])
  | 7,2 => (182,183,[0x84019d])
  | 8,1 => (178,179,[0x8f019d])
  | _,_ => (0,0,[])

set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r <;> refine verifiedLayers_intro _ _ fun k hk => ?_ <;> interval_cases k
  exacts [verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 1 (every_append 1 (every_zero _))),
    verifyStage_of_rows (every_append 2 (every_zero _)),
    verifyStage_of_rows (every_append 8 (every_zero _)),
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 57 (every_zero _)),
    verifyStage_of_rows (every_append 20 (every_append 68 (every_zero _))),
    verifyStage_of_rows (every_append 13 (every_append 25 (every_append 91 (every_zero _)))),
    verifyStage_of_rows (every_append 170 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 61 (every_zero _)),
    verifyStage_of_rows (every_append 36 (every_append 18 (every_append 46 (every_zero _)))),
    verifyStage_of_rows (every_append 10 (every_append 12 (every_append 35 (every_append 21 (every_append 71 (every_zero _)))))),
    verifyStage_of_rows (every_append 206 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 30 (every_append 30 (every_zero _))),
    verifyStage_of_rows (every_append 9 (every_append 28 (every_append 16 (every_append 38 (every_zero _))))),
    verifyStage_of_rows (every_append 7 (every_append 5 (every_append 24 (every_append 11 (every_append 29 (every_append 55 (every_zero _))))))),
    verifyStage_of_rows (every_append 178 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 20 (every_append 15 (every_append 10 (every_append 17 (every_zero _))))),
    verifyStage_of_rows (every_append 6 (every_append 15 (every_append 11 (every_append 16 (every_append 7 (every_append 4 (every_append 10 (every_append 27 (every_zero _))))))))),
    verifyStage_of_rows (every_append 8 (every_append 6 (every_append 25 (every_append 12 (every_append 26 (every_append 60 (every_zero _))))))),
    verifyStage_of_rows (every_append 188 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 7 (every_append 13 (every_append 12 (every_append 15 (every_append 8 (every_append 6 (every_append 14 (every_append 22 (every_zero _))))))))),
    verifyStage_of_rows (every_append 3 (every_append 7 (every_append 10 (every_append 19 (every_append 16 (every_append 21 (every_append 64 (every_zero _)))))))),
    verifyStage_of_rows (every_append 194 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 8 (every_append 5 (every_append 26 (every_append 10 (every_append 28 (every_append 57 (every_zero _))))))),
    verifyStage_of_rows (every_append 183 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 179 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    rfl]

end St0

namespace N157

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 205 | 4 => 177 | 5 => 187 | 6 => 193 | 7 => 182 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 19 | 3 => 37 | 4 => 67 | 5 => 92 | 6 => 113 | 7 => 132 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 157 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

/-- Every next element `a` in `[lo,hi)` is excluded. -/
def Cov (A : Finset ℕ) (j F lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → F.testBit (1450+a) = true → St A j a (fcommon F (Nat.pow 2 a)) → False

theorem cj {A : Finset ℕ} {j F l m h : ℕ} (x : Cov A j F l m) (y : Cov A j F m h) : Cov A j F l h :=
  fun a h1 h2 => (Nat.lt_or_ge a m).elim (x a h1) fun g => y a g h2

theorem cp {A : Finset ℕ} {j F p : ℕ} (h : ¬ St A j p (fcommon F (Nat.pow 2 p))) : Cov A j F p (p+1) :=
  fun a h1 h2 _ hst => h ((by omega : a = p) ▸ hst)

theorem nd {A : Finset ℕ} (c : Ctx A 157 cb) {j hi F : ℕ} (x : Cov A j F (cb (j+1)) hi)
    (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37)
noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67)
noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67) (Nat.pow 2 92)

theorem r3e {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (by
    have h := k3_complete c; rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl] at h; exact h)
    (k3_mono _ _ _) h1 h2 hf hst false))

theorem r3 {A : Finset ℕ} (c : Ctx A 157 cb) (m : ℕ) {lo hi F : ℕ}
    (rest : Cov A 3 F m hi)
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 m) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  cj (r3e c hch) rest

theorem r4e {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (by
    have h := k4_complete c; rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl] at h; exact h)
    (k4_mono _ _ _ _) h1 h2 hf hst false))

theorem r4 {A : Finset ℕ} (c : Ctx A 157 cb) (m : ℕ) {lo hi F : ℕ}
    (rest : Cov A 4 F m hi)
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 m) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  cj (r4e c hch) rest

theorem r5e {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (by
    have h := k5_complete c; rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl, show cb 5 = 92 from rfl] at h; exact h)
    (k5_mono _ _ _ _ _) h1 h2 hf hst false))

theorem r5 {A : Finset ℕ} (c : Ctx A 157 cb) (m : ℕ) {lo hi F : ℕ}
    (rest : Cov A 5 F m hi)
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 m) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  cj (r5e c hch) rest

theorem p4 {A : Finset ℕ} (c : Ctx A 157 cb) {p hi F : ℕ}
    (h : Cov A 3 (fcommon F (Nat.pow 2 p)) 67 p) (rest : Cov A 4 F (p+1) hi) : Cov A 4 F p hi :=
  cj (cp (nd c h)) rest

theorem p5 {A : Finset ℕ} (c : Ctx A 157 cb) {p hi F : ℕ}
    (h : Cov A 4 (fcommon F (Nat.pow 2 p)) 92 p) (rest : Cov A 5 F (p+1) hi) : Cov A 5 F p hi :=
  cj (cp (nd c h)) rest

theorem p5e {A : Finset ℕ} (c : Ctx A 157 cb) {p F : ℕ}
    (h : Cov A 4 (fcommon F (Nat.pow 2 p)) 92 p) : Cov A 5 F p (p+1) :=
  cp (nd c h)

abbrev F2 := fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 156)

set_option maxHeartbeats 0 in
private theorem b150 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 150 (fcommon F2 (Nat.pow 2 150)) :=
  nd c (r5 c 116 <| r5 c 119 <| r5 c 121 <| r5 c 123 <| r5 c 125 <| r5 c 127 <| r5 c 128 <| r5 c 129 <| r5 c 130 <| r5 c 131 <| r5 c 132 <| r5 c 133 <| r5 c 134 <| r5 c 135 <| r5 c 136 <| r5 c 137 <| r5 c 138 <| r5 c 139 <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 138 <| r4e c) <| p5 c (r4 c 131 <| r4e c) <| p5 c (r4 c 124 <| r4 c 135 <| r4e c) <| p5 c (r4 c 124 <| r4 c 135 <| r4e c) <| p5 c (r4 c 133 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 139 <| r4e c) <| p5 c (r4 c 133 <| r4 c 145 <| r4e c) <| r5e c)

set_option maxHeartbeats 0 in
private theorem b151 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 151 (fcommon F2 (Nat.pow 2 151)) :=
  nd c (r5 c 116 <| r5 c 119 <| r5 c 121 <| r5 c 123 <| r5 c 125 <| r5 c 126 <| r5 c 127 <| r5 c 128 <| r5 c 129 <| r5 c 130 <| r5 c 131 <| r5 c 132 <| r5 c 133 <| r5 c 134 <| r5 c 135 <| r5 c 136 <| r5 c 137 <| r5 c 138 <| p5 c (r4 c 136 <| r4e c) <| r5 c 140 <| r5 c 141 <| p5 c (r4 c 139 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 139 <| r4e c) <| p5 c (r4 c 132 <| r4e c) <| p5 c (r4 c 126 <| r4 c 137 <| r4e c) <| p5 c (r4 c 125 <| r4 c 136 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 140 <| r4e c) <| p5 c (r4 c 136 <| r4 c 147 <| r4e c) <| r5e c)

set_option maxHeartbeats 0 in
private theorem b152 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 152 (fcommon F2 (Nat.pow 2 152)) :=
  nd c (r5 c 116 <| r5 c 118 <| r5 c 120 <| r5 c 122 <| r5 c 124 <| r5 c 125 <| r5 c 126 <| r5 c 127 <| r5 c 128 <| r5 c 129 <| r5 c 130 <| r5 c 131 <| r5 c 132 <| r5 c 133 <| r5 c 134 <| r5 c 135 <| r5 c 136 <| p5 c (r4 c 134 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 132 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 140 <| r4e c) <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 133 <| r4e c) <| p5 c (r4 c 124 <| r4 c 137 <| r4 c 144 <| r4e c) <| p5 c (r4 c 122 <| r4 c 136 <| r4 c 142 <| r4e c) <| p5 c (r4 c 135 <| r4 c 147 <| r4e c) <| p5 c (r4 c 136 <| r4 c 148 <| r4e c) <| r5e c)

set_option maxHeartbeats 0 in
private theorem b153 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 153 (fcommon F2 (Nat.pow 2 153)) :=
  nd c (r5 c 116 <| r5 c 119 <| r5 c 121 <| r5 c 123 <| r5 c 125 <| r5 c 126 <| r5 c 127 <| r5 c 128 <| r5 c 129 <| r5 c 130 <| r5 c 131 <| r5 c 132 <| r5 c 133 <| r5 c 134 <| r5 c 135 <| r5 c 136 <| r5 c 137 <| r5 c 138 <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 134 <| r4e c) <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 134 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 138 <| r4e c) <| p5 c (r4 c 139 <| r4e c) <| p5 c (r4 c 140 <| r4e c) <| p5 c (r4 c 134 <| r4e c) <| p5 c (r4 c 125 <| r4 c 139 <| r4 c 147 <| r4e c) <| p5 c (r4 c 125 <| r4 c 139 <| r4 c 145 <| r4e c) <| p5 c (r4 c 131 <| r4 c 146 <| r4e c) <| r5e c)

set_option maxHeartbeats 0 in
private theorem b154 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 154 (fcommon F2 (Nat.pow 2 154)) :=
  nd c (r5 c 117 <| r5 c 120 <| r5 c 122 <| r5 c 124 <| r5 c 126 <| r5 c 127 <| r5 c 128 <| r5 c 129 <| r5 c 130 <| r5 c 131 <| r5 c 132 <| r5 c 133 <| r5 c 134 <| r5 c 135 <| r5 c 136 <| r5 c 137 <| r5 c 138 <| r5 c 139 <| r5 c 140 <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 135 <| r4e c) <| p5 c (r4 c 137 <| r4e c) <| p5 c (r4 c 136 <| r4e c) <| p5 c (r4 c 138 <| r4e c) <| p5 c (r4 c 139 <| r4e c) <| p5 c (r4 c 143 <| r4e c) <| p5 c (r4 c 138 <| r4e c) <| p5 c (r4 c 127 <| r4 c 142 <| r4 c 147 <| r4e c) <| p5 c (r4 c 119 <| r4 c 133 <| r4 c 142 <| r4 c 147 <| r4e c) <| r5e c)

set_option maxHeartbeats 0 in
private theorem b155a {A : Finset ℕ} (c : Ctx A 157 cb) : Cov A 5 (fcommon F2 (Nat.pow 2 155)) 113 140 :=
  r5 c 114 <| r5 c 115 <| r5 c 116 <| r5 c 117 <| r5 c 118 <| r5 c 119 <| r5 c 120 <| r5 c 121 <| r5 c 122 <| r5 c 123 <| r5 c 124 <| r5 c 125 <| p5 c (r4 c 121 <| r4e c) <| p5 c (r4 c 122 <| r4e c) <| p5 c (r4 c 122 <| r4e c) <| p5 c (r4 c 122 <| r4e c) <| p5 c (r4 c 123 <| r4e c) <| p5 c (r4 c 124 <| r4e c) <| p5 c (r4 c 123 <| r4e c) <| p5 c (r4 c 121 <| r4e c) <| p5 c (r4 c 122 <| r4e c) <| p5 c (r4 c 123 <| r4e c) <| p5 c (r4 c 121 <| r4e c) <| p5 c (r4 c 120 <| r4 c 133 <| r4e c) <| p5 c (r4 c 121 <| r4e c) <| p5 c (r4 c 121 <| r4 c 134 <| r4e c) <| p5e c (r4 c 122 <| r4 c 134 <| r4e c)

set_option maxHeartbeats 0 in
private theorem b155b {A : Finset ℕ} (c : Ctx A 157 cb) : Cov A 5 (fcommon F2 (Nat.pow 2 155)) 140 155 :=
  p5 c (r4 c 123 <| r4 c 134 <| r4e c) <| p5 c (r4 c 124 <| r4 c 134 <| r4e c) <| p5 c (r4 c 124 <| r4 c 134 <| r4e c) <| p5 c (r4 c 125 <| r4 c 135 <| r4e c) <| p5 c (r4 c 123 <| r4 c 134 <| r4e c) <| p5 c (r4 c 123 <| r4 c 135 <| r4 c 142 <| r4e c) <| p5 c (r4 c 122 <| r4 c 136 <| r4 c 143 <| r4e c) <| p5 c (r4 c 122 <| r4 c 137 <| r4 c 143 <| r4e c) <| p5 c (r4 c 123 <| r4 c 138 <| r4 c 143 <| r4e c) <| p5 c (r4 c 123 <| r4 c 138 <| r4 c 143 <| r4e c) <| p5 c (r4 c 122 <| r4 c 136 <| r4 c 144 <| r4e c) <| p5 c (r4 c 129 <| r4 c 144 <| r4 c 148 <| r4e c) <| p5 c (r4 c 120 <| r4 c 135 <| r4 c 145 <| r4 c 149 <| r4e c) <| p5 c (r4 c 109 <| r4 c 118 <| r4 c 126 <| r4 c 132 <| r4 c 137 <| r4 c 141 <| r4 c 144 <| r4 c 148 <| r4 c 149 <| r4 c 150 <| p4 c (r3 c 144 <| r3e c) <| r4e c) <| r5e c

theorem s156 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 156)
    (hlo : ∃ x ∈ C, 150 ≤ x) (hhi : ∀ x ∈ C, x ≤ 155) :
    ∃ S ⊆ insert 157 (insert 156 C), ∃ T ⊆ insert 157 (insert 156 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 156 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  exact cj (cp (b150 c)) (cj (cp (b151 c)) (cj (cp (b152 c)) (cj (cp (b153 c)) (cj (cp (b154 c)) (cp (nd c (cj (b155a c) (b155b c)))))))) a (by omega) (by omega) hf hst

end N157

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx hall _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N157.s156 C hC hsub hx hall
