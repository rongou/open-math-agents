import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H3_R1_H3_R1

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
  | 1,1 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019802)
  | 1,2 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019803)
  | 1,3 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019804)
  | 1,4 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019805)
  | 1,5 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019806)
  | 1,6 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019807)
  | 1,7 => (1,2,1225,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019808)
  | 1,8 => (1,2,17,0x101a0)
  | 2,1 => (1,8,114,0x1010101010501000000000000008080808080818080000000002020202020202020803000000000000000000000000c040c0000000000010101010101010704000000408080808080808080828120202020202020202020202020d03)
  | 2,2 => (1,16,114,0x1010103010000000000000000004080808100800000000000000020202020205030000000000000000000000000000000000000000001010101010406040000000000000000404080808141400000000000000000002020303060000000000000000000000c100818000000000000000101010104050700000000000080808080808101c1c0000020202020202020202050a06000000000000000000000000c041c00000000000101010101010107070000004080404080808080808281a0200000202020202020202020d04)
  | 2,3 => (1,32,90,0x101020100000000000000008080808000000000000000202020300000000000000000000000000000000000000101020500000000000000808140c1400000000000002020303060000000000000000010041c00000000000101010404080000000040408080818182000000000000202030604090000000000000000c100828000000000001010406040a0000000000008080810102c000000020202020202060b00000000000000018240828000001010001010407070b00000000000080808141030000000000202030303050c00000000000000c0c100c34000000000001010405040d00000000004080814181430000000000002020306040d00000000000000c0c180c34000001010101040406070c808080808081010101c282a0202020202020202050a0b000000000000000000c042c000000010101010101060a400000008080808080828200001000102020202020805)
  | 2,4 => (1,58,97,0x202020600000000000000000002008380000000000000000041408200000000000000004040a061200000000000000020203030a00000000000000000204010500000000000000004101c0c2c0000000000000004040c061800000000000000020306030d000000000000000182040186800000000000004041018103800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000002040a141a0a1e0000000000020203080b05100000000000000002038501888000000000000001014200c48000000000000040a0a0c082400000000000000030307031300000000000000008183818a0000000000000001014240c500000000000000004040c062a00000000000002020609041500000000000002038406020a00000000000041014202c1454000000000404040a0a120c2c0000000202030303070b071600000000000181820384828b800000000040410101c20185c0000000204040a0c14180e2c0000000000020305080a051700000000000181830304028b8000000040410101818181c58000204040808080e181a122800020002020202050a0b091500000000000000000304010b000000000000004101c28105800000000000000040a0e062e00000000000003030306041700000000000181820202028b000000000000004040c14105c0000000000000404080c082e00000000000003020607041600000000000082020384028a000000000000008101420105400000000000404080a100a2a00000000020202050508061400000000018181828303830940404040c0c10141818242c3c0402000002040608080c14200000000000010202020405100000000000000000000180878000000000000000404040c34000000000000020202040814000000000101020202020606)
  | 2,5 => (7,89,113,0xa023c000000000000000000050708031e000000000000000001028385020f800000000000008080c1c282c187c000000000000080c10161a1a0c3c000000000000040507080d0d061f00000000000001028283068683100000000000000000c0c1c2c34148400000000000000060e141a1a0a42000000000000000404080b0d052200000000000000000103050682118000000000000000014202834108c0000000000000000080e10180848000000000000000305070a0d052400000000000002828405068683118000000000000000c1c2c3434149000000000000000060c12121a0a4a000000000000040407080a0d0625000000000000000102030505829300000000000000808141c20281898000000000006060c0c0e10100e4a0000000000010103040506060726000000000000010101820203831300000000000000008081434341494000000000000000e1a1a1a1a0a4600000000000000070d0d0d0d052400000000000000028486868682928000000000000000c182c34341498000000000000000a141a1a1a0a4c0000000000000005080a0d0d052700000000000000028283058682940000000000000000c1828343414a000000000000000040610141a0a5200000000000000000408090b042900000000000000020284048502940000000000000000008141c2810a4000000000000000000040a14065400000000000000000003090a032a0000000000000000000000840115800000000000000000000083408ac00000000000000000010141a065400000000000000000000070d022b0000000000000000000282850195800000000000000001820343410a80000000008080e10181a1a1a105000000000000405080b0d0d0d0729000000000000020284050686831500000000000080814242834341ca800000000000000080e1018160a56000000000000030507090a0d062b00000000008282840405858684150000000000c0c0c141818283420ac0000000006040608080e161a1056000000000101030609090b0d082a0000000081838384058686868494000000000080014142024343420a4000000000000060c10141a1a0c520000000002050608090a0b0d0828000001818303838484858606051340c14141c1c24282834343434348c0000060a0a0c1010141a1a1a1448000000000203050606090d0d0825000000000001818183040686839280000000000000000080c18201098000000000000000000000c10044c00000000000000000304080d0425000000000000000000018384819300000000000000000000c14200c9800000000000000000606080e084a0000000000000002030505050523000000000000000000000002009200000000000000000000010180890000000000000000000000006024c0000000000000000000000060121000000000000000182830484828f0000000000000000004141c24107c0000000000000000060a0c12083e000000000000000003050508041e000000000000800182038384038e000000000040808141414180c20680000000000000000060606060838000000000000000000000001011f)
  | 2,6 => (44,129,91,0xd0d0d0346000000000001a1a1a1a088e0000000003434343434152000000006868686868683248000a0d0d0d0d0d0d0d084900e10161a1a1a1a1a1a12954141824343434343434292d8284050686868686868525a0306080a0d0d0d0d0d0a4c0080c101616181a1a1a12990102024283434343434292c00028384868686868684260000005070d0d0d0d0d074d000000a0e1a1a1a1a1a0e9a0000000003434343434153800000003838686868683270000000070d0d0d0d0d064d0000000000e1a1a1a1a0a9c0000000003434343434153800000306868686868683a6d070d0d0d0d0d0d0d0d0a4b0001a1a1a1a1a1a1a1a10980000000343434343434193400000686868686868683a68000000000d0d0d0d0d054e0000000001a1a1a1a1a0a9c0000000343434343434193400000006868686868683270000000000d0d0d0d0d054e00000001a1a1a1a1a1a0c9a00000343434343434341d2c00000686868686868683a600006060d0d0d0d0d0d084c0000e0e101a1a1a1a1a10960002020283434343434212786868686868686868685230070d0d0d0d0d0d0d0d09470000c1a1a1a1a1a1a1a1090000141c343434343434212400000306868686868683a48000000000d0d0d0d0d054a0000000001a1a1a1a1a0a960000000003434343434152c0000000000068686868226000000000070d0d0d0d054c00000001a1a1a1a1a1a0c960000000003434343434153000000000000686868682268000000000d0d0d0d0d054d000000000000e1a1a1a089c0000000000018203434113800000000038686868682a680000000000060d0d0d044e000000000000c1a1a1a089c00000000c141434343419340000000283030686868325800000000000007070d034c000000000000000001a029a0000000000000003434093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d014d0000000000000001a1a04960000000000000003434093000000000000000000680a6000000000000006080d034b0000000000e1a1a1a1a0a9200034343434343434342118000306868686868686842380000060d0d0d0d0d0d0748000000c0c1a1a1a1a1a0e900000000003434343434152400000003040686868683248000006080d0d0d0d0d074800000080c101a1a1a1a0e920000c10142424343434212481010283848686868685240000305070a0b0d0d0d08480000000060a10141a1a0c9400000000000101c2020113000000000000001028301a700000000000000000030150)
  | 2,7 => (168,169,20,0xd01a0)
  | 3,1 => (1,16,153,0x404040c0400000000000000000000000000000204040604000000000000000000000000000303030304030000000000000000000000000081018181828200000000000000000000004080c101010101c10000000000000000000000406080808080a0e0a000000000000000000000303030303030507060000000000000000000000000000000203010300000000000000004040404040404040414281c000000000002020202020204040404040c180e0000000000000000000000030303030606060600000000000000000000000101818181818303c0404040404040404040404101010101010481c0000000000000000020808080808080808120c00000000020203030303030303030303030d04)
  | 3,2 => (1,32,153,0x40408040000000000000000000000000000000404040400000000000000000000000000000103030303000000000000000000000000000001818181820000000000000000000000000000c0c10101014000000000000000000000006060606080a0c0a0000000000000000000003030303030306070600000000000000000000000000000000030083800000000000000000000000000000404140c2000000000000000000000000000020404100810000000000000000000000000000002030703090000000000000000000000000000008202018500000000000000000000000000004101424102800000000000000000000000000020a0a0c08160000000000000000000000000205060609050b000000000000000000000002030303050503050000000000000000000040404141c1c1c1c202c000000000000000000000004040c0e0e100c180000000000000000000303030306060809080c00000000000000000000010181818183848386800000000000000000008080c1010101c242034000000000000000004080808080808101412180000000000000000030303030303030509090d00000000000000000000000000000202038186800000000000400000000000404041414203030000002000000000004040404040a0c12121e140000000000000000000000010203030606060b00000000000000000000000101818181818305c00000000000000000000040c0c1010101048280000000000000000000808080808080808101000000000020202030303030303030303030d05)
  | 3,3 => (1,62,98,0x3010300000000000000000080c0810000000000000000304040305000000000000000040c100c1800000000000000020306030600000000000000000001c041c000000000000000001070208000000000000000000814082400000000000000000203020a000000000000000001028082800000000000000000409020b000000000000000001418083000000000000000000407020d000000000000000181c300c3400000000000001050809040e000000000000000081c240c3c0000000000000307080c040f00000000000000c102024104000000000000303090a0d051000000000c1418282c383c1c3c00000000040509090b0c061000000000010181828283418440000000004050707070d061200000000810101c20303c1c480000000302060608090f071300000000c0c0c0c1c24341c500000000303040407090f071400000000c0c0c101010281c540003020100020303090d0915000000000000018283048105000000000000104070a10051500000000000080814182c14580000000000020303090e05160000000000000000c1c2c0c5c000000000000000409090317000000000000014143044105800000000000000050a0e03170000000000000181c2c30105c00000000040808090e11061600010181c2430383c4c4c24500000030407080b0c1010081500000000c1824202434341c580000040404070a0a0a0a08160000000080c102428282c1c5c00000002020609090b0c0717000001818181828283034205800000001060607070a0d0717000000810101c1c1c2c34205c00020204050608080b0d091600c0c0c1c1c202020303828500003040404060707090c091500410101010101018202c2857020202030303030606080b140000000000810101c2028184800010104030408090c0c090f000000000000810182020144000000000000102030506051000000000000000c0c0c0c103c00000000030304040404060d0000010080c0c10101010202a000000010203030302020b08)
  | 3,4 => (10,101,122,0x501160000000000000000000142c344010540000000000000000050b0d0e1005160000000000000000c1c242c3044185c000000000000000506090a0d12061800000000000000c14181c1c30441c64000000000000040406080c0f150719000000000000000101020243c54186800000000000000000306080c12051b0000000000000000c0c1018243c187000000000000000030304040a15061c0000000000000000000080c204410740000000000000000000000050f021e0000000000000000000001430480c7800000000000000000002050b0f041f000000000000000000008203038107c000000000000000007090c1419051e00000000000000000001c245060107c00000000000000000004050e140420000000000000000000000042c4c0c84000000000000000000000911170321000000000000000000000003850088800000000000000000000000a10022300000000000000000000000383c088c00000000000000000000000009012400000000000000000000000244408900000000000000000000711161b0423000000000000000000028344c641090000000000000000000000c121603250000000000000000000343c505410940000000000000000000a0e11120426000000000000000001c2c3c4458149800000000000000000c1014171c052500000000000000020243c445860189800000000000007090c10121618072600000000000142c3440505064642094000005090b0d1111171a1b1f1f0b230000000182c2c3c445464646c7c289000000000060a0c121316181a1a0925000000000001c2c3c405050585c20980000000005090a0e0e13131516092600000000000182830343c4c4c5c209c00000000000007090b0d111116072800000000000001c242c344858601ca000000000000003080b0e121316072900000000000001c2c3440444c5c1ca400000000080b0d0e0e1115171c092800000000014242c30343850586c24a4000000000508090a0b0c111619092a000000004141c2024283c50586c28a800000000010507090b0e101116092b0000000000814202c2c3840505c24ac00000404060a0a0b0d1013161b0b2a000000018181c1c242c303c405428ac0002040407070709090c0c0c120c2b008081014141c1c2424243c505834aa020305050506080a0d1316181f0e28000040008141414242844505c6c30a40000000001020305080a111316092a00000000000040c0c242c304c6c20a800000000000000000608090e16052b0000000000000000c181c2c2c4418ac000000000000040508090b1116072a00000000000000008141c18304418ac00000000000000000003080e11042b0000000000000000014202c404414a80000000000000000060c0e1618052800000000000000000001824404c10a4000000000000000000060c1215042900000000000000010243838445418a00000000000000a0b1012141816072600000002434384440585c687c7c288c000000060a0b0b0f1316161a1a0a24000000000001824383c404c50582094000000000006090c0e0f1214140825000000000000018242c383c48441c9800000000000006090b0b0b0f10072600000000000181c1c243434343420940000000000000406060a0d0d0e072600000000000001014181824383c1c980000000000000003090c0d0e0f0625000000000002428242834343c44208c0000000000010306090a0a0d0f082400000000000000c181c242830441c900000000000030406080a0b0e10082300000000810182024242c303c3c2884020404060606090a0b0c0b0d0a0d1e000080c0c10141c1c242c242818307c000000000001020406070807060821000000000000000040810101810188c000000000000000000000002030226)
  | 3,5 => (57,149,116,0x1f1f1f0341000000000000000001f1f1f1f0442000000000000000191f1f1f1f054300000000000001516191f1f1f064400000000012121517191f1f1f084400000000d10111215161f1f1f0945000000b0d0d0e101315181f1f0a46005090a0c0d0e1114161f1f1f0c4600005070a0b0c101314171f1f0b47000000709090d111214161f1f0a4700607080b0f101213151f1f1f0c460000000070c0e0e0f12151f1f0947000000000080b0d0d0e0f131f0848000000000080a0b0d0d10161f08480000000000009090a0b0e131f0749000000000000809090b10141f07490000000050507090b0f151f1f09480000000000405080a0e141f1f08490000000000305060b11141f1f084900000000203070e12131f1f1f094800000050b0e121f1f1f1f1f1f0a460000000090c0e121f1f1f1f1f09470000000080a0b0f13141f1f1f094800000000007080d0f111f1f1f0849000000000000a0c0f121f1f1f074900000000000080a0c111f1f1f074a0000000000407090a0e0f1f1f084b0000000000008090b0c111f1f074b000000000000007090a0d131f064c00000000000000008080d131f054c000000000000000000f1f1f1f044b000000000000000000c111f1f044c00000000000000000000f1f1f034d000000000000000000d101f1f044d000000000000000000000001f014e000000000000000000000001f014e0000000000000000000001f1f024d0000000000000000000000010014e0000000000000000000000010014e0000000000000000000001f1f024d000000000000000001f1f1f1f044b00000000000000000001f1f1f034c00000000000000000001f1f1f034d000000000000000001f1f1f1f044d000000000000000000000001f014e0000000000000000000001f1f024e0000000000000000000001f1f024d000000000000000001f1f1f1f044e00000000000000000001f1f1f034e0000000000000001f1f1f1f1f054d0000000000000001f1f1f1f1f054b0000000000000001f1f1f1f1f054c00000000000001f1f1f1f1f1f064c000000000001f1f1f1f1f1f1f074b00000001f1f1f1f1f1f1f1f1f0949f1f1f1f1f1f1f1f1f1f1f1f1f0d4600f1f1f1f1f1f1f1f1f1f1f1f0c47000001f1f1f1f1f1f1f1f1f1f0a4800000001f1f1f1f1f1f1f1f1f094900000001f1f1f1f1f1f1f1f1f09490000000000f121f1f1f1f1f1f084a00000000000101f1f1f1f1f1f074b0000000000e131f1f1f1f1f1f084b00000000000101f1f1f1f1f1f074c0000000000c1217171f1f1f1f084c00000000c121516181f1f1f1f094b0000000000e131416171f1f1f084c0000000000010111516181b1f074d000000000000e1315171f1f1f074d000000000000d1013151f1f1f074e000000000000e101217181f1f074e00000000b0c101415171f1f1f094d000000000000d1113161f1f1f074e000000000000d11141a1f1f1f074e00000000c0d11181c1d1f1f1f094d0000b0e14191a1c1f1f1f1f1f0b4b000000b1115171a1b1f1f1f1f0a4c000000a101416181a1a1f1f1f0a4d000000b0f141616171f1f1f1f0a4d00000000c11141516161f1f1f094e00000090f12121415171f1f1f0a4e0000c1011121214171f1f1f1f0b4d000000a0d10111113181f1f1f0a4e000000a0c0d0f10141718191f0a4e000090b0d0e121616181f1f1f0b4d000080b0c0f131415181a1f1f0b4d0000000090b0e11121315161a094f000000000070a0c0f1112121408510000000000000090a0d0e0f12065300000000000000006080a0d0d0555000000000000000000006090a035700000000000000000000000060159)
  | 3,6 => (203,204,21,0x1f01a0)
  | 4,1 => (1,32,218,0x101020100000000000000000000000000000000000000000000000080808080000000000000000000000000000000000000000000103030304030000000000000000000000000000000000000000000101010101010000000000000000000000000000000000000000000030404040405000000000000000000000000000000000000000001010141414141400000000000000000000000000000000000000040505050606060600000000000000000000000000000000000001414141418181c1c1c0000000000000000000000000000000000050506060607070708080000000000000000000000000000000141818181c1c1c1c2020282000000000000000000000000000000000040404060606060809090900000000000000000000000000000000000001018181c1c1c241c280000000000000000000000000000000000000407070708080a070a000000000000000000000000000000000000000101818202424182c00000000000000000000000000000000000303030407090a0a080b0000000000000000000000000000000000000001420282828281828000000000000000000000000000000000101010106090a0b0b090b00000000000000000000000000000000000080808081c282c2c203000000000000000000000000000000202020303030307090a0c0b0c00000000000000000000000000000000004081010101020202c24340000000000000000000000000000000003030304040404090c090d00000000000000000000000000000040c0c0c101414142430302c3000000000000000000000000000000002040404050506060a0a0a0d00000000000000000000000000000000c14141818181818182c283400000000000000000000000000030404050706070707070b0b0c0c000000000000000000004080c14141c1c1c1c1c1c1c1c282828402800000000000000000001030406060606050505050606060606100b00000000000000000041014181c1c1414141414141414181c1c442c00000000000101010306070605040405050402040407070707140a000000004040c1814100c040010100804080c141014181818185822020404040301000000000000000002020404030404040404041a05)
  | 4,2 => (1,62,169,0x201030000000000000000000000000000000000018181020000000000000000000000000000000000c0c100c140000000000000000000000000000000808080a080c000000000000000000000000000002040405060506000000000000000000000000000000020283038203800000000000000000000000000000010181c2010200000000000000000000000000000000a0c0e10081200000000000000000000000000000004060609040a0000000000000000000000000000028203848502850000000000000000000000000000014141c202c142c0000000000000000000000000000000a0c121608180000000000000000000000000000000304080a040d0000000000000000000000000000000003858681868000000000000000000000000000000001828300c380000000000000000000000000000000404101a081e00000000000000000000000000000003080d0e040f0000000000000000000000000000000182058682080000000000000000000000000000c0c142834381840000000000000000000000000080c0c181e1e1e0e1e0000000000000000000000000304070a0d0d10071000000000000000000000000001020383858788038880000000000000000000000000014181c28343c1848000000000000000000000000080e0e10161a240e2400000000000000000000000000070707090911061300000000000000000000000000030303838507030a000000000000000000000000008182028282c4c1c50000000000000000000000000080e10161618200e2a0000000000000000000002030607090c0c0d13091500000000000000018082030385060606888a0a060a0000000000000000010181c2c2c2c34343448482c540000000000000004040e14161618161a1a1c1c182c0000000000000303030709090b0b0b0c0d0f140d1600000000000002018182030384858606068788068b800000000000000081010102024202c34344050305c0000000000060808080a0e1012141a1c20262a1c2c00000000000404030303060606070a0c0f0f110e1700000000028181818181810182838505870809878b80000100c0c0804080c10101c1c28343c3c5050445800040004020006080e0e1212121c2020282828242800000000000000000005050506090d0e0f10100a1500000000000000000000000202038506068808840b00000000000000000000004041c1c30343040482458000000000000000000000000080e1218181e240e2e000000000000000000000000040809090c0f12071700000000000000000000000203840506070809840b0000000000000000000000000141c242c383c481c5c0000000000000000000000000e0e1212141c220e2e000000000000000000000303070709090a0e12091600000000000000008102020383840505878909060a000000000000000000004001010101c242c4040285400000000000000000000000606080a1214181c102a0000000000000000000304050505060a0a0a0e0a1400000000000001818282028303030305858707068900000000c0c0c1414181c1c1c1c20242c383838403c000000020406080a0c0a0a0e0e0e0c0c1212122020000000010304040503040404040304050505061010000000820180000202000000000001028303038887c0400000004040000000000000810101c1c1c1c503400000000000000000202000604060a0c0c0c0c1614000000000000000000020003030303040404040a06)
  | 4,3 => (6,92,163,0x8808e0000000000000000000000000000000111218031c000000000000000000000000000001e20262e083a0000000000000000000000000003438404c541478000000000000000000000004860709098a8d838f00000000000000000000007080b0d11121419081f000000000000000000e0e0e12121e24262a36143e0000000000000181818182438484c546c747830780000000000000003030305058808090b8c8e058f80000000000000000070708090e10121516180a20000000000000000000c0c10101620222a2a3214420000000000000000000001c2838384854647820840000000000000000000004040486880a0b8d84110000000000000000000000008090b0c12171807230000000000000000000000e0e10182228323e10460000000000000000000000000203438445c6818900000000000000000000000000506078a0d0e8312000000000000000000000090a0c1114181e2208230000000000000000000000e101416222e343a10480000000000000000000000000242428505c7418940000000000000000000000000404888b8d8f8312800000000000000000000000000000a14161b042600000000000000000000000000014222434400a4c000000000000000000000001c2830506c7c881c940000000000000000000000000404888b8e8f03130000000000000000000000000080c14161c20062600000000000000000000000162224323840400e4a000000000000000002c40404c68687888888c288c0000000000000000020488090a0b0e0f0f0f85120000000000000000000070a101113171b1b1f092500000000000000000000a10182024282e363e124c0000000000000000000002c40404c5c6c7888209800000000000000000000050607088b8c0d91041380000000000000000000000090a101417181b072800000000000000000000000001a22282e30440c500000000000000000000000000242c44505c6c18a40000000000000000000000000485888b8d8e031480000000000000000000006080d17181a1c250828000000000000000000000000016282c3036480c520000000000000000000000000204448585c6418a80000000000000000000000000586098a8b1103150000000000000000000000000080a0c111317062b00000000000000000000000000c1418202e300c56000000000000000000000001c2430505c68901ca80000000000000000000000028305888a0b0d039580000000000000000000000060b0c1113181f072b000000000000000000006101c1c2028303c48125400000000000000c303c3840505c60788c989830a00000000000000485060687880a0b0d8f9212061480000000000000809090d0e111112181d1e200c2a00000000000040e0e181c2220242c32343a3e1a54000000000001c1c2830303840484c5c5c686c34ac0000000000020404860808888989898b0b8c069580000000606060c100f0f1111121313141d220f2a000000000120c121a1c1a1c20222224262c3a1c560000000001014242c282c30343848444c545c38ac0000000284840404040506068788890a8e910795005070606050507080a0c0f1112151c1e2123122800e080806040606060e141a1a22222a2c363c24530000000000004000c1c2c30343844545864704ca4000000000000020000048687088a8a8b0f10061400000000000000000000e0e1115161c1b2120092600000000000000000222a2a2a363a3c3e4442144600000000000000000383838445464607474742890000000000000000000000587088a8a8c0c8c8412800000000000000000000000c0e0f1215151607250000000000000000000000000121a20242a2c0c4c00000000000000000000000003030384850541898000000000000000000000004860888898a8c83928000000000000000000000000080d10111519062600000000000000000000000000c141a222a320c4c00000000000000000000000002c383c4c546418940000000000000000000004858708888a8a8c84118000000000000000000000009090d0e0f151707240000000000000000000000000121416222a2e0c4800000000000000000000000242c38383844541c8c00000000000000000004848485870707090b8490800000000000000000909090b0e0e0d1517180a1e00000000000000000000000121210121c2a2a0e3e00000000000000000000004101c1830304044207c000000000000000000000202838406068808840f0000000000000000003040509090a0d0d0d0d0a1c0000000000006080a080a0c121212141a1c121a340000000000000000c0c0c1014141818142c242c70000000000000000000000000010181828202830f80000000000000000000000000000030300030420)
  | 4,4 => (44,131,125,0xc8ec0924000000000000000005a606476760a90000000000262a3031333b3b3b3b094600000001212931617171a1d9d9d85238000007c888c98a4a8a8c0ececec2d2000036383e40484c4e525a5e5e7618937181a1c1c212425262a2d2e303b0e49a0b0c0c8d0f921293141516171787254448585c606c80848c98a0a8acb4392c0262a2c2e363a404648505254561a96000111317171b1c2022242729290c4c006080a8a8b8d0e10119414151786a630444c5060687484949ca0b4ecec392c00022242c2e323a424a4c525c76189800000101315171a1c2223272a2f0b4d000000009098b8d8f911293159805268000000000004c586c7c80949cb0213800000000000002e383a444c525e0e9c0000000000014191d21272b3b3b084d00000000000000a8b8e9113951d83a7000000000000000060748898a4b019380000000000000003c464c4e76760c9a000000000001b202327293b3b3b084b000000000000b0d8f1112941d9d842600000000000000006474808ca0ec1934000000000000000303a3e464e520c9a00000000000000000171a1f2325054e0000000000000000a0b8e10111d832700000000000000546474808cecec1d340000000000000242a3238424c760e9c00000000000000015161b222326064e0000000000000000a8d8f111d9d83268000000000005868788c98ececec212c00000000000002a3642464e76760e980000000000000141b1e21253b3b074c000000000000b0d0e9012941d9d8425800000005868708c949cecececec2926430343c46484e507676767676761c8c015151a1f222424292b3b3b3b3b0d47009090a8e0f10101313949d9d9d86a400004848646c7474888c98b0b4b4312400022282e34383c4242505056561892000101215181b1e1f222627292c0c4a0000007898b0c0d8f101192941605a580003c485054647074808c98a4ac312c0002020262634343a3e42484e5418980000e0e0f1518191e1e202229290c4c00000090a0a8d8d8e8f9314949d85a58000000040485c5c6470849898ec29300000000000026282e303a424652109a00000000000001416181f21253b074d000000000000000098b0d8f10928327000000000000000000586874809c1538000000000000000283034404c760c9a0000000000000000015181d2125054e00000000000000000000c8e901302270000000000000000546064809498193400000000000002a343e444c52760e96000000000000000181b1e22263b064c000000000000000000c8d8f921382a680000000000000005860708490ec1934000000000000000242830383c460c9c0000000000000000013181b1e22054e000000000000000098b0c8e901283268000000000000000004850606c8015380000000000000000000282a303a089c0000000000000000f1215191e23064d0000000000000088a0c8f12131d83a5800000000000000040506878889c1930000000000000018242a323c3e480e98000000000000f14161b1c202528084b0000005880a8b0c8e101214149d85a4b0445060647c849098a0acececec391801a242a2c343c44484a525476761a8e0000e1314161a1e212327282a2f0c480060889898c0d8f90921313159786a400004848505c646c7c809090a0a831240202224262e30363c40484a4c501a92e10111315181a1b20232425292a0e486068788898a8b0b8e10911192938724802c34384454585c687c7c848c9035280000018181c24282a2e36383e401698000000000000b1111121518191c084e0000000000000038686878a8b0b83a800000000000000000020282c4454154800000000000000000000012161c06a80000000000000000000000000090156)
  | 4,5 => (174,175,22,0x3b01a0)
  | 5,1 => (1,60,227,0x140414000000000000000000000000000000000000000000000000020281030000000000000000000000000000000000000000000010505060605060000000000000000000000000000000000000000000040c0e0e0e0a0e0000000000000000000000000000000000000000004141c18202018200000000000000000000000000000000000000000000282830404828480000000000000000000000000000000000000000000105090909050a000000000000000000000000000000000000000000c10121414140c1400000000000000000000000000000000000000000182024282c2c182c0000000000000000000000000000000000000000000404850585828600000000000000000000000000000000000000000000009090b0b040d00000000000000000000000000000000000000000000c0e14181a0a1a0000000000000000000000000000000000000000000181c202c30143800000000000000000000000000000000000000000000038385070207800000000000000000000000000000000000000000008080b0c0f050f000000000000000000000000000000000000000000e101216181c0c200000000000000000000000000000000000000000024303034383c184000000000000000000000000000000000000404858606068787878487800000000000000000000000000000000000908090a0c0e0e0f10091000000000000000000000000000000000000000010141a1c1c1e200e2200000000000000000000000000000000000000000282c34343840184800000000000000000000000000000000000000048586068707890389000000000000000000000000000000000000000000a0b0b0d0f130613000000000000000000000000000000000000000000014141a1c220a28000000000000000000000000000000000000000002c303838404818500000000000000000000000000000000000000385860606878809040a80000000000000000000000000000000407090b0c0c0e0d0f13130b15000000000000000000000000000000a10161618181c22242828281828000000000000000000000000000000418202c3430404048505454305400000000000000000000000000010101038485878808888a0a8a868b000000000000000000000020202030303090d0e0f101212141416101600000000000000000000000060606060808141a1a1e242424242a1e2e000000000000000000000000000141014142428384044484c4c54345c0000000000000000000001818182020282858788080989898b0b080b00000000000000000000000000004040606060b0c0e100f1113130d170000000000000000000000000020c0c0e0a0e18161a1e202226261c2e00000000000000000000018141418201c202c3430383c484c4c544058000000000000000101838202830304040606868708890a0a0a0a098a000000000000000000304030303050607090b0b0d0e111212141512150000000000000000008060804040604080c0e16161a1e2222242a242c000000000000000000c0c080c08040c1818181c2c34383c404c5048580000000000000000000000010080010381838304060607078889078b800000000000000000000000000000000020407080a0d0e0f11140a17000000000000000000000000000000204080c1012141420242628182c0000000000000000000000000000000040418181c20282c3c44482c5c0000000000000000000000000000000081830304850585878789058b800000000000000000000000000000304050309070b0b0c1011150c16000000000000000000000000606000006140e16141a24242828281e2800000000000000000000000000000000004101c20343430383c4428540000000000000000000000000000000001028304048505860609050a800000000000000000000000000000102060608090a0b0d0d12120c14000000000000000000000000004060a101214181a1a1a1a2222221c24000000000000000000408141820242c2c303030303030383c3c3c483c00000000000000000001020383848485050505050504850505050888000000000000000000106060708090a0b0b0a090909090909090912100000000000000060a0a0c0e0e1416140e0e0e0e0e0e0e0e101012281e00000000000000c0c1c1c201c181414100c101018181c20242428503400000001820383820201800000000081010282838383838383840b85404000002000000000000000000000101030403040504050505051b06)
  | 5,2 => (3,91,203,0x3202380000000000000000000000000000000000000000000545c08740000000000000000000000000000000000000000098b0d818f00000000000000000000000000000000000001314161a1b051e000000000000000000000000000000000002022242e34360c3e0000000000000000000000000000000202c3c4854606c74207c00000000000000000000000000038507070b0d0e0f0f0f050f000000000000000000000000006090a0b0b151a1b1d1e1e0b1f00000000000000000000000000012101618223034383c3e14400000000000000000000000000001c20303434506868747828840000000000000000000000000385850606090b0b8c0d8e85908000000000000000000000000080909090a0d151618181e0b220000000000000000000000000001010101218242a2c303c144600000000000000000000000000020282428344850587880288c0000000000000000000000000004848485060789098b8f051200000000000000000000000000000090a0b0c101115181e09240000000000000000000000000001614141a1a28323c404414460000000000000000000000000002828282c30445458707c2890000000000000000000000000000005050586070a8a8c8f049280000000000000000000000000000000b0b0c11151a1c1e082500000000000000000000000000000000018161e262e32380e4c0000000000000000000000000000000002c3048505864741c980000000000000000000000000000000687890a8b8d0e8f841280000000000000000000000000000000b0c0e1016191b1d082600000000000000000000000000000001818202e30343c3c104c0000000000000000000000000000034444c647474787884249400000000000000000000000707898c0d0d8e8e8f1111118611800000000000000000000000b0e101417181a1d202020220c2400000000000000000000000001818242628343a3c3c3e44164a000000000000000000000000000303c4844646c747478882898000000000000000000000000000507088b8c8d8e0f101105130000000000000000000000000000d1111121719191c1e200a270000000000000000000000000001e1a221e282e2e2e2e3c1450000000000000000000000001c3834403c3c40485454687830a00000000000000000000000000384048706070908898c0f059480000000000000000000000000506080a0c0e0f11141e200b2900000000000000000000000000a1016181a24282c3c404a16500000000000000000000000000001820282c384c5064788828a4000000000000000000000000000203838485868a8a8f100515000000000000000000000000000030306080d1316151e200a2a0000000000000000000000000000000040a161a1e32363c105600000000000000000000000000000000810344c48646c7c20ac0000000000000000000000000000030608080a8c8f10110495000000000000000000000000000000d0a0c0e1518191d1f092b0000000000000000000000000000000142228282e32364210560000000000000000000000000001c24344050606878849028a800000000000000000000000705878a8b8d0d90109293940614000000000000000000000000011141517171a1e1e2223240b2900000000000000000000000001e262a2a2e32383a3e3e4016540000000000000000000000034444c5458646c74787c849c30a800000000000000000000040507890a0b8c8c8d8e1010910695800000000000000000000000a0f151515191a1d1f1f22260c2b0000000000000000010141c22242832363a3a3c40444a4c1e5400000000000000000203838403c5068686c7078787c84843cac000000000000000606060707888a8d0d0d0f0e0f0f101188158000000000b0b0b0d0d0d10101515171a1b1c1c1d1e2022132a00e101218181618161a2020282a2c3636363a3a3c40444c2e510101c1c241c2828303034383c3c44586064646c7474788460a40000030303848585860586868708898b8c0c8c8c8e8e908a94800000007090608090c0c0d0e0e1215151718191a1d1f1f142800a0a0e060a101210161a1c222a2a2c2e303434343e3e462e4c000101824282c283844484c585860646468687880848c88588c000082018002850507070808890a8b0b0c0c0d0f0e8e8e8b12000000000000000090a0a0b0e0e111213161619191a1b1b102500000000000000000001616161c202022262a30343034341c4a00000000000000000000000282c2c2c34404854606060643098000000000000000000000000058606068708898a8b0c0c8593000000000000000000000090b0b0d0d0e0e10121516191c0d2500000000000000000000000000816161416181a242a2e32164c0000000000000000000000000081018202c3440444c5c5c2c9800000000000000000000000001840485058707888a8c8d85928000000000000000000000406070a0c0d0e1112191818190d2300000000000000000000004040a0e12181a1c1c2a2a2a2e1a480000000000000000000000000000c242c2c304448545858289000000000000000000000000003048484870708890a8b0b059180000000000000000000006060707090e0e11121316161b0d210000000000000000000000e0e0e1c1c20222a32323634381a3c0000000000000000000000000142020283844484c5858642c7c0000000000000000000000000000040484870808078889848f800000000000000000000000000070809090b0d0e0e10160a1e00000000000000000000000080c10121216161822222e2c183800000000000000000001018202428282c3040444458584c38640000000000000000018284048505058606068888080808078c00000000000000000000102050608090a0a0b0c0c0b0a0a0e1a000000000000000000000000004080e0e1012121212120e1638000000000000000000000000000000418181c2024242014247800000000000000000000000000000000018282820383820390000000000000000000000000000000000000000000000030123)
  | 5,3 => (40,129,118,0x4244440346000000000000000000f0fd0104111c0000000000000003a3b3d3d3d054800000000000000d4e4e8f0f4f419240000000002c3137393a3c3c41084900000000acb0b0cce0e0ececf82528000002829292b2f353637393c0a4b0088989ca0a8b0c4ccd0dce4f8312de20222628282b2e30323436390d4c707c949c9ca8b0b8c0c4d0dcec353212326282a2a2f2f3334363b3e0d4b007480a0a4a4acb4c0d0d0d8e831300181b2629292a2b2e333335380c4d00008894949ca8a8bcc8c8d4e42d340000020232427282a303033350a4e00006c788890989cacb8c4d0d42d3801a1f222224272b2e313237390c4d00606c7484848c98acbcc4d0d83139617191b1f2222262b2e3034360d4e00007078808894a8b0bcc4d8e02d340001f2225282b2c31353739390b4b00000000848c989cb8d0d0dcdc25300000000002023242a30313535084d00000000787c8098b4b8c4d0d8253400000000000001f262a2e3434064e000000000000000094a8bcc8d415380000000000000262b2f313536064d000000000000008094a8b4c4c81938000000000000000252b2f3034054e000000000000009cb0b4c4d4d8193400000002328282c313236393a094b0000000000888ca4acb8c8dce02130000000020202327292f34353a094c00007878849498acc8c8d4e8e82d2c0001f23262c2f3338383b3b3b0b4988a0a8c0d4d4d8d8e0ecececec3518023272b3233343436363639390c47007c90a0b8c0c4ccd4d4d4dcdc31200000023292b2c3133333435350a4900000094a0a8b4c4c8ccd0d0d8292400000222628292d30323232350a4a000000008c9ca4a4acc0c0c0d0252c0000020242628292b2e2e33340a4b000000788490949ca8b0b0c8d02930000000021212528292a2d3131094c00000078809898a0acb4b8c4d0292c000001e1f242427292a2c2e320a4c00000000788888889ca4a4acbc2534000001d2020202225292a2c300a4d0000007078787c808494a0a8b42938000001d1d1e1f1f212627292f0a4e006c6c7474747c848890a8b8cc3134019191c1c1c1e1e1f20272b2f0c4e5c5c5c5c687070747488a0a8c035380001717171a1a1f23262c2f330b4d000060607480809cb0b4c4d0d02d2c0000000181d1e23292b2f3232094c0000000000686c80909ca4bcc02134000000018191c2021262a2a2f094d000000000000007074849498ac19380000000000000001e2223272d054e00000000000000808494a0b4c8193400000000000001c1d2123272c064e000000000000000074808ca0b4153800000000000001e1e24282c33064d000000007078849094b0c8ccd0252c0000000001d1d2122282e2f32084c000000006c6c787890acb0bcc4253000019191b1d2126272a2d30330b4b00006870848c98a0b4c0c8d0d82d25c1e2224272c30303337393b3c0d46007078848c9cb0bcc4c4d4dce8311c0191b202124272b2e303033380c480000747884909cacb0b8c0d0dc2d20000001d1f2222282a2b2e2f320a490000647480808ca0a0acb4b4c02d2401a1d1f1f24272829292c373a0c48006070787888949ca4a4a8c8d431254171c1e1f232328282a2c2f310d495c6c7884889098a0acacb4ccd8352191c1e202224272a2a2c3032340d480050646c787c8498a0a8acb0c031280000016191b1c1d232729292a0a4c00000000505c5c68687c98989c253800000000011161618191b212608500000000000000054545860647419480000000000000001515151718055400000000000000000044484c58115800000000000000000000e0e100358)
  | 5,4 => (168,169,23,0x5201a0)
  | 6,1 => (4,94,237,0x3402340000000000000000000000000000000000000000000000000001a1b021b00000000000000000000000000000000000000000000000000d8d8d818e0000000000000000000000000000000000000000000000686c6c70701470000000000000000000000000000000000000000000034343434383a0c3a000000000000000000000000000000000000000001b1b1b1b1b1b1d071e00000000000000000000000000000000000000c8d8e0e0e0e0e0e0f048f00000000000000000000000000000000000064686870707070747474287c00000000000000000000000000000002a303436363a3a3a3a3c3c3c183e0000000000000000000000000161616191b1c1c1d1d1e1e1e1e1e1e0f1e00000000000000000000000000b0b8b8b8d0e0e0e0e0f0f8f8f8f8f878f800000000000000000000000005c5c6060606c747474747c808080803c8000000000000000000000000002e3030323232383a3a3c3c404040401e4200000000000000000000000001819191a1a1a1c1c1e1f1f212121210f2100000000000000000000000000b8c8d0d0d0d0d0d0e8f90101090910791000000000000000000000000000060686c6c6c6c6c6c788080808088388c00000000000000000000000003232363838383838383e42424242461e460000000000000000000000000191a1a1c1c1c1c1d1d1d20212122220f24000000000000000000000000000000d8e8e8e8e8f0f0f101011119186920000000000000000000000000000007474787878787878848c8c8c8c348c0000000000000000000000000000000383c3e3e3e3e3e3e44484848184800000000000000000000000000000001d1d1f2020202020202324240c250000000000000000000000000000000000f1010101010909091919285928000000000000000000000000000000000007c8484848484848484902898000000000000000000000000000000000404042424444444444444a164c00000000000000000000000000000002020202223232323232325250c250000000000000000000000000000000109090909191919191919191861300000000000000000000000000000080848488889090909090909090349800000000000000000000000000000404446464848484848484848481a4a00000000000000000000000002123232323232323232323232323230f2300000000000000000000000000f911212121212121212121212121207920000000000000000000000000030808c9090949494949494949494943c94000000000000000000000000016424246464a4a4a4a4a4a4a4a4a4a1e4c00000000000000000000000000b0b0d0e151c1d1d262626262626260f26000000000000000000000000006060607078c8d8e8f0f0f13131313879380000000000000000000000000003030343c546068747c7c7c94949c38a0000000000000000000000000016161a1a1e282c363c3c3e3e3e4c4e1e5000000000000000000000000000c0c0c0c0e0e10181c1c1e1e1e27250f2900000000000000000000000000000058686878a0c8c8e0e0e10911386948000000000000000000000000000002c2c385454646868808894a0a034a000000000000000000000000000000001818181e2a2e2e3c44444c4c185200000000000000000000000000000000a0a0c0c0f13131c222323230c2a00000000000000000000000000000000005868808080c901191921405950000000000000000000000000000000000002c38383854748888909428ac0000000000000000000000000000000001818181c1e324046464a50165600000000000000000000000000000000c0c0d0f181c21212527272a0c2a0000000000000000000000000000000058586870a0c8f10931313140615800000000000000000000000000000303038383c647c888c989c9ca034ac000000000000000000000000000001a1e1e344042464c4e4e5052521a5400000000000000000000000000f101b1f1f212325272828282828280f280000000000000000000000000080f108e1110911112139494949494879480000000000000000000000000586c7c84848c8c8c8c9ca0a4a4a4a43ca800000000000000000000020202e383e3e44484848484e4e505050542254000000000000000000011111111181c1c2023242424242426262629122b0000000000000000000090908888c0c0e9091919191919191919395091580000000000000000000484848486478848488909090909090a0a8a848a800000000000000000002626262626343c3c4446484848484a4a50502456000000000000000000011111313141a1a1f22222323232525252529122b0000000000000000000090a0a0a0a0d8f8f909090921293131314948915000000000000000050545454546c6c78787888949898989898a0a0a050a00000000000000002a28282a2a2a2a3434343e464a4a4a4a4a4a4a4a28520000000000000141414141414141414141b202323242625262626261529000000000000a0a0a8a89800a8a8a8a8e10101212121293131313130b140000004c4c50000000000000585870707488888c9494949494949494649a80000000000000000002c2c3a3e4246464646464646464646464646384600000000000000000000017171b1d202020222424242424242424241124000000000000000000000000b8b8b0e0e0e10111192121212121212081280000000000000000000000000505858586c8484888c8c8c8c8c8c943c94000000000000000000000000000041a262e363a40404042424242481c4c00000000000000000000000000000001715171c1c1c1e1e1e1717230c2600000000000000000000000000000000a0a0b0b0d09080b8b91121206128000000000000000000000000000000048485050203030445c5c5c883098000000000000000000000000000000002240a0e12121a1a1a1a1e2a184c000000000000000000000000000010102050708080808080c0e0e0e0e25000000000000000000000808081028303030303030304040708889109118000000000000000000000000808080808080c1010101014203c3c4840900000000000000000000000202020202020202020406060a1212182422480000000000000000000000000000000000000000203050608090c100823000000000000000000000000000000000000182020202830687888905108000000000000000000000000000000404080c0c1c3840404858585c34780000000000000000000000000000000000000040610141e2226262e123e0000000000000000000000000000000000000030406090f11121417091f00000000000000000000000000000000000008182878809090a0a0a050f0000000000000000000000000000000404102440444c48484848484c34700000000000000000000000000020202040a222224222626242626221e3800000000000000000000000000000000202020b0b12110d091012120c1e0000000000000000000000000000000000080818383860382028506059000000000000000000000000000000000000000000810102008080818208800000000000000000000000000000000000000000000004060604040a4a00000000000000000000000000000000000000000000001010101010526)
  | 6,2 => (46,133,134,0x45454703480000000000000000000001111111181124000000000000000004041444545450649000000000000f8fd051115151919182520000393d3d3f4143454646464646460d4600bcd4e8e8f9010109151d1d1d1d1c391ef2f2f36363f3f3f414346464747470f48b8bcbcc0c0f0fd01010111111919183d26e2e3031383f4040414141444444490f49bcbcbcc4c8f0f901050505050505203d2802f2f3032383b3d404242424242460e4bb8b8c0c0c8dce4f905050909090d283d2ef2f2f2f3131333b3f3f41414144480f4c000000c0c0c8dcf0f0fcfcfd111528313000000003138383c3c3c4345484b4b0b4b000000000000c8e0e0e10515152524253000000000000003232323e45464646084d000000000000cccccce90d19191d2c253400000000000000000344045454748064e000000000000000000010d1919212c153800000000000000000444446484a4c064d0000000000000000010505151d1d2419380000000000000000000464646484a054e00000000000000000119191d1d2d2c1934000000000004345454648484b4b4b094b000000000000010d0d0d1921212120213000000000000004244444447494949084d000000000000f9011115152125252825340000000000000000045454648484a064e00000000000000000001191919252815380000000000000000043434749494b064d000000000000000000fcfd191d1d28193800000000000000000004446464649054e0000000000000000011111111d1d28193400000000000454545454548484a4a094b000000000000011115191919192120213000000000000404246464646464646094c00000000e8f111151d1d1d1d1d1d1c2d2c000004042454647474747474747470c49f9050d1515191919191919191919183d1b83b3f4141444747474747474747470f4700e4e4eced0515151d1d1d1d1d1d1c39200373739393d4242454545464646460e4980949494949c9cd5090911111111243d2402323232324242427272c303032320e4a00888888888888889090a0b8b8c0c0392e222222222222222222528282a2e310f4b8c8c8c8c8c8c8c8c8c8c909098a0ac3d30000002222222222222222232427290c4c00000000888888888888889094b4bc2d2c00000000000232323232323232729094c0000000000000084848c8c8c8c90942134000000000001f1f21212424242424094d0000000000000000007c8888949494193800000000000000000002023232325054e0000000000000000007c88888ca8a81934000000000000000001e2020222626064e000000000000000000007c808c8c8c1538000000000000000001f2121232424064d0000000000007c808084909094a4ac252c00000000000002020202225252527084c00000000000000848484848c9898982134000000000001e1e1e212123242426094d000000000000000000787888888c8c193800000000000000000001f21232323054e00000000000000000080888890a0a01934000000000000000001d1f21232525064e0000000000000000000078848c8c98153800000000000000000212224242935064d00000000000078888c8c98bcd8d8d8252c0000000000000232323242b373737084c00000000000080809090a0c4c4c4dc253000000001e1e2124262d2d2d3131380b4b0000007c9094a8a8a8b4b4c8dce4e431261252828282a2a2e3638383a3a3a3a0f467c989c9c9ca0a0acc0c8dce4e4ecec3d1c0232727272727292c2e3137393a3a0e4884a0a0a0a0a0a0a4acb4dce0e8e8e83d22025252528282829292a3138393b3b0f498c8c8c9494a4a4a4a8b4e4e4e8e8ec3d2622222232326282a2a2a33333a3a3a0f4a008888888888909ca4a4acbcbcd0e839300002323232323232426282a2c2c300d4e0000000000008c8c8c909094a0a8ac254000000000000000000242424252829065200000000000000000000008c9494941150000000000000000000000002224240356)
  | 6,3 => (178,179,23,0x6901a0)
  | 7,1 => (51,140,135,0x4646024700000000000000000000888c8c8c8c0a8c0000000000000000010909151d1d1c191c00000000000000021a1a1a1a323a383a4000000000000434343444444464648094800000000008488888888888888888e1492000001090d0d1111151515151515203125f20a1a1a1a1a2a32323232323242407a43f3f424444444446464646464646460f4900008688888a8a8e8e8e8e8e8e8e8e1a9200010d1519191d1d1d1d1d1d1d1d1c35222232323232323232323232323232307a34245474747474747474747474747470f470000008e8e909090909090909090901890000000000121212121212121212120292400000000024a4a4a4a4a4a4a4a4a4852480000000004849494949494949494a0a4a000000000000009090909090909094109600000000000001252525252525252c212c000000000000023a4a4a4a4a4a52504260000000000000047474848484a4b4b084c00000000008c8c8c8c8c9296969696149600000000011d1d1d1d1d1d29313130293000000000000000023a3a42425a62603a68000000000000000004849494b4b4d064d0000000000000000000092929292980a9c000000000000000001212929292934193800000000000000000252525a5a6a6832680000000000000000000494b4b4b4b054e0000000000000000008e94989898980c9c0000000000000001212d31313131301d3400000000022a4a5a5a5a5a5a5a5a585258000000000464649494c4c4c4c4c4c0a4c000000000000008c8c949898989898109a000000000000011d1d29292d2d2d342134000000000000023a3a3a3a4a4a4a60427000000000000004646464646464a4d084e00000000008e8e8e8e8e8e8e969a9a149a000000000121212121212121212d2c2938000000000242424242424242424260527000000494949494949494949494c4c0c4d9292929292929292929292929696961e972121212121212121212121212121203d300000024a4a4a4a4a4a4a4a4a4a4a486260000000037373737374049494949490b4b0000006e6e6e6e6e6e6e6e6e6e6e6e1892e0e0e0e0e0e0e0e0e0e0e0e0e0e0e03d19a9a9a9b9b9b9b9b9b9b9b9b9b9b9b87a38000003434373737373737373737370c4800000000006870707070707070707014920000000000d4d4e0e0e0e0e0e0e0e0292400000000019999a9c9c9c9c9c9c9c85250000000000000033363a3a3a3a3a3a084b00000000000000686e6e6e72727272109600000000000000ccd4d4d4d8d8e4e4213000000000000001a1a1a1a1a1b1d1d0426000000000034343434343437373a3a0a4b00000000006a6a6a6a6a6a6a6a6e7614980000000000000000d0d0d0d0d0d4e01d34000000000000000001a1a1a1a1b1c8326800000000000000000003535353537054e00000000000000000066666a6a6c6c0c9c000000000000000000ccd8d8d8d8e0193400000000000000000001a1b9b9b9b82a7000000000000000000333535373738064e000000000000000068686a707072720e9a0000000000d0d0d0d8e4e4e4e4e4e4292c0000000001a9a9a9a9b9d1d1d1d1d0526000000000000003535363838383939084d000000000000006c6c6e6e6e6e6e72109a00000000000000d4dcdcdcdcdcdcdc213800000000000001b1c1c1c1c1c1c1c04270000000000363737373737373737380a4d00000000006e6e6e6e6e6e6e6e6e6e149c0000000000e0e0e0e0e0e0e0e0e0e02938000001c1c1c1c1c1c1c1c1c1c1c9c8626b93939393939393939393939393b3e0f4b7474747474747474747474747474781e980000e4e4e4e4e4e4e4e4e4e8e8ecf435300001c9c9c9c9c9c9c9c9d9d9e1e1e86a5ba3a3a3a3a3a3a3a3c3c3c3c3e41410f497070747474747474767a7a7a7a7e841e94000000e0ececececececf0f0f4f4f831300000000001c9e1e1e1e1e1e1e1e1f0527000000000000383a3a3c3c3c3d3d3d095000000000000000007272747a7a7a7a0ea4000000000000000000e4e4e4ecf8f8195000000000000000000001d1d1d1d1e02ab000000000000000000000000003a3a0258)
  | 7,2 => (190,191,24,0x8001a0)
  | 8,1 => (178,179,24,0x8f01a0)
  | _,_ => (0,0,0,0)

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
    verifyStage_of_rows (every_append 58 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_append 57 (every_zero _))),
    verifyStage_of_rows (every_append 3 (every_append 8 (every_append 15 (every_append 23 (every_append 80 (every_zero _)))))),
    verifyStage_of_rows (every_append 169 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 62 (every_zero _)),
    verifyStage_of_rows (every_append 18 (every_append 30 (every_append 10 (every_append 43 (every_zero _))))),
    verifyStage_of_rows (every_append 6 (every_append 5 (every_append 8 (every_append 11 (every_append 30 (every_append 15 (every_append 9 (every_append 65 (every_zero _))))))))),
    verifyStage_of_rows (every_append 204 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 23 (every_append 14 (every_append 25 (every_zero _)))),
    verifyStage_of_rows (every_append 6 (every_append 14 (every_append 24 (every_append 10 (every_append 5 (every_append 33 (every_zero _))))))),
    verifyStage_of_rows (every_append 5 (every_append 4 (every_append 3 (every_append 4 (every_append 13 (every_append 13 (every_append 9 (every_append 22 (every_append 7 (every_append 51 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 175 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 24 (every_append 10 (every_append 7 (every_append 19 (every_zero _))))),
    verifyStage_of_rows (every_append 13 (every_append 13 (every_append 11 (every_append 12 (every_append 6 (every_append 3 (every_append 3 (every_append 7 (every_append 23 (every_zero _)))))))))),
    verifyStage_of_rows (every_append 8 (every_append 4 (every_append 5 (every_append 6 (every_append 14 (every_append 11 (every_append 7 (every_append 15 (every_append 9 (every_append 5 (every_append 45 (every_zero _)))))))))))),
    verifyStage_of_rows (every_append 169 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 9 (every_append 5 (every_append 4 (every_append 7 (every_append 7 (every_append 5 (every_append 7 (every_append 7 (every_append 4 (every_append 3 (every_append 3 (every_append 3 (every_append 10 (every_append 20 (every_zero _))))))))))))))),
    verifyStage_of_rows (every_append 4 (every_append 4 (every_append 3 (every_append 3 (every_append 9 (every_append 15 (every_append 7 (every_append 6 (every_append 19 (every_append 8 (every_append 4 (every_append 51 (every_zero _))))))))))))),
    verifyStage_of_rows (every_append 179 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 6 (every_append 3 (every_append 3 (every_append 6 (every_append 10 (every_append 11 (every_append 6 (every_append 11 (every_append 16 (every_append 6 (every_append 5 (every_append 57 (every_zero _))))))))))))),
    verifyStage_of_rows (every_append 191 (every_zero _)),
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

namespace N160

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 168 | 3 => 203 | 4 => 174 | 5 => 168 | 6 => 178 | 7 => 190 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 13 | 3 => 31 | 4 => 59 | 5 => 82 | 6 => 105 | 7 => 128 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 160 := by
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

theorem nd {A : Finset ℕ} (c : Ctx A 160 cb) {j hi F : ℕ} (x : Cov A j F (cb (j+1)) hi)
    (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 1 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 13)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82) (Nat.pow 2 105)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl, show cb 6 = 105 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 6 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82) (Nat.pow 2 105) (Nat.pow 2 128)

theorem comp7 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl, show cb 6 = 105 from rfl, show cb 7 = 128 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 160 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 7 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

def b157_144_128 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 128))) :=
  ⟨nd c (cj (R4 c 82 117) (R4 c 117 128))⟩

def b157_144_131 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 82 116) (R4 c 116 131))⟩

def b157_144_132 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 132))⟩

def b157_144_133 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 133))⟩

def b157_144_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 134))⟩

def b157_144_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 135))⟩

def b157_144_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 136))⟩

def b157_144_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 137))⟩

def b157_144_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 138))⟩

def b157_144_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 139))⟩

def b157_144_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 140))⟩

def b157_144_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 142))⟩

def b157_144_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 143))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (cp (b157_144_128 c).out) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (cp (b157_144_131 c).out) (cj (cp (b157_144_132 c).out) (cj (cp (b157_144_133 c).out) (cj (cp (b157_144_134 c).out) (cj (cp (b157_144_135 c).out) (cj (cp (b157_144_136 c).out) (cj (cp (b157_144_137 c).out) (cj (cp (b157_144_138 c).out) (cj (cp (b157_144_139 c).out) (cj (cp (b157_144_140 c).out) (cj (R5 c 141 142) (cj (cp (b157_144_142 c).out) (cp (b157_144_143 c).out))))))))))))))))))))))))))))))⟩

def b157_145_130 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R4 c 82 114) (R4 c 114 130))⟩

def b157_145_133 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 82 115) (cj (R4 c 115 131) (R4 c 131 133)))⟩

def b157_145_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 134))⟩

def b157_145_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 135))⟩

def b157_145_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 136))⟩

def b157_145_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 137))⟩

def b157_145_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 138))⟩

def b157_145_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 139))⟩

def b157_145_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 140))⟩

def b157_145_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 141))⟩

def b157_145_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 143))⟩

def b157_145_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 144))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (cp (b157_145_130 c).out) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (cp (b157_145_133 c).out) (cj (cp (b157_145_134 c).out) (cj (cp (b157_145_135 c).out) (cj (cp (b157_145_136 c).out) (cj (cp (b157_145_137 c).out) (cj (cp (b157_145_138 c).out) (cj (cp (b157_145_139 c).out) (cj (cp (b157_145_140 c).out) (cj (cp (b157_145_141 c).out) (cj (R5 c 142 143) (cj (cp (b157_145_143 c).out) (cp (b157_145_144 c).out)))))))))))))))))))))))))))))))⟩

def b157_146_129 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 129 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 129))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 129))⟩

def b157_146_132 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 82 116) (R4 c 116 132))⟩

def b157_146_133 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 133))⟩

def b157_146_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 134))⟩

def b157_146_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 117) (cj (R4 c 117 133) (R4 c 133 135)))⟩

def b157_146_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 136))⟩

def b157_146_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 137))⟩

def b157_146_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 138))⟩

def b157_146_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 139))⟩

def b157_146_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 125) (R4 c 125 140))⟩

def b157_146_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 141))⟩

def b157_146_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 142))⟩

def b157_146_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 144))⟩

def b157_146_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 145))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_146 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (cp (b157_146_129 c).out) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (cp (b157_146_132 c).out) (cj (cp (b157_146_133 c).out) (cj (cp (b157_146_134 c).out) (cj (cp (b157_146_135 c).out) (cj (cp (b157_146_136 c).out) (cj (cp (b157_146_137 c).out) (cj (cp (b157_146_138 c).out) (cj (cp (b157_146_139 c).out) (cj (cp (b157_146_140 c).out) (cj (cp (b157_146_141 c).out) (cj (cp (b157_146_142 c).out) (cj (R5 c 143 144) (cj (cp (b157_146_144 c).out) (cp (b157_146_145 c).out))))))))))))))))))))))))))))))))⟩

def b157_147_131 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 131))⟩

def b157_147_132 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 132))⟩

def b157_147_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 118) (R4 c 118 134))⟩

def b157_147_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 135))⟩

def b157_147_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 136))⟩

def b157_147_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 117) (cj (R4 c 117 131) (R4 c 131 137)))⟩

def b157_147_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 138))⟩

def b157_147_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 139))⟩

def b157_147_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 140))⟩

def b157_147_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 141))⟩

def b157_147_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 134) (R4 c 134 142))⟩

def b157_147_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 134) (R4 c 134 143))⟩

def b157_147_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 145))⟩

def b157_147_146 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 146))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_147 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (cp (b157_147_131 c).out) (cj (cp (b157_147_132 c).out) (cj (R5 c 133 134) (cj (cp (b157_147_134 c).out) (cj (cp (b157_147_135 c).out) (cj (cp (b157_147_136 c).out) (cj (cp (b157_147_137 c).out) (cj (cp (b157_147_138 c).out) (cj (cp (b157_147_139 c).out) (cj (cp (b157_147_140 c).out) (cj (cp (b157_147_141 c).out) (cj (cp (b157_147_142 c).out) (cj (cp (b157_147_143 c).out) (cj (R5 c 144 145) (cj (cp (b157_147_145 c).out) (cp (b157_147_146 c).out)))))))))))))))))))))))))))))))))⟩

def b157_148_132 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 132))⟩

def b157_148_133 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 82 125) (R4 c 125 133))⟩

def b157_148_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 129) (R4 c 129 134))⟩

def b157_148_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 135))⟩

def b157_148_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 112) (cj (R4 c 112 123) (cj (R4 c 123 135) (R4 c 135 136))))⟩

def b157_148_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 137))⟩

def b157_148_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 138))⟩

def b157_148_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 115) (cj (R4 c 115 128) (cj (R4 c 128 138) (R4 c 138 139))))⟩

def b157_148_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 129) (R4 c 129 140))⟩

def b157_148_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 141))⟩

def b157_148_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 122) (cj (R4 c 122 136) (R4 c 136 142)))⟩

def b157_148_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 143))⟩

def b157_148_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 128) (cj (R4 c 128 143) (R4 c 143 144)))⟩

def b157_148_146 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 146))⟩

def b157_148_147 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 147))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_148 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R5 c 105 108) (cj (R5 c 108 111) (cj (R5 c 111 113) (cj (R5 c 113 115) (cj (R5 c 115 117) (cj (R5 c 117 118) (cj (R5 c 118 119) (cj (R5 c 119 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (cp (b157_148_132 c).out) (cj (cp (b157_148_133 c).out) (cj (cp (b157_148_134 c).out) (cj (cp (b157_148_135 c).out) (cj (cp (b157_148_136 c).out) (cj (cp (b157_148_137 c).out) (cj (cp (b157_148_138 c).out) (cj (cp (b157_148_139 c).out) (cj (cp (b157_148_140 c).out) (cj (cp (b157_148_141 c).out) (cj (cp (b157_148_142 c).out) (cj (cp (b157_148_143 c).out) (cj (cp (b157_148_144 c).out) (cj (R5 c 145 146) (cj (cp (b157_148_146 c).out) (cp (b157_148_147 c).out))))))))))))))))))))))))))))))))))))⟩

def b157_149_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 134))⟩

def b157_149_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 135))⟩

def b157_149_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 136))⟩

def b157_149_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 137))⟩

def b157_149_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 116) (cj (R4 c 116 129) (R4 c 129 138)))⟩

def b157_149_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 139))⟩

def b157_149_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 140))⟩

def b157_149_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 119) (cj (R4 c 119 132) (R4 c 132 141)))⟩

def b157_149_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 142))⟩

def b157_149_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 127) (cj (R4 c 127 142) (R4 c 142 143)))⟩

def b157_149_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 128) (cj (R4 c 128 142) (R4 c 142 144)))⟩

def b157_149_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 82 135) (R4 c 135 145))⟩

def b157_149_147 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 82 134) (R4 c 134 147))⟩

def b157_149_148 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 82 132) (cj (R4 c 132 147) (R4 c 147 148)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_149 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b157_149_134 c).out) (cj (cp (b157_149_135 c).out) (cj (cp (b157_149_136 c).out) (cj (cp (b157_149_137 c).out) (cj (cp (b157_149_138 c).out) (cj (cp (b157_149_139 c).out) (cj (cp (b157_149_140 c).out) (cj (cp (b157_149_141 c).out) (cj (cp (b157_149_142 c).out) (cj (cp (b157_149_143 c).out) (cj (cp (b157_149_144 c).out) (cj (cp (b157_149_145 c).out) (cj (R5 c 146 147) (cj (cp (b157_149_147 c).out) (cp (b157_149_148 c).out)))))))))))))))))))))))))))))))))))⟩

def b157_150_132 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 82 131) (R4 c 131 132))⟩

def b157_150_134 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 134))⟩

def b157_150_135 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 135))⟩

def b157_150_136 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 136))⟩

def b157_150_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 124) (R4 c 124 137))⟩

def b157_150_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 127) (R4 c 127 138))⟩

def b157_150_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 139))⟩

def b157_150_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 116) (cj (R4 c 116 127) (cj (R4 c 127 139) (R4 c 139 140))))⟩

def b157_150_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 130) (R4 c 130 141))⟩

def b157_150_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 129) (R4 c 129 142))⟩

def b157_150_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 118) (cj (R4 c 118 130) (cj (R4 c 130 141) (R4 c 141 143))))⟩

def b157_150_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 127) (cj (R4 c 127 142) (R4 c 142 144)))⟩

def b157_150_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 145))⟩

def b157_150_146 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 82 127) (cj (R4 c 127 142) (R4 c 142 146)))⟩

def b157_150_148 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 82 131) (cj (R4 c 131 146) (R4 c 146 148)))⟩

def b157_150_149 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R4 c 82 133) (cj (R4 c 133 148) (R4 c 148 149)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_150 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 150))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (cp (b157_150_132 c).out) (cj (R5 c 133 134) (cj (cp (b157_150_134 c).out) (cj (cp (b157_150_135 c).out) (cj (cp (b157_150_136 c).out) (cj (cp (b157_150_137 c).out) (cj (cp (b157_150_138 c).out) (cj (cp (b157_150_139 c).out) (cj (cp (b157_150_140 c).out) (cj (cp (b157_150_141 c).out) (cj (cp (b157_150_142 c).out) (cj (cp (b157_150_143 c).out) (cj (cp (b157_150_144 c).out) (cj (cp (b157_150_145 c).out) (cj (cp (b157_150_146 c).out) (cj (R5 c 147 148) (cj (cp (b157_150_148 c).out) (cp (b157_150_149 c).out))))))))))))))))))))))))))))))))))))⟩

def b157_151_137 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 82 135) (R4 c 135 137))⟩

def b157_151_138 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 138))⟩

def b157_151_139 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 82 128) (R4 c 128 139))⟩

def b157_151_140 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 140))⟩

def b157_151_141 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 82 134) (R4 c 134 141))⟩

def b157_151_142 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 82 120) (cj (R4 c 120 131) (R4 c 131 142)))⟩

def b157_151_143 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 82 133) (R4 c 133 143))⟩

def b157_151_144 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 82 132) (R4 c 132 144))⟩

def b157_151_145 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 82 111) (cj (R4 c 111 125) (cj (R4 c 125 133) (cj (R4 c 133 140) (R4 c 140 145)))))⟩

def b157_151_146 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 82 134) (R4 c 134 146))⟩

def b157_151_147 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 82 135) (R4 c 135 147))⟩

def b157_151_149 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R4 c 82 135) (R4 c 135 149))⟩

def b157_151_150 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 5 150 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 150))) :=
  ⟨nd c (cj (R4 c 82 135) (cj (R4 c 135 149) (R4 c 149 150)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_151 {A : Finset ℕ} (c : Ctx A 160 cb) : Holds (¬ St A 6 151 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 157)) (Nat.pow 2 151))) :=
  ⟨nd c (cj (R5 c 105 109) (cj (R5 c 109 112) (cj (R5 c 112 115) (cj (R5 c 115 117) (cj (R5 c 117 119) (cj (R5 c 119 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (cp (b157_151_137 c).out) (cj (cp (b157_151_138 c).out) (cj (cp (b157_151_139 c).out) (cj (cp (b157_151_140 c).out) (cj (cp (b157_151_141 c).out) (cj (cp (b157_151_142 c).out) (cj (cp (b157_151_143 c).out) (cj (cp (b157_151_144 c).out) (cj (cp (b157_151_145 c).out) (cj (cp (b157_151_146 c).out) (cj (cp (b157_151_147 c).out) (cj (R5 c 148 149) (cj (cp (b157_151_149 c).out) (cp (b157_151_150 c).out))))))))))))))))))))))))))))))))))))⟩

theorem s157 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 157)
    (hlo : ∃ x ∈ C, 144 ≤ x) (hhi : ∀ x ∈ C, x ≤ 151) :
    ∃ S ⊆ insert 160 (insert 157 C), ∃ T ⊆ insert 160 (insert 157 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 157 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 128 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  exact cj (cp (b157_144 c).out) (cj (cp (b157_145 c).out) (cj (cp (b157_146 c).out) (cj (cp (b157_147 c).out) (cj (cp (b157_148 c).out) (cj (cp (b157_149 c).out) (cj (cp (b157_150 c).out) (cp (b157_151 c).out))))))) a (by omega) (by omega) hf hst

end N160

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx hall _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N160.s157 C hC hsub hx hall
