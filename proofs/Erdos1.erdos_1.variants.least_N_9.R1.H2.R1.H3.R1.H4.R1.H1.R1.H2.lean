import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H4_R1_H1_R1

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
  | 1,1 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019702)
  | 1,2 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019703)
  | 1,3 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019704)
  | 1,4 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019705)
  | 1,5 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019706)
  | 1,6 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019707)
  | 1,7 => (1,2,1217,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019708)
  | 1,8 => (1,2,17,0x1019f)
  | 2,1 => (1,8,89,0x40404040414040000000404040404040c040002020202020202020803000000000000000001808180000040404040404041c1000020204040404040410090202020202020202020a03)
  | 2,2 => (1,16,90,0x1010103010000000000004040808100800000000000002020203030000000000000000000000000000001010101010406040000000000404080808141400000000000002020303060000000000000000c100818000000000101010104050700000080808080808101c1e0202020202020202050a06000000000000000000c041c0000010101010101010707000040408080808080820190202020202020202020a04)
  | 2,3 => (1,32,90,0x101020100000000000000008080808000000000000000202020300000000000000000000000000000000000000001010500000000000000408140c1400000000000002020303060000000000000000010041c00000000000101010404080000000040408080818182000000000000202030604090000000000000000c100828000000000001010406040a00000000000000808100c2c000000000002020202040b00000000000000018240828000001010001010407070b00000000000080808141030000000000202030303050c0000000000000080c100c34000000000001010405040d00000000804080814181830000000000002020306040d00000000000000c0c180c34000001010101040406070c808080808081010101c282a0201020102020202050a0b000000000000000000c042c000000010101010101060a00000040808080808081c210102020202020202020a05)
  | 2,4 => (1,58,97,0x202020600000000000000000002008380000000000000000041408200000000000000002040a061200000000000000020203030a000000000000000002040105000000000000000001020082c0000000000000000040c041800000000000000000205020d000000000000000182040186800000000000004041018103800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000002040a141a0a1e0000000000020203090c05100000000000000002038501888000000000000000c14200c48000000000000020a0a0c082400000000000000030307031300000000000000000203810a0000000000000001014240c500000000000000004040c062a00000000000002020609041500000000000002038406020a00000000000041014202c1454000000000404040a0a120c2c0000000202030303070c071600000000000101820385028b800000000000410101c20145c0000000004040a0c12160c2c00000000000203050709051700000000000181830304028b8000000040410101818181c58000004040808080e1a1e102800000002020202050b0d071500000000000000000304810b0000000000000040c1c28105800000000000002040a10082e00000000000003030306041700000000000101020202028b0000000000000000410140c5c00000000000000040a0c062e00000000020203030607061600000000018182020384030a000000000000004101420105400000000000002080a10082a0000000002020205050706140000000001818182830383094040404101010141818242c3c0402020204020608080c14200001000000010102020509100000000000000000000180878000000000000000404040c34000000000002020404040a14010002000102020202020a06)
  | 2,5 => (8,89,83,0x4011e00000000000080e10063c00000000008141c2c107c0000010101838505830f800000306080b0f0f061e0000006080e101e1e0c3e0000000141418303c148000000001018385858290800000001060a0f0f05210000000000810161e084400000000008182834108c000000010284050682918000000000306080b0424000000000060c1012084800000000c1428243c148c000000000204058782120000000000006070a0325000000000000a161a064a0000000000018242c0c9800000001828384048293000030306060808080725000000008060a0c0c0a4c000000000100c101c1098000000000102860782128000000090f0f0f0f052300000000c161e1e1e0a4800000000028343c3c1094000000010406078782930000004060a0d0f0f062600000000810161e1e0a4e0000000101418303c14a00000000182848607829400000000003060b0d0429000000000020c121808520000000101020242814a0000000000103838582148000000000002080b032a0000000000010121806540000000000000182808ac00000000000005060115800000000070a0b0f042a000000000000e12180656000000000000418280cac000000000304858782150000206080c0f0f0f0728000000a1018181e1e0c520000010142430303c18a80000810304850707839500000000407080c0d052b0000004080e12141c0c5600814141c2028303c20a80181818283030487841580202030404080c0f082b00008080c12121a1a0e55010181c2428303c3c24a00000030304048606831480000020507090c0c062900004000e121216180e500001c1c24242c30301c9b83848505060787878491b04070708090c0f0f0924004060a0c0c121e1e104a00000000c18283c3c149400000000010284860213000000000000006090226000000000060a1218084a000000000000c1c240c9800000000010182848213000000000030403060425000000000060a0a0a084600000000000000014049000000000000002830112000000000000407070323000000808060a0c120c420000010141818242818780000000000028384818f80000000000040708031f000000000060a0c12083c000000c0c101c1c2018700000810102828282838d80000000000020302031d)
  | 2,6 => (45,129,91,0x1e1e1e068c000000000003c3c3c3c111c00000000078787878782a400000000f0f0f0f0f0f0649000141a1e1e1e1e1e1e109201c202c3c3c3c3c3c3c252a0283048606878787878525b05080a0c0f0f0f0f0f0a4b0060c10141a1c1e1e1e12980001818282c303c3c3c213202038485078787878785258000005090f0f0f0f0f074c00000000e121e1e1e1e0c9a00000001c3c3c3c3c3c193400000000048487878782a7000000000070f0f0f0f054e00000000e1e1e1e1e1e0c9a0000000141c3c3c3c3c193800000000048787878782a70000007090f0f0f0f0f074d000001e1e1e1e1e1e1e0e960000000003c3c3c3c3c15300000000000078787878226800000000000f0f0f0f044d00000000000001e1e1e069c00000000000003c3c3c0d3800000000000007878781a68000000000000000f0f024e00000000000001e1e1e069c0000000003c3c3c3c3c153400000787878787878783a58000008080f0f0f0f0f074c0000c0c12121e1e1e1e1098000001c1c28283c3c3c1d2c00000384878787878783a4e090f0f0f0f0f0f0f0f0a4600e141e1e1e1e1e1e1e128e0001c3c3c3c3c3c3c3c2120000000078787878787832480000000f0f0f0f0f0f06490000000001e1e1e1e1e0a94000000000003c3c3c3c112c0000000000078787878225800000000000f0f0f0f044c000000000001e1e1e1e089800000003c3c3c3c3c3c192c00000000078787878782a6000000000000f0f0f0f044d000000000001e1e1e1e089a00000000000003c3c3c0d3800000000000004078781a700000000005080f0f0f054d000000000000c121e1e089c0000000000018203c3c113800000000028284040782a6800000000060609090f054b00000000000000e0e1e0698000000000000000003c053400000000000000000780a6800000000000000000f014e0000000000000001e1e049c00000000000003c3c3c0d3400000000000000000780a7000000000000000000f014e0000000000000001e1e049a000000000003c3c3c3c112c00000000000007878781a60000000000000000f0f024c00000000000000c101e0696000000000183c3c3c3c1524000405078787878787842300000080f0f0f0f0f0f07470000000101e1e1e1e1e0c900000018183c3c3c3c3c1d2000000000040787878782a4800000006080f0f0f0f0649000000c141e1e1e1e1e0e90000001418202c2c3c3c1d240001820284848787878424801020507090c0f0f0f094800000060a0e14181e1e0e920000000080c1824282c192c00000000000002038401a68000000000000000205024f)
  | 2,7 => (169,170,20,0xf019f)
  | 3,1 => (1,16,153,0x404080400000000000000000000000000000204040604000000000000000000000000000203030304030000000000000000000000000081018181828200000000000000000000004080c101010101c10000000000000000000000406080808080a0e0a000000000000000000000303030303030507060000000000000000000000000000000203010300000000000000004040404040404040414281c000000000002020202020204040404040c180e0001010101010101010101020203030606100600000000000000000000000101818181818303c04040404040404040404080c1010101010481c0000000000000000020808080808080808120c00000000020203030303030303030303030d04)
  | 3,2 => (1,32,153,0x40408040000000000000000000000000000000404040400000000000000000000000000000203030303000000000000000000000000000101818182020000000000000000000000000000c0c10101014000000000000000000000006060608080a0c0a0000000000000000000003030303030306070600000000000000000000000000000000030083800000000000000000000000000000404140c200000000000000000000000000002040410081000000000000000000000000000000203070309000000000000000000000000000000018201050000000000000000000000000000410142410280000000000000000000000000002080a0c08160000000000000000000000000205060609050b0000000000000000000000020303030505030500000000000000000000004041018181c1c1c2c000000000000000000000204040c0e0e100e180000000000000000000202030306060809080c000000000000000000000101818181838483868000000000000000000040c0c1010101c242034000000000000000204080808080808101414180000000000000000030303030303030509090d00000000000000000000000000000202040186800000000000400000000000404041414203030000002000000000004040404040a0c12121e140001010000000000000001010203030606100b00000000000000000000000101018181818305c0000000000000000000008080c1010101048280000000000000000020406080808080808121000000000020202020303030303030303030d05)
  | 3,3 => (1,62,105,0x3010300000000000000000001818102000000000000000000410100c140000000000000000020808060c00000000000000000303060306000000000000000000000380838000000000000000000041c0820000000000000000000040c04120000000000000000000203020a0000000000000000000205010500000000000000000001024082c000000000000000000080c04180000000000000000000406020d000000000000000003038601868000000000000000414202410380000000000000000041012061e000000000000020305080c050f000000000000000182048482080000000000000000c242434104000000000000a0c14161c1e0c1e00000000000405090a0b0c061000000000000203030505068308800000000000c14181c1c34184800000000000a0c0e10181e0c24000000000303060608090f07130000000101818181838486840a00000000c0c0c0c101c243c205000000000060606060808140e2a000003010100000303080d09150000000000000003050608820a000000000000004141c2c44145400000000000004040c0c180a2c000000000000020203090f05160000000000000000018406018b8000000000000000c141c24105c00000000000002080c1a220a2c0000000000000001060a0e04170000000000000003040586020b8000000000010182024384818580000080e0c12181e1e26261228000000000408090c0c101007150000000000838404848686838b00000000810101c24242828205800000002060a0a12141216102e0000000003060609090b0c07170000000002028304850606838b0000000000c18181c1c28301c5c000000000a0a0c0e0e141a0e2e0000030305050608080b0d09168101018183038404040607060a000040c1010101c1c182030285402040808080806060c1018162a02030202000203030706090b1400000000000182020383848309000000404040c1420242c30243c00000000000002080c10100a2000000000000001020306060510000000000000808101818183078000000000008081010101018340000000406020608080808101402000001010202020201010b08)
  | 3,4 => (10,101,122,0x7011600000000000000000001c303c4410540000000000000000070a0c0e120516000000000000000101c28283044185c000000000000000606090a0d12061800000000000000c1018181c34481c64000000000000040406080c0e15071900000000000000010181c243858186800000000000000030307090d12061b000000000000000000c101c2438147000000000000000000304040b16051c00000000000000000000c0c204010740000000000000000000000070e021e0000000000000000000041c344c107800000000000000000002050b10041f00000000000000000000024343c0c7c0000000000000003080a0e151a061e000000000000000000c20245464147c00000000000000000004050f1504200000000000000000000001028400c84000000000000000000000712180321000000000000000000000143c540c8800000000000000000000000b100223000000000000000000000002c3c088c0000000000000000000000000a012400000000000000000000000004c04900000000000000000000c10181c0423000000000000000000020344c6410900000000000000000000009111403250000000000000000000343c4c501094000000000000000000000d101103260000000000000000000003c485c0c9800000000000000000d1115181d0525000000000000000242840485c601898000000000000080a0d1113151707260000000001018303440505468702494000506090b0c1112181b1c21210c230000014142430384854606c70742c900000000006090b12121616181b0925000000000001828343c505458602098000000000208090e0e12141516092600000000000082428303c505058209c00000000000002070c0c101117072800000000000001c282c384854601ca000000000000007080c0f1113170729000000000000020303040444c5c1ca400000000080a0b0d0e1115181b09280000000001420243034384c586824a4000000000306080a0b0d111519092a0000000000c1c202428404c586824a800000000000607090b0e101116082b000000000101c242c2c38404c6024ac0000040506090a0b0d101414190b2a000000c18181c1c282c303844582cac00000504060707090a0a0b0c120b2b000080c0c14141c202028344c6030aa01010204060607090e1418191e0e280000000080c10181c284850607428a40000000001020305070a121418092a000000000000408082024344c7020a800000000000000000509090f18052b000000000000000101c2030304818ac000000000000050507080c1217072a0000000000000000c14141c304818ac00000000000000000003090f12042b000000000000000000024302c3810a80000000000000003070b0e1619062800000000000000000101c2c445414a4000000000000000004070e11110529000000000000000101c3440485018a0000000000004070d10121415170826000001020343840445c606c74702c8c00000000050a0c101417171b1b09240000000000014283c404450545820940000000000040a0d0f1011151508250000000000000102428303c44481c9800000000000004070a0c0c0f0f072600000000000101c1c24303034342094000000000000000507090c0c0d062600000000000000024181828303818980000000000000004060c0b0e0f0625000000000000c18242834384044208c000000000000040709090b0d100724000000000000014181c282c343c1c900000000000020508080a0b0d100823000000008181c2020242c2c383c28840204050506060a0a0b0b0c0a070d1e000000000080c1418202824281c24800000000000000002050606070706220000000000000000004081010101490000000000000000000010001020426)
  | 3,5 => (58,150,116,0x210142000000000000000002121212104410000000000000001a212121210542000000000000017191b21212106430000000000012151619212121074400000000f11111416191b21210944000000c0c10101116171a21210a45000070a0b0d0d1015171821210b4600007090c0c0d1314161921210b460000007090a0c1112131621210a47000000006080d101113171821094700000060a0d0f1113151821210a460000000060a0d0d10111421210947000000000070b0c0d0e0e1321084800000000007090c0c0c11152108480000000000007080a0a0e121707490000000000507080a0c0f152108490000000050607090c1015212109480000000000005070a0f13212107490000000000004060b10142121074900000000002080d1113212121084800000070b0e122121212121210a460000004080b0f1221212121210a47000000007090b0e1213212121094800000000008090c0f122121210849000000007080b0d10142121210949000000000000a0c0d11212121074a00000000000070a0b0e0f2121074b0000000000000000c0c0f2121054b00000000000000000090b1221044c00000000000000000000d1221034c000000000000000000f142121044b000000000000000000d112121044c0000000000000000000002121024d0000000000000000000002121024d0000000000000000000000021014e000000000000000000000000000000000000000000000000000012014d00000000000000000000000000000000000000000000000000000000000000000000000000000000021014d0000000000000000021212121044b0000000000000000021212121044c0000000000000000000212121034d0000000000000000000002121024d0000000000000000000000021014e0000000000000000000000021014e0000000000000000021212121044d0000000000000000000212121034e0000000000000000000212121034e0000000000000000000212121034d0000000000000002121212121054b0000000000000002121212121054c0000000000000212121212121064c0000000000021212121212121074b00000002121212121212121210949f2121212121212121212121210d4600021212121212121212121210b470000000212121212121212121094800000000021212121212121210849000000000212121212121212108490000000001014212121212121084a0000000000d12212121212121084b0000000000f14212121212121084b000000000000f161821212121074c0000000000012151521212121074c000000000121316171a212121084b0000000000010141517212121074c000000000000d111416191a21074d000000000000f121518192121074d000000000000e0f1316181a21074e00000000000000f1216191d21064e000000000000f13161a212121074d000000000000e1014191f2121074e000000000000d11161b1d2121074e0000000000e12171a1c212121084d0000c1115181a1b1c212121210b4b000000c121517191a1c2121210a4c000000a0f131717191a2121210a4d000000c10151515181a2121210a4d00000000e13131415161a2121094e00000000d10111414171b2121094e000090c0e101214171b2121210b4d00000090a0e101114191b21210a4e00000000b0e0f101517181a21094e000080b0d0e141515181a21210b4d0000000090a0c11141416171a094f000000000070a0b101111151508510000000000006080b0d101012075300000000000000000080b0c0f0455000000000000000000006080a035700000000000000000000000070159)
  | 3,6 => (205,206,22,0x21019f)
  | 4,1 => (1,32,210,0x1010100000000000000000000000000000000000000000000008080808000000000000000000000000000000000000000000020203030300000000000000000000000000000000000000000000c10100c1000000000000000000000000000000000000000000002040403050000000000000000000000000000000000000000c1014141414140000000000000000000000000000000000000405050506060606000000000000000000000000000000000001414141418181c1c1c000000000000000000000000000000000505060606070707080800000000000000000000000000000141414101c1c1c1c202028200000000000000000000000000000000004040606060608090809000000000000000000000000000000000000814141c1c1c241c2800000000000000000000000000000000000306050708080a070a0000000000000000000000000000000000000101418202424182c000000000000000000000000000000000000030407090a0a060b0000000000000000000000000000000000000141c282828281828000000000000000000000000000000000101010608090b0b080b000000000000000000000000000000008080808081c24282c24300000000000000000000000000002020202020203080a0a0c0b0c00000000000000000000000000000000404080c10101c202c243400000000000000000000000000000002030303040404090c090d000000000000000000000000000000c0c10101414142430302830000000000000000000000000000000040405050606060a0a090d000000000000000000000000000000414141418181818182c2834000000000000000000000000000304050707070707070a0b0b0c0000000000000000000001014141c181c1c1c1c1c1c28282838280000000000000000000105060606060606050506060606060f0b000000000000000080c10141c1c1814141414141418141c1c442c000000000202020305060705030505050202030507060707140a0000000040c140c140800000000080000081814141818181854220402020200000000000000000202040304030304040404041905)
  | 4,2 => (1,61,170,0xc04100000000000000000000000000000000000030402050000000000000000000000000000000040c1014101800000000000000000000000000000002040506040600000000000000000000000000000000010141c0c1c000000000000000000000000000000050607080408000000000000000000000000000000014141820102400000000000000000000000000000004040609040a0000000000000000000000000000010181c202814280000000000000000000000000000040406080b050b00000000000000000000000000000001418202810300000000000000000000000000000000304080a040d000000000000000000000000000000000202c340c3400000000000000000000000000000000060a0c030e0000000000000000000000000000000000824340c3c00000000000000000000000000000003080d0e040f000000000000000000000000000000000102c380c40000000000000000000000000000003040a0d0e05100000000000000000000000000101418303c3c3c1c3c000000000000000000000000010505080d0e100710000000000000000000000000000081818303440184400000000000000000000000000030506090c0f061200000000000000000000000000014181c2c3448184800000000000000000000000000050606090911061300000000000000000000000000004181820283418500000000000000000000000000004090a0b0b130614000000000000000000000000008101c242830401c5400000000000000000000000206070a0c0c0d130815000000000000000000010182028303034445050285000000000000000000405090b0b0b0c0d0d11120b1500000000000000000081c2424283030343438382c580000000000000002030607090c0c0c0c0d0f140c16000000000000000000010181c282c2c34343c40285c000000000000000003030407080a0b0b0d0f130b17000000000000c0c140c10181c1c243434404c54385800000000000205030402030506080a0c0f0f110e17000000000140c08040810081010202c2c34404c3c5c000000000000010300030308070b0c0f0f14140d160000000080000040404142424243c40405050504050000000000000000000010104060a0c0f1010100a150000000000000000000000008141c2830383c44205800000000000000000000000005070b0b0f11120716000000000000000000000000404141c242c4044205c0000000000000000000000000007070b0c1011061700000000000000000000000181824283c40444c2058000000000000000000000000050709090b0f1207170000000000000000000000000141c24242830441c5c000000000000000000000103070709090a0c120916000000000000000000c1010181c1c242c3848482c50000000000000000000000004040407080c0e0f0815000000000000000000000000c1014142428303420540000000000000000000303050606060a0a0a0e0a140000000000000000c101014181818182828383c30480000000003040506070607070708090b0e0e0e0f0f0000000000010141414181c1c1c141c1c2828283840000000000105030501050505030306060606060f1000000080c040000080c00000000000c0c10181c443e00000000000000000000000000030405060707140d0000000000000000000000000001414101418181828000000000000000000000000020203040403030706)
  | 4,3 => (6,93,155,0x48046c0000000000000000000000000000000689010e0000000000000000000000000000c101218041c0000000000000000000000000181a20262e0a3a00000000000000000000000243034444c5418780000000000000000000004860788898a8d838f000000000000000000006070b0d0f131518081f0000000000000000a0a0c10122024262a36143e00000000000001818182434404450686c782c7800000000000000030304050687898b8c8e050f800000000000000000606080b0f13141618092000000000000000000000e0e141e22242c30104200000000000000000001c20343844505c7c20840000000000000000000404048707090b8d84110000000000000000000000708090c12171907230000000000000000000000e121a24282e3a0e4600000000000000000000000242c30485c64189000000000000000000000038485890a0b8e0392000000000000000000008090b1215191f2108230000000000000000000000e1212162e363a0e4800000000000000000000000002028505c64149400000000000000000000000004890a0e0f82928000000000000000000000000000b1214170426000000000000000000000000010162436420a4c00000000000000000000000284850708084189400000000000000000000000004890a8e0e829300000000000000000000000080c12141d21062600000000000000000000c181e26283a3e42104a0000000000000182834404c5c5c748c8c8c2c8c00000000000000038585890a0a8c0f8f8f851200000000000000000060c101114161d1e2009250000000000000000000121c20222a2e3640104c00000000000000000002c38404850607484209800000000000000000004058688090b8d8f841380000000000000000000000090e1217191b0628000000000000000000000001824282e323c0c500000000000000000000000000244850607814a400000000000000000000000385090b8d0f0314800000000000000000000071214191c1f250728000000000000000000000001224283036480c5200000000000000000000000203048505c7018a800000000000000000000038486080a0a8c83950000000000000000000000000090b101315052b000000000000000000000000010162026300a5600000000000000000000018202c485464941ca80000000000000000000000028587890b0d031580000000000000000000006090e1113161b072b0000000000000000008181c1e202c343a4a125400000000000241c2c383c4854687488989830a000000000000403860587890a8b0e0f91118614800000000000608090c0f111113191c1d1f0c2a00000000004080c161a2022262c30323a3c1a540000000000018282c2c3848484c585c646830ac00000000020384868888088909898a8b0c0695800000505070d0e0f0e1112121314141c220f2a0000000080c0c141a18241e1e2424262c3c1c56000000000142428282438384040444c5c6034ac000002838383820485868607088b0b0e100795706040202020406090b0e111216171d21241228a040000000002060e12181c1e202c2e383c245200000000000000c100028343c40585c606c2ca40000000000000000000006880b0b0c0f10839400000000000000000000f101718181c22210826000000000000000202c2c2c383a38404040144600000000000000000003c40585c6078787820900000000000000000000006880b0b0d0d0d03928000000000000000000000c0d111016161607250000000000000000000000012161e2426280c4c0000000000000000000000024303c404c5818980000000000000000000003858788098b8c039280000000000000000000005070b0d1016160726000000000000000000000000012181e202c0a4c00000000000000000000000242c3c40585c1894000000000000000000048586880b0b0b8c841180000000000000000000009090c0d1016180724000000000000000000000121212181a202c0e48000000000000000000000242424303440581c8c000000000000000000048484860606880c0410800000000000000090909090c0b0f1118170a1e000000000000000000000120c10161a22260e3e00000000000000000000000142028343c40187c0000000000000000000183038485868788040f00000000000000003040408080a0d0c0c100a1c000000000000404060c0c0c121212121812183600000000000000000080c1010181814142424740000000000000000000000000182020102028f800000000000000000000000000000000030123)
  | 4,4 => (45,132,133,0xd005240000000000000000000000062686c069200000000000000000272d3032363d06480000000001293151697199a1e9e9e852300000000848c949ca8b4b8c4f4f4f42d1c00000363e40444c5254565c64667a189000017191b1d1f252728292d3030320d4990a0b8c8c8d91121213959697181987a4800050545860788488949cacb0b8c035280000026282e303a3c44484e565a5c189600010131515181a1f21242a2b2c2d0d4b0000007888a0a8c8d8f1093139415862600002c34484c5860687c889498a4b835300001e24262c303a3e444a5056627a1a960000000001315171e1f2426272e3d0a4c00000000000000a0b8d909092951884268000000000000000647c808c9ca8b81d34000000000000000002c383c464e540c9c0000000000000000016181f24282d064e000000000000000000d0f1214961e832680000000000000000000008098a0ac11380000000000000000000003a464e54089c00000000000000000181d21242a3d064d0000000000000000e1012939e9e9e83a58000000000000000007088909cf4f41930000000000000000002c363c424e520c9a00000000000000000161a1c222528064d00000000000000000000b8c8f111202a7000000000000000000545c707c8ca019380000000000000000030363e4a7a7a0c9a0000000000000000000001a1f2428044e0000000000000000000000c8f111302270000000000000000005464788cf4f41934000000000000000303c444c7a7a7a0e9600000000000000000191e22253d3d064c0000000000000000a0c8e9013149583a600000000000000586c748898a0f4f4212c0000000262e323a444c4e527a7a7a169311417181e232325282c2c3d3d3d3d0f460000a8a8d8f8f91129414979e9e9e86a38000004c5c70747c849898acf4f4f4312000000262830383a3c42485054585c1892000001313171b1d1e202327292d2d0c490000009090a8b8e0f0f909314159586250000004040505868747c808898a8a8312c000001e22262a32383e40424a52541896000000000001217171c1e2021262a094c000000000070a0a8c0d8f0f1114140526000000004444546068687c9498a4b02d2c0000000000000282c2e3640484c5410980000000000000000015171b202227064d000000000000000090a0b8e90121483a68000000000000000000000606c7c9011380000000000000000000002e363e4a089c0000000000000000000001a1f2428044d0000000000000000000000b8d8f92022700000000000000000000005464788c1138000000000000000000000303c444a089a000000000000000151a1e2126283d074b000000000000000000c8d8f92131e832600000000000000000054606c848c9c193400000000000000000282c383e444e0c9a00000000000000000000016191b21044e0000000000000000000000b0c0e908227000000000000000000004c647080941534000000000000000000000262c3440089c0000000000000000000001215171d044e0000000000000000000088a0c8f9182a6800000000000000040546478949cf41d2c00000000000000000262c343e424e0c980000000000000000f13161a1d1e24074c000000000000006098c0e0e111314842580000000003c585c64787c98a0a8f42924018242a30363c404a4e54565c7a7a1c8c0000f1417181b1e2325272a2b30320d4700000090a8b0b8e0f911214149617062400004044484c6470788c94a0a0a8b43520000001e20242c32363e404a4c525418920000d0f111216181b1c1f252728290d495068788090b0c8c8d91121213149587a400002c3434405054586078808890983528000000014161e2426282e363a3c44169800000000000000c0f101316181a1c084e00000000000000004850788098b8c03a8000000000000000000001c2c3440581548000000000000000000000000e121806a8000000000000000000000000000090156)
  | 4,5 => (176,177,22,0x3d019f)
  | 5,1 => (1,61,185,0x2008200000000000000000000000000000000000000010140814000000000000000000000000000000000006080a0a080c0000000000000000000000000000000404060606060606000000000000000000000000000002828283038383838380000000000000000000000000000000c141c1c1c201820000000000000000000000000000000000a0a0c10120a12000000000000000000000000000000000006070909040a00000000000000000000000000000003038404850503050000000000000000000000000000000001c1c242c2c142c000000000000000000000000000000000c0e1012180a1800000000000000000000000000000000000808090a040d00000000000000000000000000000000030304868682868000000000000000000000000000000001c20203438143800000000000000000000000000000000001210161a081e00000000000000000000000000000007080a0a0d0e060f0000000000000000000000000000000184048506870308000000000000000000000000000000c24283034383c1c400000000000000000000000000e121a1a1c1c1c1e1e121e000000000000000000000000000a0a0d0e0e0e0f10081000000000000000000000000000038485870707078804088000000000000000000000000001c0c242c34383840204800000000000000000000000000040814141a1e202410240000000000000000000000000001030407090d0f120813000000000000000000000000000000038486868709830a0000000000000000000000000001c24242c3840445020500000000000000000000000000e1212141c1a202226122a000000000000000000000000080b0a0d0d0f12141409150000000000000000000203058686868789098a0a0a060a000000000000000000000142034383840404c5454542c5400000000000000000004040c16161c202222282a2a182c0000000000000000020303090c0d0f1112121414150d1600000000000000000001820204858687880909090a060b8000000000000000c0c101414242830343c3c4c4c54385c0000000000000608080a0a0a14181c1e2426282c2c1e2c000000000000010204060606060a0d0d0f101213140f17000000000001010303830302830585060707080a8a080b800000000181c1c18141418182c2c383838485050504458000e0e100c0c06060c0c0e181620202022262828282828000708030303020202010407080c0c10111112131514150004000202018101008101010284848688090989098a0b0000000000c0000000004080c10182038444844485444580000000000000000000000000a0c101a1c1c222026122e000000000000000000000003040509090d0e0e12130a1700000000000000000000018283838505050789098b058b00000000000000000000004141814181c2c2c3c484c2c5c00000000000000000000060c0808081016181e2026162e0000000000000000000202000102040b0c0c1012140c16000000000000000000000081828286068808888a0a058a000000000000000000000000c1010142430303c40442854000000000000000000000606060c10121418181822162a00000000000000000003040407090b0c0d0d0d11120c140000000000000001818405050586068686868808080709000000008182424282c2c2c302c2c30302c34343838483c0000000612121212141414141212121212121214142420000105060a0a0a0a0a0b0a0a0a0a0a0a0a0a0a0a0a14108101010204038484038404038383840404850505050b0780004001808040c080c080810141c20282428282828503400000000000000000000040204060a0c10100e100e16140000000000000000020202030303030203040405050d06)
  | 5,2 => (4,91,170,0x171b021c00000000000000000000000000000000054646c0c740000000000000000000000000000001415181b041e0000000000000000000000000003848505c6c741878000000000000000000000000080e1015171a1c071f0000000000000000000001c2430404c58607070247c000000000000000608090a0f1015181a1c1d1d0c1e0000000000000001c18282c2c2c485c606c787c307c000000000000000707080b0c0c111517181a1e0c2000000000000000020201c2c30303450605c64703084000000000000000007080b090b12141617181e0b21000000000000000002020303028385860585c682c88000000000000000000090808090c11141515180a2300000000000000000002024242c384c5054606c288c0000000000000000000009090a0c1012131718092400000000000000000000000282430404054646c2090000000000000000000000a0a0c0d151818202209230000000000000000000000000283848546064741c900000000000000000000000000c0c0e14151822072500000000000000000000000002c344c545c64801c94000000000000000000000000000b101516171d062600000000000000000000000000038445458646c189800000000000000000000000c0e1314181c1c22082500000000000000000000000003c3c48646c6c7c1c9800000000000000000000000c101316191b1c20082600000000000000000000040444c60646c7c80882494000000000000000c0f1216181f1f1f202022230c230000000000000002c383c506c6c7c7c808080883090000000000000000d0c0d1212141b1f1f1f21220c250000000000000000020443c444c586c707c7c802c98000000000000000d0e0e11121217181b1b1f220c260000000000000002434343c484c484c5c686c88309c000000000000000009090c10111013141415220b28000000000000000001c24343830484c4c5468882ca0000000000000000004060d0d0e0d10111316220b290000000000000000000141c2028303c4450608828a4000000000000000c0d0e070b0d1011172224280c280000000000000002c343838283038405078889430a4000000000000000000000007090d0f12191d22082a0000000000000000000000000344c44505874941ca80000000000000000000000080b0d0f11141a22082b00000000000000000000000202c3840545c688020ac00000000000000000000080e0f1214171d2128092a0000000000000000000000030344054586c7c9420ac00000000000000000000090a0f1213181c1e23092b00000000000000000002834404c64647084909428a8000000000000080b0f1619191b1e21222528280d28000000000000028284c584c586468787c8c8c9434a400000000000000061115171716181b1e2020200c2a00000000000001038485c60606470788084849834a80000000000000b0d10131717191d1d1f2021220d2b000000000003434384c5858647474787c7c849038ac0000080a0c0e0e1115161a1a1e1e1e20212425112a0001c2424242c3440404c5c5c686c7c7c80808448ac00060708090b0d0c0f131616181c1c1c1c2023122b0001c20241c30383c4c5054586068686c7c848848a807070c0d0d11101012131718181a1c1e21252613280001c2c2434382c3034384c545860646c74848448a40005060a0908080a0b0c1213141818191c1d2112298000c140c181c2424243448505460646474848450a000020400000009091213141516191c1d2121211226000000000282c484c50585864707074848484883c8c0000000000000b0b0d13141616181a1c1c1d1d0d2400000000000000028282838444c505860606868309400000000000000000b0b0d0e10141517181a1f0b250000000000000000010102830384c5050585c6c2c98000000000000000000050a0c0f1013141516190a2600000000000000010282c2c303c404850606c7c309400000000000000000708090c0d0e0f1214151b0b260000000000000000010102028343c3c484c606c2c9800000000000000000304090d0e1010141518190b25000000000000000142c34383c484c5060606470308c0000000000000000070909090c0c12141518190b2400000000000000000000000141c28484c505460209000000000000000000000000008091213141616072300000000000000000000000242c484c505858642084000000000000000007090c0c131416161619190b1e0000000000000000000001c1c2c3440404c5858247c000000000000000000000407080c0d0f101113091f0000000000000000000000820242838383c4050247800000000000000000606090a0b0b0c101114160b1c0000000000000041c242c2c3030304044484c503468000000000000000003080a0a0b0c0c0d0c0c0d0b1c000000000000000000008142424282c2c2028282878000000000000000000000003090909090706060820000000000000000000000000000041418280c14188c000000000000000000000000000000000102010326)
  | 5,3 => (44,130,118,0xf901040d2000000000000383b3e3f41414207460000000000ccccdcececfcfd00211c00000002a2e2f3337383b3c3c0948000000a4acacacc4d0d4e4f0f02924027282a2b2b2f323436393c400c4988909ca4a8a8b0c4d0d0d8e4ec3528020242829292b3033343435390c4b7484a0a4a4a8b4ccd0d0d4e0f0352c000252627272b2e31323436370b4c0000889494a0a4b0c0c4d0d4e02d31f21212527272c2c323435373b0d4b007474889090a0a0b0c8ccd0e03130018181d2222252528313233370c4d54546878788c9094b0bcbccce0353400000001c1d2123262b2c3033094e0000000000007c8c98a8b8c0c81d380000000000021262a2c2e3739074d00000000000000849ca4acc8d01938000000000001e2124292f3134074e0000000000000090a4b0c0e4e8193400000000000272a3435363b3b074b0000000000000098c0c8c8d8d819300000000000000212a2f2f3333064d0000000000000000a8b0c4c4d0153400000000000000000292d2d30044e000000000000000094a4a4b8d41538000000000000023242c2f3236064d00000000000000848498b0b8c41938000000000002020222b2c2f37074e0000000000000090a0b0c0d4dc193400000000000262d303439393a074b000000000000009cacc0d4d4d819300000000000022252c34343537074c00000000000094b4c4c4d0d8d81d2c0000000262c2e3133333637370949889ca4b4c0ccd0d0d0dce0e4e43518023282a2d2f333434343535350c4700849498a4b0bcccd0d0d0d4d43120021232426292b3031343535350c4900009090a0a8b4bcc4c8c8d0d82d2400000232629292c2e2f2f31340a4a0000008894a8a8a8a8b4b4b8c8292c00000222627272a2a2a2a2f320a4b000000808c949498a0acacb8c429300001e2022222325272a2c30300b4c007c7c7c808c90a4acb8c0c4cc312c01f1f2020202125282b2e2f330c4c007c7c7c80808084949ca8b0c43135b1b1c1d2020202124272b2d320d4d0000000074747884848c98a0b82538000000000001e1e202323272f074e000000000000747c8080a0bcc81d3400000000000001e1f1f24292d064e000000000000686c6c80909cb81d3800000000000001d1f24282c30064d0000000000007494a0a4c8d0d01d2c00000000000002326282e3333064c00000000000000788894a0c0c419340000000000000001f262b2b2f054d000000000000000000909c9cac1138000000000000000202323282a054e0000000000000084849494a8cc193400000000000001e1e2222242e064e0000000000006464787c80a8b41d3800000000000001a1b24282b30064d000000000000808c94acc0ccd81d2c00000000000002022292b2d33064c0000000000006c7498a0a8b8cc1d30000000000002224262a2e3135074b000000008490a0a4b8c4ccdce02525c212525282f303136363a3f3f0d46007484888cb0bcbcc8c8dcf0f0311c01c202122282c2c30303237370c4864747c8088a0a0b4b4bcccccd435200001c1f202324282b2c2f2f320b490000747880888c98a4b4b4b8bc2d2581c1f202021272a2b2b2c33370d48006c7c80808490a4acacb0c0d0312591b1e202023282a2a2b2d30320d490050606c78808894a4a4a8b0b4312c0000018181b1f20232929292b0a4d000000006060647074849498a8253c00000000014151519191d21210851000000000000484c4c545864701d4c00000000000000000001314160355)
  | 5,4 => (173,174,23,0x54019f)
  | 6,1 => (5,94,205,0x1a011a00000000000000000000000000000000000000000000d0d810d8000000000000000000000000000000000000000006c6c6c0c70000000000000000000000000000000000000034363638380a38000000000000000000000000000000000001a1a1a1a1c1d061d0000000000000000000000000000000000d8d8d8d8d8d8e838f000000000000000000000000000000646c707070707070782478000000000000000000000000000323434383838383a3a3a143e0000000000000000000000015181a1b1b1d1d1d1d1e1e1e0c1f000000000000000000b0b0b0c8d8e0e0e8e8f0f0f0f0f0f078f000000000000000000585c5c5c6870707070787c7c7c7c7c3c7c000000000000000002e2e303030363a3a3a3a3e404040401e40000000000000000000018181919191c1d1d1e1e202020200e21000000000000000000c0c8c8d0d0d0e0e0f0f8f9090909087908000000000000000000064686868686868747c80808484883888000000000000000000030343636363636363c40404040441c460000000000000000019191b1c1c1c1c1c1c1f21212121230f23000000000000000000000000e0e0e0e0e8e8e90109091110612000000000000000000000000007474747878788080888c8c2c90000000000000000000000003a3c3c3c3c3c3c42464646461846000000000000000000000001c1e1f1f1f1f1f1f222424240c240000000000000000000000000000f90101010101011921205128000000000000000000000000000808080808484848c8c9428940000000000000000000000000003e424242424242424248144c000000000000000000000000000202121222222222222250a26000000000000000000000001010101111919191919192928612800000000000000000000000848484848c8c8c8c8c8c8c8c309800000000000000000000000004244444848484848484848164c000000000000000000000002223232424242424242424240c250000000000000000010919191919191919191919191919187918000000000000000002c88909090909090909090909090903c900000000000000000018404648484a4a4a4a4a4a4a4a4a4a1e4a000000000000000000021212323252525252525252525250e2600000000000000000058586870a8e0e8e8f0f13131313130793000000000000000000003030383c646c747878789898989c389c000000000000000000018181a1e2a30343a3e3e3e4a4a4e1c50000000000000000000b0b0d0d0f14161b1e1e1f1f1f26270f2800000000000000000000000050707080c0e0e0f0f0f1092861480000000000000000000000000283050646470707084889c2ca40000000000000000000000016161a2a32343440444a505018500000000000000000000000009090b0d1517171e222226260c2900000000000000000000000000006060789898e11119191851500000000000000000000000000003034343c64808c8c90a028a800000000000000000000000000016161a1c2a384444484a14560000000000000000000000000000c0c0e0f191d232325280a2b00000000000000000000000060606878c0e10909293939506150000000000000000000000002c2c343850647884989898a030ac00000000000000000000000001c1c1e323e44464c4e4e501656000000000000000000000000f0f1a2021232627272829290c2a0000000000000000007880d8f8f90919293941414141414079400000000000000000040788470888c8890989ca4a4a4a4a43ca4000000000000000002c363e4242464646464e52525252521e5400000000000001010171c1f1f222424242427272828282a112a00000000000000888888c0e0e1011921212121213131314889580000000000000004844606074848c8c8c8c8c8c8c8c9ca840ac0000000000000222424323c42424448484848484850545422540000000000000101312131a1e1e22232424242425252828112b00000000000000009898a0d0d0f91111191919292929294881580000000000000505050506c7c7c8484849094989898a4a444a80000000282a282a2a36363c3c3c444a4c4c4c4c4c50505028500000000151413151515151a1a1a1f23252525252525252514290000000098a0a0a0a000a0a0a0d901191919292931313130a1480004850500000000000005470808084909094989898989858a260000000000000000003838424044464a4a4a4a4a4a4a4a304c0000000000000161d1f2120232323232323232323232323112300000000000000b8b8e8e90101011121212121212121212089200000000000000000000587070707c888c9090909090909038940000000000000000028282c2c343e42444646464646464a1e4a0000000000000000000020213171b1d20202021212119190e26000000000000000000080858b898b0d0e0e0f0f090c8c928793000000000000000404040404505058586838384c64646464449400000000000000404040404242428281216161e1e1e1e22224c0000000000000000002020203120407090a0a0a0a0a0e100f26000000000000000000181818203840404040404040505080792800000000000000810101010101014181818181c28444450448c000000000000002060606060606060606080a0a0e16161c224800000000000000000000001010101010101040507080a0b0d240000000000000000000000000008080810283030303840785918000000000000000000000000808080c0c10141424404848308400000000000000002020202020204080a141822262a2a32203c00000000000000000000101010101020506080b111314160e1f000000000000000000001010101010101828388890a0a0b070f80000000000000000000000808080c0c182c484c5450505034780000000000000000000060606080e262628262a2a282a2a1c38000000000000000000000020404040d0d14130f0b1214140d1d00000000000000000000000008181828484870483038607060f800000000000000000000000000000081018182810101020248400000000000000000000000000000000004080a0a0808040e46000000000000000000000000000000000000203030303030625)
  | 6,2 => (47,133,134,0x115151c0d200000000000000000000004444444604490000000000000000010105111515141924000000000003e3f4144454546464609480000e4f4f4fd050d15191919191918351802f353a3a3e4040424547474747470e47bcbcbcd8d8fcfcfd050d19191d1d1c3d2002f2f30303c3f40404044444646460e49b8b8c0c4e0fd0101050505111111243d2402f2f31323c3e40414141414141480e4a00bcbcc0c8e0ecf501090909090918392ee2e30303237393e4141424242434a0f4b00000000c4c4ccecfcfd05050511202d3000000000000373c3c3f3f3f44454a094c000000000000e0f0f0f10d15212d2c252c00000000000003838384145454949084c00000000000000c8c8c8f9151919182134000000000000000003a434646474b064d000000000000000000000115151d2011380000000000000000000004646484b044e000000000000000001111119212930193400000000000000000000045474749044e000000000000000000000119192128113800000000000000000464647474b4b064d0000000000000115151921212d2d2c212c00000000000004343434648484848084c00000000000001091111111d25252421340000000000000000045454849494a064d00000000000000000000011921212811380000000000000000000004646494a044e0000000000000000010d0d1d25252c19340000000000000000000004647474a044e00000000000000000000011919192411380000000000000000044444447474a064d000000000000011515151521212928212c00000000000004445464646464848084c000000000001010919191919191918253000000000000444547474747474747094b000000010915191d1d1d1d1d1d1d1c2d27e41434545464646464646464646460f4600ecfd0505111d1d1d1d1d1d1d1d1c391c039393b3b414545474747474747470e4800dcdce4e4f5090915151519191918392402525252526262629292e323234340e4900909090909090909898a8c0c0c8c839280242424242424242424272a2a2c300e4b949494949494949494949898a0a8b43d2c000000024242424242424242526290b4c00000000000090909090909090989c25300000000000025252525252525292b094b000000000000008c8c94949494989c213000000000000002121232326262626084d0000000000000000008490909c9c9c193400000000000000000000022252525044e000000000000000000000084909094113800000000000000000202222242828064d000000000000000000000084889494113800000000000000000000021232325044e0000000000000000008488888c9898193400000000000002222222427272729084b000000000000008c8c8c8c94a0a0a0213000000000000002020202323252626084d000000000000000000808090909494193400000000000000000000021232525044e0000000000000000000000889090981138000000000000000001f2123252727064d0000000000000000000000808c9494113800000000000000000000023242626044e00000000000000000080909494a0c419340000000000000252525262d393939084b0000000000000088889898a8cccccc21300000000000020202326282f2f2f33094c00000000000084989cb0b0b0bcbcd0252c000000023272a2a2a2c2c30383a3a0b4984a0a4a4a4a8a8b4c8d0e4ececf4f43d1802529292929292b2e3033393b3c3c0e47008ca8a8a8a8a8a8acb4bce4e8f0f0392222727272a2a2a2b2b2c333a3b3d3d0f48009494949c9cacacacb0bcececf0f03926424242525282a2c2c2c35353c3c3c0f4900909090909098a4acacb4c4c4d8f0392c00025252525252526282a2c2e2e320d4d00000000000094949498989ca8b0b4253c00000000000000000262626272a2b06510000000000000000000000949c9c9c114c000000000000000000000002426260355)
  | 6,3 => (179,180,23,0x6b019f)
  | 7,1 => (49,137,167,0x8e0290000000000000000000000000000000011919200d2000000000000000000000000000000222222238224800000000000000000000000004545454545480649000000000000000000008a8c8c8c8c8c8c909012900000000000000000011111191919191919191829240000000000000222222a2a3a3a3a3a3a3a3a38624800000004143434546464747474747474747470f4882828282888c8c8c8c8c8c8c8c8c8c8c8c8c8c268d0109090909151d1d1d1d1d1d1d1d1d1d1d1d1c4d1c000000021a1a323a3a424242424242424242407a4000000000000004646484848484848484848480c4900000000000000008e929292929292929292921692000000000000000001212525252525252525282928000000000000000002324242424242424242505258000000000000000000000494949494949494b084b000000000000000000000000009292929294940c9800000000000000000000000001212121292d2c193000000000000000000000023232324a5a5a5a584258000000000000000000000000047474a4c4c4c064c000000000000000000000000000090909698980a9a000000000000000000000000012125252d2d34193400000000000000000000000000024a4a4a4a602a700000000000000000000000000484a4a4a4a4d064e00000000000000000000008c92949496969a9a109a0000000000000000000000000001252d2d2d2c15380000000000000000000000000000026262626022700000000000000000000000000004c4c4c4c4c054d000000000000000000000096969696969696961096000000000000000000000000013131313131301930000000000000000000000000000262626262602a6800000000000000000000000004a4a4b4b4b4d064d00000000000000000000000000008e929292980a9c00000000000000000000000001191919192934193800000000000000000000023a3a3a3a3a5a6a6842680000000000000000000000000484848484b4b064e000000000000000000000000009090909090980c9c0000000000000000000001252525252525313021340000000000000000024a4a4a4a4a4a4a5a5a58525800000000000000000484848484848484848480a4c00000000000000009292929292929292929292169800000000000001252525252525252525252524312c000000024242424242424242424242424242407a4c6464646464646464646464646464646464646134678787878787878787878787878787878787878268e00000000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e83d2000000000000001c9c9c9c9c9c9c9c9c9c9c9c8624800000000000000039393939393939393939390b49000000000000000000747474747474747474741494000000000000000000dcdcdce4e4e4e4e4e4e4292c0000000000000000000001b1b1c9c9c9c9c9c842580000000000000000000000000363a3a3a3a3a064c000000000000000000000000006e6e747474740c980000000000000000000000d4d4dcececececec212c00000000000000000000000001a9c1e1e1e1e03260000000000000000000000000000363939393b054d000000000000000000000000006a6e6e6e70700c9a0000000000000000000000000000d8d8d8d8d8153800000000000000000000000001b1b1b1b1b1b032700000000000000000000003737373737373737084d00000000000000000000000000006c6c6c6c6c0a9c000000000000000000000000000000d8d8d8d811380000000000000000000000000001b9b9b9b9c82a68000000000000000000000353537373838393c084b000000000000000000000000006a70707070740c980000000000000000000000000000d8e4e4e4e4153400000000000000000000000001a9b9b9c9c9d032680000000000000000000000000003636373a3a054e000000000000000000000000006c6c6c7076760c9c0000000000000000000000dcdcdcdce4f0f0f0213400000000000000000000000001b9b9c1d1d1d032700000000000000000000000000383839393939064e00000000000000000000006e72727272727272109a000000000000000000e0e8e8e8e8e8e8e8e8f0292c000000000000000001c1c9c9c9c9c9c9c9c9d05260000000000000000393939393939393939393b0b4c00000000000000747474747474747474747878189600000000e8e8e8e8e8e8e8e8e8e8ececf0fcfc3d25d9d9d9d9d9d9d9d9d9d9d9d9d9ea02020202109a33c3c3c3c3c3c3c3c3c3c3c3c3c3c3e4141414113470000000076767676767676767678787a7e7e821e9200000000000000ececececececececf4f4f8f8312c000000000000000001e1e1e1e1e1e1e1e1f1f0526800000000000000000003a3a3c3c3c3c3c3c3d094f00000000000000000000000000747a7a7a7a7a0ca2000000000000000000000000000000ecf8f8f8114c00000000000000000000000000000001d1e1e01aa8000000000000000000000000000000000003b0157)
  | 7,2 => (185,186,24,0x82019f)
  | 8,1 => (178,179,24,0x8f019f)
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
    verifyStage_of_rows (every_append 28 (every_append 61 (every_zero _))),
    verifyStage_of_rows (every_append 8 (every_append 12 (every_append 27 (every_append 82 (every_zero _))))),
    verifyStage_of_rows (every_append 170 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 62 (every_zero _)),
    verifyStage_of_rows (every_append 12 (every_append 34 (every_append 11 (every_append 44 (every_zero _))))),
    verifyStage_of_rows (every_append 8 (every_append 6 (every_append 10 (every_append 31 (every_append 16 (every_append 12 (every_append 67 (every_zero _)))))))),
    verifyStage_of_rows (every_append 206 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 35 (every_append 26 (every_zero _))),
    verifyStage_of_rows (every_append 14 (every_append 22 (every_append 17 (every_append 6 (every_append 34 (every_zero _)))))),
    verifyStage_of_rows (every_append 5 (every_append 4 (every_append 4 (every_append 7 (every_append 19 (every_append 9 (every_append 24 (every_append 8 (every_append 52 (every_zero _)))))))))),
    verifyStage_of_rows (every_append 177 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 21 (every_append 14 (every_append 6 (every_append 20 (every_zero _))))),
    verifyStage_of_rows (every_append 13 (every_append 15 (every_append 9 (every_append 12 (every_append 5 (every_append 4 (every_append 7 (every_append 26 (every_zero _))))))))),
    verifyStage_of_rows (every_append 1 (every_append 7 (every_append 4 (every_append 5 (every_append 19 (every_append 10 (every_append 9 (every_append 19 (every_append 7 (every_append 49 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 174 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 12 (every_append 5 (every_append 7 (every_append 8 (every_append 6 (every_append 9 (every_append 6 (every_append 4 (every_append 4 (every_append 6 (every_append 8 (every_append 19 (every_zero _))))))))))))),
    verifyStage_of_rows (every_append 6 (every_append 3 (every_append 3 (every_append 6 (every_append 19 (every_append 8 (every_append 14 (every_append 17 (every_append 5 (every_append 52 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 180 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 6 (every_append 3 (every_append 3 (every_append 10 (every_append 17 (every_append 6 (every_append 13 (every_append 18 (every_append 5 (every_append 56 (every_zero _))))))))))),
    verifyStage_of_rows (every_append 186 (every_zero _)),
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

namespace N159

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 205 | 4 => 176 | 5 => 173 | 6 => 179 | 7 => 185 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 15 | 3 => 33 | 4 => 61 | 5 => 84 | 6 => 107 | 7 => 130 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 159 := by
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

theorem nd {A : Finset ℕ} (c : Ctx A 159 cb) {j hi F : ℕ} (x : Cov A j F (cb (j+1)) hi)
    (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 1 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 15)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33)

theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61)

theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84)

theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84) (Nat.pow 2 107)

theorem comp6 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl, show cb 6 = 107 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 6 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84) (Nat.pow 2 107) (Nat.pow 2 130)

theorem comp7 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl, show cb 6 = 107 from rfl, show cb 7 = 130 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 159 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 7 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

def b157_146_131 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 84 130) (R4 c 130 131))⟩

def b157_146_133 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 84 119) (R4 c 119 133))⟩

def b157_146_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

def b157_146_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 118) (cj (R4 c 118 134) (R4 c 134 135)))⟩

def b157_146_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b157_146_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 130) (R4 c 130 137))⟩

def b157_146_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 132) (R4 c 132 138))⟩

def b157_146_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 139))⟩

def b157_146_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 140))⟩

def b157_146_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 141))⟩

def b157_146_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 128) (R4 c 128 142))⟩

def b157_146_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 143))⟩

def b157_146_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 130) (R4 c 130 145))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (cp (b157_146_131 c).out) (cj (R5 c 132 133) (cj (cp (b157_146_133 c).out) (cj (cp (b157_146_134 c).out) (cj (cp (b157_146_135 c).out) (cj (cp (b157_146_136 c).out) (cj (cp (b157_146_137 c).out) (cj (cp (b157_146_138 c).out) (cj (cp (b157_146_139 c).out) (cj (cp (b157_146_140 c).out) (cj (cp (b157_146_141 c).out) (cj (cp (b157_146_142 c).out) (cj (cp (b157_146_143 c).out) (cj (R5 c 144 145) (cp (b157_146_145 c).out))))))))))))))))))))))))))))))⟩

def b157_147_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

def b157_147_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 135))⟩

def b157_147_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b157_147_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 137))⟩

def b157_147_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b157_147_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 139))⟩

def b157_147_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 140))⟩

def b157_147_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 138) (R4 c 138 141))⟩

def b157_147_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 142))⟩

def b157_147_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 143))⟩

def b157_147_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 144))⟩

def b157_147_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 143) (R4 c 143 146)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 117) (cj (R5 c 117 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b157_147_134 c).out) (cj (cp (b157_147_135 c).out) (cj (cp (b157_147_136 c).out) (cj (cp (b157_147_137 c).out) (cj (cp (b157_147_138 c).out) (cj (cp (b157_147_139 c).out) (cj (cp (b157_147_140 c).out) (cj (cp (b157_147_141 c).out) (cj (cp (b157_147_142 c).out) (cj (cp (b157_147_143 c).out) (cj (cp (b157_147_144 c).out) (cj (R5 c 145 146) (cp (b157_147_146 c).out))))))))))))))))))))))))))))))⟩

def b157_148_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

def b157_148_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 128) (R4 c 128 135))⟩

def b157_148_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b157_148_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 119) (cj (R4 c 119 136) (R4 c 136 137)))⟩

def b157_148_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b157_148_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 119) (cj (R4 c 119 132) (R4 c 132 139)))⟩

def b157_148_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 140))⟩

def b157_148_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 128) (R4 c 128 141))⟩

def b157_148_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 142))⟩

def b157_148_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 143))⟩

def b157_148_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 129) (cj (R4 c 129 143) (R4 c 143 144)))⟩

def b157_148_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 145))⟩

def b157_148_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 143) (R4 c 143 147)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_148 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b157_148_134 c).out) (cj (cp (b157_148_135 c).out) (cj (cp (b157_148_136 c).out) (cj (cp (b157_148_137 c).out) (cj (cp (b157_148_138 c).out) (cj (cp (b157_148_139 c).out) (cj (cp (b157_148_140 c).out) (cj (cp (b157_148_141 c).out) (cj (cp (b157_148_142 c).out) (cj (cp (b157_148_143 c).out) (cj (cp (b157_148_144 c).out) (cj (cp (b157_148_145 c).out) (cj (R5 c 146 147) (cp (b157_148_147 c).out)))))))))))))))))))))))))))))))))⟩

def b157_149_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 132) (R4 c 132 136))⟩

def b157_149_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 137))⟩

def b157_149_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b157_149_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 124) (R4 c 124 139))⟩

def b157_149_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 140))⟩

def b157_149_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 125) (cj (R4 c 125 140) (R4 c 140 141)))⟩

def b157_149_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 142))⟩

def b157_149_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 137) (R4 c 137 143))⟩

def b157_149_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 137) (R4 c 137 144))⟩

def b157_149_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 139) (R4 c 139 145))⟩

def b157_149_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 146))⟩

def b157_149_148 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 143) (R4 c 143 148)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_149 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 117) (cj (R5 c 117 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b157_149_136 c).out) (cj (cp (b157_149_137 c).out) (cj (cp (b157_149_138 c).out) (cj (cp (b157_149_139 c).out) (cj (cp (b157_149_140 c).out) (cj (cp (b157_149_141 c).out) (cj (cp (b157_149_142 c).out) (cj (cp (b157_149_143 c).out) (cj (cp (b157_149_144 c).out) (cj (cp (b157_149_145 c).out) (cj (cp (b157_149_146 c).out) (cj (R5 c 147 148) (cp (b157_149_148 c).out))))))))))))))))))))))))))))))))⟩

def b157_150_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 135))⟩

def b157_150_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 137))⟩

def b157_150_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 138))⟩

def b157_150_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 128) (R4 c 128 139))⟩

def b157_150_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 132) (R4 c 132 140))⟩

def b157_150_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 120) (cj (R4 c 120 131) (R4 c 131 141)))⟩

def b157_150_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 142))⟩

def b157_150_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 120) (cj (R4 c 120 132) (R4 c 132 143)))⟩

def b157_150_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 132) (R4 c 132 144))⟩

def b157_150_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 144) (R4 c 144 145)))⟩

def b157_150_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 129) (cj (R4 c 129 143) (R4 c 143 146)))⟩

def b157_150_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 147))⟩

def b157_150_149 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 143) (R4 c 143 149)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_150 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 150))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (cp (b157_150_135 c).out) (cj (R5 c 136 137) (cj (cp (b157_150_137 c).out) (cj (cp (b157_150_138 c).out) (cj (cp (b157_150_139 c).out) (cj (cp (b157_150_140 c).out) (cj (cp (b157_150_141 c).out) (cj (cp (b157_150_142 c).out) (cj (cp (b157_150_143 c).out) (cj (cp (b157_150_144 c).out) (cj (cp (b157_150_145 c).out) (cj (cp (b157_150_146 c).out) (cj (cp (b157_150_147 c).out) (cj (R5 c 148 149) (cp (b157_150_149 c).out)))))))))))))))))))))))))))))))))))⟩

def b157_151_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 132) (R4 c 132 136))⟩

def b157_151_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 138))⟩

def b157_151_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 140))⟩

def b157_151_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 141))⟩

def b157_151_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 142))⟩

def b157_151_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 125) (cj (R4 c 125 139) (R4 c 139 143)))⟩

def b157_151_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 144))⟩

def b157_151_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 125) (cj (R4 c 125 138) (R4 c 138 145)))⟩

def b157_151_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 146))⟩

def b157_151_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 84 132) (cj (R4 c 132 144) (R4 c 144 147)))⟩

def b157_151_148 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 84 137) (R4 c 137 148))⟩

def b157_151_150 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 150 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151)) (Nat.pow 2 150))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 143) (R4 c 143 150)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_151 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 151 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 151))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b157_151_136 c).out) (cj (R5 c 137 138) (cj (cp (b157_151_138 c).out) (cj (R5 c 139 140) (cj (cp (b157_151_140 c).out) (cj (cp (b157_151_141 c).out) (cj (cp (b157_151_142 c).out) (cj (cp (b157_151_143 c).out) (cj (cp (b157_151_144 c).out) (cj (cp (b157_151_145 c).out) (cj (cp (b157_151_146 c).out) (cj (cp (b157_151_147 c).out) (cj (cp (b157_151_148 c).out) (cj (R5 c 149 150) (cp (b157_151_150 c).out)))))))))))))))))))))))))))))))))))⟩

def b157_152_134 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 134))⟩

def b157_152_135 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 135))⟩

def b157_152_136 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 136))⟩

def b157_152_137 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 137))⟩

def b157_152_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 138))⟩

def b157_152_139 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 84 131) (R4 c 131 139))⟩

def b157_152_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 140))⟩

def b157_152_141 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 141))⟩

def b157_152_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 142))⟩

def b157_152_143 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 84 129) (R4 c 129 143))⟩

def b157_152_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 144))⟩

def b157_152_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 119) (cj (R4 c 119 132) (cj (R4 c 132 141) (R4 c 141 145))))⟩

def b157_152_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 146))⟩

def b157_152_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 84 119) (cj (R4 c 119 133) (cj (R4 c 133 139) (R4 c 139 147))))⟩

def b157_152_148 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 84 130) (cj (R4 c 130 144) (R4 c 144 148)))⟩

def b157_152_149 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R4 c 84 131) (cj (R4 c 131 145) (R4 c 145 149)))⟩

def b157_152_151 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 151 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152)) (Nat.pow 2 151))) :=
  ⟨nd c (cj (R4 c 84 131) (cj (R4 c 131 145) (R4 c 145 151)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_152 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 152 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 152))) :=
  ⟨nd c (cj (R5 c 107 111) (cj (R5 c 111 114) (cj (R5 c 114 116) (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b157_152_134 c).out) (cj (cp (b157_152_135 c).out) (cj (cp (b157_152_136 c).out) (cj (cp (b157_152_137 c).out) (cj (cp (b157_152_138 c).out) (cj (cp (b157_152_139 c).out) (cj (cp (b157_152_140 c).out) (cj (cp (b157_152_141 c).out) (cj (cp (b157_152_142 c).out) (cj (cp (b157_152_143 c).out) (cj (cp (b157_152_144 c).out) (cj (cp (b157_152_145 c).out) (cj (cp (b157_152_146 c).out) (cj (cp (b157_152_147 c).out) (cj (cp (b157_152_148 c).out) (cj (cp (b157_152_149 c).out) (cj (R5 c 150 151) (cp (b157_152_151 c).out))))))))))))))))))))))))))))))))))))⟩

def b157_153_138 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 138))⟩

def b157_153_140 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 140))⟩

def b157_153_142 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 84 133) (R4 c 133 142))⟩

def b157_153_144 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 84 134) (R4 c 134 144))⟩

def b157_153_145 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 84 137) (R4 c 137 145))⟩

def b157_153_146 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 84 135) (R4 c 135 146))⟩

def b157_153_147 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 84 129) (cj (R4 c 129 142) (R4 c 142 147)))⟩

def b157_153_148 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 84 136) (R4 c 136 148))⟩

def b157_153_149 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R4 c 84 122) (cj (R4 c 122 136) (cj (R4 c 136 142) (R4 c 142 149))))⟩

def b157_153_150 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 150 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150))) :=
  ⟨nd c (cj (R4 c 84 139) (R4 c 139 150))⟩

def b157_153_152 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 5 152 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152))) :=
  ⟨nd c (cj (R4 c 84 135) (cj (R4 c 135 149) (R4 c 149 152)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b157_153 {A : Finset ℕ} (c : Ctx A 159 cb) : Holds (¬ St A 6 153 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)) (Nat.pow 2 153))) :=
  ⟨nd c (cj (R5 c 107 112) (cj (R5 c 112 115) (cj (R5 c 115 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (b157_153_138 c).out) (cj (R5 c 139 140) (cj (cp (b157_153_140 c).out) (cj (R5 c 141 142) (cj (cp (b157_153_142 c).out) (cj (R5 c 143 144) (cj (cp (b157_153_144 c).out) (cj (cp (b157_153_145 c).out) (cj (cp (b157_153_146 c).out) (cj (cp (b157_153_147 c).out) (cj (cp (b157_153_148 c).out) (cj (cp (b157_153_149 c).out) (cj (cp (b157_153_150 c).out) (cj (R5 c 151 152) (cp (b157_153_152 c).out)))))))))))))))))))))))))))))))))))⟩

theorem s157 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 157)
    (hlo : ∃ x ∈ C, 146 ≤ x) (hhi : ∀ x ∈ C, x ≤ 153) :
    ∃ S ⊆ insert 159 (insert 157 C), ∃ T ⊆ insert 159 (insert 157 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 157 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 130 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  exact cj (cp (b157_146 c).out) (cj (cp (b157_147 c).out) (cj (cp (b157_148 c).out) (cj (cp (b157_149 c).out) (cj (cp (b157_150 c).out) (cj (cp (b157_151 c).out) (cj (cp (b157_152 c).out) (cp (b157_153 c).out))))))) a (by omega) (by omega) hf hst

end N159

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx hall _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N159.s157 C hC hsub hx hall
