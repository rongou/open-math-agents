import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  | 1,1 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019402)
  | 1,2 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019403)
  | 1,3 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019404)
  | 1,4 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019405)
  | 1,5 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019406)
  | 1,6 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019407)
  | 1,7 => (1,2,1193,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019408)
  | 1,8 => (1,2,17,0x1019c)
  | 2,1 => (1,8,105,0x4040404100400000000000404040404040c040000000002020202020202070300000000000000000000018081c040404040404040404040430100000040404040404040404120800000002020202020202020803)
  | 2,2 => (1,16,105,0x404040c040000000000000000040404060400000000000000000102020303000000000000000000000000000000000000000040404041014100000000000000004040404080a000000000000020202020305060000000000000000000182010300000000000000404040410141c00000000040404040404080e0e0000020202020202020205090600000000000000000000018083c0404040404040404040404301c0000040002040404040404120c00000002020202020202020804)
  | 2,3 => (1,32,105,0x4040804000000000000000000040404040000000000000000000202020300000000000000000000000000000000000000000000004040814000000000000000204040a080a0000000000000000020203030600000000000000000000020083800000000000000040404101020000000000000020404040c0a100000000000000002020306040900000000000000000001820105000000000000000040410181028000000000000000404040808160000000000000001020202040b000000000000000000030481050000000000004000404101c182c000000000000000404040a08180000000000000002030303040c000000000000000001818201868000000000000040404101414340000000004020004040a0c0e180000000002000000020306070d00000000000000000181830186800000000040404041010181c30000404040404040808080e14140000020202000202020205090b00000000000000000000018085c0000000000040404040404302800000000000404040404040c1000000001000002020202020805)
  | 2,4 => (1,58,97,0x1010600000000000000000002008380000000000000000041408200000000000000004040a061200000000000000020203030a0000000000000000020401050000000000000000410200c2c0000000000000004040c061800000000000000000206020d000000000000000102040186800000000000000000c18083800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000000040a141c081e0000000000000003080c031000000000000000020385018880000000000000410141c1048000000000004040a0a0c0a2400000000000202030307051300000000000000000183810a0000000000000000414240c500000000000000000040c042a00000000000000020509031500000000000002038406020a0000000000004101420301454000000000404040a0a120c2c0000000002030303070c061600000000000181820385028b800000004040010101c201c5c0000000004040a0c12180c2c0000000000020305080a051700000000000181828304028b800000000040c0c1818181858000002040608080e1820102800000000010202050a0e061500000000000000000304810b0000000000000040c1c28105800000000000000040a10062e00000000000003030306041700000000000081820202028b0000000000000000410100c5c0000000000000002080c062e00000000000003020207041600000000000001820384020a00000000000000410141c105400000000000004080a10082a0000000000020205050805140000000001818182830403094040404080c10181818242c3c0402000002040606080e14200000000000000002020403100000000000000000000180878000000000000000404040c34000000000000000002040414000000000002020202020506)
  | 2,5 => (8,88,98,0x1804780000000000000000060a021f00000000000000c1c282c107c000000000406080b0f12061e00000000410101c203c4c1c7c00000000020505060d11062000000000000080c1c2c3c1484000000000003060a0e13052100000000000000c202c44108800000000000000060a0e0323000000000000010242838108c0000000000000004070b032400000000000000014283c0c90000000000004090d1012052300000000000001c2c3840109000000000000005070a0d04250000000000000001c2c380c940000000000000000060c0226000000000000000141c280c98000000000004050708080525000000000000c0c141818149800000000000003030407042600000000000000814344c109400000000000b101317170523000000000001c2c485c5c1490000000000003090e1317052500000000000001c24445410980000000000020a0d1215052600000000000000c2c4050109c00000000000000060b0f032800000000000001824304010a00000000000000307080c042900000000000000c14202810a40000000004050608090a0628000000000001414181c2414a40000000000030203050a052a00000000000000008242c0ca800000000000000000308022b000000000000000000c1c08ac0000000000000002060f032a000000000000000000c2c08ac00000000000000010609032b00000000000000c1c283c10a80000000005070a0f10140628000000000001824343c4c14a4000000000003070a0d11052a00000000000102428385014a800000000000407080b11052b0000000000c141c24283818ac000002050508080b0f11082a000000c0c0c181818243820ac00000003030304080c0f072b0000000040c14242434381ca80001000507090b0d1013092800000000014182428344018a4000000000407080a0e0f062900000081414202024283420a0000205050708090b0b0c092681414181c20283440505c2c8c0003040506080a0d1017092400000000c1014141c34441c9400000000000305070d110525000000000000008101c34109800000000000000000509022600000000000000814283410940000000000000002060a03260000000000000000814200c98000000000000020303070425000000000000008141414108c000000000000000003030224000000000000000000808089000000000000000000000000000000000000000000002004840000000000000006090a031e0000000000000000c1c200c7c00000000000000050708031f00000000000000c141824107800000000000304070709051c0000000040808141414141c6c00000000000000030302031d)
  | 2,6 => (45,128,84,0x170147000000000000017170248000000000001717170349000000012151717170549000000f1013171717064a0000a0d0e11121717074b6090b0c0f10141717094b307080a0d0e111717094c000060a0b0c121717074c007090a0f13171717084b00005090b0f171717074c0000007090d111717064d00000070b0d171717064d000000009090d1117054e0000000070a0e1717054e00000070b0e171717064d0000005090b0f1017064e0000000080b0e1117054e00000000c0f111717054d000000c1717171717064b00000000b17171717054c00000000017171717044d00000000000171717034d00000000000000017014e00000000000000017014e000000000000c1717034d00000000000000017014e00000000000000017014e000000000000d0f10034d00000000d0e101011054b00000000c0e0f0f0f054c000000b0c0d0e0e10064c00000000a0c0e1117054b00000080d10171717064980b1017171717171709460090d17171717171708470000a0d171717171707480000000171717171705490000000171717171705490000000000d171717044a00000000000171717034b00000000000171717034b000000000000b1717034c000000000000c1717034c00000000017171717044b00000000000171717034c000000000000a1717034d00000000000001717024d00000000000000017014e00000000000000a0d024e000000000000a0e17034d00000000000070c0f034e00000000000070a0f034e00000000006090b0d044d000000709090a0b0c064b0000000080808090b054c0000000060707090a054d0000000000007080a034d0000000000000000000000000000000000000000000000000000000000b014d00000000000000000000000000000000000000000000000000000000000000000000000000000017014b0000000000000000c014c0000000000000000b014c0000000000006080b034b000000006090c0f170549007080c0e12171717084600000090c1017171706470000000090d101717054800000060a0e0e171706480000000000a0c101704490000000060a0e1017054900000080c0e12171706480000004080d0e1017064900000050b0c0d1117064900006090a0d0f101407480000307080b0c0e11074900000000506090a0d054b00000000000040708034d00000000000000205024f)
  | 2,7 => (169,170,21,0x17019c)
  | 3,1 => (1,16,105,0x404080400000000000000000204040604000000000000000102030304030000000000000101018181828200000000000000c101010101410000000000004060808080a0c0a000000000102030303030507060000000000000000000203010300004040404040404040414281e020202020202040404040c180e000000000102020303060607060000000000010181818181830380000000000080c10101010181c00000000060808080808080e0c00030303030303030303030a04)
  | 3,2 => (1,32,129,0x40404000000000000000000000000040404040000000000000000000000000303020300000000000000000000000181818182000000000000000000000000c10100c14000000000000000000000608080a080a0000000000000000000000020306030600000000000000000000000000030083800000000000000000000000004140820000000000000000000000004041006100000000000000000000000020307030900000000000000000000000101820185000000000000000000000001014240c280000000000000000000000060a0c06160000000000000000000001050609040b000000000000000000828303050503050000000000000000004141c1c1c1c182c000000000000000004040a0e0e100c180000000000000102030306060809080c000000000000010001818181838484068000000000000000c0c0c10101c241c34000000000004060808080808101412180000000000010203030303030509090d00000000000000000000000202040186800000400000000000004041414243032000000000000000402040c0c12121e140000000000000000000202030606050b0000000000000000010081818181830580000000000000000040810101010182800000000000000040806080808080e1000000000030202030303030303030a05)
  | 3,3 => (1,61,97,0x10082000000000000000000c10081400000000000000000206040c00000000000000020306030600000000000000000003808380000000000000000041c08200000000000000000040c041200000000000000000003010a000000000000000002050105000000000000000000c24082c0000000000000000000c021800000000000000000407020d000000000000000003860106800000000000000001424083800000000000000000e12041e0000000000000306080c040f00000000000101820484828800000000000000c202838104000000000080c14161c1e0c1e000000000505070b0b0c06100000000000028204050682888000000000010181c1c341448000000000a0a0c10181e0c240000000303050608090f071300000001818181830486838a0000000000c10101c243c1850000000000606080808140c2a0000000000000303080d041500000000000003050609020a0000000000000101c2c441054000000000000040c0c18082c0000000000000303080f041600000000000000020406018b8000000000000000c1c240c5c0000000000000a0c1c24082c00000000000000060b0e031700000000000003038506020b80000000004141824304818580000000c0e181e1e26260e280000000406090b0c1010071500000000820404048606838b0000000081020282828281c5800000002060a100e0e160e2e00000101010406080b0c081700000001030305050606838b00000000018181c1c2830185c00000008080c0e0e161a0e2e00020205040608080b0d091601010183838404040607050a0000c0c101018181c20342454040606080808080a1012142b0101020002030306070a0b1400000000018202040385830900000040c0c141c203030203c000000000002060a10120a200000000000000202060604100000000000000181818182078000000000004040c10101434000000000206060808080c1400000000000001020303040a)
  | 3,4 => (11,100,99,0x70c02150000000000000000e1822062c00000000000001c283044105c00000000000204050609028c000000000000507070d110519000000000080c10161e280c3200000000000101c20385414680000000000000204068a020d800000000000003070810041c0000000000006080814280a380000000000000000c203c0c7400000000000000000387010f000000000000000040911031e000000000000000001220043e00000000000000024303c0c7c00000000000385070a8e028f00000000000030609131b051f0000000000000000a1c2c06400000000000000001c2c440c840000000000000004080c0190800000000000000070c150322000000000000000000020024600000000000000000003c048c000000000000000000048092000000000000000000715022400000000000001824303c084600000000000001c34506410900000000000000005070b01928000000000000000a0f140325000000000000000000e1c044c000000000000000001c4c089800000000000000080b8d019280000000000000010141a0326000000000000020262e2e084c000000000344050506c7c189405058688090b8e8e8f910511800000b0d1316181a1d1e08240000000001e262a3036380c4a0000000003038485060641898000000000687080a0a8b0313000000002070d0d1113150727000000000020a181a222a0c50000000000001c3444486414a00000000000038607088b0294800000000070a0d11121906290000010141a1c22283038105000000001c2838384c50681ca400000002040586888a0d0395000000306080a0f12141c082a0000000040e141a20222e0e56000000018202c38404c601cac020304050586880a098d0515006060707090b0c0e0f170a2b8080c0a0e12101618181e1656c0c1410141c202c3444642ca8010283040587080c0d0f8514000020306080b0f12191d09290000002060a10141e202e1054000000000001c2c344c6814a80000000000020485878a82958000000000005070c0d12052b0000000080a12121424320e5400000000000000014204c0cac00000000000000030809819580000000000000007090f032a000000000000e182030380a50000000000000020284c5810a40000000000000305080a821480000000000000a0f1214042800000000014161c242a300c4c018242c384858606c7478288c00000405870a0a0c0d8d84120000000000b11111514160625000000010141c22242c2a0e4a00000000018282c38484c1898000000000304858607880313000000000060a0c0d0d0d0625000000000000e140c0e160a4c000000000000004102034109800000000000083858708029280000000208090d0d10110723000000000000c0e161c200a48000000000000c20243438149000000000820385058708839180002040708080c0c0e100921402080a0e14161818120c163e0000000040c1c202420181c840000000000000002838281920000000000000000002030226)
  | 3,5 => (59,149,94,0xa00504000000000000000282802420000000000000088a0a00d0c000000000001b1f20280444000000005460687484a0191000000111217181b2028074500003038405058647ca0211870a0c0d1214171c1f280a46000024303c444c6470a0211c000000b0d1015181a1d07470020283444545c6878a02518000000a0c1013161b2807470000001c2c344040506c1d2000000070a0c0e12161a0748000000001c202c3c506019240000006070a0d11161b07490000141c2c3044546ca021200000000070a0f13171c064900000000182c405464a0192400000060c1215181b28074800243c546064a0a0a0a025180000b1014161928282808470000002c404c5464a0a01d2000000090d111317282807490000002c40445064a0a01d24000000a0d0e13162828074a000000242c303c445ca01d2c0000000090b0d101728064b000000000000003048580d3000000000000000d1117034c0000000000003848a0a0112c0000000000000001428024c000000000000000000a005340000000000000000028014d00000000000000000048053800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028014d000000000000a0a0a0a0112c0000000000000282828034c0000000000000000a0a009340000000000000002828024d000000000000000000a005380000000000000000028014e000000000000000000a00534000000000000000000000000000000000000000000000000000000000000000028014d00000000000000a0a0a00d2c0000000000000002828024c00000000000000a0a0a00d300000000000028282828044b00000000a0a0a0a0a0a0192682828282828282828280a460000a0a0a0a0a0a0a0a0211c0000016282828282828074800000000a0a0a0a0a0a01924000000028282828282806490000000050a0a0a0a0a01928000000000161a282828054b00000000445c6ca0a0a0192c00000000012161c2828054c000000000044606c747c153000000001117191c1d1f064b00000000004854686c7815300000000000f1417181d054d000000000044545c6c7c15340000000000f1315181d054e00000000003c48506074153800000000f1013191f28064d0000000034404c58708819380000000000f13181d22054e000000304454647884a01d3400d13171c1d21232828094b000034485c6c788488a02130000001014191d202128074d000038485868707884a02134000000d1418181b1d21074e000000344854607078a01d3800a0e1113171b1e2028094d00002c38404c606c74a02138000000c0f1517191c1f074e0024304450586c707884253400000090f1214181a1c074f0000000020344044585c1944000000000070b0e10130553000000000000002024340d5400000000000000000060157)
  | 3,6 => (205,206,22,0x28019c)
  | 4,1 => (1,32,210,0x101010000000000000000000000000000000000000000000000808080800000000000000000000000000000000000000000002030303030000000000000000000000000000000000000000000000c1008100000000000000000000000000000000000000000000303040305000000000000000000000000000000000000000000c10141410140000000000000000000000000000000000000004050506060506000000000000000000000000000000000000010141418181c181c00000000000000000000000000000000000506060607070707080000000000000000000000000000000041414181c1c1c202024200000000000000000000000000000000004040606060608090809000000000000000000000000000000000000414141c1c1c241c2800000000000000000000000000000000000104050708080a070a0000000000000000000000000000000000000101014202424182c000000000000000000000000000000000000030306070a0a060b00000000000000000000000000000000000001018202828281828000000000000000000000000000000000000010507090a0b060b000000000000000000000000000000000000008081820282c1830000000000000000000000000000000000003030308090a0c070c00000000000000000000000000000000000080c081020202c1c3400000000000000000000000000000000030202030404090c080d000000000000000000000000000000000040c1014142430302030000000000000000000000000000000010202040506060a0a090d0000000000000000000000000000000080c1018181818182c2434000000000000000000000000000305050607070707070a0b0b0c0000000000000000000000c1010141c18181414181c24242838280000000000000000000204050506060603030405050606060f0b000000000000000080808141818180c080c08081010141818442c000000000000000105040703020000000101020205050607110a000000004040c0c100804000000000004081410101818181854220201020201000000000000000001030302020204040404041905)
  | 4,2 => (1,60,146,0x30105000000000000000000000000000001010081800000000000000000000000000000406020600000000000000000000000000000181c081c000000000000000000000000000607080308000000000000000000000000010141820102400000000000000000000000004060609040a0000000000000000000000000181c202810280000000000000000000000000407080b040b00000000000000000000000000010242c0c300000000000000000000000000303090a040d0000000000000000000000000001c28340c340000000000000000000000000005080c030e0000000000000000000000000000820300c3c00000000000000000000000003070b0e040f000000000000000000000000010102830104000000000000000000000000005080b0d041000000000000000000001014182c343c3c1c3c000000000000000000000405080b0e100610000000000000000000000000014243840104400000000000000000000000005070e0f041200000000000000000000000081c2c344814480000000000000000000000000709091004130000000000000000000000000101c283c1050000000000000000000000003080a0b130514000000000000000000000001420282c40145400000000000000000006070a0b0c0d130715000000000000000102024283034444c50245000000000000403090a0a0b0d0d0d11120b150000000000000141c20242c302c34383828580000000000000507080c0b0a0c0e0e130a16000000000000004181c242020282c343c285c000000000000030307080808090b0e130a170000000001008101c1c1c202c34384c5430580000000000010301010604080b0e0e110b1700000000000040000000018242c343c482c5c000000000000000002000a0c0e0f1313081600000000000001420242834343c484c50285000000000000000000505060b0d0e101008150000000000000000000040c182c3038401c580000000000000000000206070b0c0f110716000000000000000000000101c2c303c40185c000000000000000000040707070b0f1107170000000000000000000182028383c444c1c58000000000000000000000007090e0f1205170000000000000000000000000242c3844105c0000000000000000000000060a0a0e100516000000000000000000c1818242c3c40482050000000000000000000020407090b0e0f07150000000000000000000081014242830381c540000000000000000040506060a0a0a0e081400000000000080c181818181824242c3c2c480003050505070505060607080a0d0d0e0f0f00000080c0c0c0c08080c08141c2424283840000203020300000000000004040405060f1080004000000000000000000000c141414443c00000000000000000000020004050607060d0000000000000000000001010181418181828000000000000000200000001030403030907)
  | 4,3 => (7,91,115,0x3202380000000000000000000004460087400000000000000000007898a818f0000000000000000d1113151b051e0000000000000141824262a300c3e0000000001c1c203c484c546c207c00000003040687888a0c0d8f048f000000000070a0f0f1116191b081f0000000000e12181a24282c301040000000000001c202c384c4c5c1c840000000000000486070a0b0f03108000000000000000a0d11151905220000000000000001012202a2e0a46000000000000000242c485478148c00000000000000000508098c8212000000000000000090c0f12190524000000000000000161c2a3c440a46000000000000000242c3c6478149000000000000000000487098c8212800000000000000080712151e05250000000000000000000182432064c0000000000000000000344c780c980000000000000006090c8e0f0292800000000000000090c12181d0526000000000000000161c2a363a0a4c000000000002c3848606470781c940000050708098b8c0d8f9091051180006080a0a121516181b1f1f0b24000000e100c2024262a30383c144a0000000001034404048546878209800000000050707088a8c8f108413000000000000b0c100f131a2007270000000000000001a161e243c0a50000000000000000002c44788010a0000000000000000005870c8f0214800000000000000000a0f1e2004290000000000000141e32383e440c500000000000000002c3c60648014a40000000000000000058a8b8f0215000000000000000091215191c052a00000000000000000142626300856000000000000000002c30546410ac0000000000000385090a8c8f8315000000000000005090d13161e062b000000000000010182426323c0c560000000001c2c34405864708420a80003040788098b0d0f1091928594000030b0d0d1015161c1e21230b290000c12161c20222632383c40165481418243040484c586468708034a801018506070809098b0b0c0e0615807090d0e0e101111121617180c2ba12121a1e1a1e1e262628343a1a540002034282c2c34484c4854642cac030402838385860688098a8b061580203050a060b0e10131518190c2a000000c16182024262a323a481450000000008002c30404c54646c24a40000000000000008098a8c0d82948000000000000001315181b1f052800000000000002a3030363e3e0c4c00000404c546060606c787880288c00000000090909090a8c0d8f041200000000000050e0e1013171907250000000000016181a20242a2c0e4a0000000000000182c30404c541898000000000000000586080909829300000000000060b0c0d101315072500000000000000a16181e20260c4c000000000000000103034404c149800000000000005860688090a8312800000000000b0c101315181a07230000000000000001620242a2c0a4800000000000000000004054600c9000000000000000000008098a8191800000000000000070910121105210000000000010161a2026282c0e3c0000000000008101c303c444c1c7c000000000001028486068708838f800000000020608080b0d1011081e000000404081012121a1a18201438000000000000810141824241c1c78000000000000000001828282021000000000000000000000000020123)
  | 4,4 => (48,131,101,0xd0d80924000000000005c62666c740a90000272b30313436393a3b094601192941718189a1b1c9d0523f8808498acb0b4c8d4d8dc2d232383a444c50525e62686c1693819202124252b2e3034370b49a8b8e0f1091939516999a85a500545c6c70848c98a8bcc4292e6262e303c40444a54585c16972131417191d1f2325282a0b4c000000a8c0e0f921294980426000000006c78909ca8c4d81d2c00000000000424c4e5a660a9800000000000001d23272d044d000000000000d0f91139602a680000000000000000084940938000000000000000000056029c00000000000000000282f024d000000000000000001114812700000000000000000000980538000000000000000004e58049a0000000000021262a2e46054b000000000000010929516822600000000000000708898a0113400000000000323a424a4e0a9a000000000000000002123024e00000000000000000001200a700000000000000000098a8093400000000000000000444a049c000000000000000000023014e00000000000000000131601268000000000008094a8b4c4152c0000000000000424e565a0898000000000001d2124292c054c00000000d8f109214971803a58000007484989ca8b4c8cc2127a464a5050585c626c6c70168db20212626292a2f3333340b4700e8e91121393959818188524006c74788090949cb0b8bc2927032383c44464850545a5c1692017181a1f21222628292b0a4a00a8b0b0d8f8f911214948525c84c4c5c707480809498ac2d2dc20202a30343c3c4246521698000001314191c1f202529084c00000000b0c0e9112941583a580000000000068748894a41530000000000000032363e4a089a0000000000015191c2126054d000000000000000000d100127000000000000000000008c0538000000000000000004248049a000000000000000001c20024e00000000000000000001100a70000000000000000008c940934000000000003e424a525a0a9600000000000001e20242a044c00000000000000c8e109282268000000000000060708094113400000000000000000343e049c000000000000000000020014e000000000000000000e9201268000000000000000005c780938000000000000000000036029c000000000000000002125024d000000000000d0f92139602a580000000000000647c8ca411300000000000026323e404a0a98000000010151c1f22282b074b000000b0e9091139517188424f078848c9ca4b4bcc8ccd02d1b0343842484c505c5e6666168e015171c2023252a2b2f310a488898c8e0f91929415179885a43c4858606c84889498b4b82d260242a2e3a3c404852545a1692f101114191a1b202526280b4a0060688090a8b0c0f1091852600002c3034404854586c7c2538000000000001820262a300aa00000000000000000010120252)
  | 4,5 => (178,179,23,0x46019c)
  | 5,1 => (1,62,193,0x3010300000000000000000000000000000000000000000102010200000000000000000000000000000000000000000001004140000000000000000000000000000000000000000060a040c000000000000000000000000000000000000040506060406000000000000000000000000000000000000020303838203800000000000000000000000000000000001414181c2014200000000000000000000000000000000000000a0c0e12081200000000000000000000000000000000000005070809040a00000000000000000000000000000000030384048485030500000000000000000000000000000000000181820242c142c0000000000000000000000000000000000000c0e12180818000000000000000000000000000000000000080a090c040d00000000000000000000000000000000030303850606830680000000000000000000000000000000018181c283038183800000000000000000000000000000000000e1012121a0a1e000000000000000000000000000000000007080a0c0f050f00000000000000000000000000000000000384850587028800000000000000000000000000000000024282c343438184000000000000000000000000000000e141616181a1c1e101e00000000000000000000000000000008090c0c0d0e100710000000000000000000000000000000000084060707880308800000000000000000000000000000000202838404040184800000000000000000000000000000e141c1a201e22241024000000000000000000000000000607080a0c0e0f1213091300000000000000000000000000000383848587088889840a0000000000000000000000000001c1c203844484848502450000000000000000000000000000e101a1c2224242626122a000000000000000000000003060a0d0f0f10111313140b150000000000000000000002840687070787880a0a0a0a060a000000000000000000000041c242c303c3c3c4848505430540000000000000000000004040e121a16181e20202428182c00000000000000000000020205090a0a0d0f101013150c160000000000000000000000820103040507068688088a860b800000000000000000010000c08181c282c3038444c54345c00000000000000000000000408101216181c24282a2c162c000000000000000000000001010206090b0d0f1012140b1700000000000000000000000000008384860708080a0a848b8000000000000000000000000082028383c404c54545428580000000000000000000a060e141a20201e20242828281a28000000000000000000000304080a0c0c0b0f0f1212150c150000000000000000000000820404058485060707888a860b0000000000000000000041418181814242c30384c4c54345800000000000000000004060808060a101416161c22261a2e000000000000000001030200000305070808090b11140e1700000000000000000000000000000182030488080a0b040b0000000000000000000000000000000101420284048501c5c0000000000000000000000000000040810141620222a102e0000000000000000000000000005070a0b0b0c0f13150916000000000000000000000203850585858608090a0a0a060a000000000000000000000081c2828202c3034344044443054000000000000000000040e12100c14181818181818241a2a0000000000000002080806090b0b0d0c0b0b0c0d0f100f14000000000183830405050605048504048605858808080909004141418182024241c1814242828282c2c2c3c3c3c3c583c000000020a0e0e100600040a0a0c101414141414141426200000000306060400000000000005060606060709090a1310000000810000000000000000000000010182828405050a07c000000000000000000000000000000040000001820285c3400000000000000000000000000000000000c081010100a14000000000000000000000000000000000203050505040609)
  | 5,2 => (8,96,140,0x16011900000000000000000000000001518190319000000000000000000000001213151a041a0000000000000000000000d1115181a051b00000000000000000000c0f12171819061c000000000000000050c10141617191b081c000000000000004050910141415191a091d00000000000000000050d101215171a071e000000000000000060a0f111216191b081e00000000000000000060c0f1016181c071f000000000000000000a0e1013181a1c071f0000000000000070c0d1517191b1c1d091e000000000000000070a1115161a1a1d081f00000000000000007070f1315171b1c08200000000000000000000091114151a1b062100000000000000000000e1215171b2006210000000000000000000091013151b2006220000000000000000000000d1215181d052300000000000000000000b0f12161d2006230000000000000000000000c11141a2005240000000000000000000090f12181a2006240000000000000000a0c0e161a1d21230823000000000000000000b0e15191b1e200724000000000000000000b0e13191b1c2007250000000000000000b0f1316191b202308250000000000000000c0d1112171a1b20082600000000000000b0d0e111417191b1f092600000000000000d0f101516191c1e2409250000000000000000c0e1012181b1d1e08260000000000000000b0f1115191b1c1e082600000000000000d1011181a1b1e1f1f0925000000000001014161a191b1d1e1f220a230000000000000001316141b1c1e1e200824000000000000000001212141a1e1e200725000000000000000000f1315181b1a2007260000000000000000407121716192023082600000000000000000040912161819200727000000000000000000006100f151720062800000000000000000000813111720230628000000000000000000005110f16192006290000000000000000003090e151920230729000000000000000080b11181a2226280828000000000000000050b10171b2023260829000000000000000050a0f1a1a1b2123082a00000000000000409171919191b1c24092a0000000000000031216161617191c21092b000000000000e1014141215191b1e240a2b000000000000f121317181a1e2126290a2a0000000000000041314141a1d1f2425092b000000000000f1113171c1c1f1f21270a2b0000000001013171a1e1e1e202326270b2a0000f1317191b1d1e1f1f22232628280e280000d0f14181a1b1b1b1e1e1e2223250e290000a0b0f1319171717191b1f1f1f200e2a000090c131515141418171c1d1d1f240e2a000060d0e111110111212191b1b1c1e0e2b0070a0d0d0d0d0d0d141117181b1c210f2ba0900000900000f0f131616191d2224102a0000000000000000e0f101415181e20082b0000000000000000c0d1013151a1c21082b00000000000090b0d0d1214171d21240a2a00000000000080a1012151d1f241f240a280000000000000000911121418161b1d08290000000000000000a10131514191a1d082900000000000000810131414171821240928000000000070f0f1416171d1f2424240b260000a0c101115151a1b1b1b1f1f1f220e23000060b0c0e11151515151619191a1c0e2400000090a0d0f11101314141417181b0d2500006070b0b0b0b0e0f0f111517181a0e2500002040705050509090b0e121415170e2600000000000000000000d0f111215160626000000000000000080c0e0f1115171d082500000000000000000090b0c0e1313150726000000000000000080a0b0a0e10131408260000000000005070808000b0e1014150a2500000000000000000080b0d1214171907230000000000000000002030c0e11141507240000000000000000000080b0d101314062400000000000000000070b0d0f12131d07230000000000004090c0d0f1014171a1b0a210000007080a0e0e11131316171a1b1b0d1e000000506090a0a0c0e1012131619160d1f00000000608070b0b0b0f10121412150c1f000000001060307080a0b0c0d0e10100c20000000000000000020606090b0b0b0b082200000000000000000000003080a0a06052400000000000000000000000000506050326)
  | 5,3 => (54,139,94,0x3c41430346000000000000dcdcf4fc111c000000000343636393b0548000000b0ccd0d4e0e4f01d2000026272f313236383a0849808c98a8bcc0c4d4dcf429262262b2d303234393d3e0a4800009ca4acbcc4e0ecf02124000262a2c2e3336393d08498898a0b0c4d0d8ecf8f8292272b2f323a3c3c3e3f3f0a460000a8b4d4dcdcf4f4f4211c000002a33343638383b07480000008cb4c8c8dcdce41d2400000002f313536373f06490000000000b8c4ccd8e815280000000002c30303238054b0000000000b0b4c4d0e0152c000000000292a2d3234054c0000000098a0a8c0c8d819300000000002a2e32373d054b00000000000000b4cce00d300000000000000002f35024d00000000000000a8c0e00d340000000000000000031014e000000000000000000c8053800000000000002d3538034d0000000000000000c0d4093800000000000002d3234034e0000000000a8b8c0d4e0153400000002c3136383a3a064b0000000000b8c8d4dcdc15300000000002c30353636054d0000000000b4c4ccccdc15340000000002a2f303032054e000000009cacb4b4c4d0193800000282a2a2f303438074d000000a0a4a4b0bcc4cc1d3800028292a2a2f303135084e90989ca0b4bcc0c4ccd829340282a2a2f3031353639094b00000000acacbcc4c4d019300000000002a2f303136054c00000000b0bcbcc4d4d4192c0272a2b2f30313636380949a8b4bcc0c4cce0e4e8f029180002b2f3031363637380847000000b4bcc4d0dcdce01d2000000282c3031363638074900000000b0bcccccd4e419240000000002e30303136054a0000000000a4b4b4bccc152c0000000002a2a2b3034054b0000000000a4a4acb8c8153000000002626282a2f34064c0000000000a0acc0c8d8152c00000000000002c2e33034c0000000000000000acc009340000000000000282b33034d000000000000000000b80538000000000000000002f014e00000000000000a0c0d80d340000000000000002b31024e00000000000000a0b4cc0d3800000000023292e3236054d00000000a8b8c0d8e0e8192c0000000002c2e333637054c0000000000a0b0bcccd01534000000000282e303034054d000000000098a8b4bcc81538000000021292a2b2f31064e0000009ca4a4b8b8ccf41d34000002528282a2c2d36074e00008c8c8ca4a4acccd8213a121222424262e3135390a4d888894a8b0bcd0e0e8f8292c00023272a2d3234363a084c00009094a0bcc4d4dce42132223272c2e3033353a3e0a4b8ca4acbcc0c4d8e8f500292800026282a2e2f31393a084c000000909ca0acb0b4d01d3800000000025272a2a2c0550000000000000848ca4a4114800000000000001d1f240354)
  | 5,4 => (192,193,23,0x60019c)
  | 6,1 => (7,96,139,0x1801190000000000000000000000000323232063200000000000000000000000686868681068000000000000000000000d0d0d0d0d828d800000000000000000019191b1b1b1b061c00000000000000032343434363638381038000000000000064686868686868707424740000000000000c0d0d8d8d8d8d8d8e848f0000000000000191b1c1c1c1c1c1c1e091e00000000000003434383838383a3a3a123e0000000000000006c74747474787878207c0000000000000e0e8e8f0f0f0f0f0f048f00000000000001c1c1c1e1f1f1f1f1f091f0000000000000003a3a3a3e404040401040000000000000000747478788080808020840000000000000e0e0f0f8f909090908490800000000000000001d1f2020212122072200000000000000000003c40404040440c4600000000000000000707c848484848c1c8c0000000000000000000e90109091110312000000000000000001e1e2020222323072400000000000003c3c3c3c424646464612460000000000000007c7c7c7c8890909020900000000000000010101010101192120412800000000000020202021212123232509250000000000000424242424242424248124c0000000000000008488888888888894209800000000000011119191919191929284928000000000000212323232323232323092600000000000000000484848484848480e4c00000000000000000909090909090901c940000000000000f1011119191919191849180000000000001d1d1f2224242424240924000000000000000203c4a464a4a4a4a104a0000000000000004454949494949494209800000000000006890f1313131313130493000000000000000000e262626262627072700000000000000000003e3e4a4a4a4e0c500000000000000000078787c7c7c989c1ca0000000000000000000090c8f0f109283148000000000000000013171a1c212528072900000000000001e283438424a4a50501250000000000000000506c74789494989820a4000000000000000a8e0e0f9192131384150000000000000161a1a1f2025252728092a0000000000000242e2e3c40464a4c5012560000000000000004c70808090909ca420ac0000000000000c901010919394151504950000000000000151e1f212227282828092b00000000000002e4240484e52525252125600000007c8484848494a0a4a4a4a4a430a80e9011111111131414141414141414079401a1e212022232326262729292929290f2902c36344242464646464e50525252521e540006c7c7c888c8c90909c9ca0a0a0a838a8000b8e0e1011911212121213131314871580018181d210000232323232323272a0e2b00032000000004848484848485054541c5400000000000008c8c9090909494a0a024ac00000000000000119191929292929484158000000000000000024252626262929072a00000000000004a4c4c4c4c4c505050125000000000000008c949490949494949424a40000000000000011919092131313130414800000000000021222225262626262609280000000424444464a4a4a4a4a4a4a4a184c080808c8c8c8c8c8c8c8c8c8c8c6c783c8c0e0e101010111110909212120b0b0d0792016161c1c1c201212131414141414160f250002c2c2c1c1c1c202020242626282e1c4a0000000000028303030303c3c484c542898000000000000000485858607898a0a0413000000000000009090c0c1011111213092500000000000000c0c14181a1a1a1e20124c0000000000000001c2424242c30303c20980000000000000000038484860608088392800000000000006080a0c0e0f101419092300000000000000a0e0e141a1a1c222a124800000000000000018202c2c383c486c20900000000000000304048607080b8b8e04918000000060709090e0f14141818181b0c2100e1014161e24242426262e36362e301e3c0202024244044444444444c5c5c585c3c7f030484868686878808088a08898988880f8000007090909090c0c0f101210100f0d2100000000000000c1010121820221c201246000000000000000001818242438342c1c94000000000000000000020203848584831380000000000000000000000000507070329)
  | 6,2 => (55,140,87,0x43450247000000007e86868c8c0a8c000000ecf10d0d1110191c0001d1d1ea0a1222283a43438383d3e434345460948606a6a787c8286888c129200c4e8f8f9090911182125b9f1f1f9fa1a2a2a384a4333c3d3f4044444446094900007c8082888a8a8a0e920001051115151919181d220a1a2a3232323232304a34040424547474747470947000082868c8c8e8e8e0e90000001011111191918192400020a0a0a222222483a4800000414141414148064a00000084848484848c0c96000105050909090d281d2c00000000020a0a224022600000000000044454a034c00000000008a9096960896000000000115152524113000000000000002323012680000000000000474b024d000000000000008e90049c00000000000001212c0938000000000232425260226800000000045474749044e0000000000008c9094069c00000000011d1d2d2c113400022a3242425a5a583a5800000434648484848064c00000088888e9292920c9a0001111515212525281d340000022a2a3242425032700004343464646494a074e7e7e8686868e929296129ae4e4fcfcfd191d1d282538000001ca223232324832700000000444447474a054d0000008a8a909094940c9600000000b0b0e921201530000001515161617978326000000002a2d2d3030054b000000565c5c5c60760c92a8b4b4b8d4d4d4ecec251949595969898989a9a84a380002a2b2e2e2e313107480000005458585c5e5e0c920000a8acacb0bcbcc01d240000015959596981803250000002c2c2c2c2e31064b000052525258585c5e0e960000000000a4a4b4b411300000000000015161701a600000000002b2d2d2f044b00000000005054585c089800000000000000a4b0093400000000000001616812680000000000000292d024e000000000000005c5c049c0000000000acacbcbc11340000000001494961782270000000000002a2f30034e000000000058606666089a0000a8c4c8c8c8cccc1d2c0000017191919191903260000002c3333333333064d0000566060606666660e9a000000b8b8b8c0c0d019380001696969717189983a72d2d2d2d2d2f323434094d5c5c5c5c5c5c5e6266129c0000b8b8b8bcbcc0cc1d3800017979798199a1b03a6ae3030303435373841094b5a5e5e626a6a6c6c7a129800b8c0c8c8d8d8e90c213171818999b1c1f9fa204a5ae2f313136373c3c40094c00005e6064666e74740e9c000000c0c0c4c4e0e419400000000171718989a82a9000000000000002f310254)
  | 6,3 => (194,195,23,0x74019c)
  | 7,1 => (53,139,111,0x2323012300000000000000000047474703470000000000000000868c8e8e089000000000000111111119192019200000000002222222222222383a480000044444545454545454809498686868a8c8c8c8c8c8c909018900000011119191919191919182524000000023a3a3a3a3a3a3a3842480000047474747474747474709488c8c8c8c8c8c8c8c8c8c8c8c188c0000011d1d1d1d1d1d1d1d1c251c0000000002424242424242403a400000000000048484848484806490000000000929292929292920e92000000000000012525252528152800000000000000024242425022580000000000000494949494b054b0000000000000000929294940898000000000000012121292d2c1530000000000232324a5a5a5a583a580000000000000004a4c4c4c044c000000000000000000009898049a000000000000000000012d340934000000000000000000024a6012700000000000000000000004d014e000000000000000000009a9a049a000000000000000000012d2c093800000000000000000002626012700000000000000004c4c4c4c044d0000000000969696969696960e960000000000000131313131301530000000000000000262626260226800000000000004a4b4b4b4d054d000000000000000092929298089c000000000000011919192934153800000000023a3a3a3a5a6a683a6800000000000484848484b4b064e0000000000909090909090980e9c00000125252525252525313025364a4a4a4a4a4a4a4a4a5a5a58625800000004848484848484848084c0000000000009292929292920c98000000000000f0f0f0f0f0f0192c00000001e9e9e9e9e9e9e9e8424ba3a3a3c3c3c3c3c3c3c3c3c0c46000000727278787878787878128e0000000000e4f4f4f4f4f4f41d20000000000001d1d1e9e9e9e8324800000000038383a3e3e3e3e07490000000000000070767e7e7e0a940000000000000000e4f0f0f0112c00000000000001c1d1d1d1d82a5800000000000000039393939044c0000000000000072727272720a980000000000e8e8e8e8e8e8e81d2c0000000000000001c9c9c9c8226000000000000000000003939024d000000000000000000007474049a00000000000000000000e0e009380000000000000000000001c00a700000000000000000000393c024d000000000000000000007074049c00000000000000000000e4e409380000000000000001c9c9c9d822680000000003a3a3a3a3c3f3f074b000000000000007474767a7a0a980000000000000000ececf0f0113400000000000001d1e1e1e1e02a680000000000000003b3d3d3d044e0000000000000076787878780a9c0000000000f0f0f0f0f0f0f01d34000000000001e9e9e9e9e9e832700000000003d3d3d3d3d3d3d074e0000007c7c7c7c7c7c7c7c7c129afcfcfcfcfcfcfcfcfcfcfcfc312c000001f1f1f1f1f1f1f1f1f04a6000000003e3e3e3e3e3e3e3e084c0000007e7e7e7e7e7e7e7e821296f4f4fcfcfcfcfcfd010909083124000001ea0202020202020a084a580000000003e414141414141074d0000000000007a7e7e8282820c9e0000000000000000f8f8fd081144000000000000000001f1f1f01a9800000000000000000003f3f0255)
  | 7,2 => (191,192,24,0x85019c)
  | 8,1 => (178,179,24,0x8f019c)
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
    verifyStage_of_rows (every_append 23 (every_append 65 (every_zero _))),
    verifyStage_of_rows (every_append 10 (every_append 26 (every_append 92 (every_zero _)))),
    verifyStage_of_rows (every_append 170 (every_zero _)),
    rfl,
    verifyStage_of_rows (every_append 16 (every_zero _)),
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 61 (every_zero _)),
    verifyStage_of_rows (every_append 20 (every_append 33 (every_append 47 (every_zero _)))),
    verifyStage_of_rows (every_append 8 (every_append 9 (every_append 24 (every_append 35 (every_append 73 (every_zero _)))))),
    verifyStage_of_rows (every_append 206 (every_zero _)),
    rfl,
    rfl,
    verifyStage_of_rows (every_append 32 (every_zero _)),
    verifyStage_of_rows (every_append 27 (every_append 33 (every_zero _))),
    verifyStage_of_rows (every_append 5 (every_append 26 (every_append 21 (every_append 39 (every_zero _))))),
    verifyStage_of_rows (every_append 7 (every_append 7 (every_append 29 (every_append 31 (every_append 57 (every_zero _)))))),
    verifyStage_of_rows (every_append 179 (every_zero _)),
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 27 (every_append 13 (every_append 22 (every_zero _)))),
    verifyStage_of_rows (every_append 7 (every_append 20 (every_append 19 (every_append 9 (every_append 12 (every_append 29 (every_zero _))))))),
    verifyStage_of_rows (every_append 7 (every_append 12 (every_append 23 (every_append 31 (every_append 66 (every_zero _)))))),
    verifyStage_of_rows (every_append 193 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 15 (every_append 16 (every_append 18 (every_append 7 (every_append 14 (every_append 26 (every_zero _))))))),
    verifyStage_of_rows (every_append 8 (every_append 13 (every_append 23 (every_append 29 (every_append 67 (every_zero _)))))),
    verifyStage_of_rows (every_append 195 (every_zero _)),
    rfl,
    rfl,
    rfl,
    rfl,
    rfl,
    verifyStage_of_rows (every_append 7 (every_append 13 (every_append 23 (every_append 31 (every_append 65 (every_zero _)))))),
    verifyStage_of_rows (every_append 192 (every_zero _)),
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

namespace N156

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 169 | 3 => 205 | 4 => 178 | 5 => 192 | 6 => 194 | 7 => 191 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 23 | 3 => 40 | 4 => 70 | 5 => 96 | 6 => 116 | 7 => 133 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 156 := by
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

theorem nd {A : Finset ℕ} (c : Ctx A 156 cb) {j hi F : ℕ} (x : Cov A j F (cb (j+1)) hi)
    (hj : j+1 ≤ 8 := by decide) : ¬ St A (j+1) hi F :=
  fun h => let ⟨a,h1,h2,hf,hst⟩ := st_step c hj h; x a h1 h2 hf hst

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 1 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 23)

theorem comp2 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40)

theorem comp3 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70)

theorem comp4 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70) (Nat.pow 2 96)

theorem comp5 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl, show cb 5 = 96 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70) (Nat.pow 2 96) (Nat.pow 2 116)

theorem comp6 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl, show cb 5 = 96 from rfl, show cb 6 = 116 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 6 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 1) (Nat.pow 2 23) (Nat.pow 2 40) (Nat.pow 2 70) (Nat.pow 2 96) (Nat.pow 2 116) (Nat.pow 2 133)

theorem comp7 {A : Finset ℕ} (c : Ctx A 156 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 23 from rfl, show cb 3 = 40 from rfl, show cb 4 = 70 from rfl, show cb 5 = 96 from rfl, show cb 6 = 116 from rfl, show cb 7 = 133 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 156 cb) (lo hi : ℕ) {F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 7 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

def b150_133 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 125) (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (R5 c 132 133)))))))))⟩

set_option maxHeartbeats 0 in
def b150_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R5 c 116 118) (cj (R5 c 118 119) (cj (R5 c 119 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (R5 c 133 134)))))))))))))))⟩

set_option maxHeartbeats 0 in
def b150_135 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 122) (cj (R5 c 122 124) (cj (R5 c 124 126) (cj (R5 c 126 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (R5 c 134 135)))))))))))⟩

set_option maxHeartbeats 0 in
def b150_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R5 c 116 118) (cj (R5 c 118 120) (cj (R5 c 120 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (R5 c 135 136))))))))))))))))⟩

set_option maxHeartbeats 0 in
def b150_137 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 122) (cj (R5 c 122 124) (cj (R5 c 124 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (R5 c 136 137))))))))))))))⟩

def b150_138_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 138)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 135) (R4 c 135 136))⟩

set_option maxHeartbeats 0 in
def b150_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 122) (cj (R5 c 122 124) (cj (R5 c 124 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b150_138_136 c).out) (R5 c 137 138)))))))))))))))⟩

set_option maxHeartbeats 0 in
def b150_139 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 122) (cj (R5 c 122 124) (cj (R5 c 124 126) (cj (R5 c 126 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (R5 c 138 139)))))))))))))))⟩

def b150_140_130 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R4 c 96 121) (R4 c 121 130))⟩

def b150_140_132 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 96 131) (R4 c 131 132))⟩

def b150_140_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 136))⟩

def b150_140_137 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 96 136) (R4 c 136 137))⟩

def b150_140_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 96 136) (R4 c 136 138))⟩

set_option maxHeartbeats 0 in
def b150_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (cp (b150_140_130 c).out) (cj (R5 c 131 132) (cj (cp (b150_140_132 c).out) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (cp (b150_140_136 c).out) (cj (cp (b150_140_137 c).out) (cj (cp (b150_140_138 c).out) (R5 c 139 140)))))))))))))))))))⟩

def b150_141_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 141)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 139) (R4 c 139 140))⟩

set_option maxHeartbeats 0 in
def b150_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 123) (cj (R5 c 123 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cp (b150_141_140 c).out)))))))))))))))))⟩

def b150_142_128 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 128))) :=
  ⟨nd c (cj (R4 c 96 121) (R4 c 121 128))⟩

def b150_142_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 96 119) (R4 c 119 134))⟩

def b150_142_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 96 137) (R4 c 137 138))⟩

def b150_142_139 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 96 135) (R4 c 135 139))⟩

def b150_142_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 130) (R4 c 130 140))⟩

def b150_142_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 140) (R4 c 140 141))⟩

set_option maxHeartbeats 0 in
def b150_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 122) (cj (R5 c 122 124) (cj (R5 c 124 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (cp (b150_142_128 c).out) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b150_142_134 c).out) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (cp (b150_142_138 c).out) (cj (cp (b150_142_139 c).out) (cj (cp (b150_142_140 c).out) (cp (b150_142_141 c).out)))))))))))))))))))⟩

def b150_143_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 126) (R4 c 126 136))⟩

def b150_143_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 136) (R4 c 136 140))⟩

def b150_143_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 140) (R4 c 140 141))⟩

def b150_143_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 96 138) (R4 c 138 142))⟩

set_option maxHeartbeats 0 in
def b150_143 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 123) (cj (R5 c 123 125) (cj (R5 c 125 127) (cj (R5 c 127 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (cp (b150_143_136 c).out) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (cp (b150_143_140 c).out) (cj (cp (b150_143_141 c).out) (cp (b150_143_142 c).out))))))))))))))))))⟩

def b150_144_128 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 128))) :=
  ⟨nd c (cj (R4 c 96 120) (R4 c 120 128))⟩

def b150_144_130 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 130))) :=
  ⟨nd c (cj (R4 c 96 120) (R4 c 120 130))⟩

def b150_144_131 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 131))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 131))⟩

def b150_144_132 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 132))) :=
  ⟨nd c (cj (R4 c 96 116) (cj (R4 c 116 127) (R4 c 127 132)))⟩

def b150_144_133 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 133))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 133))⟩

def b150_144_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 96 118) (cj (R4 c 118 131) (R4 c 131 134)))⟩

def b150_144_135 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 135))) :=
  ⟨nd c (cj (R4 c 96 132) (R4 c 132 135))⟩

def b150_144_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 120) (cj (R4 c 120 132) (R4 c 132 136)))⟩

def b150_144_137 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 137))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 137))⟩

def b150_144_139 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 139))⟩

def b150_144_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 122) (cj (R4 c 122 132) (R4 c 132 140)))⟩

def b150_144_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 130) (R4 c 130 141))⟩

def b150_144_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 96 122) (cj (R4 c 122 134) (cj (R4 c 134 140) (R4 c 140 142))))⟩

def b150_144_143 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 96 127) (cj (R4 c 127 140) (R4 c 140 143)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b150_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R5 c 116 118) (cj (R5 c 118 119) (cj (R5 c 119 121) (cj (R5 c 121 122) (cj (R5 c 122 123) (cj (R5 c 123 124) (cj (R5 c 124 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (cp (b150_144_128 c).out) (cj (R5 c 129 130) (cj (cp (b150_144_130 c).out) (cj (cp (b150_144_131 c).out) (cj (cp (b150_144_132 c).out) (cj (cp (b150_144_133 c).out) (cj (cp (b150_144_134 c).out) (cj (cp (b150_144_135 c).out) (cj (cp (b150_144_136 c).out) (cj (cp (b150_144_137 c).out) (cj (R5 c 138 139) (cj (cp (b150_144_139 c).out) (cj (cp (b150_144_140 c).out) (cj (cp (b150_144_141 c).out) (cj (cp (b150_144_142 c).out) (cp (b150_144_143 c).out))))))))))))))))))))))))))⟩

def b150_145_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 96 126) (R4 c 126 134))⟩

def b150_145_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 128) (R4 c 128 140))⟩

def b150_145_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 140) (R4 c 140 141))⟩

def b150_145_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 96 134) (R4 c 134 142))⟩

def b150_145_143 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 96 141) (R4 c 141 143))⟩

def b150_145_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 96 127) (cj (R4 c 127 140) (R4 c 140 144)))⟩

set_option maxHeartbeats 0 in
def b150_145 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 123) (cj (R5 c 123 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b150_145_134 c).out) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (cp (b150_145_140 c).out) (cj (cp (b150_145_141 c).out) (cj (cp (b150_145_142 c).out) (cj (cp (b150_145_143 c).out) (cp (b150_145_144 c).out)))))))))))))))))))))⟩

def b150_146_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 96 127) (R4 c 127 134))⟩

def b150_146_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 120) (cj (R4 c 120 134) (R4 c 134 136)))⟩

def b150_146_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 96 136) (R4 c 136 138))⟩

def b150_146_139 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 96 137) (R4 c 137 139))⟩

def b150_146_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 139) (R4 c 139 141))⟩

def b150_146_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 96 124) (cj (R4 c 124 134) (R4 c 134 142)))⟩

def b150_146_143 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 96 135) (R4 c 135 143))⟩

def b150_146_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 96 126) (cj (R4 c 126 136) (cj (R4 c 136 142) (cj (R4 c 142 143) (R4 c 143 144)))))⟩

def b150_146_145 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 96 136) (R4 c 136 145))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b150_146 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b150_146_134 c).out) (cj (R5 c 135 136) (cj (cp (b150_146_136 c).out) (cj (R5 c 137 138) (cj (cp (b150_146_138 c).out) (cj (cp (b150_146_139 c).out) (cj (R5 c 140 141) (cj (cp (b150_146_141 c).out) (cj (cp (b150_146_142 c).out) (cj (cp (b150_146_143 c).out) (cj (cp (b150_146_144 c).out) (cp (b150_146_145 c).out))))))))))))))))))))))))⟩

def b150_147_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 96 137) (R4 c 137 138))⟩

def b150_147_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 96 121) (cj (R4 c 121 130) (cj (R4 c 130 136) (cj (R4 c 136 143) (R4 c 143 144)))))⟩

def b150_147_145 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 96 144) (R4 c 144 145))⟩

def b150_147_146 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 96 142) (R4 c 142 146))⟩

set_option maxHeartbeats 0 in
def b150_147 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 123) (cj (R5 c 123 126) (cj (R5 c 126 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (b150_147_138 c).out) (cj (R5 c 139 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (b150_147_144 c).out) (cj (cp (b150_147_145 c).out) (cp (b150_147_146 c).out)))))))))))))))))))))⟩

def b150_148_134 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 134))) :=
  ⟨nd c (cj (R4 c 96 127) (R4 c 127 134))⟩

def b150_148_136 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 136))) :=
  ⟨nd c (cj (R4 c 96 125) (R4 c 125 136))⟩

def b150_148_138 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 138))) :=
  ⟨nd c (cj (R4 c 96 137) (R4 c 137 138))⟩

def b150_148_139 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 139))) :=
  ⟨nd c (cj (R4 c 96 138) (R4 c 138 139))⟩

def b150_148_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 120) (cj (R4 c 120 130) (R4 c 130 140)))⟩

def b150_148_141 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 141))) :=
  ⟨nd c (cj (R4 c 96 140) (R4 c 140 141))⟩

def b150_148_143 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143))) :=
  ⟨nd c (cj (R4 c 96 139) (R4 c 139 143))⟩

def b150_148_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 96 128) (cj (R4 c 128 140) (R4 c 140 144)))⟩

def b150_148_145 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 96 135) (R4 c 135 145))⟩

def b150_148_146 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 96 120) (cj (R4 c 120 132) (cj (R4 c 132 136) (cj (R4 c 136 145) (R4 c 145 146)))))⟩

def b150_148_147 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 96 140) (R4 c 140 147))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b150_148 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R5 c 116 119) (cj (R5 c 119 121) (cj (R5 c 121 123) (cj (R5 c 123 125) (cj (R5 c 125 126) (cj (R5 c 126 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (cp (b150_148_134 c).out) (cj (R5 c 135 136) (cj (cp (b150_148_136 c).out) (cj (R5 c 137 138) (cj (cp (b150_148_138 c).out) (cj (cp (b150_148_139 c).out) (cj (cp (b150_148_140 c).out) (cj (cp (b150_148_141 c).out) (cj (R5 c 142 143) (cj (cp (b150_148_143 c).out) (cj (cp (b150_148_144 c).out) (cj (cp (b150_148_145 c).out) (cj (cp (b150_148_146 c).out) (cp (b150_148_147 c).out)))))))))))))))))))))))))))⟩

def b150_149_140 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 140))) :=
  ⟨nd c (cj (R4 c 96 137) (R4 c 137 140))⟩

def b150_149_142 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142))) :=
  ⟨nd c (cj (R4 c 96 128) (cj (R4 c 128 140) (R4 c 140 142)))⟩

def b150_149_144 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144))) :=
  ⟨nd c (cj (R4 c 96 128) (cj (R4 c 128 139) (R4 c 139 144)))⟩

def b150_149_145 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145))) :=
  ⟨nd c (cj (R4 c 96 142) (R4 c 142 145))⟩

def b150_149_146 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146))) :=
  ⟨nd c (cj (R4 c 96 135) (R4 c 135 146))⟩

def b150_149_147 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147))) :=
  ⟨nd c (cj (R4 c 96 144) (R4 c 144 147))⟩

def b150_149_148 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148))) :=
  ⟨nd c (cj (R4 c 96 127) (cj (R4 c 127 139) (R4 c 139 148)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b150_149 {A : Finset ℕ} (c : Ctx A 156 cb) : Holds (¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 156)) (Nat.pow 2 150)) (Nat.pow 2 149))) :=
  ⟨nd c (cj (R5 c 116 120) (cj (R5 c 120 123) (cj (R5 c 123 125) (cj (R5 c 125 127) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (cp (b150_149_140 c).out) (cj (R5 c 141 142) (cj (cp (b150_149_142 c).out) (cj (R5 c 143 144) (cj (cp (b150_149_144 c).out) (cj (cp (b150_149_145 c).out) (cj (cp (b150_149_146 c).out) (cj (cp (b150_149_147 c).out) (cp (b150_149_148 c).out))))))))))))))))))))))))))⟩

set_option maxHeartbeats 0 in
theorem s150 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 150)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 156 (insert 150 C), ∃ T ⊆ insert 156 (insert 150 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 150 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 133 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  exact cj (cp (b150_133 c).out) (cj (cp (b150_134 c).out) (cj (cp (b150_135 c).out) (cj (cp (b150_136 c).out) (cj (cp (b150_137 c).out) (cj (cp (b150_138 c).out) (cj (cp (b150_139 c).out) (cj (cp (b150_140 c).out) (cj (cp (b150_141 c).out) (cj (cp (b150_142 c).out) (cj (cp (b150_143 c).out) (cj (cp (b150_144 c).out) (cj (cp (b150_145 c).out) (cj (cp (b150_146 c).out) (cj (cp (b150_147 c).out) (cj (cp (b150_148 c).out) (cp (b150_149 c).out)))))))))))))))) a (by omega) (by omega) hf hst

end N156

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N156.s150 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
