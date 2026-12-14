import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1

Combines H1 and H2 of reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.
-/

/- Inlined Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1 -/
namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-- Candidates with largest element 157, second largest 153, third largest 128 to 149. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 157 ≤ a → a ≤ 157 → 153 ≤ b → b ≤ 153 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) → (∀ x ∈ C, x ≤ 149) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 157, second largest 153, third largest 150 to 152. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 157 ≤ a → a ≤ 157 → 153 ≤ b → b ≤ 153 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 150 ≤ x) → (∀ x ∈ C, x ≤ 152) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  have hall : ∀ x ∈ C, x ≤ 152 := fun x hm => by
    have := Finset.mem_Ico.mp (hCs hm); omega
  by_cases c2 : ∃ x ∈ C, 150 ≤ x
  · exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs c2 hall hsq hsum
  have hall : ∀ x ∈ C, x ≤ 149 := fun x hm => by
    by_contra hc; exact c2 ⟨x, hm, by omega⟩
  exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hall hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/- Inlined Child 1 (H1) -/
namespace Child1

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
  | 1,1 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019502)
  | 1,2 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019503)
  | 1,3 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019504)
  | 1,4 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019505)
  | 1,5 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019506)
  | 1,6 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019507)
  | 1,7 => (1,2,1201,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019508)
  | 1,8 => (1,2,17,0x1019d)
  | 2,1 => (1,8,74,0x10101010401000040808080808180801010202020202070300000000000000c040c0101010101010107040080808080808081c12020202020202020803)
  | 2,2 => (1,16,81,0x404040c040000000000020404060400000000000102020303000000000000000000000000000040404041014100000000002040404080a000000000002020303060000000000000182010300000000404040410141c00020404040404080e0f0102020202020205090600000000000000018083800040404040404041c1c00040404040404040e0c02010202020202020804)
  | 2,3 => (1,32,89,0x404040000000000000004040404000000000000000202020300000000000000000000000000000000000000004041400000000000002040a060a0000000000000202030306000000000000000002008380000000000000404100c2000000000000404040c081000000000000202030604090000000000000001820105000000000000404101810280000000000000404080616000000000001020202040b0000000000000003048105000000004000404101c182c00000000000204040a0818000000000002030303040c000000000000010102018680000000000040010141034000000000004040a0c0818000000000002020306040d000000000000018183018680000040404041010181c3204040404040808080e1414010102000202020205090b0000000000000000018085800000000000404040410280000040202020204040e100000000002020202020505)
  | 2,4 => (1,57,97,0x18083800000000000000000414082000000000000000000408041200000000000000020203030a0000000000000000020401050000000000000000410200c2c0000000000000000040c041800000000000000000206020d000000000000000102040186800000000000000001018083800000000000000040408061e00000000000000020202030f00000000000000000000000000000000000000000041c0840000000000000040a161c081e0000000000000003090c03100000000000000001838501888000000000000000c14200c4800000000000004080a0c082400000000000000020306031300000000000000000103810a00000000000000000142408500000000000000000040c042a00000000000000010608031500000000000002038406020a0000000000004101420301454000000000204040a0a120c2c0000000001030303070c061600000000000101020385028b800000000000010101c20105c0000000002040a0c12180c2c0000000000020205080a051700000000000181830304028b8000000000410101818181858000000040808080e1a200e2800000000000202050b0e051500000000000000000304810b000000000000004101c28105800000000000004040a10082e00000000000002030306041700000000000001820202020b000000000000000000c0c085c00000000000000000008022e00000000000000000207021600000000000102020384028a0000000000000040c1420105400000000000404080a100a2a0000000002010205050806140000000001818182830403094040404081010181818242c3c0200000002040608080c14200000000000000002020503100000000000000000000180878000000000000000404040c34000000000000000004040414000000000002020202020506)
  | 2,5 => (8,88,98,0x81808780000000000000002060a031f00000000000000c1c242c107c000000000306080a0e13061e0000000000c141c20384c187c00000000000404060d10052000000000000080c182c3c1484000000000002070a0e1305210000000000000101c3040108800000000000002060a0e0423000000000000018202838108c0000000000000206080c042400000000000000c182c3c1090000000000005090c0e130523000000000000c182c3040149000000000000004070a0d0425000000000000018202c3410940000000000000003090b03260000000000000002020280c980000000000040408080805250000000000000001014180c9800000000000000030407032600000000000000014304c0c9400000000000a1013131305230000000000018344c4c4c14900000000002050b0e13130625000000000000c142c3c4c1498000000000002080d1313052600000000000000028404c0c9c00000000000002060b0f042800000000000081420344014a00000000000000305090e042900000000000000c18203010a40000000003040607090a062800000000000040c101c2414a400000000000000020406032a0000000000000000414200ca800000000000000000005012b00000000000000000000c04ac0000000000000001050f032a00000000000000000083408ac0000000000000000050a022b0000000000000001430380ca80000000005060c0f1013062800000000000142c34404c14a4000000000003090c0d10052a00000000000182428384814a800000000000406080c10052b00000000008101828283818ac000002040508080b0d0f082a00000080c0c141818283820ac00000002030304080c0f072b0000000000c142424343418a80000040407090b0d101308280000000000c142424344018a4000000000205070a0e0d062900000000010201c2c2c3418a0000204040609090b0c0c09268101018202828343c4c4c2c8c0002020406080a0c1313092400000000c1010102438401c9400000000000204080e1305250000000000000000c242c0c9800000000000000000609022600000000000000814243410940000000000000000040902260000000000000000818240c98000000000000000304070325000000000000010141014108c000000000000000000030124000000000000000000408089000000000000000000000000000000000000000000002404840000000000040606090a051e0000000000000001018200c7c00000000000003040709041f000000000000c10181c24147800000000030304070709061c000000000040814141010186c00000000000000030202031d)
  | 2,6 => (45,129,90,0x4c0518000000000000001313024700000000000004c4c4c0d20000000000013131313044900000003c444c4c4c4c192400000c0d0f13131313074a00018282c3440444c4c212e0508090c0e101313130a4b00c1420283038444c4c2530000006090a0c131313074c0101c20283c4c4c4c4c252c000005070b13131313074c00000000024344c4c4c1534000000070913131313064d0000000000024344c4c113800000000000a131313044e00000001c284c4c4c4c193400000005070b131313064e00000000020284c4c4c1538000000090c0d131313064d00000004c4c4c4c4c4c192c000000001313131313054c0000000004c4c4c4c4c1534000000000013131313044d0000000000000004c4c0938000000000000001313024e000000000004c4c4c4c1134000000000000001313024e0000000000000004c4c0938000000000009131313044d00000002430344c4c4c192c000000080c0c0d0d0f064c000002028283030344c1d30000000070a0a0d1313064b000000020304c4c4c4c1924080b131313131313130946000204c4c4c4c4c4c4c211c0000090e131313131307480000000004c4c4c4c4c15240000001313131313130649000000000004c4c4c4c1128000000000013131313044b000000000004c4c4c4c112c000000000000131313034c00000000000004c4c4c0d30000000000013131313044b00000000000004c4c4c0d30000000000000131313034d0000000000000004c4c0934000000000000001313024e000000000000014284c0d380000000000000b1313034d0000000000000202c4c0d38000000000000070b13034e0000000000018242430113400000006070709090b064b00000001018181c1c2c193000000000000006070a034d00000000000000000280534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013014b000000000000000004c0530000000000000000013014c0000000000000181c280d2c0000000000090b13130449000002030384c4c4c4c1d18000000090c131313130647000000000244c4c4c4c1520000000060a1313131306480000000000028304c4c112400000000060a131313054900000002030384c4c4c192000000004090b0c0f13064900000001c2428344c4c192400020507090b0e10130848000000c141c282c38441d2400000002030608090d064b000000000000010181c0d34000000000000000204024f)
  | 2,7 => (169,170,21,0x13019d)
  | 3,1 => (1,16,98,0x101020100000000000000000080808080000000000000002030303030000000000000000c0c0c0c10000000000103040404040604000000008080c0c1010141c140000000202030303030507060000000000000000010180818000000000000000101050307000000000000008080818101c000000000102030306060606000000000080c0c0c0c0c181c000000010303040404040707000000810101010101010201a030303030303030303030b04)
  | 3,2 => (1,32,90,0x10102010000000000000000808080800000000000000030302030000000000000080c0c0c100000000000000104040305000000000000c101014101400000000000003030603060000000000000000018041c000000000000000105020800000000000000808200c2000000000000000030702090000000000000000c100828000000000001040509040a00000000000001014180c2c000000000003050609040b00000000c18181828281828000000010407070707060b00000000808141c1c201830000002020306060809070c0000000080c0c0c1c241834000103020304040709080d8080c0c1010101020282830020203020303030509090d00000000000001010200c34000000000101050509050c00000040408181824241c28000000000203030606050b000000008040c0c0c0c182c000000020204040404060a0000408100c1010101020230202030303030303030a05)
  | 3,3 => (1,61,98,0xc0410000000000000000004040205000000000000000000c10081800000000000000030306030600000000000000000001c041c000000000000000001070208000000000000000000018042400000000000000000003010a000000000000000001028082800000000000000000309020b000000000000000000018043000000000000000000007010d000000000000000001c30083400000000000000000709020e0000000000000000820240c3c0000000000000306090c040f00000000000000c102424104000000000000003080a0e04100000000001018282c383c183c000000030405080b0b0c071000000000010141428283418440000000000040607070d051200000000010141820303c18480000000203060608090f0713000000008080c0c1c24341c500000000003040407090f06140000000000c0c0c10102818540000000000000303090d0415000000000000018283048105000000000000005070a11041500000000000000814183010580000000000000203090f04160000000000000000c202c0c5c000000000000000306090317000000000000008183848105800000000000000060b0f0317000000000000018202c30105c00000000000407090e110516000000014242c383c484c1c500000000508080b0c101007150000000081020202434341c580000030304070a0a0a0a081600000000814102024242c1c5c00000001020406060b0c07170000000081418282830341c5800000000050607070a0d06170000000101018181c2c341c5c00010305050608080b0c0916008080c181c202020303828500002030404070606090b09150080c0c0c10101018202c28560102020202030306060a0b140000000000c10101c1c2c184800000000030408080a0c060f000000000000410142424144000000000000001030606041000000000000000c0c0c0c103c00000000010101030304060d000000000040c0c101010182800000000000202010202050a)
  | 3,4 => (11,100,114,0xa10021500000000000000000002838400c580000000000000000080a0c10041700000000000000014282434481460000000000000000606070c1205190000000000000101820303c581864000000000000000407090f15051a000000000000000001c24344c106c000000000000000004050910041c0000000000000000c0c1028481470000000000000000003030a0f041d00000000000000000000018400878000000000000000000040d13031e00000000000000000001028400c7c000000000000000002070c0f041f000000000000000142434546c147800000000000000000509131a041f00000000000000000001838500c80000000000000000000050a12032100000000000000000002448600c84000000000000000000000d130222000000000000000000000003c048c00000000000000000000090d022300000000000000000000000200490000000000000000000000c1402240000000000000000028485c78108c0000000000000000000f151b032400000000000000000002c48540c940000000000000000000b1115032500000000000000000000030400898000000000000000000000d1402260000000000000000034445c701094000000000000000000101719032600000000000000030444c585c149800000000000b0d1014141b2007250001c243034444864707880842c8c000000090b1013161a1a1c1f09240000000002828444c5860686c20940000000000000c10121518190626000000000002c3438445054581c980000000000010b0d0d12121707270000000000000082c3038445c18a0000000000000030c0c10161906280000000000000002c3040485c14a4000000000000080b101013190629000000000242c34384454647020a00000000001080c0d0e14161c082900000000000182430304458681ca8000000000607080a1013161b082a00000000000182028304044581cac000000000606090b0e101418082b00000101424282c344048546c28a80000050607070a0b0c0e0f160a2b000101018141c24242c2c2c482cac02020405050607090a0e15190c2a80000081418202c384858647c34a0000000000506090b0e11161d0829000000000040c14202c38446020a800000000010003080a0d121c082a000000000000000102028404814ac0000000000000305080a0c11062b0000000000010142020204c601ca8000000000000020404050d13062b00000000000000000001834480cac000000000000000000070c10032a000000000000000002844646c10a00000000000000000000a11160329000000000000000001c384c5810a400000000000000070e1013100528000000000001c282c304450601c98000405070a0f131418191c1e0b23000000010242c44445460686824900000000004090e0f1214151808250000000000020303844444c541c94000000000004090a0e0f13120726000000000001018242c303c401c98000000000505070a0b0d0d0c08250000000000000141c242c2428189800000000000005000305090e0626000000000000000081824383c149400000000000305080d0e0f110723000000000000000142024384014900000000000000105070a0d100624000000000000c1024282c3c3c1c8c00000003060809080a0b0e0f09210000c0c10141c2428303028202c7c0000000000020407080908080721000000000000000081418140c148c0000000000000000000203030325)
  | 3,5 => (59,149,102,0x9494090400000000000000025252503420000000000000074949494110c00000000000171b1d252505440000000048505c687094941d100000010101216171b252508450000283034404c5868789425180070a0c0e1113181b25250a460000202c2c3c4454606c94251c00000070a0e121517182508470000202838485054649494251800000000b0d1011161a25074700000000242c38383c50641d200000000070b0d0e11151a074800000000001c28283c4c5c192400000000009090c1115250649000000141c28303c5894942120000000005070a0e1318250749000000000018284054609419240000000060c13141725250748000028404c5860949494942518000000c0f121617252525084700000024303c484c94949421200000000090e101116252507490000001c343c404c949494212400000050a0c0f12152525084a000000102028303c3c5894212c000000000000b0c111625054b00000000000000002c48540d300000000000000000d1025034c00000000000000004894940d2c000000000000000002525024c00000000000000000000940534000000000000000001225024d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002525024d0000000000000094949494112c000000000000000252525034c00000000000000009494940d34000000000000000252525034d00000000000000000094940938000000000000000002525024e00000000000000000000940534000000000000000000000000000000000000000000000000000000000000000000000025014d0000000000000094949494112c000000000000000252525034c00000000000000009494940d30000000000002525252525054b00000000949494949494941d265252525252525252525250b460000949494949494949494251c0000025252525252525250848000000004c9494949494941d24000000025252525252525074900000000009494949494941928000000000132525252525064b0000000000546094949494192c00000000010131a252525064c00000000003c5064689494193000000000f1616191b1d21074b0000000000404c58646c80193000000000000121516181e054d00000000003c50545c7094193400000000000121316191c054e0000000000383c4c586494193800000000d0f12151b2525074d0000000000384448647c9419380000000000d10151b1f25064e0000000034485c6c7880941d340000f16191b1e20252525094b00000040506470709494942130000000e12161b1b1e2525084d00002c40505c60687894942534000000c111617171a1c25084e0000002c3c50546068949421380000c101113171b1d2525094d0000003438404c5c6c78942138000000a0d1014161a1a1d084e0000283448505c646c7894253400000070b0f121518191b084f000000000028383c4c5454194400000000000090b0e1113055300000000000000002028380d540000000000000000000080157)
  | 3,6 => (205,206,22,0x25019d)
  | 4,1 => (1,32,210,0x1010100000000000000000000000000000000000000000000008080808000000000000000000000000000000000000000000020203030300000000000000000000000000000000000000000000c10100c100000000000000000000000000000000000000000000304040305000000000000000000000000000000000000000101414141414140000000000000000000000000000000000000405050606060606000000000000000000000000000000000001014141418181c1c1c000000000000000000000000000000000506060606070707080800000000000000000000000000000001414101c1c1c1c2020242000000000000000000000000000000000050506060606080908090000000000000000000000000000000000004101c1c1c1c241c2800000000000000000000000000000000000205060608080a070a0000000000000000000000000000000000000081818202424182c000000000000000000000000000000000000040406090a0a060b0000000000000000000000000000000000000101c2828282818280000000000000000000000000000000000010105080a0b0b070b000000000000000000000000000000000000008081820282c1830000000000000000000000000000000000002030307090a0c070c00000000000000000000000000000000000080808101c202c1c3400000000000000000000000000000000020203030404090b080d000000000000000000000000000000c0408101014142430302830000000000000000000000000000000020203050506060a0a090d00000000000000000000000000000040c0c1418181818182c2834000000000000000000000000010404050706070607070b0b0c0c0000000000000000000081010181c1c181c1c1c1c1c2828283c280000000000000000000305050606060504050405060606060f0b0000000000000040c0c1018181c14100c0c0c0c1414181c1c482c000000000000010406050603020000010101010506060607120a0000000081410141004000000000000040c1810141818181854230302020200000000000000000202020203030404040404041905)
  | 4,2 => (1,60,153,0xc0414000000000000000000000000000000080a040c000000000000000000000000000003040603060000000000000000000000000000020303818380000000000000000000000000010181c201020000000000000000000000000000a0c0e1008120000000000000000000000000000040609030a000000000000000000000000000283848502050000000000000000000000000001418202c102c00000000000000000000000000080c12160818000000000000000000000000000304090a040d00000000000000000000000000000305868186800000000000000000000000000001024300c380000000000000000000000000000040e1a061e0000000000000000000000000003070d0e040f0000000000000000000000000001818487020800000000000000000000000000c0c1c383814400000000000000000000000080c161e1e1e0c1e00000000000000000000040405080c0f100710000000000000000000000000020284870802888000000000000000000000000001420343c10480000000000000000000000000a0e161a220a24000000000000000000000000020708091005130000000000000000000000000003038507020a00000000000000000000000001028282c4814500000000000000000000000060e121418200c2a0000000000000000000203080a0c0c0d1308150000000000000001840484860606888a0a050a0000000000000142028282c2c34343444482c54000000000000040c101212181618181c1c162c000000000000000609090b0b0b0c0e0f140a160000000000000001830384840585860708050b80000000000000c0c0c1c1c24242c3438502c5c00000000000804060c0e0e10161820262a182c000000000003020303020708080c0d0f110c170000000000008180800002038505868809860b80000000000000000000c2024343c3c5050205800000000000000001212141a1e1e282828122800000000000000000004050a0b0c10101008150000000000000000000001020405878808838b000000000000000000000041820283c40481c580000000000000000000000080c121620200c2e000000000000000000000004050b0c0f1106170000000000000000000003048486878809038b000000000000000000000000c2028303c48185c0000000000000000000000040e14161a220c2e00000000000000000000000709090a0e1106160000000000000000000083040505870909040a000000000000000000000080c1c242c383c1c540000000000000000000008080a1214181c0e2a000000000000000102040506060a0a0a0d0a140000000000008182828303030305050707060900000101014141814141c1c20202c3838343c3c00000204060c0606040e06060a0e1212121e2000000204020200000000000204060506060f108180810000000000000000000102028303090780000000000000000000004040c0c14181c1c340000000000000000000000060a0c0a0a0a0c1400000000000000000001000104040404030806)
  | 4,3 => (7,91,123,0x2030043800000000000000000000038445c0c740000000000000000000608098a820f0000000000000000a0e1214151b061e00000000000000c161a22242a320e3e000000000001c20243c48505474207c0000000303040687888a0d0e8f050f0000000000606090e0f11151a1c091f0000000000c0c12181a202a2c301240000000000001c1c2030444c4c60208400000000000004048608898b8f8390800000000000000070a0e12171b06220000000000000000e1014202a300c46000000000000000202034485c7c188c00000000000000000005088b8d8212000000000000000000a0d10181d052400000000000000012181e3040440c4600000000000000000242c5c6c78149000000000000000000004870c0c821280000000000000000080a11171f05250000000000000000000001e2e36064c0000000000000000000243c60841098000000000000000006088c1091029280000000000000000090f13181b052600000000000000000181c2a30440a4c00000000000002c3848546088881c94000000058708890b0c0d91111185118000000070b0a101316181c1c1f0a2400000000e100e2222222a30363e144a0000000000000383c44445c687c1c980000000000058707090a8c8f91041300000000000000b0c110f171b1f0727000000000000000001e181e303e0a500000000000000000030305c748414a000000000000000000005878c0f821480000000000000000000b171b1e0429000000000000000141c30343e440c50000000000000000202c3c5c6c7c18a400000000000000000006898c0d8215000000000000000000a0f14181b052a000000000000000000014222630085600000000000000000003c445c6c10ac000000000000000405888c0c908315000000000000000060a0f12161b062b0000000000000001018222632360c56000000000001c38384054686c9420a8000003848687898a8c8e909313059400000090a0c0e1015161b1d22220b29000001012161e22222630383a3e1654000102424343c3c4c5c6468707830a80000820586070889098b8b8c8d8615800090c0e0f10111113131518180c2ba0c10141c1e1c1c22242828343a1c540000824382c282c343c444c586830ac000385040403858587880a0b0b8615f07030404080c0b0e10131418210e2a0000c080e161e20242c2c304246185000000000c1010303c405058647028a4000000000000000008098b0c0e0294800000000000000001416171c2105280000000000000262830383844440e4c000000000585858607070848484248c000000000008090b0b0b8d0d0e041200000000000000c0e0f11151818072500000000000000a14181e2a2c2c0e4a0000000000000141820344850541c980000000000000202850708888b03930000000000000060a0d0e13161607250000000000000000c141a1e20280c4c00000000000000000282c3c405014980000000000000000058788098b029280000000000000a0f1012161618072300000000000000000181e20262e0a4800000000000000000003c40486010900000000000000000060788090b02918000000000000000c0e0e0e0e12062100000000000001014161a24262a0e3c00000000000000c141c2c3844481c7c00000000000000020505870708030f80000000000000608080b0c0f11071e000000008080a0e14121c1c1c1e1438000000000000c14141828281c2020740000000000000000018202028282900000000000000000000000002030222)
  | 4,4 => (47,131,109,0x1a9b812480000000000000b4c4ccd10c1520000004e565e60666a708686128c0002425272c2f2f333538390a4700f909113159696989a1a9b05a45c6c78788c9ca4a8bcc8c8d43127032343e464a4c565c62666a1892016181d1f2224282b2d31330b4a0098a8c8d8f10921395981885a58050545c6478848c9cb0b4b82d2c022242a2e343a40444c52541698f111315171a1e21232629300c4c000098b8d0e91121416189b05258000000000647088949cb8c81d3000000000000003e464a525e0a9a00000000000001c2124282e054d00000000000000b8e10119402a70000000000000000008090b00d38000000000000000004e5c62069a0000000000000000000242b024e000000000000000000f129401a70000000000000000008ca0b00d34000000000000046505686860a9600000000000001d22262b2e054c0000000000000000e10931482268000000000000060748894a0153400000000000002c323c44480a9c000000000000000001f2126034e0000000000000000010939581a68000000000000000000088980938000000000000000003a404a069c000000000000000001f2843034d000000000000010131521a182a580000000000000708498a8b81530000000000000038424a52580a98000000000191d2025282f43074b0000b8d0e1012941516a1a18524e8708c909c9cb4b4c10d0d0c31180343e42484852565a64646a168e0181c1d222226272b2f2f310b480000d0d8f1011919396969705248058606c78848888a0acacb82d2402a3030364242444a50565a16940001516161c2020232528290a4b0090a0a0c0e0e909093139585a5803844445860687c7c8890a42d3000000262c2c38383e404e521298000000016191b1e2327292c084b000000000000a0d8f1193150326000000000000005c6878889c153400000000000002a323a444e0a9a00000000000000000191d23034e00000000000000000000d920127000000000000000000788c980d3400000000000000000003a42049c00000000000000000181c22034e000000000000000000e911201a6800000000000007c8494a8b4152c0000000000000363c424c560a980000000000000001a1d2227044d00000000000000a8c0e909302a6800000000000000000606c800d38000000000000000002e3640069c000000000000000001b1e25034d00000000000000000000c0f81270000000000000000004854700d38000000000000000002e3e46069a00000000000001b2023272c054b00000000000000a8d8f911382a60000000000000050687880901530000000000222a383c424e540e960000d12171b1f2126292c300a4998d0e90111294961718191a062300646874848c98a4b0b8c4c82d1c02a2c2e3840444a54585c5e169001213181c1f2225282a2e300b48008090b0c0d8f909213159685a4b84048546074788090a4a8ac3125c222228323438404a4a5058189200d0e0f121616181d2122240b4b000050587080a0a0b8e0f0f852680000000002c38404c5060701d3c0000000000000001e20242c08a200000000000000000000c0e0253)
  | 4,5 => (177,178,23,0x43019d)
  | 5,1 => (1,62,202,0x3010300000000000000000000000000000000000000000000c10081000000000000000000000000000000000000000000104050305000000000000000000000000000000000000000000c10140c180000000000000000000000000000000000000000060606030600000000000000000000000000000000000000010141c1c101c0000000000000000000000000000000000000505070708050800000000000000000000000000000000000000014141c2410240000000000000000000000000000000000000005050809040a0000000000000000000000000000000000000181c24282814280000000000000000000000000000000000000607090b0b050b0000000000000000000000000000000000000181c1c2c30143000000000000000000000000000000000000007070b0b0c050d000000000000000000000000000000000181820282c34341c3400000000000000000000000000000006070708090a0c0e080e00000000000000000000000000000000014141c20282c381c3c00000000000000000000000000000000000707090a0c0e060f0000000000000000000000000000000000000202030303814400000000000000000000000000000000000090a0b0c0d0f0610000000000000000000000000000001c1c28303030343c3c243c00000000000000000000000000000007080b0d0d0e0f10081000000000000000000000000000000000000242c34383c44184400000000000000000000000000000000000a0b0c0e10110612000000000000000000000000000000000202c34404048481c48000000000000000000000000000000060a0d0f0f1112130813000000000000000000000000000001c242028384040444c245000000000000000000000000006060708080c10101212140b14000000000000000000000000000001c1c20304044484c4c24540000000000000000000000000005080d0f0f11111314140a1500000000000000000000000182834383c3c3c444c5050503050000000000000000000000001070a0e0e0f0f0f101313150c15000000000000000000000000808202838383c403c4c5054305800000000000000000000000203080a0e0e0f10101314150c16000000000000000000000000410101c2c28303040384850305c000000000000000000010404050308080a0b0c0d1313140e170000000000000001010140c0c0c0c1c2830344c484c54584058000000000000000405000202010102070a0c0c121313131017000000000000000000008000808040418282848444c4c54385c000000000000000000000101010207090c1110121315150d1600000000000000008040404101c2434404448484c4c5050405000000000000000000000010305090c0d0f1112101212150d15000000000000000000000040c202024343434343c3c44543458000000000000000000020204050708080c0c0c0d1013120e160000000000000000000000c080c141c1c1c202c383c4044345c0000000000000000000103040606060507090a0e0f0f100e17000000000000000040c1818140c080c18181c24343448504058000000000000000203050500000000020306070b0c0f12101700000000000000c0c10000000000000000c18203038404c445c00000000020200000000000000000305070c0c0c10131413160000000000000000000000004101c2428343040484c505030500000000000000000000000000409090b0c0c0d0d1111110b15000000000000000000000001c2424282c242c2c3030304830540000000000000000040606090908090b0c0b0b0d0d110e0f1400000000010181014201c202c282c2c282c3030302c383c4c4a0404010606070b080908080a0a0a0b090a0b0b0c0e0f0f180f000000814040c101c1c20182020282420202020242828285440000300000005050606060608080808040506060707090a1610000000010080c1400181820200008080810101018241c20503c0100000000010708000000000000000002040304040408170d00000080000000000000000000000000000000c14181c1c542800000000000000000000000000000000000303040405050608)
  | 5,2 => (6,96,188,0x15011900000000000000000000000000000000000001516190319000000000000000000000000000000000001415161a041a0000000000000000000000000000000001214141519051b00000000000000000000000000000000d0f10131819061c000000000000000000000000000040a0e1116171a1c081c000000000000000000000000004050b0f141515191b091d00000000000000000000000040406080e131415181a0a1e000000000000000000000000505080b10121516191d0a1e00000000000000000000000000007080e101215181d081f000000000000000000000000006080c0e101416191a091f0000000000000000000000607080d0d1316181a1d1e0b1e00000000000000000000000000608091014171a1b1f091f00000000000000000000000000707070d1315171d1f09200000000000000000000000000000008091113151d1e072100000000000000000000000000000080e141417191f07210000000000000000000000000000808091214171d1f08220000000000000000000000000000008090f12151d1e072300000000000000000000000000000090b0f14151d1f072300000000000000000000000000000000a0c10131d1f062400000000000000000000000000000090a0d101d1e1f072400000000000000000000000000a0b0b0e151d1f2223092300000000000000000000000000a0b0b0f131d1e1f2009240000000000000000000000000000b0d0f0f17181d1f082500000000000000000000000000c0b0c0e15181d1f230925000000000000000000000000000000b0d12191d1e1f0726000000000000000000000000000000d131618191b230726000000000000000000000000b0f111116171a1d1e230a25000000000000000000000000c0f0f101113191b1d1e0a2600000000000000000000d0d0c0d0e111317191b1c1e0c260000000000000000c0c0c0c0e0e1213181a1b1d1e230e2500000000000000b0b0c0e0d121616191d1c1c1e20230f2300000000000000000000c0d0f1115161a1d1d1b1e200c24000000000000000000000000c0f1012171717181d240a2500000000000000000000000000e0e10141214191f220926000000000000000000000000c0d0e1010151d1e1f220a26000000000000000000000000000000e0c12151d1e1f07270000000000000000000000000000007090f1215151d072800000000000000000000000000005070e0f13161d20082800000000000000000000000000000000a0e1215171d062900000000000000000000000000000080f1213181d1f07290000000000000000000000000000d1013171d1f222408280000000000000000000000000000a0d11161d1e1f22082900000000000000000000000000008090e13171d1e21082a000000000000000000000000000080b1016181d1e25082a00000000000000000000000000006090d161b1b1f22082b00000000000000000000000040609141a1a1d1e1f240a2b00000000000000000000000081618181b1d1e2124260a2a00000000000000000000000121216171a191b1f21250a2b00000000000000000000e0f101212171a191d1f21260c2b00000000000000b0c0d0f0f121519181c1d1f2325280f2a000000000000b0c0e0f13161b1c1e1e1f242527272810280000000000000000b0d12171a1a1d1d1e20202523240e290000000000000000409111618191a191a1d1e1f20200e2a000000000000003090d13151917171a1a1b1c1d1e220f2a000000000000002040b0e10161418191617181c1d1e0f2b000000000000103060b0f131319111014161a1b1c20102b00000000004060a0e0e100d0d0b14121718191b1f21112a00000000004080b0c0c0b090808100f151616181c1d112b00000000307090909000000070e100f131415171a1f122b00004070804000000000000000e0f101315171b1f20142a800000000000000000000000c0e1114171c1c1f2021162800000000000000000000000000a0e111415191c1d1d092900000000000000000000000070a0c11141517151b1d0a29000000000000000000007070a0b0f12151317181c1f0c28000000000000000050509090b0f101615181a1d21230e26000000000000007090b0d0e1114171a1f1f202123210f2300000000000000005090b0c0e141617181a1c1c1c1c0e240000000000000000007090b0d1012161618171718190d250000000000000000005080c0e0f121414131416171f0d25000000000000000000000090c0d0e100d0e111314170b260000000000000000000070a0c0b09090b0d0f1015180c26000000000000000000908030305070b0c0e121616180d250000000000000000005000000000008090b0e1212150d260000000000000000000000000000607090c0f0f11140826000000000000000000000000000070b0b0d0f0f131408250000000000000000000000007090a0b0a0c1014151c0a230000000000000000000000000060203060a0c0f12150924000000000000000000000000000000303080b0e111307240000000000000000000000000000004080a0c1010140723000000000000000000000000005080a0b0e1013171b092100000000000000000020307090b0f101217191a1a1b0d1e0000000000000000000000408090b0e0e14141717180b1f00000000000000000000007080a0a0b0f11111313150b1f0000000000000000004090909090c0c0c0f0f0f11150d1e00000000000000000000709060607090a0b0b0b0c120c1f000000000000000000000040604040406080a0a09090b2100000000000000000000000020400000004070705050a230000000000000000000000000000000000000030403032500000000000000000000000000000000000000000020127)
  | 5,3 => (51,137,134,0xf4052000000000000000000000000393b4003480000000000000000000000d0dce0f011240000000000000000032333336373d0649000000000000a4bcbcc8d4d8e4f4f8252000000000024262c2d2e3234373a3b0a490000007c888c9ca8b4c4ccd0dce0f03125d1e1f202526292e30313537393c3c0f48787c8c94a4b0b4c4c8d8e8e8f4f4f43d1800000222528292d2e3236373b3b3b0c4700000000008c90a4a8bcd4dce0e0e02920000000000002225262c32333738390949000000000084888ca4c0c8d0e0e4f02924000000000000000222b2f3238383a074a00000000000000000000b0c0d4d4dc152c00000000000000000002d3334353a054b00000000000000000000a0b4c4c8d815300000000000000000000002d303436044c00000000000000000000b0c4c4dcf0152c0000000000000000000282f2f3238054c0000000000000000000000a8acc0d01134000000000000000000026282a3034054d000000000000000000008c98a0b8c4153800000000000000000000000292d31034e000000000000000000000000acd4e00d3400000000000000000000000002e33024e000000000000000000000000a8bcd40d38000000000000000000000002e373a034d00000000000000000000c0d4dce8f0152c00000000000000000002b31333637054c0000000000000000000000b4c4d0d011340000000000000000000292e303235054d0000000000000000000098acb4bcc415380000000000000000000002a2b3235044e000000000000000000009cb8ccd4d815340000000000000000000262a323334054e000000000000000000009cbcc0c4d81538000000000000000272c2e2f313337074d000000000098a0acacb8bcc8d8dce0292c000000000002728282b2b2f333435094c00000000009c9c9ca0a0acc0c4d0dc2930000002727272828282c2f303336370c4b8c9494949ca0a4b0b0c0ccccdcdce03d264252529292c3030333435373737390f460000009498a4b0b4c0d0d0d0d4d4d4311c00000000025282b2c3134343535350a480000000000009ca0a4b4c4c4d0d0d425240000000002425262a2d2e313134360a49000000000000000094a4acb4b8c0d41d280000000000000000000262b2c2d35054b00000000000000000000a0a4a8c8d8152c00000000000000000002627292e35054c00000000000000000000009ca8c4c8113000000000000000000002b2d2f3136054b000000000000000000009ca8b0b8cc153000000000000000000000028282b2f044d000000000000000000009498a4acc415340000000000000000000202225272c054e0000000000000000000000008894b80d3800000000000000000000000272d32034d00000000000000000000000000a4b8093800000000000000000000000242731034e000000000000000000000000acbccc0d3400000000000000000002b2e343639054b00000000000000000000a0b0c8d0d81530000000000000000000000282c3132044d0000000000000000000090a8b4b4d01534000000000000000000020252b2b30054e000000000000000000000098a0b0bc11380000000000000000000262a2b2f34054d00000000000000000000889ca0a4bc153800000000000000000002527272c30054e0000000000000000889090a8b4c4e81d34000000000202324282a2c33393a3b0a4b0000000000008c9094a4a8c0d8dce8253000000000024242425272d323338390a4c0000008484849498a8b8bcccd0dce8312df1f1f2222262a2b2f303337393d3e0f4980808c949cacb0b8ccd8dcf0f4f8fc3d1c0000020242528292b2f3235393a3d0c490000000000848894a0a8b8bcc0d8e0292c000000000001e1f2326272a2d2d33094d0000000000000000007c9498a4a4a8193c00000000000000000000020242528045100000000000000000000000070848c0d4c0000000000000000000000000001f0155)
  | 5,4 => (187,188,23,0x5c019d)
  | 6,1 => (6,97,149,0x600460000000000000000000000000000002430043200000000000000000000000000e1515190419000000000000000000000000408898c8c828d00000000000000000000001c44444c5868186c000000000000000000008181c2426282e0e38000000000000000020b0b131313131519091c00000000000000085858608888a0a0a0b050e8000000000000004143030303848505054287800000000000000414141a1a1a242a2a2a143c00000000000000004040b0d0d11131316091f000000000000000000285870709090a0b040f8000000000000004283030484c4c505c6c2878000000000000000081616262626262a30123e000000000000000010b0c0d101414141609200000000000000000086060606070a0a0a8490800000000000000818183434344c545458288400000000000000004040e1a1a1c282c2c12440000000000000000000030c0e0e141515072300000000000000000010306878a8a8b0b8411800000000000000000000c34383c5858601c9000000000000000000061c1c1e2c2e32361048000000000000004080f0f171818191c200a230000000000000000287880c0c0c0c0d0e84920000000000000000144044485464646464249400000000000000c22222222262c2c3232144a0000000000000070b0b121212121414180a260000000000000038386080809090991120513000000000000002038384044888c8c90902894000000000000000101014464646464646124c0000000000000040422242424242424240a260000000000000001212121212121212120492800000000000008c8c8c8c8c8c8c8c8c8c288c000000000000048484848484848484848144800000000000000022222424242424252509250000000000000001292911111119192928493000000000000009898987c7c849898989828980000000000000004c4c364c3c3c4c4c4e124e000000000000000000025252525252527072800000000000000000131313131313131404140000000000000000000054989898989c9c1ca40000000000000000048484a4a4a4e505010520000000000000232323232326282828280a280000000000000001212121212139494948494800000000000000090908c909494a0a4a424a80000000000000444242464a4c4c50505414540000000000000181b1b212425262626290a2b00000000000000b8c8e11121293939395051580000000000000687c8c989c9ca0a0a8a828a800000000000002e3640484c4c50505050145600000000000001c2121242427292929290a2b0000000000d90909090929414949494948615005c74808888888898a0a0989c9ca0a0a040a0026343c42444446464c444448484c4e52205200014181f2121232321212121222225280f2a0080a0e0f8f910e8f8f8f8f8f8f8f92138815000044547070808c64647078788080808c3cac0002430303a422a2a2c30383e4040404e1e5721212191e00001218181d1f1f1f232628112a0000009800000000b8b8c8c8c8e0f111207158000000000000054545c60686870707c9828ac0000000000000202c323234343a44485214540000000000000171919191c26262528280a280000000000000000b8b8b8d12929292928494800000000000004858606098989898989828a400000000000002e304c4c4c4c4c4c4c4c14500000000001517171925252525252525250c2600e909091919191919191919191919191881180007474804880909090909090909090903c900002e2e383838424848484848484848481e4a016161616161d212123232323232323251025000000b8b8b8b8e8e901010109090909207130000000000005c5c7070707878787888942c9800000000000002c2c343434343e464a4a144a00000000000000014141414141b202323092600000000000000a8a8a8a8a8a8e10101205130000000000000058585858587070849090289400000000000002c2c2c2c3a42424646461446000000000000000171717171d1d202020092400000000000000b8b8b8b8b8b8e0e0e1085120000000000000058585858585858748484288c0000000002e2e2e2e2e2e2e3a3a404040184201717171717171717171c1c1c1e1e1e1e101e0000b0b0b0b0b0b0b0b0b0b0b0d0d0d0d078f805050505050505050505050505050506c407c02a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a20400000000151515151515151515151515150d220000000000000000a0a0a0a0a0a0a0a0a049200000000000000000000484848484848481c980000000000000000000001e1e1e1e1e1e0c50000000000000000000000000000101010032a)
  | 6,2 => (54,140,95,0x1e1f012380000000003b3b3c3f43054600000000767676767a800c8e000000d0d4e0f0f0f0f01d2001a1a1a1a1b1c9c9e1e04a42a2e2e353535353737390a4954545e66666a6a6c6c6e1492acc4c4ccccd8d8d8e0f029200159596989a1a1b9b9b84a4a727292b2e32353535370a49004e54586268686a6a701290a0c0c8c8d0d0d8dce4e429180151618991a9a9a9b9b84a38026282b31333335363609480000004e626464666c6c0e92000000acc8c8c8d0dcdc1d240000013999999999a9c03a5000000002d2d2d333334064b0000005252525a5a68680e96000000989898a4a4b8cc1d30000000000131315191a02a60000000000272c2e3335054b00000000000050545a660898000000000000949ca4cc1134000000000000013169a01a680000000000000002935024e000000000000004c5e5e069c000000000000acacc0d81134000000000001414161b022700000000002626293037054e00000000004e587070700a9a000000a4c8e4e4e4e4e41d2c0000013971d1d1d1d1d03a6000000002b3434343439064d000000526060606066660e9a000000a0b4b4b4b4bcbc1d38000001595959596161603a7002a2a2a2a2a2a2a2c2c094d00545454545454545454129cacacacacacacacacacac29380001515151515151515042680002a2a2a2a2a2a2a2c084b000000005656565656560c9800000001191919191918193000022a3a3a3a3a3a3a384258000474747474747474708498c8c8c8c8c8c8c8c8c8c148c011d1d1d1d1d1d1d1d1c251c022a2a3a3a3a3a3a3a384a4000000454545464646460749000000848488888888920e92000000f8f905050505201d2800000001c1e9e9e9ea303258000003737373737434a074b00000070707070707e900e980000000000e4e4e5152815300000000001d20a425a582a58000000000003b454949044c00000000000076828c8c089a0000000000000109092c0d340000000000000001e240127000000000000003d444b034e0000000000007c909498089a000000000000f9111d2411380000000001e1f21a2a502a700000000003d3f474b4b054d0000007c8690909696960e96000000f4f511112121201d3000000001e9f1f2222220326800000393c3e3e3e3e4a074d00000074747a7e7e7e8c0e9c000000ececf8fcfd01281d3801d9d9e1f1f202324a584a6803a3a3c3c3c3f404547094e707074767a7a7e7e8292149c00e4f0f0f4f501151d282535d1e1e1e1fa1a32425250525803a3a3a3d3d40444646094c6a727676767c7c80808c1498e8ececf0f0f8f9091d1c292dc1d1d1e1e1e1e21a1a3852580353538383b3d3d3d3d094d0000006a6a6a6a72787a0e9e00000000c4d0d8d8d8d8194400000000017191a9b1b02a9800000000000000033350255)
  | 6,3 => (193,194,23,0x71019d)
  | 7,1 => (49,134,135,0x48014900000000000000000000008c8c90900890000000000000000000011919191918152400000000000000023a3a3a3a3a3a383a48000000000464747474747474747470a48008c8c8c8c8c8c8c8c8c8c8c8c8c8c1c8d09151d1d1d1d1d1d1d1d1d1d1d1d1c3d1c021a323a3a424242424242424242407240044444646484848484848484848480e49888888888e929292929292929292921e920000000115212525252525252525282d2800000000000002424242424242425042580000000000000004949494949494b074b0000000000000000009292929294940c9800000000000000011d212121292d2c1d30000000000000000002324a5a5a5a5832580000000000000000000004a4c4c4c044c000000000000000000000000969898069a0000000000000000000001252d2d341134000000000000000000000000024a60127000000000000000000000000004a4d024e000000000000000000000096969a9a089a0000000000000000000000012d2d2c0d380000000000000000000002626262602270000000000000000004b4c4c4c4c4c064d0000000000000000009696969696960c9600000000000000000000013131313011300000000000000000000000026262601a680000000000000000000004b4b4b4d044d000000000000000000000000009298049c000000000000000000000000012934093800000000000000000000023a5a6a68226800000000000000000000000484b4b034e000000000000000000000090909098089c000000000000000001252525253130193400000000000000024a4a4a4a5a5a583a5800000000000000000484848484848064c0000000000000000929292929292920e98000000000000012525252525252524212c0000000242424242424242424242405a4c646464646464646464646464646460f46008e8e8e8e8e8e8e8e8e8e8e8e8e8e1c8e00f0f0f0f0f0f0f121212121212120392001e9e9e9e9e9e9e9e9e9e9e9e9e9e8724be3e3e3e3e3e3e3e3e3e3e3e3e3e3e0f49000000007878787878787878787878169400000000000000ecececececececec212c0000000000000001d9d9d9d9d9d9d83a58000000000000000003c3c3c3c3c3c064c0000000000000000727272767676760e98000000000000000000e0e0ecececec192c0000000000000000000001c1e1e1e022600000000000000000000000039393c034d00000000000000000000006e6e727a089a00000000000000000000000000dce8093800000000000000000000000001c1d8127000000000000000000000037393939044d000000000000000000000000707070069c0000000000000000000000e0e0e0e01138000000000000000001c9c9c9c9c9c8326800000000000000000383838383839064b0000000000000000000000707070700898000000000000000000000000e4e4e40d340000000000000000000001b9b9c9c822680000000000000000000000000373a024e000000000000000000000000007076049c0000000000000000000000dce4e4ec1134000000000000000000000001c1c1c81a700000000000000000000003838383a044e00000000000000000072727272767c0c9a0000000000000000e4e4e8f0f0f0f41d2c000000000000000001d1d1d9d9d9d83260000000000000000393b3b3b3b3b3b074c000000000000007478787878787878109600000000e8ececececececececf0fc2d25d9d9d9d9d9d9d9d9d9d9ea020202007a3003c3c3c3c3c3c3c3c3c3c3e3e40400e4700787878787878787878787a7a7c821c90f4f4f4f4f4f4f4f4f4f4f4f4f4fd083d2001f1f1f1f1f1f1f1f1f1f1f1f1f1f072500000000003d3d3d3d3d3d3d3d3d3e0a4c00000000000000007a7a7a7a7a7a7a0e9c00000000000000000000f8f8f8f8f815400000000000000000000001e1e1f1f022900000000000000000000000000003c0154)
  | 7,2 => (182,183,24,0x84019d)
  | 8,1 => (178,179,24,0x8f019d)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_0_1 : Holds (everyFrom (RO 1 0) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 0)) v_1_0_0.out rfl) v_1_0_1.out rfl)

def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_1_1 : Holds (everyFrom (RO 1 1) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 1)) v_1_1_0.out rfl) v_1_1_1.out rfl)

def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_2_1 : Holds (everyFrom (RO 1 2) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 2)) v_1_2_0.out rfl) v_1_2_1.out rfl)

def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_3_1 : Holds (everyFrom (RO 1 3) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 3)) v_1_3_0.out rfl) v_1_3_1.out rfl)

def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_4_1 : Holds (everyFrom (RO 1 4) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 4)) v_1_4_0.out rfl) v_1_4_1.out rfl)

def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_5_1 : Holds (everyFrom (RO 1 5) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 5)) v_1_5_0.out rfl) v_1_5_1.out rfl)

def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 1 = true) := ⟨by decide +kernel⟩

def v_1_6_1 : Holds (everyFrom (RO 1 6) 1 1 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 2 rfl
    (every_append 2 (every_append 1 (every_zero (RO 1 6)) v_1_6_0.out rfl) v_1_6_1.out rfl)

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

def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 68 = true) := ⟨by decide +kernel⟩

def v_2_4_1 : Holds (everyFrom (RO 2 4) 68 20 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 88 rfl
    (every_append 88 (every_append 68 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)

def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 91 = true) := ⟨by decide +kernel⟩

def v_2_5_1 : Holds (everyFrom (RO 2 5) 91 25 = true) := ⟨by decide +kernel⟩

def v_2_5_2 : Holds (everyFrom (RO 2 5) 116 13 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 129 rfl
    (every_append 129 (every_append 116 (every_append 91 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl) v_2_5_2.out rfl)

def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 170 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 170 rfl
    (every_append 170 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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

def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 61 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 61 rfl
    (every_append 61 (every_zero (RO 3 2)) v_3_2_0.out rfl)

def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 46 = true) := ⟨by decide +kernel⟩

def v_3_3_1 : Holds (everyFrom (RO 3 3) 46 18 = true) := ⟨by decide +kernel⟩

def v_3_3_2 : Holds (everyFrom (RO 3 3) 64 36 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 100 rfl
    (every_append 100 (every_append 64 (every_append 46 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl)

def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 71 = true) := ⟨by decide +kernel⟩

def v_3_4_1 : Holds (everyFrom (RO 3 4) 71 21 = true) := ⟨by decide +kernel⟩

def v_3_4_2 : Holds (everyFrom (RO 3 4) 92 35 = true) := ⟨by decide +kernel⟩

def v_3_4_3 : Holds (everyFrom (RO 3 4) 127 12 = true) := ⟨by decide +kernel⟩

def v_3_4_4 : Holds (everyFrom (RO 3 4) 139 10 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_append 139 (every_append 127 (every_append 92 (every_append 71 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl)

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

def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 30 = true) := ⟨by decide +kernel⟩

def v_4_1_1 : Holds (everyFrom (RO 4 1) 30 30 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 30 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 38 = true) := ⟨by decide +kernel⟩

def v_4_2_1 : Holds (everyFrom (RO 4 2) 38 16 = true) := ⟨by decide +kernel⟩

def v_4_2_2 : Holds (everyFrom (RO 4 2) 54 28 = true) := ⟨by decide +kernel⟩

def v_4_2_3 : Holds (everyFrom (RO 4 2) 82 9 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_append 82 (every_append 54 (every_append 38 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl)

def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 55 = true) := ⟨by decide +kernel⟩

def v_4_3_1 : Holds (everyFrom (RO 4 3) 55 29 = true) := ⟨by decide +kernel⟩

def v_4_3_2 : Holds (everyFrom (RO 4 3) 84 11 = true) := ⟨by decide +kernel⟩

def v_4_3_3 : Holds (everyFrom (RO 4 3) 95 24 = true) := ⟨by decide +kernel⟩

def v_4_3_4 : Holds (everyFrom (RO 4 3) 119 5 = true) := ⟨by decide +kernel⟩

def v_4_3_5 : Holds (everyFrom (RO 4 3) 124 7 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_append 124 (every_append 119 (every_append 95 (every_append 84 (every_append 55 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl) v_4_3_4.out rfl) v_4_3_5.out rfl)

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

def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 17 = true) := ⟨by decide +kernel⟩

def v_5_0_1 : Holds (everyFrom (RO 5 0) 17 10 = true) := ⟨by decide +kernel⟩

def v_5_0_2 : Holds (everyFrom (RO 5 0) 27 15 = true) := ⟨by decide +kernel⟩

def v_5_0_3 : Holds (everyFrom (RO 5 0) 42 20 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_append 42 (every_append 27 (every_append 17 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)

def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 27 = true) := ⟨by decide +kernel⟩

def v_5_1_1 : Holds (everyFrom (RO 5 1) 27 10 = true) := ⟨by decide +kernel⟩

def v_5_1_2 : Holds (everyFrom (RO 5 1) 37 4 = true) := ⟨by decide +kernel⟩

def v_5_1_3 : Holds (everyFrom (RO 5 1) 41 7 = true) := ⟨by decide +kernel⟩

def v_5_1_4 : Holds (everyFrom (RO 5 1) 48 16 = true) := ⟨by decide +kernel⟩

def v_5_1_5 : Holds (everyFrom (RO 5 1) 64 11 = true) := ⟨by decide +kernel⟩

def v_5_1_6 : Holds (everyFrom (RO 5 1) 75 15 = true) := ⟨by decide +kernel⟩

def v_5_1_7 : Holds (everyFrom (RO 5 1) 90 6 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 96 rfl
    (every_append 96 (every_append 90 (every_append 75 (every_append 64 (every_append 48 (every_append 41 (every_append 37 (every_append 27 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl)

def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 60 = true) := ⟨by decide +kernel⟩

def v_5_2_1 : Holds (everyFrom (RO 5 2) 60 26 = true) := ⟨by decide +kernel⟩

def v_5_2_2 : Holds (everyFrom (RO 5 2) 86 12 = true) := ⟨by decide +kernel⟩

def v_5_2_3 : Holds (everyFrom (RO 5 2) 98 25 = true) := ⟨by decide +kernel⟩

def v_5_2_4 : Holds (everyFrom (RO 5 2) 123 6 = true) := ⟨by decide +kernel⟩

def v_5_2_5 : Holds (everyFrom (RO 5 2) 129 8 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 137 rfl
    (every_append 137 (every_append 129 (every_append 123 (every_append 98 (every_append 86 (every_append 60 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl) v_5_2_4.out rfl) v_5_2_5.out rfl)

def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 188 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 188 rfl
    (every_append 188 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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

def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 22 = true) := ⟨by decide +kernel⟩

def v_6_0_1 : Holds (everyFrom (RO 6 0) 22 14 = true) := ⟨by decide +kernel⟩

def v_6_0_2 : Holds (everyFrom (RO 6 0) 36 6 = true) := ⟨by decide +kernel⟩

def v_6_0_3 : Holds (everyFrom (RO 6 0) 42 8 = true) := ⟨by decide +kernel⟩

def v_6_0_4 : Holds (everyFrom (RO 6 0) 50 15 = true) := ⟨by decide +kernel⟩

def v_6_0_5 : Holds (everyFrom (RO 6 0) 65 12 = true) := ⟨by decide +kernel⟩

def v_6_0_6 : Holds (everyFrom (RO 6 0) 77 13 = true) := ⟨by decide +kernel⟩

def v_6_0_7 : Holds (everyFrom (RO 6 0) 90 7 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 97 rfl
    (every_append 97 (every_append 90 (every_append 77 (every_append 65 (every_append 50 (every_append 42 (every_append 36 (every_append 22 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl)

def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 64 = true) := ⟨by decide +kernel⟩

def v_6_1_1 : Holds (everyFrom (RO 6 1) 64 21 = true) := ⟨by decide +kernel⟩

def v_6_1_2 : Holds (everyFrom (RO 6 1) 85 16 = true) := ⟨by decide +kernel⟩

def v_6_1_3 : Holds (everyFrom (RO 6 1) 101 19 = true) := ⟨by decide +kernel⟩

def v_6_1_4 : Holds (everyFrom (RO 6 1) 120 10 = true) := ⟨by decide +kernel⟩

def v_6_1_5 : Holds (everyFrom (RO 6 1) 130 7 = true) := ⟨by decide +kernel⟩

def v_6_1_6 : Holds (everyFrom (RO 6 1) 137 3 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 140 rfl
    (every_append 140 (every_append 137 (every_append 130 (every_append 120 (every_append 101 (every_append 85 (every_append 64 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl) v_6_1_5.out rfl) v_6_1_6.out rfl)

def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 194 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 194 rfl
    (every_append 194 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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

def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 57 = true) := ⟨by decide +kernel⟩

def v_7_0_1 : Holds (everyFrom (RO 7 0) 57 28 = true) := ⟨by decide +kernel⟩

def v_7_0_2 : Holds (everyFrom (RO 7 0) 85 10 = true) := ⟨by decide +kernel⟩

def v_7_0_3 : Holds (everyFrom (RO 7 0) 95 26 = true) := ⟨by decide +kernel⟩

def v_7_0_4 : Holds (everyFrom (RO 7 0) 121 5 = true) := ⟨by decide +kernel⟩

def v_7_0_5 : Holds (everyFrom (RO 7 0) 126 8 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 134 rfl
    (every_append 134 (every_append 126 (every_append 121 (every_append 95 (every_append 85 (every_append 57 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl) v_7_0_4.out rfl) v_7_0_5.out rfl)

def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 183 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 183 rfl
    (every_append 183 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 19)

theorem comp2 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37)

theorem comp3 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67)

theorem comp4 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67) (Nat.pow 2 92)

theorem comp5 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl, show cb 5 = 92 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67) (Nat.pow 2 92) (Nat.pow 2 113)

theorem comp6 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl, show cb 5 = 92 from rfl, show cb 6 = 113 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 1) (Nat.pow 2 19) (Nat.pow 2 37) (Nat.pow 2 67) (Nat.pow 2 92) (Nat.pow 2 113) (Nat.pow 2 132)

theorem comp7 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 19 from rfl, show cb 3 = 37 from rfl, show cb 4 = 67 from rfl, show cb 5 = 92 from rfl, show cb 6 = 113 from rfl, show cb 7 = 132 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

def b153_132_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_132_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem b153_132 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    rcases Nat.lt_or_ge a 119 with g | g
    ·
      rcases Nat.lt_or_ge a 116 with g | g
      ·
        exact R5 c b153_132_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b153_132_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      ·
        exact R5 c b153_132_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b153_132_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_132_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b153_132_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b153_132_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b153_132_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b153_132_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_132_c9.out (by omega) (by omega) hf hst

def b153_133_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_133_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b153_133 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    rcases Nat.lt_or_ge a 119 with g | g
    ·
      rcases Nat.lt_or_ge a 116 with g | g
      ·
        exact R5 c b153_133_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b153_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        exact R5 c b153_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_133_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_133_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b153_133_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b153_133_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b153_133_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_133_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_133_c9.out (by omega) (by omega) hf hst

def b153_134_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_134_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b153_134 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    rcases Nat.lt_or_ge a 121 with g | g
    ·
      rcases Nat.lt_or_ge a 116 with g | g
      ·
        exact R5 c b153_134_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 119 with g | g
        ·
          exact R5 c b153_134_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_134_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        exact R5 c b153_134_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b153_134_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_134_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b153_134_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b153_134_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_134_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b153_134_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_134_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b153_134_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_134_c12.out (by omega) (by omega) hf hst

def b153_135_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_135_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b153_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  ·
    rcases Nat.lt_or_ge a 122 with g | g
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      ·
        exact R5 c b153_135_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        ·
          exact R5 c b153_135_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_135_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        exact R5 c b153_135_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b153_135_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_135_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b153_135_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_135_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_135_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_135_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_135_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b153_135_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_135_c12.out (by omega) (by omega) hf hst

def b153_136_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c8 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c9 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c10 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c11 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c12 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_136_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b153_136 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      ·
        rcases Nat.lt_or_ge a 116 with g | g
        ·
          exact R5 c b153_136_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        ·
          exact R5 c b153_136_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_136_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b153_136_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b153_136_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_136_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b153_136_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_136_c14.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_136_c15.out (by omega) (by omega) hf hst

def b153_137_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_137_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b153_137 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 122 with g | g
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      ·
        exact R5 c b153_137_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        ·
          exact R5 c b153_137_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_137_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b153_137_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b153_137_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b153_137_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b153_137_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b153_137_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_137_c13.out (by omega) (by omega) hf hst

def b153_138_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_138_136_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_138_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b153_138_136 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_138_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_138_136_c1.out (by omega) (by omega) hf hst

def b153_138_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b153_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_138_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        ·
          exact R5 c b153_138_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_138_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b153_138_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_138_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b153_138_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b153_138_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_138_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b153_138_c14.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            obtain rfl : a = 136 := by omega
            exact b153_138_136 c hst
          ·
            exact R5 c b153_138_c16.out (by omega) (by omega) hf hst

def b153_139_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_139_c17 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_139_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b153_139_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          exact R5 c b153_139_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b153_139_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            exact R5 c b153_139_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_139_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_139_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_139_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b153_139_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_139_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b153_139_c15.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            exact R5 c b153_139_c16.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_139_c17.out (by omega) (by omega) hf hst

def b153_140_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_127_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 127)) false = false) := ⟨by decide +kernel⟩

def b153_140_127_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 127)) false = false) := ⟨by decide +kernel⟩

theorem b153_140_127 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 127 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 127)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_140_127_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_140_127_c1.out (by omega) (by omega) hf hst

def b153_140_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_140_138_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_140_138_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b153_140_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b153_140_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_140_138_c1.out (by omega) (by omega) hf hst

def b153_140_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_140_139_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_140_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_140_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_140_139_c1.out (by omega) (by omega) hf hst

theorem b153_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    rcases Nat.lt_or_ge a 123 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_140_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_140_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b153_140_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_140_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_140_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_140_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b153_140_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            obtain rfl : a = 127 := by omega
            exact b153_140_127 c hst
          ·
            exact R5 c b153_140_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_140_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_140_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_140_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_140_c12.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_140_c13.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_140_c14.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_140_c15.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b153_140_c16.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            obtain rfl : a = 138 := by omega
            exact b153_140_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b153_140_139 c hst

def b153_141_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c2 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c3 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c4 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_141_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_141_139_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_141_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_141_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_141_139_c1.out (by omega) (by omega) hf hst

def b153_141_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_141_140_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_141_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_141_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_141_140_c1.out (by omega) (by omega) hf hst

theorem b153_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      ·
        rcases Nat.lt_or_ge a 118 with g | g
        ·
          exact R5 c b153_141_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        ·
          exact R5 c b153_141_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b153_141_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_141_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b153_141_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_141_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_141_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b153_141_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b153_141_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_141_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b153_141_c15.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b153_141_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b153_141_140 c hst

def b153_142_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_127_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 127)) false = false) := ⟨by decide +kernel⟩

def b153_142_127_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 127)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_127 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 127 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 127)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_142_127_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_127_c1.out (by omega) (by omega) hf hst

def b153_142_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_131_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

def b153_142_131_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_131 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_142_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_131_c1.out (by omega) (by omega) hf hst

def b153_142_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_134_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_142_134_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_134 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_142_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_134_c1.out (by omega) (by omega) hf hst

def b153_142_135_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_142_135_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_142_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_135_c1.out (by omega) (by omega) hf hst

def b153_142_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_142_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_142_140_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b153_142_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_140_c1.out (by omega) (by omega) hf hst

def b153_142_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_142_141_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_142_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b153_142_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_142_141_c1.out (by omega) (by omega) hf hst

theorem b153_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_142_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_142_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b153_142_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          ·
            exact R5 c b153_142_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_142_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b153_142_c5.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 127 := by omega
          exact b153_142_127 c hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_142_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b153_142_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_142_c9.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          obtain rfl : a = 131 := by omega
          exact b153_142_131 c hst
        ·
          exact R5 c b153_142_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b153_142_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            obtain rfl : a = 134 := by omega
            exact b153_142_134 c hst
          ·
            obtain rfl : a = 135 := by omega
            exact b153_142_135 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b153_142_c15.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_142_c16.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b153_142_c17.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact b153_142_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact b153_142_141 c hst

def b153_143_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_133_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

def b153_143_133_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem b153_143_133 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 133 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b153_143_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_143_133_c1.out (by omega) (by omega) hf hst

def b153_143_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_143_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_143_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_143_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_143_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_143_140_c1.out (by omega) (by omega) hf hst

def b153_143_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_143_141_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_143_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b153_143_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_143_141_c1.out (by omega) (by omega) hf hst

def b153_143_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_143_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_143_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b153_143_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_143_142_c1.out (by omega) (by omega) hf hst

theorem b153_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_143_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_143_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b153_143_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          ·
            exact R5 c b153_143_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_143_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b153_143_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_143_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_143_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            exact R5 c b153_143_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_143_c9.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b153_143_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 133 := by omega
          exact b153_143_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_143_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b153_143_c13.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_143_c14.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b153_143_c15.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_143_c16.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b153_143_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            obtain rfl : a = 141 := by omega
            exact b153_143_141 c hst
          ·
            obtain rfl : a = 142 := by omega
            exact b153_143_142 c hst

def b153_144_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_131_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

def b153_144_131_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_131 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_144_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_131_c1.out (by omega) (by omega) hf hst

def b153_144_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_135_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_144_135_c1 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  ·
    exact R4 c b153_144_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_135_c1.out (by omega) (by omega) hf hst

def b153_144_136_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_144_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_136 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_144_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_136_c1.out (by omega) (by omega) hf hst

def b153_144_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_138_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_144_138_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b153_144_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_138_c1.out (by omega) (by omega) hf hst

def b153_144_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_144_139_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_144_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_139_c1.out (by omega) (by omega) hf hst

def b153_144_c19 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_144_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_144_141_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_144_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_141_c1.out (by omega) (by omega) hf hst

def b153_144_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_144_142_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b153_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_142_c1.out (by omega) (by omega) hf hst

def b153_144_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_144_143_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_144_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_144_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_144_143_c1.out (by omega) (by omega) hf hst

theorem b153_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_144_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_144_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          exact R5 c b153_144_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          ·
            exact R5 c b153_144_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_144_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c b153_144_c5.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            exact R5 c b153_144_c6.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_144_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_144_c8.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            exact R5 c b153_144_c9.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 131 := by omega
            exact b153_144_131 c hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b153_144_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          ·
            exact R5 c b153_144_c12.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_144_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b153_144_135 c hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            obtain rfl : a = 136 := by omega
            exact b153_144_136 c hst
          ·
            exact R5 c b153_144_c16.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b153_144_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b153_144_139 c hst
          ·
            exact R5 c b153_144_c19.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b153_144_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_144_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b153_144_143 c hst

def b153_145_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c2 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c3 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c4 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c5 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c6 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_137_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_145_137_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b153_145_137 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_145_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_145_137_c1.out (by omega) (by omega) hf hst

def b153_145_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c15 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_c16 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_145_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_145_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_145_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_145_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_145_142_c1.out (by omega) (by omega) hf hst

def b153_145_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_145_143_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_145_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b153_145_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_145_143_c1.out (by omega) (by omega) hf hst

def b153_145_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_145_144_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_145_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b153_145_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_145_144_c1.out (by omega) (by omega) hf hst

theorem b153_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      ·
        rcases Nat.lt_or_ge a 118 with g | g
        ·
          exact R5 c b153_145_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_145_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_145_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          ·
            exact R5 c b153_145_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_145_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b153_145_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_145_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_145_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_145_c9.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_145_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_145_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b153_145_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            obtain rfl : a = 137 := by omega
            exact b153_145_137 c hst
          ·
            exact R5 c b153_145_c14.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b153_145_c15.out (by omega) (by omega) hf hst
        ·
          exact R5 c b153_145_c16.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact b153_145_142 c hst
        ·
          rcases Nat.lt_or_ge a 144 with g | g
          ·
            obtain rfl : a = 143 := by omega
            exact b153_145_143 c hst
          ·
            obtain rfl : a = 144 := by omega
            exact b153_145_144 c hst

def b153_146_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_135_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 123) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_146_135_c1 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with g | g
  ·
    exact R4 c b153_146_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_135_c1.out (by omega) (by omega) hf hst

def b153_146_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_138_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_146_138_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b153_146_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_138_c1.out (by omega) (by omega) hf hst

def b153_146_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_146_139_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_146_139_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_146_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b153_146_139_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_146_139_c2.out (by omega) (by omega) hf hst

def b153_146_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_146_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_146_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_140_c1.out (by omega) (by omega) hf hst

def b153_146_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_146_141_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_146_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_141_c1.out (by omega) (by omega) hf hst

def b153_146_c20 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_146_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_146_143_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_146_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_143_c1.out (by omega) (by omega) hf hst

def b153_146_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_146_144_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_146_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_144_c1.out (by omega) (by omega) hf hst

def b153_146_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_146_145_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_146_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_146_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_146_145_c1.out (by omega) (by omega) hf hst

theorem b153_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        rcases Nat.lt_or_ge a 116 with g | g
        ·
          exact R5 c b153_146_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with g | g
          ·
            exact R5 c b153_146_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          ·
            exact R5 c b153_146_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_146_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_146_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b153_146_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_146_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_146_c9.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_146_c10.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_146_c11.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_146_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            obtain rfl : a = 135 := by omega
            exact b153_146_135 c hst
          ·
            exact R5 c b153_146_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b153_146_c15.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            obtain rfl : a = 138 := by omega
            exact b153_146_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b153_146_139 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b153_146_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            obtain rfl : a = 141 := by omega
            exact b153_146_141 c hst
          ·
            exact R5 c b153_146_c20.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b153_146_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b153_146_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b153_146_145 c hst

def b153_147_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_137_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_147_137_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_137 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b153_147_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_137_c1.out (by omega) (by omega) hf hst

def b153_147_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_147_139_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b153_147_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_139_c1.out (by omega) (by omega) hf hst

def b153_147_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_147_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_147_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_140_c1.out (by omega) (by omega) hf hst

def b153_147_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_147_141_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b153_147_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_141_c1.out (by omega) (by omega) hf hst

def b153_147_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_147_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_147_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_142_c1.out (by omega) (by omega) hf hst

def b153_147_c21 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_147_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_147_144_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c b153_147_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_144_c1.out (by omega) (by omega) hf hst

def b153_147_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_147_145_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b153_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_145_c1.out (by omega) (by omega) hf hst

def b153_147_146_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_147_146_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b153_147_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_147_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_147_146_c1.out (by omega) (by omega) hf hst

theorem b153_147 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_147_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 120 with g | g
          ·
            exact R5 c b153_147_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_147_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_147_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          ·
            exact R5 c b153_147_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_147_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_147_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b153_147_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_147_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b153_147_c9.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_147_c10.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_147_c11.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_147_c12.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b153_147_c13.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_147_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact b153_147_137 c hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c b153_147_c16.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 139 := by omega
            exact b153_147_139 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b153_147_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            obtain rfl : a = 141 := by omega
            exact b153_147_141 c hst
          ·
            obtain rfl : a = 142 := by omega
            exact b153_147_142 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          rcases Nat.lt_or_ge a 144 with g | g
          ·
            exact R5 c b153_147_c21.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 144 := by omega
            exact b153_147_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact b153_147_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact b153_147_146 c hst

def b153_148_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c1 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c3 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_c17 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_148_139_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_148_139_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_148_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b153_148_139_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_148_139_c2.out (by omega) (by omega) hf hst

def b153_148_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_148_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_148_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_140_c1.out (by omega) (by omega) hf hst

def b153_148_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_148_141_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_148_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_141_c1.out (by omega) (by omega) hf hst

def b153_148_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_148_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_148_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_142_c1.out (by omega) (by omega) hf hst

def b153_148_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_148_143_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_148_143_c2 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_148_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R4 c b153_148_143_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_148_143_c2.out (by omega) (by omega) hf hst

def b153_148_c23 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_148_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_148_145_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_148_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_145_c1.out (by omega) (by omega) hf hst

def b153_148_146_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_148_146_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_148_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_146_c1.out (by omega) (by omega) hf hst

def b153_148_147_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_148_147_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b153_148_147 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_148_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_148_147_c1.out (by omega) (by omega) hf hst

theorem b153_148 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 122 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          exact R5 c b153_148_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 120 with g | g
          ·
            exact R5 c b153_148_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c b153_148_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          ·
            exact R5 c b153_148_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b153_148_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 129 with g | g
          ·
            exact R5 c b153_148_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            exact R5 c b153_148_c9.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c10.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_148_c11.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c12.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b153_148_c13.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b153_148_c14.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c15.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            exact R5 c b153_148_c16.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_148_c17.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b153_148_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b153_148_140 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b153_148_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_148_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b153_148_143 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            exact R5 c b153_148_c23.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 145 := by omega
            exact b153_148_145 c hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b153_148_146 c hst
          ·
            obtain rfl : a = 147 := by omega
            exact b153_148_147 c hst

def b153_149_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c1 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c5 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c6 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c7 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c8 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_c9 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_126_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

def b153_149_126_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 126)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_126 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 126 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 126)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_149_126_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_126_c1.out (by omega) (by omega) hf hst

def b153_149_c11 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_128_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

def b153_149_128_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_128 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 128 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_149_128_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_128_c1.out (by omega) (by omega) hf hst

def b153_149_129_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

def b153_149_129_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_129 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 129 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 129)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b153_149_129_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_129_c1.out (by omega) (by omega) hf hst

def b153_149_130_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

def b153_149_130_c1 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_130 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 130 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  ·
    exact R4 c b153_149_130_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_130_c1.out (by omega) (by omega) hf hst

def b153_149_131_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

def b153_149_131_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_131 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 131 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R4 c b153_149_131_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_131_c1.out (by omega) (by omega) hf hst

def b153_149_132_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 122) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

def b153_149_132_c1 : Holds (levelK K4 (Nat.pow 2 122) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_132 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 132 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 122 with g | g
  ·
    exact R4 c b153_149_132_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_132_c1.out (by omega) (by omega) hf hst

def b153_149_c17 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_134_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

def b153_149_134_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_134 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_149_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_134_c1.out (by omega) (by omega) hf hst

def b153_149_135_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

def b153_149_135_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_135 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b153_149_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_135_c1.out (by omega) (by omega) hf hst

def b153_149_136_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 123) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

def b153_149_136_c1 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_136 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 123 with g | g
  ·
    exact R4 c b153_149_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_136_c1.out (by omega) (by omega) hf hst

def b153_149_137_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

def b153_149_137_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_137 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_149_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_137_c1.out (by omega) (by omega) hf hst

def b153_149_138_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_149_138_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

def b153_149_138_c2 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_138 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 124 with g | g
  ·
    exact R4 c b153_149_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R4 c b153_149_138_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_138_c2.out (by omega) (by omega) hf hst

def b153_149_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_149_139_c1 : Holds (levelK K4 (Nat.pow 2 128) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c b153_149_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_149_139_c1.out (by omega) (by omega) hf hst

def b153_149_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_149_140_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_149_140_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_149_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b153_149_140_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_140_c2.out (by omega) (by omega) hf hst

def b153_149_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 116) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_149_141_c1 : Holds (levelK K4 (Nat.pow 2 116) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_149_141_c2 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_149_141_c3 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_149_141_c4 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    ·
      exact R4 c b153_149_141_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_141_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R4 c b153_149_141_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R4 c b153_149_141_c3.out (by omega) (by omega) hf hst
      ·
        exact R4 c b153_149_141_c4.out (by omega) (by omega) hf hst

def b153_149_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_149_142_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_149_142_c2 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_149_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R4 c b153_149_142_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_142_c2.out (by omega) (by omega) hf hst

def b153_149_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 130) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_149_143_c1 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_149_143_c2 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R4 c b153_149_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R4 c b153_149_143_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_143_c2.out (by omega) (by omega) hf hst

def b153_149_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 127) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_149_144_c1 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_149_144_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  ·
    exact R4 c b153_149_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c b153_149_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_144_c2.out (by omega) (by omega) hf hst

def b153_149_c29 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_149_146_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_149_146_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_149_146_c2 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_149_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R4 c b153_149_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_146_c2.out (by omega) (by omega) hf hst

def b153_149_147_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_149_147_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_149_147_c2 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_147 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 126 with g | g
  ·
    exact R4 c b153_149_147_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R4 c b153_149_147_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_147_c2.out (by omega) (by omega) hf hst

def b153_149_148_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_149_148_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_149_148_c2 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_149_148_c3 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b153_149_148 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R4 c b153_149_148_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_148_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      exact R4 c b153_149_148_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_149_148_c3.out (by omega) (by omega) hf hst

theorem b153_149 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      ·
        rcases Nat.lt_or_ge a 117 with g | g
        ·
          rcases Nat.lt_or_ge a 115 with g | g
          ·
            exact R5 c b153_149_c0.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_149_c1.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with g | g
          ·
            exact R5 c b153_149_c2.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_149_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        ·
          rcases Nat.lt_or_ge a 121 with g | g
          ·
            exact R5 c b153_149_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_149_c5.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          ·
            exact R5 c b153_149_c6.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_149_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          ·
            exact R5 c b153_149_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_149_c9.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          ·
            obtain rfl : a = 126 := by omega
            exact b153_149_126 c hst
          ·
            exact R5 c b153_149_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          rcases Nat.lt_or_ge a 129 with g | g
          ·
            obtain rfl : a = 128 := by omega
            exact b153_149_128 c hst
          ·
            obtain rfl : a = 129 := by omega
            exact b153_149_129 c hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            obtain rfl : a = 130 := by omega
            exact b153_149_130 c hst
          ·
            obtain rfl : a = 131 := by omega
            exact b153_149_131 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            obtain rfl : a = 132 := by omega
            exact b153_149_132 c hst
          ·
            exact R5 c b153_149_c17.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            obtain rfl : a = 134 := by omega
            exact b153_149_134 c hst
          ·
            obtain rfl : a = 135 := by omega
            exact b153_149_135 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            obtain rfl : a = 136 := by omega
            exact b153_149_136 c hst
          ·
            obtain rfl : a = 137 := by omega
            exact b153_149_137 c hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            obtain rfl : a = 138 := by omega
            exact b153_149_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b153_149_139 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact b153_149_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact b153_149_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_149_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b153_149_143 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b153_149_144 c hst
          ·
            exact R5 c b153_149_c29.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b153_149_146 c hst
          ·
            rcases Nat.lt_or_ge a 148 with g | g
            ·
              obtain rfl : a = 147 := by omega
              exact b153_149_147 c hst
            ·
              obtain rfl : a = 148 := by omega
              exact b153_149_148 c hst

theorem s153 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 153)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 149) :
    ∃ S ⊆ insert 157 (insert 153 C), ∃ T ⊆ insert 157 (insert 153 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 153 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 132 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact b153_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact b153_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact b153_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact b153_135 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact b153_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact b153_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b153_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b153_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b153_140 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b153_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b153_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b153_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b153_144 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b153_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact b153_146 c hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact b153_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            obtain rfl : a = 148 := by omega
            exact b153_148 c hst
          ·
            obtain rfl : a = 149 := by omega
            exact b153_149 c hst

end N157

end OMA.SumDistinct9

theorem child1_solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx hall _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N157.s153 C hC hsub hx hall

end Child1

/- Inlined Child 2 (H2) -/
namespace Child2

namespace OMA.SumDistinct9
open Child1.OMA.SumDistinct9

open Finset

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

end

namespace St0
open Child1.OMA.SumDistinct9.St0

end St0

namespace N157
open Child1.OMA.SumDistinct9.N157

def b153_150_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_c17 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_139_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

def b153_150_139_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_139 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_150_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_150_139_c1.out (by omega) (by omega) hf hst

def b153_150_c19 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_150_141_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b153_150_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_150_141_c1.out (by omega) (by omega) hf hst

def b153_150_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_150_142_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b153_150_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_150_142_c1.out (by omega) (by omega) hf hst

def b153_150_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_150_143_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_150_143_c2 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_150_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R4 c b153_150_143_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_150_143_c2.out (by omega) (by omega) hf hst

def b153_150_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_150_144_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_150_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_150_144_c1.out (by omega) (by omega) hf hst

def b153_150_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_150_145_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_150_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_150_145_c1.out (by omega) (by omega) hf hst

def b153_150_c25 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_150_147_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_150_147_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_150_147_c2 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_147 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c b153_150_147_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R4 c b153_150_147_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_150_147_c2.out (by omega) (by omega) hf hst

def b153_150_148_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_150_148_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_150_148_c2 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_148 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b153_150_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      exact R4 c b153_150_148_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_150_148_c2.out (by omega) (by omega) hf hst

def b153_150_149_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_150_149_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_150_149_c2 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_150_149_c3 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b153_150_149 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      exact R4 c b153_150_149_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_150_149_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      exact R4 c b153_150_149_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_150_149_c3.out (by omega) (by omega) hf hst

theorem b153_150 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      ·
        rcases Nat.lt_or_ge a 116 with g | g
        ·
          exact R5 c b153_150_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 119 with g | g
          ·
            exact R5 c b153_150_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 125 with g | g
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          ·
            exact R5 c b153_150_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c4.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          ·
            exact R5 c b153_150_c5.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b153_150_c7.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b153_150_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          ·
            exact R5 c b153_150_c10.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          ·
            exact R5 c b153_150_c12.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c13.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b153_150_c14.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            exact R5 c b153_150_c15.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_150_c16.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c b153_150_c17.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 139 := by omega
            exact b153_150_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            exact R5 c b153_150_c19.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 141 := by omega
            exact b153_150_141 c hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_150_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b153_150_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b153_150_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b153_150_145 c hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            exact R5 c b153_150_c25.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 147 := by omega
            exact b153_150_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            obtain rfl : a = 148 := by omega
            exact b153_150_148 c hst
          ·
            obtain rfl : a = 149 := by omega
            exact b153_150_149 c hst

def b153_151_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c1 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c2 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c3 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c4 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c5 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c6 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c13 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c15 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_c16 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_151_141_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b153_151_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_141_c1.out (by omega) (by omega) hf hst

def b153_151_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_151_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_151_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_142_c1.out (by omega) (by omega) hf hst

def b153_151_c19 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_151_144_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_151_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_144_c1.out (by omega) (by omega) hf hst

def b153_151_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_151_145_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b153_151_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_145_c1.out (by omega) (by omega) hf hst

def b153_151_146_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_151_146_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c b153_151_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_146_c1.out (by omega) (by omega) hf hst

def b153_151_c23 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_151_148_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

def b153_151_148_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_148 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b153_151_148_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_151_148_c1.out (by omega) (by omega) hf hst

def b153_151_149_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 114) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c1 : Holds (levelK K4 (Nat.pow 2 114) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c2 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c3 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c4 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c5 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_151_149_c6 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_149 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    ·
      exact R4 c b153_151_149_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R4 c b153_151_149_c1.out (by omega) (by omega) hf hst
      ·
        exact R4 c b153_151_149_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R4 c b153_151_149_c3.out (by omega) (by omega) hf hst
      ·
        exact R4 c b153_151_149_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        exact R4 c b153_151_149_c5.out (by omega) (by omega) hf hst
      ·
        exact R4 c b153_151_149_c6.out (by omega) (by omega) hf hst

def b153_151_150_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_151_150_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_151_150_c2 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem b153_151_150 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 150 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b153_151_150_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 149 with g | g
    ·
      exact R4 c b153_151_150_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_151_150_c2.out (by omega) (by omega) hf hst

theorem b153_151 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 151 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 151)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 124 with g | g
      ·
        rcases Nat.lt_or_ge a 118 with g | g
        ·
          exact R5 c b153_151_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with g | g
          ·
            exact R5 c b153_151_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b153_151_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            exact R5 c b153_151_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b153_151_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 132 with g | g
          ·
            exact R5 c b153_151_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          ·
            exact R5 c b153_151_c9.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c10.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b153_151_c11.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c12.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b153_151_c13.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c b153_151_c14.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_151_c15.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            exact R5 c b153_151_c16.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 141 := by omega
            exact b153_151_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_151_142 c hst
          ·
            exact R5 c b153_151_c19.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b153_151_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact b153_151_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact b153_151_146 c hst
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            exact R5 c b153_151_c23.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 148 := by omega
            exact b153_151_148 c hst
        ·
          rcases Nat.lt_or_ge a 150 with g | g
          ·
            obtain rfl : a = 149 := by omega
            exact b153_151_149 c hst
          ·
            obtain rfl : a = 150 := by omega
            exact b153_151_150 c hst

def b153_152_c0 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c1 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c2 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c16 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c17 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c18 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_c19 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_140_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

def b153_152_140_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_140 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b153_152_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_140_c1.out (by omega) (by omega) hf hst

def b153_152_141_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def b153_152_141_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_141 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b153_152_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_141_c1.out (by omega) (by omega) hf hst

def b153_152_142_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

def b153_152_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_142 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b153_152_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_142_c1.out (by omega) (by omega) hf hst

def b153_152_143_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def b153_152_143_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_143 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_152_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_143_c1.out (by omega) (by omega) hf hst

def b153_152_144_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def b153_152_144_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_144 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b153_152_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_144_c1.out (by omega) (by omega) hf hst

def b153_152_145_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def b153_152_145_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_145 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b153_152_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_145_c1.out (by omega) (by omega) hf hst

def b153_152_146_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def b153_152_146_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_146 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b153_152_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_146_c1.out (by omega) (by omega) hf hst

def b153_152_147_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_152_147_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_152_147_c2 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def b153_152_147_c3 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_147 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      exact R4 c b153_152_147_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_147_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      exact R4 c b153_152_147_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_147_c3.out (by omega) (by omega) hf hst

def b153_152_c28 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

def b153_152_149_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_152_149_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_152_149_c2 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

def b153_152_149_c3 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_149 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 125 with g | g
    ·
      exact R4 c b153_152_149_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_149_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      exact R4 c b153_152_149_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_149_c3.out (by omega) (by omega) hf hst

def b153_152_150_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

def b153_152_150_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 150) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_150 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 150 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c b153_152_150_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b153_152_150_c1.out (by omega) (by omega) hf hst

def b153_152_151_c0 : Holds (levelK K4 (Nat.pow 2 92) (Nat.pow 2 129) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_152_151_c1 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_152_151_c2 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

def b153_152_151_c3 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 151) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

theorem b153_152_151 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 5 151 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 92 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      exact R4 c b153_152_151_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_151_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 149 with g | g
    ·
      exact R4 c b153_152_151_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b153_152_151_c3.out (by omega) (by omega) hf hst

theorem b153_152 {A : Finset ℕ} (c : Ctx A 157 cb) : ¬ St A 6 152 (fcommon (fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)) (Nat.pow 2 152)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 113 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      ·
        rcases Nat.lt_or_ge a 119 with g | g
        ·
          rcases Nat.lt_or_ge a 116 with g | g
          ·
            exact R5 c b153_152_c0.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c1.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with g | g
          ·
            exact R5 c b153_152_c2.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          ·
            exact R5 c b153_152_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c5.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          ·
            exact R5 c b153_152_c6.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          rcases Nat.lt_or_ge a 129 with g | g
          ·
            exact R5 c b153_152_c8.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c9.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            exact R5 c b153_152_c10.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b153_152_c12.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c13.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 135 with g | g
          ·
            exact R5 c b153_152_c14.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c15.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            exact R5 c b153_152_c16.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c17.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c b153_152_c18.out (by omega) (by omega) hf hst
          ·
            exact R5 c b153_152_c19.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact b153_152_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact b153_152_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b153_152_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b153_152_143 c hst
    ·
      rcases Nat.lt_or_ge a 148 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b153_152_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b153_152_145 c hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b153_152_146 c hst
          ·
            obtain rfl : a = 147 := by omega
            exact b153_152_147 c hst
      ·
        rcases Nat.lt_or_ge a 150 with g | g
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            exact R5 c b153_152_c28.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 149 := by omega
            exact b153_152_149 c hst
        ·
          rcases Nat.lt_or_ge a 151 with g | g
          ·
            obtain rfl : a = 150 := by omega
            exact b153_152_150 c hst
          ·
            obtain rfl : a = 151 := by omega
            exact b153_152_151 c hst

theorem s153b (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 153)
    (hlo : ∃ x ∈ C, 150 ≤ x) (hhi : ∀ x ∈ C, x ≤ 152) :
    ∃ S ⊆ insert 157 (insert 153 C), ∃ T ⊆ insert 157 (insert 153 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 153 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 132 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 151 with g | g
  ·
    obtain rfl : a = 150 := by omega
    exact b153_150 c hst
  ·
    rcases Nat.lt_or_ge a 152 with g | g
    ·
      obtain rfl : a = 151 := by omega
      exact b153_151 c hst
    ·
      obtain rfl : a = 152 := by omega
      exact b153_152 c hst

end N157

end OMA.SumDistinct9

theorem child2_solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx hall _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N157.s153b C hC hsub hx hall

end Child2

/- Final Assembly -/
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.main Child1.child1_solution Child2.child2_solution
