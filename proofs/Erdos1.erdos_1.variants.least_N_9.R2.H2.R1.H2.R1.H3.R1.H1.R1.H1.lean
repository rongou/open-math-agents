import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @aren209, reusing OMA.SumDistinct9Fast from Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H2

namespace OMA.SumDistinct9Fast

open Finset

structure Holds (p : Prop) : Type where
  out : p

def q0 (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem q1 {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    q0 (insert a A) t = q0 A t + q0 A (t - a) := by
  unfold q0
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem q5 (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : q0 A s ≤ q0 A t := by
  unfold q0
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem q6 (A : Finset ℕ) (t : ℤ) : q0 A t ≤ 2 ^ A.card := by
  unfold q0
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def q7 (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem q8 {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    q0 A t = ((q7 A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold q0 q7
  rw [sum_image inj]

theorem q9 {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : q0 A (t+w) ≤ q0 A t + w := by
  rw [q8 h, q8 h]
  let B := q7 A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem q10 {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

theorem q11 {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, q0 A t = m := by
  have htotal : q0 A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold q0
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ q0 A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ q0 A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold q0
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ q0 A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := q9 h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show q0 A (k:ℤ) ≤ m by omega)

def q12 : ℕ → ℕ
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

def q13 (n m : ℕ) := ((q12 n) >>> (10*m)) % 1024

def q14 (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && q14 p n

theorem q15 {p : ℕ → Bool} {n : ℕ} (h : q14 p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ q14 p n = true := by simpa only [q14, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem q16 {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    q14 p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [q14,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def q17 (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && q17 p lo n

theorem q18 (p : ℕ → Bool) : q14 p 0 = true := rfl

theorem q19 {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : q14 p a = true)
    (h2 : q17 p a n = true) (hc : a+n = c) : q14 p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ q17 p a n = true := by
      simpa only [q17,Bool.and_eq_true] using h2
    change q14 p (a+n+1) = true
    simp only [q14,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def q20 (n : ℕ) : Bool :=
  q14 (fun i => q14 (fun j => decide
    (q13 (n+1) (i+j) ≤ q13 n i + max i (q13 n j))) (i+1)) (2^n+1)

set_option maxHeartbeats 0 in
theorem q21 : q14 q20 8 = true := by decide +kernel

theorem q22 (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    q13 (n.val+1) (i.val+j.val) ≤ q13 n.val i.val + max i.val (q13 n.val j.val) := by
  have hx := q15 q21 n.isLt
  exact of_decide_eq_true (q15 (q15 (p := fun i => _) (show
    q14 _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem q23 (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : q13 A.card (q0 A t) ≤ q0 A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [q0, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [q1 ha, q1 ha]
    let i := q0 A t
    let j := q0 A (t-a)
    have ji : j ≤ i := q5 A (by omega)
    have hi := q6 A t
    have hj := q6 A (t-a)
    have hh := q22 ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := q5 A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

def q24 (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (q24 f lo n)

theorem q25 (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    q24 f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

theorem q26 (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    q24 f a l ≤ q24 g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def q27 (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  q24 (fun j =>
    let i := m-j
    let lo := q13 n i-i
    let other := max (i-j) (q13 n j-j)
    if lo+other ≤ b then q24 (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem q28 (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    q27 n m b f ≤ q27 n m b g := by
  unfold q27
  apply q26; intro j; dsimp only; split_ifs
  · exact q26 _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def q29 (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  q24 (fun j =>
    let i := m - j
    if q13 n j ≤ i ∧ q13 n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem q30 (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    q29 n m b f ≤ q29 n m b g := by
  unfold q29
  apply q26; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def q31 (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  q24 (fun j =>
    let i := m - j
    let dlo := q13 8 i - i
    let elo := max (i - j - g) (q13 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if q13 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      q24 (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem q32 (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    q31 g m b f ≤ q31 g m b g' := by
  unfold q31
  apply q26; intro j; dsimp only; split_ifs
  · exact q26 _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def q33 (m N : ℕ) : ℕ :=
  q24 (fun j =>
    let i := m - j
    if q13 8 j ≤ i ∧ q13 8 i - i + (i - j) ≤ N then
      (q13 8 i - i) + (q13 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem q34 {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : q33 m N ≤ M := by
  obtain ⟨t, ht⟩ := q11 h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := q0 U t
  let j := q0 U (t - N)
  have hji : j ≤ i := q5 U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using q6 U t
  have hij : i + j = m := by rw [← ht, ← hUeq, q1 hNU]
  have hgiN : i ≤ q0 U (t + N) := q5 U (by omega)
  have hgN0 : q13 8 i ≤ q0 U (t + N) := by simpa [hUcard] using q23 U N hUleN (by omega) t
  have hgN1 : q13 8 j ≤ i := by
    have h1 := q23 U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : q0 A (t + N) ≤ m + N := by rw [← ht]; exact q9 h t N
  rw [← hUeq, q1 hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change q0 U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ q0 U (t + M) := q5 U (by omega)
  have hgjM : j ≤ q0 U (t - N + M) := q5 U (by omega)
  have hgM0 : q13 8 i ≤ q0 U (t + M) := by simpa [hUcard] using q23 U M hM (by omega) t
  have hgM1 : q13 8 j ≤ q0 U (t - N + M) := by simpa [hUcard] using q23 U M hM (by omega) (t - N)
  have hwinM : q0 A (t + M) ≤ m + M := by rw [← ht]; exact q9 h t M
  rw [← hUeq, q1 hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change q0 U (t + M) + q0 U (t - N + M) ≤ m + M at hwinM
  unfold q33
  refine (q25 _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def q35 (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => q13 r m - m
  | k+1, m, b => q27 (r + k) m b (q35 r k)

theorem q36 (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : q0 (P ∪ B) (t+M) ≤ q0 (P ∪ B) t + b) :
    q35 r P.card (q0 (P ∪ B) t) b + q0 (P ∪ B) t ≤ q0 (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, q35] at *
    have hh := q23 B w hw (by omega) t
    rw [hr] at hh
    have hg := q5 B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := q0 U t
    let j := q0 U (t - a)
    let d := q0 U (t + M) - i
    have hji : j ≤ i := q5 U (by omega)
    have hi := q6 U t
    rw [hcard] at hi
    have h0 := q23 U M hU hsmall t
    have h1 := q23 U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := q5 U (show t ≤ t + M by omega)
    have g1 := q5 U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, q1 haU, q1 haU] at hwin
    change q0 U (t + M) + q0 U (t + M - a) ≤ i + j + b at hwin
    change q13 (r + P.card) i ≤ q0 U (t + M) at h0
    change q13 (r + P.card) j ≤ q0 U (t + M - a) at h1
    change i ≤ q0 U (t + M) at g0
    change i ≤ q0 U (t + M - a) at g1
    let L := q13 (r + P.card) i - i
    let K := max (i - j) (q13 (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change q0 U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change q0 U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, q1 haU, q1 haU, card_insert_of_notMem ha]
    change q27 (r + P.card) (i + j) b (q35 r P.card) + (i + j) ≤ q0 U (t + w) + q0 U (t + w - a)
    unfold q27
    refine Nat.le_trans (Nat.add_le_add_right (q25 _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then q24 _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (q25 _ _ _ d hdlo (by omega)) _) ?_
    change q35 r P.card i d + i ≤ q0 U (t + w) at e0
    change q35 r P.card j (b - d) + j ≤ q0 U (t + w - a) at e1
    omega

def q37 (r m b : ℕ) : ℕ :=
  q29 7 m b (q35 r (7 - r))

theorem q38 {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : q0 U (t + M) ≤ q0 U t + b) :
    q37 r (q0 U t) b + q0 U t ≤ q0 U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := q0 V t
  let j := q0 V (t - M)
  have hji : j ≤ i := q5 V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using q6 V t
  have hgi : i ≤ q0 V (t + M) := q5 V (by omega)
  have hg0 : q13 7 i ≤ q0 V (t + M) := by simpa [hVcard] using q23 V M hVle (by omega) t
  have hg1 : q13 7 j ≤ i := by
    have h1 := q23 V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, q1 hMV, q1 hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change q0 V (t + M) + i ≤ i + j + b at hwin
  have e0 := q36 P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change q0 V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := q36 P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change q35 r (7 - r) i (b - (i - j)) + i ≤ q0 V (t + w) at e0
  change q35 r (7 - r) j (i - j) + j ≤ q0 V (t + w - M) at e1
  change q29 7 (i + j) b (q35 r (7 - r)) + (i + j) ≤ q0 V (t + w) + q0 V (t + w - M)
  unfold q29
  refine Nat.le_trans (Nat.add_le_add_right (q25 _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem q39 {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    q31 (N - M) m M (q37 r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := q11 h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := q10 h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
  let i := q0 U t
  let j := q0 U (t - N)
  have hji : j ≤ i := q5 U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using q6 U t
  have hij : i + j = m := by rw [← ht, ← hUeq, q1 hNU]
  have hgi : i ≤ q0 U (t + M) := q5 U (by omega)
  have hg0 : q13 8 i ≤ q0 U (t + M) := by simpa [hUcard] using q23 U M hMle (by omega) t
  have hg1 : q13 8 j ≤ q0 U (t - N + M) := by simpa [hUcard] using q23 U M hMle (by omega) (t - N)
  have hmono : q0 U (t - N + M) ≤ i := q5 U (by omega)
  have hwinG : i ≤ q0 U (t - N + M) + (N - M) := by
    have hw' := q9 hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : q0 A (t + M) ≤ m + M := by rw [← ht]; exact q9 h t M
  rw [← hUeq, q1 hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change q0 U (t + M) + q0 U (t - N + M) ≤ m + M at hwinA
  let e := q0 U (t - N + M) - j
  have hje : j ≤ q0 U (t - N + M) := q5 U (by omega)
  have helo : max (i - j - (N - M)) (q13 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (q13 8 i - i)) := by dsimp [e]; omega
  have e0 := q38 hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change q0 U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := q38 hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change q0 U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change q37 r i (M - e) + i ≤ q0 U (t + w) at e0
  change q37 r j e + j ≤ q0 U (t + w - N) at e1
  have hwinW : q0 A (t + w) ≤ m + w := by rw [← ht]; exact q9 h t w
  rw [← hUeq, q1 hNU] at hwinW
  change q0 U (t + w) + q0 U (t + w - N) ≤ m + w at hwinW
  have hstep : q31 (N - M) m M (q37 r) ≤ q37 r i (M - e) + q37 r j e := by
    unfold q31
    refine (q25 _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact q25 _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def q40 (x i : ℕ) := (x >>> (8*i)) % 256

def q41 (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def q42 (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := q41 s m
  let lo := q40 v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + q40 v 1 then q40 v (2+(b-lo)) else 0

def q43 (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := q41 s m
  q14 (fun j =>
    let z := q40 v (2+j)
    if z == 0 then true else decide (z ≤ f m (q40 v 0+j))) (q40 v 1)

def q44 (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  q14 (q43 s f) s.2.1

theorem q45 (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : q14 (q43 s f) n = true) : q44 s f = true := by
  subst hn; exact h

theorem q46 {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : q44 s f = true) (m b : ℕ) : q42 s m b ≤ f m b := by
  let v := q41 s m
  let lo := q40 v 0
  unfold q42
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + q40 v 1 then q40 v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have q12 := q15 h hb.1
    change q14 (fun j => if q40 v (2+j) == 0 then true else
      decide (q40 v (2+j) ≤ f m (lo+j))) (q40 v 1) = true at q12
    have cell := q15 q12 (i := b - lo) (by omega)
    by_cases hz : q40 v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def q47 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => q13 r m - m
  | k+1, m, b => q42 (st r (k+1)) m b

theorem q48 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → q44 (st r (j+1)) (fun m b => q27 (r+j) m b (q47 st r j)) = true) →
    ∀ m b, q47 st r k m b ≤ q35 r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (q46 hk m b).trans (q28 (r + k) m b hprev)

theorem q49 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → q44 (st r (j+1)) (fun m b => q27 (r+j) m b (q47 st r j)) = true)
    (hexact : q44 (st r (8 - r)) (fun m b => q29 7 m b (q47 st r (7 - r))) = true)
    (m b : ℕ) :
    q42 (st r (8 - r)) m b ≤ q37 r m b := by
  exact (q46 hexact m b).trans (q30 7 m b (q48 st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def q50 (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def q51 : Nat := q50 1450
def q52 (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def q53 : Nat := q52 482
def q54 : Nat := q52 802
theorem q55 : q53 = q52 482 := rfl
theorem q56 : q54 = q52 802 := rfl
def q57 (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def q58 (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def q59 (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def q60 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  q59 (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (q57 W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def q61 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) q53
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          q59 (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (q57 U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => q60 l1 cand2 (Nat.land (Nat.shiftRight (q57 W3 q3) 160) q53) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def q62 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  q59 (fun q4 k' => q61 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (q57 F q4) 1130) q54) k')
    160 (q58 l4 p F) k

noncomputable def q63 (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  q59 (fun q k' => nxt q (q57 F q) k') 160 (q58 l p F) k

noncomputable def q64 (l1 l2 l3 l4 l5 : Nat) := q63 (q62 l1 l2 l3 l4) l5
noncomputable def q65 (l1 l2 l3 l4 l5 l6 : Nat) := q63 (q64 l1 l2 l3 l4 l5) l6
noncomputable def q66 (l1 l2 l3 l4 l5 l6 l7 : Nat) := q63 (q65 l1 l2 l3 l4 l5 l6) l7

theorem q67 (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    q59 q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (q59 q n ((m+1) &&& m) k) := rfl

theorem q68 (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem q69 (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem q70 {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, q59 q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [q67, ih]; exact hq _

theorem q71 {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → q59 q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [q67]
      rcases q68 m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def q72 (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem q73 (c n : ℕ) (hn : n ≤ 2*c) (hb : (q50 c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : q50 c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem q74 : q72 1450 1450 1450 ∅ q51 := by
  intro n _ hn hb
  have h := q73 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem q75 (F a n : ℕ) : (q57 F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : q57 F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem q76 {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : q72 c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    q72 c (lo - a) (hi - a) (insert a P) (q57 F (2^a)) := by
  intro n h1 h2 hb
  rw [q75] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem q77 {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : q72 c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = q52 w) :
    q72 c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (q52 w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem q78 {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem q79 {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : q72 c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def q80 (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def q81 (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    q72 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem q82 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : q81 A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      q81 A N M j a (q57 F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    q79 c.1 hPA hF haP haA (by omega)
  have hF' : q72 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (q57 F (2^a)) := by
    have h0 := q76 hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

theorem q83 (l1 cand2 W2 : ℕ) : q60 l1 cand2 W2 true = true := by
  unfold q60
  exact q70 (fun q => by cases Nat.land (Nat.shiftRight (q57 W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem q84 {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : q72 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    q60 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
  have hF' : q72 160 (160 - a2) (320 - a2) (insert a2 P) (q57 W2 (2^a2)) :=
    q76 hF ha2P (by omega) (by omega) (by omega)
  have hbit : (q57 W2 (2^a2)).testBit (160 + a1) = true :=
    q79 c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (q57 W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    q78 ha1bd ha1lt hbit
  unfold q60
  refine q71 (fun q => by cases Nat.land (Nat.shiftRight (q57 W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (q57 W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem q85 (l1 l2 l3 p W3 : ℕ) : q61 l1 l2 l3 p W3 true = true := by
  unfold q61
  let U3 := Nat.land (Nat.shiftRight W3 160) q53
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      q59 (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (q57 U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => q60 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (q57 W3 q3) 160) q53) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine q70 (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (q57 U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact q83 _ _ _

theorem q86 {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : q72 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    q61 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) q53
  have hU3 : q72 160 160 320 P U3 :=
    q77 hF (by omega) (by omega) (by omega) (by omega) (by omega) q55
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    q78 ha1bd (by omega) (q79 c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    q78 (by omega) (by omega) (q79 c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    q78 (by omega) ha3lt (q79 c.1 hPA hU3 ha3P ha3A (by omega))
  unfold q61; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := q69 m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := q69 m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := q69 m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine q71 (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (q57 U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact q83 _ _ _
      · intro k'
        have hU3' : q72 160 (160 - a3) (320 - a3) (insert a3 P) (q57 U3 (2^a3)) :=
          q76 hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (q57 U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          q78 ha1bd (by omega) (q79 c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (q57 U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          q78 (by omega) ha2lt (q79 c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (q57 U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := q69 mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : q72 320 (320 - a3) (480 - a3) (insert a3 P) (q57 W3 (2^a3)) :=
              q76 hF ha3P (by omega) (by omega) (by omega)
            have hW2 : q72 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (q57 W3 (2^a3)) 160) q53) :=
              q77 hW3' (by omega) (by omega) (by omega) (by omega) (by omega) q55
            refine q84 c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def q87 (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, q81 A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def q88 (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem q89 (l1 l2 l3 l4 : ℕ) : q88 (q62 l1 l2 l3 l4) :=
  fun _ _ => q70 (fun _ => q85 _ _ _ _ _) _ _

theorem q90 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) :
    q87 A N M 4 (q62 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := q82 c (by decide) h
  unfold q62
  refine q71 (fun _ => q85 _ _ _ _ _) ?_ _ _ _ (q78 h1 h2 hf)
  intro k'
  have hW3 : q72 320 320 480 P (Nat.land (Nat.shiftRight (q57 F (2^a)) 1130) q54) :=
    q77 hF (by omega) (by omega) (by omega) (by omega) (by omega) q56
  exact q86 c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem q91 {nxt : Nat → Nat → Bool → Bool} (hm : q88 nxt) (l : ℕ) :
    q88 (q63 nxt l) := fun _ F => q70 (fun q => hm q (q57 F q)) _ _

theorem q92 {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : q87 A N M j nxt) (hm : q88 nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : q81 A N M j a (q57 F (Nat.pow 2 a))) (k : Bool) :
    q63 nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  q71 (q := fun q k' => nxt q (q57 F q) k') (fun q => hm q (q57 F q))
    (fun k' => hc a _ hst k') _ _ _ (q78 h1 h2 hf)

theorem q93 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : q87 A N M j nxt) (hm : q88 nxt) :
    q87 A N M (j + 1) (q63 nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := q82 c hj h
  exact q92 hc hm h1 h2 hf hst k

theorem q94 (l1 l2 l3 l4 l5 : ℕ) : q88 (q64 l1 l2 l3 l4 l5) := q91 (q89 _ _ _ _) l5
theorem q95 (l1 l2 l3 l4 l5 l6 : ℕ) : q88 (q65 l1 l2 l3 l4 l5 l6) := q91 (q94 _ _ _ _ _) l6
theorem q96 (l1 l2 l3 l4 l5 l6 l7 : ℕ) : q88 (q66 l1 l2 l3 l4 l5 l6 l7) := q91 (q95 _ _ _ _ _ _) l7

theorem q97 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) :
    q87 A N M 5 (q64 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  q93 c (by decide) (q90 c) (q89 _ _ _ _)

theorem q98 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) :
    q87 A N M 6 (q65 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  q93 c (by decide) (q97 c) (q94 _ _ _ _ _)

theorem q99 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) :
    q87 A N M 7 (q66 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  q93 c (by decide) (q98 c) (q95 _ _ _ _ _ _)

theorem q100 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    q81 A N M 7 M (q57 (q57 q51 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : q72 1450 (1450 - N) (1450 - N) {N} (q57 q51 (2^N)) := by
    simpa using q76 q74 (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : q72 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (q57 (q57 q51 (2^N)) (2^M)) := by
    have h0 := q76 hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- Build q80 A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem q101 {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, q42 (st r (8 - r)) m b ≤ q37 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ q31 (N - M) (cut r) M (q42 (st r (8 - r)))) :
    q80 A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := q32 (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := q39 h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem q102 {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, q42 (st r (8 - r)) m b ≤ q37 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ q31 (N - M) (cut r) M (q42 (st r (8 - r))))
    (hrej : q80 A N M bd → ¬ q81 A N M 7 M (q57 (q57 q51 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := q101 hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (q100 c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem q103 {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : q87 A N M j nxt) (hm : q88 nxt) {lo hi a F : ℕ}
    (hch : q63 nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : q81 A N M j a (q57 F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (q92 hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside q62)! -/
theorem q104 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) {lo hi a F : ℕ}
    (hch : q62 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : q81 A N M 3 a (q57 F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : q62 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold q62
    refine q71 (fun _ => q85 _ _ _ _ _) ?_ _ _ _ (q78 h1 h2 hf)
    intro k'
    have hW3 : q72 320 320 480 P (Nat.land (Nat.shiftRight (q57 F (2^a)) 1130) q54) :=
      q77 hF (by omega) (by omega) (by omega) (by omega) (by omega) q56
    exact q86 c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem q105 {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    q43 s f m = true := by
  unfold q43 q41
  rw [if_pos hm]; rfl

theorem q106 (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    q14 (q43 s f) s.1 = true :=
  q16 fun _ hi => q105 hi

theorem q107 {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
  omega

theorem q108 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ q33 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (q34 hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem q109 {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem q110 {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem q111 {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem q112 {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : q87 A N M j nxt) (hm : q88 nxt) {lo hi F : ℕ}
    (hch : q63 nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      q81 A N M j a (q57 F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => q103 hc hm hch h1 h2 hf hst

theorem q113 {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd) {lo hi F : ℕ}
    (hch : q62 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      q81 A N M 3 a (q57 F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => q104 c hch h1 h2 hf hst

theorem q114 {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (q57 F (Nat.pow 2 k)).testBit (1450 + a) = true →
      q81 A N M j a (q57 (q57 F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      q81 A N M (j + 1) a (q57 F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := q82 c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem q115 {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      q81 A N M 6 a (q57 F (Nat.pow 2 a)) → False) :
    ¬ q81 A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := q82 c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem q116 {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    q81 A N M 7 hi7 (q57 (q57 q51 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : q72 1450 (1450 - N) (1450 - N) {N} (q57 q51 (2^N)) := by
    simpa using q76 q74 (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : q72 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (q57 (q57 q51 (2^N)) (2^M)) := by
    have h0 := q76 hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

theorem q117 {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, q42 (st r (8 - r)) m b ≤ q37 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ q31 (N - M) (cut r) M (q42 (st r (8 - r))))
    (hrej : q80 A N M bd → ¬ q81 A N M 7 hi7 (q57 (q57 q51 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := q101 hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (q116 c hNA hMA hhi7 hBle)

theorem q118 {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : q80 A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      q81 A N M 6 a (q57 F (Nat.pow 2 a)) → False) :
    ¬ q81 A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    q79 c.1 hPA hF haP haA (by omega)
  have hF' : q72 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (q57 F (2^a)) := by
    have h0 := q76 hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.SumDistinct9Fast

open OMA.SumDistinct9Fast
open Finset

def q119 : ℕ × ℕ × ℕ × ℕ := (0, 5, 288, 0x1a00000000000000010101010101010101010101010101010101010101010101010101011c01000000000000000000000000000000000000000000000000000000000000000000001c02000000000101010101010101010101010101010101010101010101010101010101011e02000000000000000000000000000000000000000000000000000000000000000000002200)
def q120 : ℕ × ℕ × ℕ × ℕ := (0, 9, 288, 0xf00000000000000000000000000000000010101010101010101010101010101010101011301000000000000000000000000000000000000000000000000000000000000000000001702000000000000000000010101010101010101010101010101010101010101010101011903000000000000000000000000000000000000000000000000000000000000000000021b03000000000000010101010101010101010101010101010101010101010101010101011c04000000000000000000000000000000000000000000000000000000000000000000001c04000000000101010101010101010101010101010101010101010101010101010101011e03000000000000000000000000000000000000000000000000000000000000000000002200)
def q121 : ℕ × ℕ × ℕ × ℕ := (0, 17, 288, 0xd00000000000000000000000000000000000000000001010101010101010101010101010e01000000000000000000000000000000000000000000000000000000000000000000000e02000000000000000000000000000000000000000001010101010101010101010101010e03000000000000000000000000000000000000000000000000000000000000000000000e04000000000000000000000000000000000000000001010101010101010101010101030e04000000000000000000000000000000000000000000000000000000000000000000020e05000000000000000000000000000000000000000001010101010101010101010101010e06000000000000000000000000000000000000000000000000000000000000000000001106000000000000000000000000000001010101010101010101010101010101010101011407000000000000000000000000000000000000000000000000000000000000000000021807000000000000000101010101010101010101010101010101010101010101010101031b06000000000000000000000000000000000000000000000000000000000000000000021b07000000000000010101010101010101010101010101010101010101010101010101011c07000000000000000000000000000000000000000000000000000000000000000000001c06000000000101010101010101010101010101010101010101010101010101010101011e04000000000000000000000000000000000000000000000000000000000000000000002200)
def q122 : ℕ × ℕ × ℕ × ℕ := (0, 33, 288, 0x600000000000000000000000000000000000000000000000000000000010101010101010701000000000000000000000000000000000000000000000000000000000000000000000702000000000000000000000000000000000000000000000000000001010101010101010803000000000000000000000000000000000000000000000000000000000000000000000904000000000000000000000000000000000000000000000000010101010101010101010a05000000000000000000000000000000000000000000000000000000000000000000040c05000000000000000000000000000000000000000000010101010101010101010101030d06000000000000000000000000000000000000000000000000000000000000000000020e07000000000000000000000000000000000000000001010101010101010101010101010e08000000000000000000000000000000000000000000000000000000000000000000000e08000000000000000000000000000000000000000001010101010101010101010101010e09000000000000000000000000000000000000000000000000000000000000000000000d0a000000000000000000000000000000000000000001010101010101010101010101030e0a000000000000000000000000000000000000000000000000000000000000000000020e0b000000000000000000000000000000000000000001010101010101010101010101010e0b000000000000000000000000000000000000000000000000000000000000000004060e0a000000000000000000000000000000000000000001010101010101010101010103050e0b000000000000000000000000000000000000000000000000000000000000000002040d0c000000000000000000000000000000000000000001010101010101010101010101030e0c000000000000000000000000000000000000000000000000000000000000000000020e0d000000000000000000000000000000000000000001010101010101010101010101010e0d00000000000000000000000000000000000000000000000000000000000000000000100c00000000000000000000000000000000000001010101010101010101010101010101100d00000000000000000000000000000000000000000000000000000000000000000002120d00000000000000000000000001010101010101010101010101010101010101010103160c000000000000000000000000000000000000000000000000000000000000020202041b0a000000000000000101010101010101010101010101010101010101010101010101031b0b000000000000000000000000000000000000000000000000000000000000000000021b0b000000000000010101010101010101010101010101010101010101010101010101011c0a000000000000000000000000000000000000000000000000000000000000000000001c08000000000101010101010101010101010101010101010101010101010101010101011e05000000000000000000000000000000000000000000000000000000000000000000002200)
def q123 : ℕ × ℕ × ℕ × ℕ := (0, 63, 240, 0x10200000000000000000000000000000000000000000000000000000101020300000000000000000000000000000000000000000000000000000000030400000000000000000000000000000000000000000000000001010101040500000000000000000000000000000000000000000000000000000000050600000000000000000000000000000000000000000001010101010105070600000000000000000000000000000000000000000000000000000004070700000000000000000000000000000000000000000000000101010103050800000000000000000000000000000000000000000000000000000002050900000000000000000000000000000000000000000000000101010101050a00000000000000000000000000000000000000000000000000000000050a00000000000000000000000000000000000000000000000001010101040b00000000000000000000000000000000000000000000000000000000040c00000000000000000000000000000000000000000000000000010101030d00000000000000000000000000000000000000000000000000000004040d00000000000000000000000000000000000000000000000001010103040e00000000000000000000000000000000000000000000000000000002040f00000000000000000000000000000000000000000000000001010101040f0000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000010101010505100000000000000000000000000000000000000000000000000004060a070f000000000000000000000000000000000000000000010101010305090710000000000000000000000000000000000000000000000000000204080611000000000000000000000000000000000000000000010101010101050712000000000000000000000000000000000000000000000000000004060912000000000000000000000000000000000000010101010101010103050a13000000000000000000000000000000000000000000000000000002040b14000000000000000000000000000000010101010101010101010101030d14000000000000000000000000000000000000000000000000000000020e15000000000000000000000000000001010101010101010101010101010e15000000000000000000000000000000000000000000000000000000000e14000000000000000000000000000000010101010101010101010101010d15000000000000000000000000000000000000000000000000000000000d16000000000000000000000000000000000101010101010101010101030c16000000000000000000000000000000000000000000000000000000020b17000000000000000000000000000000000101010101010101010101010c17000000000000000000000000000000000000000000000000000004060d16000000000000000000000000000000010101010101010101010103050d17000000000000000000000000000000000000000000000000000202040e17000000000000000000000000000000010101010101010101010303030d160000000000000000000000000000000000000000000002020204080a0e14000000000000000000000000000000010101010101010101010307090d15000000000000000000000000000000000000000000000000000004060d16000000000000000000000000000000000101010101010101010305070c16000000000000000000000000000000000000000000000000000204060b17000000000000000000000000000000000101010101010101010103050c17000000000000000000000000000000000000000000000000020202040d16000000000000000000000000000000010101010101010101010101030d17000000000000000000000000000000000000000000000000000000020e17000000000000000000000000000001010101010101010101010101010e16000000000000000000000000000000000000000000000000000000001014000000000000000000000000010101010101010101010101010101011015000000000000000000000000000000000000000000000000000000021015000000000000000000000101010101010101010101010101010101031214000000000000000000000000000000000000000000000000020202041512000001010101010101010101010101010101010101010101030303051a0f000000000000000000000000000000000000000000000000020202041b10000101010101010101010101010101010101010101010101010101031b10000000000000000000000000000000000000000000000000000000021b0f010000000001010101010101010101010101010101010101010101011c0d00000000000000000000000000000000000000000000000000000000180a000101010101010101010101010101010101010101010101010101011b06000000000000000000000000000000000000000000000000000000001b06)
def q124 : ℕ × ℕ × ℕ × ℕ := (6, 102, 88, 0x501160000000000000004060316000000010103050b0f0615000000000002040a0e071600000000010101090d051700000000000000060a0418000000000001010105041a000000000000000000011d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001401230000000000000000130124000000000000000c100225000000000000000b0f02260000000000000a0c100326000000000005070b0f042700000000000406080c042800000000030507090d052800000000020204060a0529000000000103030307052900000002020204080a06280000000101010307090629000000000000000406062a000001010101030507072a000000000000020406072b000101010101010103082c000000000000000000072f00000000000101010104330000000000000000000336000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003050223000000000000000204022400000000000001010303240000000000000000020523000001010101010101072100000000000000000009200001010101010101010822000000000000000000072400000001010101010106260000000000000000000528000000000001010101042a000000000000000000032c000000000000000101022e0000000000000000000130)
def q125 : ℕ × ℕ × ℕ × ℕ := (60, 164, 80, 0x191f2303380000000012181e2204390000000f11151b1f053a00000a0e10141a1e063b0000070b0d11171b063c00060a0c10141a1e073c0005090b0d13171d073d000006080c10161a063e00000507090d1317063f000000080a0e141a053f00000000070b111704400000000004040c1004410000000003070d1104410000000002040a0e0442000000000103090d04430000000000000006014500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a014d0000000007090d0f044b0000000006080c0e044c000000000305090b044d0000000004060a0c044d0000000001030709044e0000000000000406054e0001010103050709074d0000000002040608064e0001010101030507074e0000000002020204084e00010101010101010750000000000000000006520000000001010101045400000000000000000356)
def q126 : ℕ × ℕ × ℕ × ℕ := (0, 9, 128, 0x50000000000000000000101010101010601000000000000020202020202020208020000000000020202020202020202090300000000000000000000000000030a03000000000000010101010101010108040000000000020202020202020202090400000000020202020202020202020a0300000000000000000000000000000e00)
def q127 : ℕ × ℕ × ℕ × ℕ := (0, 17, 128, 0x3000000000000000000000001010101040100000000000000000002020202020502000000000000000000020202020205030000000000000000000000000000040400000000000000000001010101040504000000000000000000020202020205050000000000000000000002020203040600000000000000000000000003040506000000000000000101010101010407070000000000020202020202020204090700000000020202020202020202050a0600000000000000000000000000030707000000000000000101010101010107070000000000020202020202020202090600000000020202020202020202020a0400000000000000000000000000000e00)
def q128 : ℕ × ℕ × ℕ × ℕ := (0, 33, 128, 0x20000000000000000000000000101010301000000000000000000000002020203020000000000000000000000020202030300000000000000000000000000000304000000000000000000000000010102050000000000000000000000020205030500000000000000000000000202030306000000000000000000000000000403070000000000000000000000010104030800000000000000000002020202060508000000000000000000020202030605090000000000000000000000000304030a0000000000000000000000010406030a0000000000000000000000020204030b0000000000000000000000020202030b0000000000000000000000000609050a0000000000000000000101010407050b0000000000000000000000020205030c0000000000000000000000030303030c0000000000000000000000030304030d0000000000000000000000010405030d0000000000000000000202020506050c0000000000000000000202020306050d0000000000000000000000030306060d0000000000010101010101040406090c00000000020202020202040404070a0a0000000000000000020202020205060b0000000000000000000000000003050b0000000000000000010101010101060a0000000000020202020202020202090800000000020202020202020202020a0500000000000000000000000000000e00)
def q129 : ℕ × ℕ × ℕ × ℕ := (0, 57, 88, 0x4010700000000000000010502080000000000000202050309000000000000000203020a000000000000000408030a000000000000000408020b000000000000000206020c000000000000000306020d000000000000000408020d000000000000000406020e000000000000000204020f000000000000020202030f00000000000000000001100000000000000000070110000000000000050b0e030f00000000000000090c021000000000000000070a0211000000000000000508021200000000000000050602120000000000000003070213000000000000000407021400000000000004050903140000000000000002060215000000000000020609031500000000000407080c051400000000010405080c0515000000000000000509021600000000000003070c031600000000000000000a01170000000000000000080117000000000000060a0c0316000000000000000000000000000000000000000801170000000000000006060216000000000404070d100514000000000202050b0e0515000000000000000609021600000000000004070a031600000000000000000801170000000000000000060117000000000000040404031600000000000000000000000000000000000000060117000000000000000607021600000000040404070805140000000004040405080515000000000002040508041500000000020205050805140000000303030606080912010104040406060609090f00000000020404040705100000000000000202050310000000000000000003030f000000000101010101050d020202020202020202090a02020202020202020209070000000000000000000509)
def q130 : ℕ × ℕ × ℕ × ℕ := (9, 89, 56, 0xb011e000005090e031e000000000c011f000000000b011f00000b1014031e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010012a080c0f10140528080000001405290000000011012a00000a0e14032a0000000011012b000000000e012b00000b0f14032a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070120000000070a021e040407070a051c0200000005051d)
def q131 : ℕ × ℕ × ℕ × ℕ := (47, 133, 40, 0x13191e034811151a034900001b014900001b01481f242803461f24280347000025014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b014800000000000000000000000018014914181e03480e121803490000180149000015014815191e03461014190347)
def q132 : ℕ × ℕ × ℕ × ℕ := (0, 17, 152, 0x6000000000000000000000000010101010101060100000000000000000000020202020202020702000000000000000000000003030303030306030000000000000000000000030303030303060400000000000000000000040404040404040704000000000000000000000004040404040506050000000000000000000000030303030305060600000000000000000000000000000004060706000000000000000000000101010101010507070000000000000000020202020202020206090700000000000303030303030303030306060c0600000000000003030303030303030303030b0700000000040404040404040404040404040d0700000000040404040404040404040404040d0600000000030303030303030303030303030d0400000000000000000000000000000000001100)
def q133 : ℕ × ℕ × ℕ × ℕ := (0, 33, 128, 0x40000000000000000000001010101010501000000000000000002020202020206020000000000000000000303030303050300000000000000000003030303030504000000000000000000040404040405050000000000000000040404040405060500000000000000000003030303060506000000000000000000000000000605070000000000000000000101010105050800000000000000020202020202080708000000000000000003030303030706090000000000000000030303030404060a0000000000000000040404040509060a0000000000000000040404050506060b0000000000000000000305060609050b0000000000000000040606060a0a070a0000000000000000010507070707060b0000000000000000000206070708050c0000000000000000030306060809060c0000000000000000030303030709060d0000000000000000000404040709050d000000000000000404040404080a070c0000000000000000030303030509060d0000000000000000000000040408070d0000000000010101010101050509090c00000202020202020202060609090c0a00000000030303030303030306060a0b00000003030000000003030303030b0b00040000000000040404040404040d0a0000000000000004040404040404070800000003030303030303030303030b0500000000000000000000000000000e00)
def q134 : ℕ × ℕ × ℕ × ℕ := (0, 57, 104, 0x7010700000000000000000001070208000000000000000002020603090000000000000003030303040a000000000003030303040a060a0000000000000004040509040b0000000000000000040506030c0000000000000000030607030d000000000000000006070c030d0000000000000000050809030e0000000000000000020809030f000000000000000007090c030f000000000000000004090903100000000000000005090a0e0410000000000005060a0b0e0f060f00000000000000090b0b0c041000000000000000000a0a0d0311000000000000000007070d03120000000000000000080c0f0312000000000000000008090f0313000000000000000007090d0314000000000000000007090f0314000000000000000004040a0315000000000000000303090d041500000000000000060a0c1207140000000000000105070b110515000000000000020206060c0516000000000003030003090f0616000000000003000000080c0617000000000000000005090903170000000000000000060e1203160000000000000000000b0f02170000000000000000000b0c02170000000000000008090f1204160000000008090c0f0f13130714000000000000000c0c101004150000000000000000090d0d03160000000000000000000a0a02160000000000000000000a0b02170000000000000000090b0c031700000000000000000a0c0d03160000000000000000000b0d02170000000000000000000b0d02170000000000000008080b0d04160000000007070808080c0e0714000000000000070707090d0515000000000000040406080c0515000000000303030307070b0714000000000004040408080c07120100000005050509090c0c0b0f00000000000000060609090410000000000000000003060603100000000000000003030303040f0000000004040404040404070d0000000004040404040404070a0000000303030303030303080700000000000000000000000509)
def q135 : ℕ × ℕ × ℕ × ℕ := (9, 93, 72, 0x14011b00000000000010011c00000000000b16021c00000000000a11021d00000000000000000000000000000013011e00000000000010011f0000000000090d022000000400000016051f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014161c032a00000000000017012b00000000000c12022b0000000b0f0019042a08000014181a2007280000000015191f03290000000012001a032a0000000000151d022a00000000000018012b0000000000000d012d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012011e00000000000011011f00000000000c10021f00000007090b0f041e00040000060a0a061d00000000000003011f)
def q136 : ℕ × ℕ × ℕ × ℕ := (49, 141, 56, 0x2801470000000026014700000027320246000000222d0247000000002201480000001c2302480000001920024900000000000000000000002c0148000000002701490000000028014900000023270249220000003605470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3202460000002b310247000000002c0148000000272f02480000002228024900000000250149000000242c024800000000230149000000002201490000000017014a)
def q137 : ℕ × ℕ × ℕ × ℕ := (0, 33, 152, 0x30000000000000000000000000000010101010401000000000000000000000000000202020204020000000000000000000000000003030303040300000000000000000000000000040404040404000000000000000000000000000404040404050000000000000000000000000005050505040500000000000000000000000000060606060406000000000000000000000000000606060704070000000000000000000000000007070707040800000000000000000000000007070708080508000000000000000000000006060606080906090000000000000000000000000707070709050a000000000000000000000007070708080a060a0000000000000000000000000006080909040b0000000000000000000000000007090a0a040b000000000000000000000005080a0a0a0a060a00000000000000000000000006090b0b0b050b00000000000000000000000002070a0b0b050c00000000000000000000000303080a0a0c060c000000000000000000000000000408080b040d000000000000000000000000000404090c040d00000000000000000000000505050a0c0c060c0000000000000000000000000606060a0a050d000000000000000000000006060606060b060d0000000000000000070707070707070b0b090c00000000070707070707070707070a0a0a0d0a00000000000000060606060606060606060a0b00000000000007000000070707070707070b0b0000000000000000000007070707070707070a0000000000000000060606060606060606090800000000040404040404040404040404040d0500000000000000000000000000000000001100)
def q138 : ℕ × ℕ × ℕ × ℕ := (0, 57, 120, 0x7010700000000000000000000000708020800000000000000000000070708030900000000000000000006060609040a0000000000000000000707090a040a0000000000000000000007080b030b0000000000000000000006090b030c0000000000000000000000090a020d00000000000000000000080b0d030d00000000000000000000060b0c030e00000000000000000000000a0d020f00000000000000000000080d0e030f00000000000000000000040c0e0310000000000000000000050a0e0e04100000000000000000000e0f0f0f040f000000000000000000000f10100310000000000000000000000e1010031100000000000000000000000f0f0212000000000000000000000d0d12031200000000000000000000090911031300000000000000000000000a0f0214000000000000000000000b0b130314000000000000000000000b0c1103150000000000000000000c0c0d13041500000000000000000c0d111414051400000000000000000d0d0d1212051500000000000000000c0d0d0e0e0516000000000000000c000c0e0f1406160000000000000000000d0d0f1004170000000000000000000d0e101404170000000000000000000e1013150416000000000000000000000f0f1103170000000000000000000e0e10130417000000000000000000000f141403160000000000000000001014141404140000000000000000001010101004150000000000000000000f11111104160000000000000000000011111203160000000000000000000010101203170000000000000000000e0e111204170000000000000000000f1111130416000000000000000000000f0f1203170000000000000000000a0b0e110417000000000000000000000a0f1203160000000000000000000b1012120414000000000000000000090c101004150000000000000000050a0a0c0e05150000000000000000060a0a0a0f05140000000000060606060b0b0f0f0812070707070707070b0b0b0e0e0e0d0f000000070707070707070a0a0a0a1000000000000000060606060606061000000000000000000007070707040f00000000000000000707070707050d00000000000606060606060606080a040404040404040404040404040d06000000000000000000000000000a07)
def q139 : ℕ × ℕ × ℕ × ℕ := (7, 88, 64, 0x151b021e000000001519021f00001314151d041f0000151b1d1e041e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025012a00001f232626042800001d1f24240429000019000020042a000000001e20022a000000001a1c022b000013171818042b000014141e23042a000000001a1f022b000000000015012e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016011f0000000000000000000000000012011e00000e0e0e13041c0a0a0a0a0f0f061b00060000060b051d000000000007011f)
def q140 : ℕ × ℕ × ℕ × ℕ := (45, 133, 48, 0x3a4002480000343a02490000383c024934383b4304483b41434404460000414202470000003e01480000003c01490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c01470000000000000000000000000000000000000000000000000000003201480000002e01490000282a02492125262604482227313604460000282d02470000292e0247000000240149)
def q141 : ℕ × ℕ × ℕ × ℕ := (0, 56, 96, 0x8010800000000000000000009010900000000000000000909020a0000000000000a0a0a0a040a00000000000000000b0b020b0000000000000000000c010c0000000000000000000c010d0000000000000000000d010d0000000000000000000e010e0000000000000000000e010f0000000000000000000f010f0000000000000000000e011000000000000000000f0f02100000000000000f0f0f0f040f0000000000000000101002100000000000000000001101110000000000000000001101120000000000000000001201120000000000000000001301130000000000000000001301140000000000000000001401140000000000000000001301150000000000000013141403150000000000001414141404140000000000000015151503150000000000000014151503160000000000001214141604160000000000000000121502170000000000000000131602170000000000001414161604160000000000000000001401170000000000000000001501170000000000000015151503160000000000001414141404140000000000000000151502150000000000000000001501160000000000000000141602160000000000000000001501170000000000000000131602170000000000001014161604160000000000000000001401170000000000000000001501170000000000000012151503160000000000001214141404140000000000000011111103150000000000000c0c0c1204150000000000000d0d12120414000000000d0d0d11111106120c0000000c0c0f0f0f0f0a0f00000000000000000a0a021000000000000000000b0b02100000000000000b0b0b0b040f0000000000000a0a0a0a040d00000000080808080808060a000000000505050505050607000000000000000000000409)
def q142 : ℕ × ℕ × ℕ × ℕ := (9, 90, 48, 0x1b011d0000000000000000001d011e0000000000000000001d011f00001d1e022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027012b00240028032a25002828042800002525022900000000000000000027012a00000000000000000027012b00000021012d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019011f00001416021f11110017041e12001717041c00000012011e)
def q143 : ℕ × ℕ × ℕ × ℕ := (48, 136, 32, 0x420148003f01490000000000450148004201490000000000450148424602480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410147003c0148393b02480036014900000000003e01480039014900000000003e014800380149)
def q144 : ℕ × ℕ × ℕ × ℕ := (9, 91, 56, 0x1c011c00000000000000000000001d011e00001c1c1e031e000000001d011f0000001e1e021f1e001e1e1e051e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028012b000000000000000000002929022a28282828280528290000292905290000000029012a000028282a032a0000000029012b000000272a022b0000282a2a032a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e011e000000001a011f000000000000000000001b1b021e15151a1a1a051c1400000014051d)
def q145 : ℕ × ℕ × ℕ × ℕ := (47, 138, 56, 0x44014700000000000000000000000000000000000000000000000000460149000045454703480000444446034900000000450149000000464602484600464646054600004747470347000000004701480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460146000000424202470000000000000000000000000000000000000000000000000044014900003e4345034800003d3d3f034900000000430149000000414402480000424444034600003c3e3e0347)
def q146 : ℕ × ℕ × ℕ × ℕ := (48, 136, 48, 0x46480248000000000000000000000000000048480248000000000000000000000000000047470248464646460446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470148000046480248000000000000000000000000000048480248000000000000000000000000000047470248000046460246)

def q147 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => q119
  | 1, 2 => q120
  | 1, 3 => q121
  | 1, 4 => q122
  | 1, 5 => q123
  | 1, 6 => q124
  | 1, 7 => q125
  | 2, 1 => q126
  | 2, 2 => q127
  | 2, 3 => q128
  | 2, 4 => q129
  | 2, 5 => q130
  | 2, 6 => q131
  | 3, 1 => q132
  | 3, 2 => q133
  | 3, 3 => q134
  | 3, 4 => q135
  | 3, 5 => q136
  | 4, 1 => q137
  | 4, 2 => q138
  | 4, 3 => q139
  | 4, 4 => q140
  | 5, 1 => q141
  | 5, 2 => q142
  | 5, 3 => q143
  | 6, 1 => q144
  | 6, 2 => q145
  | 7, 1 => q146
  | _, _ => (0, 0, 0, 0)

set_option maxHeartbeats 0 in
def q148 : Holds (q17 (q43 q119 (fun m b => q27 1 m b (q47 q147 1 0))) 0 5 = true) := ⟨by decide +kernel⟩
theorem q149 : q44 (q147 1 1) (fun m b => q27 1 m b (q47 q147 1 0)) = true := by
  refine q45 q119 (fun m b => q27 1 m b (q47 q147 1 0)) 5 rfl ?_
  have h0 : q14 (q43 q119 (fun m b => q27 1 m b (q47 q147 1 0))) 0 = true := q106 q119 (fun m b => q27 1 m b (q47 q147 1 0))
  have h1 : q14 (q43 q119 (fun m b => q27 1 m b (q47 q147 1 0))) 5 = true := q19 5 h0 q148.out rfl
  exact h1

set_option maxHeartbeats 0 in
def q150 : Holds (q17 (q43 q120 (fun m b => q27 2 m b (q47 q147 1 1))) 0 9 = true) := ⟨by decide +kernel⟩
theorem q151 : q44 (q147 1 2) (fun m b => q27 2 m b (q47 q147 1 1)) = true := by
  refine q45 q120 (fun m b => q27 2 m b (q47 q147 1 1)) 9 rfl ?_
  have h0 : q14 (q43 q120 (fun m b => q27 2 m b (q47 q147 1 1))) 0 = true := q106 q120 (fun m b => q27 2 m b (q47 q147 1 1))
  have h1 : q14 (q43 q120 (fun m b => q27 2 m b (q47 q147 1 1))) 9 = true := q19 9 h0 q150.out rfl
  exact h1

set_option maxHeartbeats 0 in
def q152 : Holds (q17 (q43 q121 (fun m b => q27 3 m b (q47 q147 1 2))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q153 : Holds (q17 (q43 q121 (fun m b => q27 3 m b (q47 q147 1 2))) 16 1 = true) := ⟨by decide +kernel⟩
theorem q154 : q44 (q147 1 3) (fun m b => q27 3 m b (q47 q147 1 2)) = true := by
  refine q45 q121 (fun m b => q27 3 m b (q47 q147 1 2)) 17 rfl ?_
  have h0 : q14 (q43 q121 (fun m b => q27 3 m b (q47 q147 1 2))) 0 = true := q106 q121 (fun m b => q27 3 m b (q47 q147 1 2))
  have h1 : q14 (q43 q121 (fun m b => q27 3 m b (q47 q147 1 2))) 16 = true := q19 16 h0 q152.out rfl
  have h2 : q14 (q43 q121 (fun m b => q27 3 m b (q47 q147 1 2))) 17 = true := q19 17 h1 q153.out rfl
  exact h2

set_option maxHeartbeats 0 in
def q155 : Holds (q17 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q156 : Holds (q17 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q157 : Holds (q17 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 32 1 = true) := ⟨by decide +kernel⟩
theorem q158 : q44 (q147 1 4) (fun m b => q27 4 m b (q47 q147 1 3)) = true := by
  refine q45 q122 (fun m b => q27 4 m b (q47 q147 1 3)) 33 rfl ?_
  have h0 : q14 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 0 = true := q106 q122 (fun m b => q27 4 m b (q47 q147 1 3))
  have h1 : q14 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 16 = true := q19 16 h0 q155.out rfl
  have h2 : q14 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 32 = true := q19 32 h1 q156.out rfl
  have h3 : q14 (q43 q122 (fun m b => q27 4 m b (q47 q147 1 3))) 33 = true := q19 33 h2 q157.out rfl
  exact h3

set_option maxHeartbeats 0 in
def q159 : Holds (q17 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q160 : Holds (q17 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q161 : Holds (q17 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q162 : Holds (q17 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 48 15 = true) := ⟨by decide +kernel⟩
theorem q163 : q44 (q147 1 5) (fun m b => q27 5 m b (q47 q147 1 4)) = true := by
  refine q45 q123 (fun m b => q27 5 m b (q47 q147 1 4)) 63 rfl ?_
  have h0 : q14 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 0 = true := q106 q123 (fun m b => q27 5 m b (q47 q147 1 4))
  have h1 : q14 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 16 = true := q19 16 h0 q159.out rfl
  have h2 : q14 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 32 = true := q19 32 h1 q160.out rfl
  have h3 : q14 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 48 = true := q19 48 h2 q161.out rfl
  have h4 : q14 (q43 q123 (fun m b => q27 5 m b (q47 q147 1 4))) 63 = true := q19 63 h3 q162.out rfl
  exact h4

set_option maxHeartbeats 0 in
def q164 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 6 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q165 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 22 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q166 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 38 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q167 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 54 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q168 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 70 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q169 : Holds (q17 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 86 16 = true) := ⟨by decide +kernel⟩
theorem q170 : q44 (q147 1 6) (fun m b => q27 6 m b (q47 q147 1 5)) = true := by
  refine q45 q124 (fun m b => q27 6 m b (q47 q147 1 5)) 102 rfl ?_
  have h0 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 6 = true := q106 q124 (fun m b => q27 6 m b (q47 q147 1 5))
  have h1 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 22 = true := q19 22 h0 q164.out rfl
  have h2 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 38 = true := q19 38 h1 q165.out rfl
  have h3 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 54 = true := q19 54 h2 q166.out rfl
  have h4 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 70 = true := q19 70 h3 q167.out rfl
  have h5 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 86 = true := q19 86 h4 q168.out rfl
  have h6 : q14 (q43 q124 (fun m b => q27 6 m b (q47 q147 1 5))) 102 = true := q19 102 h5 q169.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q171 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 60 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q172 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 76 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q173 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 92 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q174 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 108 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q175 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 124 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q176 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 140 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q177 : Holds (q17 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 156 8 = true) := ⟨by decide +kernel⟩
theorem q178 : q44 (q147 1 7) (fun m b => q29 7 m b (q47 q147 1 6)) = true := by
  refine q45 q125 (fun m b => q29 7 m b (q47 q147 1 6)) 164 rfl ?_
  have h0 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 60 = true := q106 q125 (fun m b => q29 7 m b (q47 q147 1 6))
  have h1 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 76 = true := q19 76 h0 q171.out rfl
  have h2 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 92 = true := q19 92 h1 q172.out rfl
  have h3 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 108 = true := q19 108 h2 q173.out rfl
  have h4 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 124 = true := q19 124 h3 q174.out rfl
  have h5 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 140 = true := q19 140 h4 q175.out rfl
  have h6 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 156 = true := q19 156 h5 q176.out rfl
  have h7 : q14 (q43 q125 (fun m b => q29 7 m b (q47 q147 1 6))) 164 = true := q19 164 h6 q177.out rfl
  exact h7

set_option maxHeartbeats 0 in
def q179 : Holds (q17 (q43 q126 (fun m b => q27 2 m b (q47 q147 2 0))) 0 9 = true) := ⟨by decide +kernel⟩
theorem q180 : q44 (q147 2 1) (fun m b => q27 2 m b (q47 q147 2 0)) = true := by
  refine q45 q126 (fun m b => q27 2 m b (q47 q147 2 0)) 9 rfl ?_
  have h0 : q14 (q43 q126 (fun m b => q27 2 m b (q47 q147 2 0))) 0 = true := q106 q126 (fun m b => q27 2 m b (q47 q147 2 0))
  have h1 : q14 (q43 q126 (fun m b => q27 2 m b (q47 q147 2 0))) 9 = true := q19 9 h0 q179.out rfl
  exact h1

set_option maxHeartbeats 0 in
def q181 : Holds (q17 (q43 q127 (fun m b => q27 3 m b (q47 q147 2 1))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q182 : Holds (q17 (q43 q127 (fun m b => q27 3 m b (q47 q147 2 1))) 16 1 = true) := ⟨by decide +kernel⟩
theorem q183 : q44 (q147 2 2) (fun m b => q27 3 m b (q47 q147 2 1)) = true := by
  refine q45 q127 (fun m b => q27 3 m b (q47 q147 2 1)) 17 rfl ?_
  have h0 : q14 (q43 q127 (fun m b => q27 3 m b (q47 q147 2 1))) 0 = true := q106 q127 (fun m b => q27 3 m b (q47 q147 2 1))
  have h1 : q14 (q43 q127 (fun m b => q27 3 m b (q47 q147 2 1))) 16 = true := q19 16 h0 q181.out rfl
  have h2 : q14 (q43 q127 (fun m b => q27 3 m b (q47 q147 2 1))) 17 = true := q19 17 h1 q182.out rfl
  exact h2

set_option maxHeartbeats 0 in
def q184 : Holds (q17 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q185 : Holds (q17 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q186 : Holds (q17 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 32 1 = true) := ⟨by decide +kernel⟩
theorem q187 : q44 (q147 2 3) (fun m b => q27 4 m b (q47 q147 2 2)) = true := by
  refine q45 q128 (fun m b => q27 4 m b (q47 q147 2 2)) 33 rfl ?_
  have h0 : q14 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 0 = true := q106 q128 (fun m b => q27 4 m b (q47 q147 2 2))
  have h1 : q14 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 16 = true := q19 16 h0 q184.out rfl
  have h2 : q14 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 32 = true := q19 32 h1 q185.out rfl
  have h3 : q14 (q43 q128 (fun m b => q27 4 m b (q47 q147 2 2))) 33 = true := q19 33 h2 q186.out rfl
  exact h3

set_option maxHeartbeats 0 in
def q188 : Holds (q17 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q189 : Holds (q17 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q190 : Holds (q17 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q191 : Holds (q17 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 48 9 = true) := ⟨by decide +kernel⟩
theorem q192 : q44 (q147 2 4) (fun m b => q27 5 m b (q47 q147 2 3)) = true := by
  refine q45 q129 (fun m b => q27 5 m b (q47 q147 2 3)) 57 rfl ?_
  have h0 : q14 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 0 = true := q106 q129 (fun m b => q27 5 m b (q47 q147 2 3))
  have h1 : q14 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 16 = true := q19 16 h0 q188.out rfl
  have h2 : q14 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 32 = true := q19 32 h1 q189.out rfl
  have h3 : q14 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 48 = true := q19 48 h2 q190.out rfl
  have h4 : q14 (q43 q129 (fun m b => q27 5 m b (q47 q147 2 3))) 57 = true := q19 57 h3 q191.out rfl
  exact h4

set_option maxHeartbeats 0 in
def q193 : Holds (q17 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 9 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q194 : Holds (q17 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 25 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q195 : Holds (q17 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 41 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q196 : Holds (q17 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 57 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q197 : Holds (q17 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 73 16 = true) := ⟨by decide +kernel⟩
theorem q198 : q44 (q147 2 5) (fun m b => q27 6 m b (q47 q147 2 4)) = true := by
  refine q45 q130 (fun m b => q27 6 m b (q47 q147 2 4)) 89 rfl ?_
  have h0 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 9 = true := q106 q130 (fun m b => q27 6 m b (q47 q147 2 4))
  have h1 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 25 = true := q19 25 h0 q193.out rfl
  have h2 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 41 = true := q19 41 h1 q194.out rfl
  have h3 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 57 = true := q19 57 h2 q195.out rfl
  have h4 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 73 = true := q19 73 h3 q196.out rfl
  have h5 : q14 (q43 q130 (fun m b => q27 6 m b (q47 q147 2 4))) 89 = true := q19 89 h4 q197.out rfl
  exact h5

set_option maxHeartbeats 0 in
def q199 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 47 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q200 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 63 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q201 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 79 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q202 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 95 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q203 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 111 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q204 : Holds (q17 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 127 6 = true) := ⟨by decide +kernel⟩
theorem q205 : q44 (q147 2 6) (fun m b => q29 7 m b (q47 q147 2 5)) = true := by
  refine q45 q131 (fun m b => q29 7 m b (q47 q147 2 5)) 133 rfl ?_
  have h0 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 47 = true := q106 q131 (fun m b => q29 7 m b (q47 q147 2 5))
  have h1 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 63 = true := q19 63 h0 q199.out rfl
  have h2 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 79 = true := q19 79 h1 q200.out rfl
  have h3 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 95 = true := q19 95 h2 q201.out rfl
  have h4 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 111 = true := q19 111 h3 q202.out rfl
  have h5 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 127 = true := q19 127 h4 q203.out rfl
  have h6 : q14 (q43 q131 (fun m b => q29 7 m b (q47 q147 2 5))) 133 = true := q19 133 h5 q204.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q206 : Holds (q17 (q43 q132 (fun m b => q27 3 m b (q47 q147 3 0))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q207 : Holds (q17 (q43 q132 (fun m b => q27 3 m b (q47 q147 3 0))) 16 1 = true) := ⟨by decide +kernel⟩
theorem q208 : q44 (q147 3 1) (fun m b => q27 3 m b (q47 q147 3 0)) = true := by
  refine q45 q132 (fun m b => q27 3 m b (q47 q147 3 0)) 17 rfl ?_
  have h0 : q14 (q43 q132 (fun m b => q27 3 m b (q47 q147 3 0))) 0 = true := q106 q132 (fun m b => q27 3 m b (q47 q147 3 0))
  have h1 : q14 (q43 q132 (fun m b => q27 3 m b (q47 q147 3 0))) 16 = true := q19 16 h0 q206.out rfl
  have h2 : q14 (q43 q132 (fun m b => q27 3 m b (q47 q147 3 0))) 17 = true := q19 17 h1 q207.out rfl
  exact h2

set_option maxHeartbeats 0 in
def q209 : Holds (q17 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q210 : Holds (q17 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q211 : Holds (q17 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 32 1 = true) := ⟨by decide +kernel⟩
theorem q212 : q44 (q147 3 2) (fun m b => q27 4 m b (q47 q147 3 1)) = true := by
  refine q45 q133 (fun m b => q27 4 m b (q47 q147 3 1)) 33 rfl ?_
  have h0 : q14 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 0 = true := q106 q133 (fun m b => q27 4 m b (q47 q147 3 1))
  have h1 : q14 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 16 = true := q19 16 h0 q209.out rfl
  have h2 : q14 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 32 = true := q19 32 h1 q210.out rfl
  have h3 : q14 (q43 q133 (fun m b => q27 4 m b (q47 q147 3 1))) 33 = true := q19 33 h2 q211.out rfl
  exact h3

set_option maxHeartbeats 0 in
def q213 : Holds (q17 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q214 : Holds (q17 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q215 : Holds (q17 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q216 : Holds (q17 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 48 9 = true) := ⟨by decide +kernel⟩
theorem q217 : q44 (q147 3 3) (fun m b => q27 5 m b (q47 q147 3 2)) = true := by
  refine q45 q134 (fun m b => q27 5 m b (q47 q147 3 2)) 57 rfl ?_
  have h0 : q14 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 0 = true := q106 q134 (fun m b => q27 5 m b (q47 q147 3 2))
  have h1 : q14 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 16 = true := q19 16 h0 q213.out rfl
  have h2 : q14 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 32 = true := q19 32 h1 q214.out rfl
  have h3 : q14 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 48 = true := q19 48 h2 q215.out rfl
  have h4 : q14 (q43 q134 (fun m b => q27 5 m b (q47 q147 3 2))) 57 = true := q19 57 h3 q216.out rfl
  exact h4

set_option maxHeartbeats 0 in
def q218 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 9 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q219 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 25 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q220 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 41 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q221 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 57 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q222 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 73 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q223 : Holds (q17 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 89 4 = true) := ⟨by decide +kernel⟩
theorem q224 : q44 (q147 3 4) (fun m b => q27 6 m b (q47 q147 3 3)) = true := by
  refine q45 q135 (fun m b => q27 6 m b (q47 q147 3 3)) 93 rfl ?_
  have h0 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 9 = true := q106 q135 (fun m b => q27 6 m b (q47 q147 3 3))
  have h1 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 25 = true := q19 25 h0 q218.out rfl
  have h2 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 41 = true := q19 41 h1 q219.out rfl
  have h3 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 57 = true := q19 57 h2 q220.out rfl
  have h4 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 73 = true := q19 73 h3 q221.out rfl
  have h5 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 89 = true := q19 89 h4 q222.out rfl
  have h6 : q14 (q43 q135 (fun m b => q27 6 m b (q47 q147 3 3))) 93 = true := q19 93 h5 q223.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q225 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 49 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q226 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 65 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q227 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 81 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q228 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 97 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q229 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 113 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q230 : Holds (q17 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 129 12 = true) := ⟨by decide +kernel⟩
theorem q231 : q44 (q147 3 5) (fun m b => q29 7 m b (q47 q147 3 4)) = true := by
  refine q45 q136 (fun m b => q29 7 m b (q47 q147 3 4)) 141 rfl ?_
  have h0 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 49 = true := q106 q136 (fun m b => q29 7 m b (q47 q147 3 4))
  have h1 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 65 = true := q19 65 h0 q225.out rfl
  have h2 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 81 = true := q19 81 h1 q226.out rfl
  have h3 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 97 = true := q19 97 h2 q227.out rfl
  have h4 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 113 = true := q19 113 h3 q228.out rfl
  have h5 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 129 = true := q19 129 h4 q229.out rfl
  have h6 : q14 (q43 q136 (fun m b => q29 7 m b (q47 q147 3 4))) 141 = true := q19 141 h5 q230.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q232 : Holds (q17 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q233 : Holds (q17 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q234 : Holds (q17 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 32 1 = true) := ⟨by decide +kernel⟩
theorem q235 : q44 (q147 4 1) (fun m b => q27 4 m b (q47 q147 4 0)) = true := by
  refine q45 q137 (fun m b => q27 4 m b (q47 q147 4 0)) 33 rfl ?_
  have h0 : q14 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 0 = true := q106 q137 (fun m b => q27 4 m b (q47 q147 4 0))
  have h1 : q14 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 16 = true := q19 16 h0 q232.out rfl
  have h2 : q14 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 32 = true := q19 32 h1 q233.out rfl
  have h3 : q14 (q43 q137 (fun m b => q27 4 m b (q47 q147 4 0))) 33 = true := q19 33 h2 q234.out rfl
  exact h3

set_option maxHeartbeats 0 in
def q236 : Holds (q17 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q237 : Holds (q17 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q238 : Holds (q17 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q239 : Holds (q17 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 48 9 = true) := ⟨by decide +kernel⟩
theorem q240 : q44 (q147 4 2) (fun m b => q27 5 m b (q47 q147 4 1)) = true := by
  refine q45 q138 (fun m b => q27 5 m b (q47 q147 4 1)) 57 rfl ?_
  have h0 : q14 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 0 = true := q106 q138 (fun m b => q27 5 m b (q47 q147 4 1))
  have h1 : q14 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 16 = true := q19 16 h0 q236.out rfl
  have h2 : q14 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 32 = true := q19 32 h1 q237.out rfl
  have h3 : q14 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 48 = true := q19 48 h2 q238.out rfl
  have h4 : q14 (q43 q138 (fun m b => q27 5 m b (q47 q147 4 1))) 57 = true := q19 57 h3 q239.out rfl
  exact h4

set_option maxHeartbeats 0 in
def q241 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 7 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q242 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 23 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q243 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 39 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q244 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 55 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q245 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 71 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q246 : Holds (q17 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 87 1 = true) := ⟨by decide +kernel⟩
theorem q247 : q44 (q147 4 3) (fun m b => q27 6 m b (q47 q147 4 2)) = true := by
  refine q45 q139 (fun m b => q27 6 m b (q47 q147 4 2)) 88 rfl ?_
  have h0 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 7 = true := q106 q139 (fun m b => q27 6 m b (q47 q147 4 2))
  have h1 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 23 = true := q19 23 h0 q241.out rfl
  have h2 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 39 = true := q19 39 h1 q242.out rfl
  have h3 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 55 = true := q19 55 h2 q243.out rfl
  have h4 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 71 = true := q19 71 h3 q244.out rfl
  have h5 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 87 = true := q19 87 h4 q245.out rfl
  have h6 : q14 (q43 q139 (fun m b => q27 6 m b (q47 q147 4 2))) 88 = true := q19 88 h5 q246.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q248 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 45 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q249 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 61 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q250 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 77 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q251 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 93 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q252 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 109 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q253 : Holds (q17 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 125 8 = true) := ⟨by decide +kernel⟩
theorem q254 : q44 (q147 4 4) (fun m b => q29 7 m b (q47 q147 4 3)) = true := by
  refine q45 q140 (fun m b => q29 7 m b (q47 q147 4 3)) 133 rfl ?_
  have h0 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 45 = true := q106 q140 (fun m b => q29 7 m b (q47 q147 4 3))
  have h1 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 61 = true := q19 61 h0 q248.out rfl
  have h2 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 77 = true := q19 77 h1 q249.out rfl
  have h3 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 93 = true := q19 93 h2 q250.out rfl
  have h4 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 109 = true := q19 109 h3 q251.out rfl
  have h5 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 125 = true := q19 125 h4 q252.out rfl
  have h6 : q14 (q43 q140 (fun m b => q29 7 m b (q47 q147 4 3))) 133 = true := q19 133 h5 q253.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q255 : Holds (q17 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 0 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q256 : Holds (q17 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 16 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q257 : Holds (q17 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 32 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q258 : Holds (q17 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 48 8 = true) := ⟨by decide +kernel⟩
theorem q259 : q44 (q147 5 1) (fun m b => q27 5 m b (q47 q147 5 0)) = true := by
  refine q45 q141 (fun m b => q27 5 m b (q47 q147 5 0)) 56 rfl ?_
  have h0 : q14 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 0 = true := q106 q141 (fun m b => q27 5 m b (q47 q147 5 0))
  have h1 : q14 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 16 = true := q19 16 h0 q255.out rfl
  have h2 : q14 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 32 = true := q19 32 h1 q256.out rfl
  have h3 : q14 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 48 = true := q19 48 h2 q257.out rfl
  have h4 : q14 (q43 q141 (fun m b => q27 5 m b (q47 q147 5 0))) 56 = true := q19 56 h3 q258.out rfl
  exact h4

set_option maxHeartbeats 0 in
def q260 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 9 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q261 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 25 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q262 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 41 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q263 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 57 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q264 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 73 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q265 : Holds (q17 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 89 1 = true) := ⟨by decide +kernel⟩
theorem q266 : q44 (q147 5 2) (fun m b => q27 6 m b (q47 q147 5 1)) = true := by
  refine q45 q142 (fun m b => q27 6 m b (q47 q147 5 1)) 90 rfl ?_
  have h0 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 9 = true := q106 q142 (fun m b => q27 6 m b (q47 q147 5 1))
  have h1 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 25 = true := q19 25 h0 q260.out rfl
  have h2 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 41 = true := q19 41 h1 q261.out rfl
  have h3 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 57 = true := q19 57 h2 q262.out rfl
  have h4 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 73 = true := q19 73 h3 q263.out rfl
  have h5 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 89 = true := q19 89 h4 q264.out rfl
  have h6 : q14 (q43 q142 (fun m b => q27 6 m b (q47 q147 5 1))) 90 = true := q19 90 h5 q265.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q267 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q268 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q269 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q270 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q271 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q272 : Holds (q17 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 128 8 = true) := ⟨by decide +kernel⟩
theorem q273 : q44 (q147 5 3) (fun m b => q29 7 m b (q47 q147 5 2)) = true := by
  refine q45 q143 (fun m b => q29 7 m b (q47 q147 5 2)) 136 rfl ?_
  have h0 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 48 = true := q106 q143 (fun m b => q29 7 m b (q47 q147 5 2))
  have h1 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 64 = true := q19 64 h0 q267.out rfl
  have h2 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 80 = true := q19 80 h1 q268.out rfl
  have h3 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 96 = true := q19 96 h2 q269.out rfl
  have h4 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 112 = true := q19 112 h3 q270.out rfl
  have h5 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 128 = true := q19 128 h4 q271.out rfl
  have h6 : q14 (q43 q143 (fun m b => q29 7 m b (q47 q147 5 2))) 136 = true := q19 136 h5 q272.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q274 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 9 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q275 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 25 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q276 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 41 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q277 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 57 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q278 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 73 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q279 : Holds (q17 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 89 2 = true) := ⟨by decide +kernel⟩
theorem q280 : q44 (q147 6 1) (fun m b => q27 6 m b (q47 q147 6 0)) = true := by
  refine q45 q144 (fun m b => q27 6 m b (q47 q147 6 0)) 91 rfl ?_
  have h0 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 9 = true := q106 q144 (fun m b => q27 6 m b (q47 q147 6 0))
  have h1 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 25 = true := q19 25 h0 q274.out rfl
  have h2 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 41 = true := q19 41 h1 q275.out rfl
  have h3 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 57 = true := q19 57 h2 q276.out rfl
  have h4 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 73 = true := q19 73 h3 q277.out rfl
  have h5 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 89 = true := q19 89 h4 q278.out rfl
  have h6 : q14 (q43 q144 (fun m b => q27 6 m b (q47 q147 6 0))) 91 = true := q19 91 h5 q279.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q281 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 47 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q282 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 63 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q283 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 79 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q284 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 95 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q285 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 111 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q286 : Holds (q17 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 127 11 = true) := ⟨by decide +kernel⟩
theorem q287 : q44 (q147 6 2) (fun m b => q29 7 m b (q47 q147 6 1)) = true := by
  refine q45 q145 (fun m b => q29 7 m b (q47 q147 6 1)) 138 rfl ?_
  have h0 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 47 = true := q106 q145 (fun m b => q29 7 m b (q47 q147 6 1))
  have h1 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 63 = true := q19 63 h0 q281.out rfl
  have h2 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 79 = true := q19 79 h1 q282.out rfl
  have h3 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 95 = true := q19 95 h2 q283.out rfl
  have h4 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 111 = true := q19 111 h3 q284.out rfl
  have h5 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 127 = true := q19 127 h4 q285.out rfl
  have h6 : q14 (q43 q145 (fun m b => q29 7 m b (q47 q147 6 1))) 138 = true := q19 138 h5 q286.out rfl
  exact h6

set_option maxHeartbeats 0 in
def q288 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q289 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q290 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q291 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q292 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q293 : Holds (q17 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 128 8 = true) := ⟨by decide +kernel⟩
theorem q294 : q44 (q147 7 1) (fun m b => q29 7 m b (q47 q147 7 0)) = true := by
  refine q45 q146 (fun m b => q29 7 m b (q47 q147 7 0)) 136 rfl ?_
  have h0 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 48 = true := q106 q146 (fun m b => q29 7 m b (q47 q147 7 0))
  have h1 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 64 = true := q19 64 h0 q288.out rfl
  have h2 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 80 = true := q19 80 h1 q289.out rfl
  have h3 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 96 = true := q19 96 h2 q290.out rfl
  have h4 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 112 = true := q19 112 h3 q291.out rfl
  have h5 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 128 = true := q19 128 h4 q292.out rfl
  have h6 : q14 (q43 q146 (fun m b => q29 7 m b (q47 q147 7 0))) 136 = true := q19 136 h5 q293.out rfl
  exact h6

theorem q295 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, q42 (q147 r (8 - r)) m b ≤ q37 r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine q49 q147 1 (fun j hj => ?_) q178
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact q149
    · exact q151
    · exact q154
    · exact q158
    · exact q163
    · exact q170
  · refine q49 q147 2 (fun j hj => ?_) q205
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact q180
    · exact q183
    · exact q187
    · exact q192
    · exact q198
  · refine q49 q147 3 (fun j hj => ?_) q231
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact q208
    · exact q212
    · exact q217
    · exact q224
  · refine q49 q147 4 (fun j hj => ?_) q254
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact q235
    · exact q240
    · exact q247
  · refine q49 q147 5 (fun j hj => ?_) q273
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact q259
    · exact q266
  · refine q49 q147 6 (fun j hj => ?_) q287
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact q280
  · refine q49 q147 7 (fun j hj => ?_) q294
    omega

set_option maxHeartbeats 0 in
def q296 : Holds (143 ≤ q33 178 159) := ⟨by decide +kernel⟩

def q297 : ℕ → ℕ
  | 1 => 225
  | 2 => 184
  | 3 => 184
  | 4 => 185
  | 5 => 185
  | 6 => 181
  | 7 => 180
  | _ => 0
def q298 : ℕ → ℕ
  | 1 => 15
  | 2 => 63
  | 3 => 98
  | 4 => 125
  | 5 => 135
  | 6 => 138
  | 7 => 142
  | _ => 0
theorem q299 : ∀ r, 1 ≤ r → r ≤ 7 → q297 r ≤ 512 := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 0 in
def q300 : Holds (q14 (fun r => decide (q298 r ≤ q31 16 (q297 r) 143 (q42 (q147 r (8 - r))))) 8 = true) := ⟨by decide +kernel⟩
theorem q301 : ∀ r, 1 ≤ r → r ≤ 7 → q298 r ≤ q31 (159 - 143) (q297 r) 143 (q42 (q147 r (8 - r))) := by
  intro r _ hr7
  exact of_decide_eq_true (q15 q300.out (by omega))
def q302 : Nat := q57 (q57 q51 (Nat.pow 2 159)) (Nat.pow 2 143)
noncomputable def q303 := q65 (Nat.pow 2 (q298 1)) (Nat.pow 2 (q298 2)) (Nat.pow 2 (q298 3)) (Nat.pow 2 (q298 4)) (Nat.pow 2 (q298 5)) (Nat.pow 2 (q298 6))
set_option maxHeartbeats 0 in
def q304 : Holds (q63 q303 (Nat.pow 2 142) (Nat.pow 2 143) q302 false = false) := ⟨by decide +kernel⟩
theorem q305 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A) (hc : A.card = 9)
    (_ : 143 < 159) (hMA : 143 ∈ A.erase 159) (hMle : ∀ y ∈ A.erase 159, y ≤ 143) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  q102 hA hNA hMA hMle hc (by omega) (by omega) q299 q295 q301 fun c =>
    q115 c (q112 (q98 c) (q95 _ _ _ _ _ _) q304.out)

def q306 : ℕ → ℕ
  | 1 => 221
  | 2 => 179
  | 3 => 192
  | 4 => 178
  | 5 => 184
  | 6 => 186
  | 7 => 184
  | _ => 0
def q307 : ℕ → ℕ
  | 1 => 13
  | 2 => 50
  | 3 => 75
  | 4 => 103
  | 5 => 128
  | 6 => 133
  | 7 => 141
  | _ => 0
theorem q308 : ∀ r, 1 ≤ r → r ≤ 7 → q306 r ≤ 512 := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 0 in
def q309 : Holds (q14 (fun r => decide (q307 r ≤ q31 15 (q306 r) 144 (q42 (q147 r (8 - r))))) 8 = true) := ⟨by decide +kernel⟩
theorem q310 : ∀ r, 1 ≤ r → r ≤ 7 → q307 r ≤ q31 (159 - 144) (q306 r) 144 (q42 (q147 r (8 - r))) := by
  intro r _ hr7
  exact of_decide_eq_true (q15 q309.out (by omega))
def q311 : Nat := q57 (q57 q51 (Nat.pow 2 159)) (Nat.pow 2 144)
noncomputable def q312 := q65 (Nat.pow 2 (q307 1)) (Nat.pow 2 (q307 2)) (Nat.pow 2 (q307 3)) (Nat.pow 2 (q307 4)) (Nat.pow 2 (q307 5)) (Nat.pow 2 (q307 6))
set_option maxHeartbeats 0 in
def q313 : Holds (q63 q312 (Nat.pow 2 141) (Nat.pow 2 142) q311 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q314 : Holds (q63 q312 (Nat.pow 2 142) (Nat.pow 2 143) q311 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q315 : Holds (q63 q312 (Nat.pow 2 143) (Nat.pow 2 144) q311 false = false) := ⟨by decide +kernel⟩
theorem q316 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A) (hc : A.card = 9)
    (_ : 144 < 159) (hMA : 144 ∈ A.erase 159) (hMle : ∀ y ∈ A.erase 159, y ≤ 144) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  q102 hA hNA hMA hMle hc (by omega) (by omega) q308 q295 q310 fun c =>
    q115 c (q109 (q112 (q98 c) (q95 _ _ _ _ _ _) q313.out) (q109 (q112 (q98 c) (q95 _ _ _ _ _ _) q314.out) (q112 (q98 c) (q95 _ _ _ _ _ _) q315.out)))

def q317 : ℕ → ℕ
  | 1 => 222
  | 2 => 179
  | 3 => 186
  | 4 => 177
  | 5 => 183
  | 6 => 179
  | 7 => 184
  | _ => 0
def q318 : ℕ → ℕ
  | 1 => 12
  | 2 => 44
  | 3 => 68
  | 4 => 97
  | 5 => 122
  | 6 => 131
  | 7 => 141
  | _ => 0
theorem q319 : ∀ r, 1 ≤ r → r ≤ 7 → q317 r ≤ 512 := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 0 in
def q320 : Holds (q14 (fun r => decide (q318 r ≤ q31 14 (q317 r) 145 (q42 (q147 r (8 - r))))) 8 = true) := ⟨by decide +kernel⟩
theorem q321 : ∀ r, 1 ≤ r → r ≤ 7 → q318 r ≤ q31 (159 - 145) (q317 r) 145 (q42 (q147 r (8 - r))) := by
  intro r _ hr7
  exact of_decide_eq_true (q15 q320.out (by omega))
def q322 : Nat := q57 (q57 q51 (Nat.pow 2 159)) (Nat.pow 2 145)
noncomputable def q323 := q65 (Nat.pow 2 (q318 1)) (Nat.pow 2 (q318 2)) (Nat.pow 2 (q318 3)) (Nat.pow 2 (q318 4)) (Nat.pow 2 (q318 5)) (Nat.pow 2 (q318 6))
set_option maxHeartbeats 0 in
def q324 : Holds (q63 q323 (Nat.pow 2 141) (Nat.pow 2 142) q322 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q325 : Holds (q63 q323 (Nat.pow 2 142) (Nat.pow 2 143) q322 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q326 : Holds (q63 q323 (Nat.pow 2 143) (Nat.pow 2 144) q322 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def q327 : Holds (q63 q323 (Nat.pow 2 144) (Nat.pow 2 145) q322 false = false) := ⟨by decide +kernel⟩
theorem q328 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A) (hc : A.card = 9)
    (_ : 145 < 159) (hMA : 145 ∈ A.erase 159) (hMle : ∀ y ∈ A.erase 159, y ≤ 145) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  q102 hA hNA hMA hMle hc (by omega) (by omega) q319 q295 q321 fun c =>
    q115 c (q109 (q112 (q98 c) (q95 _ _ _ _ _ _) q324.out) (q109 (q112 (q98 c) (q95 _ _ _ _ _ _) q325.out) (q109 (q112 (q98 c) (q95 _ _ _ _ _ _) q326.out) (q112 (q98 c) (q95 _ _ _ _ _ _) q327.out))))

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro A hA hNA hhi hc _ _ _
  exact q108 (lo := 143) (hi := 145) hA hNA hc (Or.inl q296.out) hhi
    (q109 (q110 (q305 hA hNA hc))
      (q109 (q110 (q316 hA hNA hc))
        (q110 (q328 hA hNA hc))))
