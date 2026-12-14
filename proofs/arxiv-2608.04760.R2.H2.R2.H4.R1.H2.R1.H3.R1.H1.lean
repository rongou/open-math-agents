import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1
import Mathlib



-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

namespace FreimanLevFastRup

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Step := Clause × List Nat

def scl (xs : List Int) : Clause :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def Lit.flip (l : Lit) : Lit := (l.1, !l.2)

def Lit.key (l : Lit) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem key_inj : Function.Injective Lit.key := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [Lit.key] at h ⊢ <;> omega

def TrueLit (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2

def SatClause (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, TrueLit v l

def Dead (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.key = true → ¬ TrueLit v l

def block (b : Nat) (l : Lit) : Nat := b ||| (1 <<< l.key)

theorem block_sound {v : Nat → Bool} {b : Nat} {l : Lit}
    (hb : Dead v b) (hl : ¬ TrueLit v l) : Dead v (block b l) := by
  intro m hm ht
  rw [block, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.key = l.key := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.key ≤ m.key) = true := by grind
      have hh : Nat.testBit 1 (m.key-l.key) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (key_inj he ▸ ht)

theorem dead_lor {v : Nat → Bool} {a b : Nat} (ha : Dead v a) (hb : Dead v b) : Dead v (a ||| b) := by
  intro m hm ht
  rw [Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact ha m hm ht
  · exact hb m hm ht

def flipKey (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

theorem key_flip (l : Lit) : l.flip.key = flipKey l.key := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [Lit.flip, Lit.key, flipKey]

def keyToLit (k : Nat) : Lit := (k / 2, k % 2 == 1)

theorem key_keyToLit (k : Nat) : (keyToLit k).key = k := by
  simp only [keyToLit, Lit.key]
  by_cases h : k % 2 = 1
  · simp [h]; omega
  · have h0 : k % 2 = 0 := by omega
    simp [h0]; omega

theorem keyToLit_key (l : Lit) : keyToLit l.key = l := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [keyToLit, Lit.key]
  omega

def scanK (blocked : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | k :: ks, acc =>
    if blocked.testBit k then scanK blocked ks acc
    else if acc = 0 then scanK blocked ks (k + 2)
    else 1

theorem dead_flip {v : Nat → Bool} {l : Lit} (h : TrueLit v l) : ¬ TrueLit v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLit, Lit.flip]

theorem scanK_sound {v : Nat → Bool} {blocked : Nat} (hb : Dead v blocked)
    (ks : List Nat) (acc : Nat) {k : Nat} (hk : k ∈ ks) (ht : TrueLit v (keyToLit k)) :
    scanK blocked ks acc ≠ 0 ∧ (∀ u, scanK blocked ks acc = u + 2 → u = k ∨ acc = u + 2) := by
  have hnb : blocked.testBit k = false :=
    Bool.eq_false_iff.mpr fun h => hb (keyToLit k) (by rwa [key_keyToLit]) ht
  induction ks generalizing acc with
  | nil => cases hk
  | cons x xs ih =>
    simp only [scanK]
    rcases List.mem_cons.mp hk with rfl | hmem
    · rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ha : acc = 0
      · rw [if_pos ha]
        have go : ∀ ys, scanK blocked ys (k + 2) ≠ 0 ∧ ∀ u, scanK blocked ys (k + 2) = u + 2 → u = k := by
          intro ys; induction ys with
          | nil => simp [scanK]
          | cons y ys' ihy =>
            simp only [scanK]
            split
            · exact ihy
            · simp
        exact ⟨(go xs).1, fun u hu => Or.inl ((go xs).2 u hu)⟩
      · rw [if_neg ha]; simp
    · split
      · exact ih acc hmem
      · by_cases ha : acc = 0
        · rw [if_pos ha]
          have hnone : ∀ ys, k ∈ ys → ∀ a, a ≠ 0 → scanK blocked ys a = 1 := by
            intro ys hky a ha0; induction ys with
            | nil => cases hky
            | cons y ys' ihy =>
              simp only [scanK]
              rcases List.mem_cons.mp hky with rfl | hky'
              · rw [hnb]; simp [ha0]
              · split
                · exact ihy hky'
                · simp
          rw [hnone xs hmem (x + 2) (by omega)]
          simp
        · rw [if_neg ha]; simp

abbrev KClause := List Nat

def SatK (v : Nat → Bool) (c : KClause) : Prop := ∃ k ∈ c, TrueLit v (keyToLit k)

theorem satK_of_satClause {v : Nat → Bool} {c : Clause} (h : SatClause v c) :
    SatK v (c.map Lit.key) := by
  obtain ⟨l, hl, ht⟩ := h
  exact ⟨l.key, List.mem_map.mpr ⟨l, hl, rfl⟩, by rwa [keyToLit_key]⟩

def kfallback : KClause := [1, 0]

theorem kfallback_sat (v : Nat → Bool) : SatK v kfallback := by
  cases h : v 0 with
  | false => exact ⟨0, by decide, h⟩
  | true => exact ⟨1, by decide, h⟩

inductive Trie where
  | empty
  | node (c : KClause) (t0 t1 t2 t3 : Trie)

def Trie.get : Trie → Nat → KClause
  | .empty, _ => kfallback
  | .node c t0 t1 t2 t3, i =>
    if i = 0 then c
    else
      let j := i - 1
      match j % 4 with
      | 0 => t0.get (j / 4)
      | 1 => t1.get (j / 4)
      | 2 => t2.get (j / 4)
      | _ => t3.get (j / 4)

def Trie.put : Nat → Trie → Nat → KClause → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,t0,t1,t2,t3) := match db with
      | .empty => (kfallback,.empty,.empty,.empty,.empty)
      | .node old t0 t1 t2 t3 => (old,t0,t1,t2,t3)
    if i = 0 then .node c t0 t1 t2 t3
    else
      let j := i - 1
      match j % 4 with
      | 0 => .node old (t0.put fuel (j / 4) c) t1 t2 t3
      | 1 => .node old t0 (t1.put fuel (j / 4) c) t2 t3
      | 2 => .node old t0 t1 (t2.put fuel (j / 4) c) t3
      | _ => .node old t0 t1 t2 (t3.put fuel (j / 4) c)

def Trie.Sound (v : Nat → Bool) : Trie → Prop
  | .empty => True
  | .node c t0 t1 t2 t3 => SatK v c ∧ t0.Sound v ∧ t1.Sound v ∧ t2.Sound v ∧ t3.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    SatK v (db.get i) := by
  induction db generalizing i with
  | empty => exact kfallback_sat v
  | node c t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    obtain ⟨hc,h0,h1,h2,h3⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact hc
    · split
      · exact ih0 h0 _
      · exact ih1 h1 _
      · exact ih2 h2 _
      · exact ih3 h3 _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : KClause) (hc : SatK v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨hc,trivial,trivial,trivial,trivial⟩
    · split
      · exact ⟨kfallback_sat v,ih .empty trivial _,trivial,trivial,trivial⟩
      · exact ⟨kfallback_sat v,trivial,ih .empty trivial _,trivial,trivial⟩
      · exact ⟨kfallback_sat v,trivial,trivial,ih .empty trivial _,trivial⟩
      · exact ⟨kfallback_sat v,trivial,trivial,trivial,ih .empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
    · split
      · exact ⟨h.1,ih _ h.2.1 _,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,ih _ h.2.2.1 _,h.2.2.2.1,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,h.2.2.1,ih _ h.2.2.2.1 _,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih _ h.2.2.2.2 _⟩

def initialK (db : Trie) (i : Nat) : List KClause → Trie
  | [] => db
  | c::cs => initialK (db.put 7 i c) (i+1) cs

theorem initialK_sound (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List KClause)
    (hd : db.Sound v) (hc : ∀ c ∈ cs, SatK v c) :
    (initialK db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def blockK (b k : Nat) : Nat := b ||| (1 <<< k)

theorem blockK_sound {v : Nat → Bool} {b k : Nat} (hb : Dead v b) (hk : ¬ TrueLit v (keyToLit k)) :
    Dead v (blockK b k) := by
  have heq : blockK b k = block b (keyToLit k) := by simp [blockK, block, key_keyToLit]
  rw [heq]; exact block_sound hb hk

def blockedOfK (c : KClause) : Nat := c.foldl blockK 0

theorem foldl_blockK_sound (v : Nat → Bool) (c : KClause) (b : Nat) (hb : Dead v b)
    (hc : ∀ k ∈ c, ¬ TrueLit v (keyToLit k)) : Dead v (c.foldl blockK b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons k c ih =>
    exact ih _ (blockK_sound hb (hc k (by simp))) (fun x hx => hc x (by simp [hx]))

def rupGoK (db : Trie) (blocked : Nat) : List Nat → Bool
  | [] => false
  | h :: rest =>
    match scanK blocked (db.get h) 0 with
    | 0 => true
    | 1 => false
    | u + 2 => rupGoK db (blockK blocked (flipKey u)) rest

theorem rupGoK_sound (v : Nat → Bool) (db : Trie) (hd : db.Sound v) (hints : List Nat) (blocked : Nat)
    (hb : Dead v blocked) (h : rupGoK db blocked hints = true) : False := by
  induction hints generalizing blocked with
  | nil => simp [rupGoK] at h
  | cons idx rest ih =>
    obtain ⟨k, hk, ht⟩ := db.get_sound v hd idx
    obtain ⟨hne, hunit⟩ := scanK_sound hb (db.get idx) 0 hk ht
    simp only [rupGoK] at h
    cases he : scanK blocked (db.get idx) 0 with
    | zero => exact hne he
    | succ n =>
      cases n with
      | zero => rw [he] at h; simp at h
      | succ u =>
        rw [he] at h
        have huk : u = k := (hunit u he).resolve_right (by omega)
        have hfl : ¬ TrueLit v (keyToLit (flipKey u)) := by
          have : keyToLit (flipKey u) = (keyToLit u).flip := by
            rw [← key_keyToLit u, ← key_flip, keyToLit_key, key_keyToLit]
          rw [this, huk]; exact dead_flip ht
        exact ih (blockK blocked (flipKey u)) (blockK_sound hb hfl) h

def decKLits : Nat → Nat → KClause × Nat
  | 0, n => ([], n)
  | f+1, n =>
    let k := n % 512
    if k == 0 then ([], n / 512)
    else let r := decKLits f (n / 512); (k :: r.1, r.2)

def decKHints : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | f+1, n => (n % 2048) :: decKHints f (n / 2048)

def decKStep (n : Nat) : KClause × List Nat :=
  let (c, m) := decKLits 20 n
  (c, decKHints 68 m)

def replayK (u : Nat) (db : Trie) (i : Nat) : List Nat → Bool
  | [] => false
  | s :: rest =>
    let (c, hints) := decKStep s
    if rupGoK db (u ||| blockedOfK c) hints then
      if c.isEmpty then true else replayK u (db.put 7 i c) (i+1) rest
    else false

theorem replayK_sound (v : Nat → Bool) (u : Nat) (hu : Dead v u) (db : Trie) (i : Nat)
    (steps : List Nat) (hd : db.Sound v) (h : replayK u db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replayK] at h
  | cons next rest ih =>
    simp only [replayK] at h
    rcases hd_eq : decKStep next with ⟨c, hints⟩
    rw [hd_eq] at h
    dsimp only at h
    split at h
    next hr =>
      have hc : SatK v c := by
        by_contra hn
        exact rupGoK_sound v db hd hints (u ||| blockedOfK c)
          (dead_lor hu (foldl_blockK_sound v c 0 (fun l hl => by simp at hl) fun k hk ht => hn ⟨k, hk, ht⟩)) hr
      cases c with
      | nil => simp [SatK] at hc
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_sound v _ hd _ _ hc) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev Row (n : ℕ) := Fin n → ℤ

def dot {n : ℕ} (r x : Row n) : ℤ := ∑ i, r i * x i

def linComb {n : ℕ} (rows : ℕ → Row n) : List (ℕ × ℤ) → Row n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * rows i j + linComb rows rest j

theorem linComb_zero {n : ℕ} (rows : ℕ → Row n) (terms : List (ℕ × ℤ)) (x : Row n)
    (ht : ∀ t ∈ terms, dot (rows t.1) x = 0) : dot (linComb rows terms) x = 0 := by
  induction terms with
  | nil => simp [dot, linComb]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : dot (rows i) x = 0 := ht (i,c) (by simp)
    have htail : dot (linComb rows terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [dot,linComb,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure Conflict where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def valid {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ linComb rows w.terms j) ∧ ∃ j : Fin n, 0 < linComb rows w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, linComb rows w.terms j = w.scale * rows w.target j

instance {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (valid rows core w) := by unfold valid; infer_instance

theorem valid_conflict {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict)
    (x : Row n) (hx : ∀ j, 0 < x j) (h : valid rows core w)
    (hc : ∀ l ∈ core, decide (dot (rows l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := linComb_zero rows w.terms x (fun t ht => by
    simpa using hc (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < dot (linComb rows w.terms) x := by
      unfold dot
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,hs,he⟩ := hcert
    have hrow : linComb rows w.terms = fun j => w.scale * rows w.target j := funext he
    rw [hrow] at hz
    simp only [dot,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hn : dot (rows w.target) x ≠ 0 := by simpa using hc (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def certifyRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ)
    (row : Clause × Conflict) : Prop :=
  valid rows row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) :
    Decidable (certifyRow rows limit row) := by unfold certifyRow; infer_instance

def assignment {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dot (rows i) x = 0) else external i

theorem certifiedClause {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : Clause × Conflict)
    (hrow : certifyRow rows limit row) :
    SatClause (assignment rows limit x external) (row.1.map Lit.flip) := by
  classical
  by_contra hn
  refine valid_conflict rows row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ TrueLit (assignment rows limit x external) (Lit.flip l) := fun h =>
    hn ⟨Lit.flip l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : assignment rows limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [TrueLit,Lit.flip] using nh
  simpa [assignment, hrow.2 l hl] using he
end FreimanLevCertified

/-!
Bridge from a normalized finset to explicit index pairs (for the Freiman–Lev base certificate).
Self-contained; the restricted sumset is the site's definition, copied verbatim.
Indices are natural numbers; `a` is strictly increasing on `[0, k)`.
-/

namespace OMA.FLBridge

open Finset

/-- The site's restricted sumset (same as `OMA.S_arxiv_2402_01471.restrictedSumset`). -/
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- Index pairs `i < j < k`. -/
def idxPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)

/-- Sums over index pairs. -/
def pairSums (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (idxPairs k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma inj_lt {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h

/-- (2) All pairs `i < j` cover the restricted sumset of the image. -/
theorem pairs_cover : restrictedSumset ((range k).image a) = pairSums a k := by
  ext s
  simp only [restrictedSumset, pairSums, idxPairs, Finset.product_eq_sprod, mem_image, mem_filter,
    Finset.mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, ⟨⟨hi, hj⟩, h⟩, rfl⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨j, i, ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    refine ⟨a i, a j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
    intro h
    exact absurd (inj_lt ha hi hj h) (ne_of_lt hij)

/-- (3) Equal sums of two different pairs force strict nesting. -/
theorem nesting {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hj hy hc; omega
    · subst hc; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [inj_lt ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hy hj hc; omega
    · subst hc; omega

end

/-- The endpoint pairs `(0,j)` for `j = 1..k-1`, then `(i,k-1)` for `i = 1..k-2`. -/
def endpointPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))

/-- Their sums, in list order. -/
def endpointSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (endpointPairs k).map (fun p => a p.1 + a p.2)

lemma endpointPairs_length (k : ℕ) (hk : 2 ≤ k) : (endpointPairs k).length = 2 * k - 3 := by
  simp [endpointPairs]; omega

lemma endpointSums_length (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (endpointSums a k).length = 2 * k - 3 := by
  simp [endpointSums, endpointPairs_length k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- (1) The endpoint sums are strictly increasing along the list. -/
theorem endpointSums_sorted : (endpointSums a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [endpointSums, endpointPairs, List.map_append, List.map_map]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 1) 1 (by norm_num))
    intro j j' hj hj' hlt
    simp only [List.mem_range'] at hj hj'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 2) 1 (by norm_num))
    intro i i' hi hi' hlt
    simp only [List.mem_range'] at hi hi'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · intro s hs t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at hs ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := ht
    -- a 0 + a j ≤ a 0 + a (k-1) < a i + a (k-1)
    have h1 : a j ≤ a (k - 1) := by
      rcases Nat.lt_or_ge j (k - 1) with h | h
      · exact le_of_lt (mono (by omega) (by omega) h)
      · have : j = k - 1 := by omega
        rw [this]
    have h2 : a 0 < a i := mono (by omega) (by omega) (by omega)
    omega

/-- (1') Hence the `2k-3` endpoint sums are distinct. -/
theorem endpointSums_nodup : (endpointSums a k).Nodup :=
  (endpointSums_sorted ha).imp ne_of_lt

/-- Every endpoint pair is an index pair `i < j < k`. -/
lemma endpointPairs_sub (hk : 2 ≤ k) : ∀ p ∈ endpointPairs k, p ∈ idxPairs k := by
  intro p hp
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'] at hp
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range]
  rcases hp with ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> simp <;> omega

/-- Consequence: the restricted sumset has at least `2k-3` elements. -/
theorem card_ge_two_mul_sub_three (hk : 2 ≤ k) :
    2 * k - 3 ≤ (restrictedSumset ((range k).image a)).card := by
  rw [pairs_cover ha]
  have hsub : (endpointSums a k).toFinset ⊆ pairSums a k := by
    intro s hs
    rw [List.mem_toFinset] at hs
    simp only [endpointSums, List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact mem_image_of_mem _ (endpointPairs_sub ha hk p hp)
  calc 2 * k - 3 = (endpointSums a k).toFinset.card := by
        rw [List.toFinset_card_of_nodup (endpointSums_nodup ha), endpointSums_length a k hk]
    _ ≤ _ := card_le_card hsub

end

/-! ## Transport from the site's finset -/

/-- The sorted enumeration of a finset, as a function `ℕ → ℕ` (junk value 0 off range). -/
noncomputable def sortedFn (A : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma sortedFn_strictMonoOn (A : Finset ℕ) : StrictMonoOn (sortedFn A) (Set.Iio A.card) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [sortedFn, hi, hj, dif_pos]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

lemma image_sortedFn (A : Finset ℕ) : (range A.card).image (sortedFn A) = A := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [sortedFn, hi, dif_pos]
    exact A.orderEmbOfFin_mem rfl _
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [sortedFn, hi]⟩

/-- Normalization: `0 ∈ A` makes the first entry `0`. -/
lemma sortedFn_zero (A : Finset ℕ) (h0 : 0 ∈ A) (hk : 0 < A.card) : sortedFn A 0 = 0 := by
  simp only [sortedFn, hk, dif_pos]
  have := A.orderEmbOfFin_zero rfl hk
  rw [show (⟨0, hk⟩ : Fin A.card) = ⟨0, hk⟩ from rfl] at *
  rw [this]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le A 0 h0)

/-- Normalization: `l ∈ A` with `A ⊆ [0,l]` makes the last entry `l`. -/
lemma sortedFn_last (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l)
    (hk : 0 < A.card) : sortedFn A (A.card - 1) = l := by
  have hlt : A.card - 1 < A.card := by omega
  simp only [sortedFn, hlt, dif_pos]
  have := A.orderEmbOfFin_last rfl hk
  rw [this]
  exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' A l hl)

/-- The bridge: the site's restricted sumset of `A` is the pair-sum set of its sorted
enumeration, and its size is at least `2|A| - 3`. -/
theorem site_bridge (A : Finset ℕ) :
    restrictedSumset A = pairSums (sortedFn A) A.card := by
  conv_lhs => rw [← image_sortedFn A]
  exact pairs_cover (sortedFn_strictMonoOn A)

theorem site_card_ge (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  have := card_ge_two_mul_sub_three (sortedFn_strictMonoOn A) hk
  rwa [image_sortedFn] at this

/-- gcd transport: the gcd of the sorted entries is the gcd of `A`. -/
lemma sortedFn_gcd (A : Finset ℕ) : ((range A.card).image (sortedFn A)).gcd id = A.gcd id := by
  rw [image_sortedFn]

/-- Every sorted entry lies in `A`, hence in `[0, l]` when `A ⊆ [0, l]`. -/
lemma sortedFn_mem (A : Finset ℕ) {i : ℕ} (hi : i < A.card) : sortedFn A i ∈ A := by
  simp only [sortedFn, hi, dif_pos]
  exact A.orderEmbOfFin_mem rfl _

lemma sortedFn_le (A : Finset ℕ) (l : ℕ) (hle : ∀ x ∈ A, x ≤ l) {i : ℕ} (hi : i < A.card) :
    sortedFn A i ≤ l :=
  hle _ (sortedFn_mem A hi)

/-! ## Ordered slots, fresh flags, novelty budget, nested witnesses -/

/-- Interior pairs `(i,j)` with `1 ≤ i < j ≤ k-2`, in lexicographic order. -/
def interiorPairsOrdered (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))

/-- All slots: the endpoint pairs, then the interior pairs. -/
def orderedSlots (k : ℕ) : List (ℕ × ℕ) := endpointPairs k ++ interiorPairsOrdered k

lemma mem_endpointPairs {k : ℕ} {p : ℕ × ℕ} :
    p ∈ endpointPairs k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma mem_interiorPairsOrdered {k : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairsOrdered k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [interiorPairsOrdered, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩

/-- The slots cover exactly the index pairs `i < j < k` (for `k ≥ 2`). -/
theorem mem_orderedSlots {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ orderedSlots k ↔ p ∈ idxPairs k := by
  obtain ⟨x, y⟩ := p
  simp only [orderedSlots, List.mem_append, mem_endpointPairs, mem_interiorPairsOrdered, idxPairs,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma endpointPairs_nodup (k : ℕ) : (endpointPairs k).Nodup := by
  rw [endpointPairs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · intro p hp q hq
    simp only [List.mem_map, List.mem_range'_1] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := hq
    intro h; simp only [Prod.mk.injEq] at h; omega

lemma interiorPairsOrdered_nodup (k : ℕ) : (interiorPairsOrdered k).Nodup := by
  rw [interiorPairsOrdered, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 3) 1 (by norm_num))
  intro i i' _ _ hlt
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  omega

/-- The slots are pairwise distinct (so they are an exact enumeration of `idxPairs k`). -/
theorem orderedSlots_nodup (k : ℕ) : (orderedSlots k).Nodup := by
  rw [orderedSlots, List.nodup_append]
  refine ⟨endpointPairs_nodup k, interiorPairsOrdered_nodup k, ?_⟩
  intro p hp q hq hpq
  subst hpq
  rw [mem_endpointPairs] at hp
  rw [mem_interiorPairsOrdered] at hq
  omega

/-- Fresh flags: one per element of `rest`, true iff it is not among the earlier values. -/
def fresh (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: fresh (x :: prior) rest

theorem novel_card (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (fresh prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [fresh]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [fresh, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [fresh, h, Finset.card_insert_of_notMem hi]
      omega

lemma fresh_length (prior rest : List ℕ) : (fresh prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [fresh, ih]

/-- A false flag at position `t` means the value already occurred earlier. -/
theorem fresh_false_mem (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (fresh prior rest)[t]'(by rw [fresh_length]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [fresh, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [fresh] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto

/-- Sums of the interior slots, and their fresh flags relative to all earlier slots. -/
def interiorSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (interiorPairsOrdered k).map (fun p => a p.1 + a p.2)

def freshFlags (a : ℕ → ℕ) (k : ℕ) : List Bool := fresh (endpointSums a k) (interiorSums a k)

lemma freshFlags_length (a : ℕ → ℕ) (k : ℕ) :
    (freshFlags a k).length = (interiorPairsOrdered k).length := by
  simp [freshFlags, fresh_length, interiorSums]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- Novelty budget: if `|R| < 3k-7` then at most `k-5` interior slots are fresh. -/
theorem fresh_budget (hk : 5 ≤ k)
    (hsmall : (restrictedSumset ((range k).image a)).card < 3 * k - 7) :
    (freshFlags a k).count true ≤ k - 5 := by
  have hsub : (endpointSums a k ++ interiorSums a k).toFinset ⊆
      restrictedSumset ((range k).image a) := by
    rw [pairs_cover ha]
    intro s hs
    rw [List.mem_toFinset, List.mem_append] at hs
    have key : ∀ p ∈ orderedSlots k, a p.1 + a p.2 ∈ pairSums a k := fun p hp =>
      mem_image_of_mem _ ((mem_orderedSlots (by omega)).mp hp)
    rcases hs with hs | hs
    · simp only [endpointSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_left _ hp)
    · simp only [interiorSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_right _ hp)
  have hc := card_le_card hsub
  rw [novel_card, List.toFinset_card_of_nodup (endpointSums_nodup ha),
    endpointSums_length a k (by omega)] at hc
  unfold freshFlags
  omega

/-- A false flag exposes an earlier slot with the same sum, strictly nested with the current one. -/
theorem false_flag_witness (t : ℕ) (ht : t < (interiorPairsOrdered k).length)
    (hf : (freshFlags a k)[t]'(by rw [freshFlags_length]; exact ht) = false) :
    ∃ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t,
      a q.1 + a q.2 = a (interiorPairsOrdered k)[t].1 + a (interiorPairsOrdered k)[t].2 ∧
      (((interiorPairsOrdered k)[t].1 < q.1 ∧ q.2 < (interiorPairsOrdered k)[t].2) ∨
       (q.1 < (interiorPairsOrdered k)[t].1 ∧ (interiorPairsOrdered k)[t].2 < q.2)) := by
  set P := interiorPairsOrdered k with hP
  set p := P[t] with hp
  have htl : t < (interiorSums a k).length := by simpa [interiorSums] using ht
  have hmem := fresh_false_mem (endpointSums a k) (interiorSums a k) t htl hf
  have hval : (interiorSums a k)[t] = a p.1 + a p.2 := by simp [interiorSums, hp, hP]
  rw [hval] at hmem
  -- locate an earlier slot q with the same sum
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ endpointPairs k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [endpointSums, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [interiorSums, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := mem_interiorPairsOrdered.mp hpP
  -- q is a genuine index pair distinct from p
  have hqslot : q ∈ orderedSlots k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (mem_orderedSlots (k := k) (by omega)).mp hqslot
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := mem_endpointPairs.mp h; omega
    · -- p = P[t] cannot occur in P.take t, by nodup
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (interiorPairsOrdered_nodup k).getElem_inj_iff.mp hiq
      omega
  rcases nesting ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end

/-- Base case `k ≤ 4`: the elementary bound already gives `3k-7`. -/
theorem base_le_four (A : Finset ℕ) (hk : A.card ≤ 4) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · omega
  · have := site_card_ge A h; omega

/-! ## Pigeonhole on flags, and gap coordinates -/

/-- The number of `true` entries equals the number of in-range positions holding `true`. -/
lemma count_true_eq_card (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]

/-- (1) Pigeonhole: with at most `b` true flags, any `b+1` in-range positions contain a false one. -/
theorem exists_false_of_count_le (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < flags.length) (hcard : S.card = b + 1) :
    ∃ t ∈ S, ∃ h : t < flags.length, flags[t] = false := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (range flags.length).filter (fun t => flags.getD t false = true) := by
    intro t ht
    have hlt := hS t ht
    rw [mem_filter, mem_range]
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    have := hcon t ht hlt
    cases h : flags[t] <;> simp_all
  have := card_le_card hsub
  rw [← count_true_eq_card] at this
  omega

/-- (2) Gaps `G j = a (j+1) - a j`, taken in `ℤ`. -/
def gap (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j

/-- With `a 0 = 0`, each entry is the sum of the gaps below it. -/
theorem entry_eq_sum_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, gap a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, gap]; ring

/-- Any linear form in the entries is the corresponding form in the gaps, with tail-sum
coefficients: `Σ_{i<k} c i * a i = Σ_{j<k} (Σ_{j<i<k} c i) * G j`. -/
theorem linear_form_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * gap a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      entry_eq_sum_gaps a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring

/-- Gaps are positive below the top index. -/
lemma gap_pos {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < gap a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold gap; omega

/-- A collision `a i + a j = a x + a y` (all indices below `k`) is a vanishing gap row:
the tail sums of the coefficient vector `e_i + e_j - e_x - e_y` pair to zero with the gaps. -/
theorem collision_gap_row (a : ℕ → ℕ) (h0 : a 0 = 0) {k i j x y : ℕ}
    (hi : i < k) (hj : j < k) (hx : x < k) (hy : y < k) (hsum : a i + a j = a x + a y) :
    ∑ m ∈ range k, (∑ n ∈ Ico (m + 1) k,
      ((if n = i then 1 else 0) + (if n = j then 1 else 0) -
        (if n = x then 1 else 0) - (if n = y then 1 else 0) : ℤ)) * gap a m = 0 := by
  rw [← linear_form_gaps a h0]
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_range, hi, hj, hx, hy, if_true]
  have : ((a i + a j : ℕ) : ℤ) = ((a x + a y : ℕ) : ℤ) := by rw [hsum]
  push_cast at this
  linarith

end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)

abbrev Raw := List (ℕ × ℤ)

def coeff : Raw → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + coeff rest j

def evalRaw (a : ℕ → ℕ) : Raw → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + evalRaw a rest

def gapRow (k : ℕ) (raw : Raw) : Row (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, coeff raw i

theorem evalRaw_eq (a : ℕ → ℕ) (k : ℕ) (raw : Raw)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, coeff raw i * (a i : ℤ)) = evalRaw a raw := by
  induction raw with
  | nil => simp [coeff,evalRaw]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [coeff, evalRaw, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem dot_gapRow (k : ℕ) (hk : 0 < k) (raw : Raw) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    dot (gapRow k raw) (fun i => gap a i) = evalRaw a raw := by
  rw [← evalRaw_eq a k raw h, linear_form_gaps a h0 (coeff raw) k]
  unfold dot gapRow
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatch where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def MatchOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, gapRow k raw j = m.scale * rows m.index j

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) :
    Decidable (MatchOK rows limit raw m) := by unfold MatchOK; infer_instance

theorem atom_iff {k : ℕ} (hk : 0 < k) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : Raw)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatch) (hm : MatchOK rows limit raw m) :
    assignment rows limit (fun j => gap a j) flags m.index = true ↔ evalRaw a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← dot_gapRow k hk raw a h0 hraw, show gapRow k raw = _ by exact funext he]
  simp only [assignment, if_pos hi, decide_eq_true_eq, dot, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def rawCollision (p q : ℕ × ℕ) : Raw := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def flagAssign (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (freshFlags a k)[i-(limit+1)]?.getD false

theorem assignedFlag {k : ℕ} (a : ℕ → ℕ) (rows : ℕ → Row (k-1)) (limit t : ℕ)
    (ht : t < (freshFlags a k).length) :
    assignment rows limit (fun j => gap a j) (flagAssign a k limit) (limit+1+t) =
      (freshFlags a k)[t] := by
  simp [assignment, flagAssign, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def nested (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (nested p q) := by unfold nested; infer_instance

def Slot (k t : ℕ) : ℕ × ℕ := (interiorPairsOrdered k)[t]?.getD (0,0)

def FreshOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) : Prop :=
  t < (interiorPairsOrdered k).length ∧
    ∀ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t, nested (Slot k t) q →
      ∃ m ∈ matchesList, MatchOK rows limit (rawCollision (Slot k t) q) m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (FreshOK rows limit t matchesList) := by unfold FreshOK; infer_instance

def freshClause (limit t : ℕ) (matchesList : List AtomMatch) : Clause :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem freshClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (rows : ℕ → Row (k-1)) (limit t : ℕ) (ms : List AtomMatch)
    (h : FreshOK rows limit t ms) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (freshClause limit t ms) := by
  have ht : t < (freshFlags a k).length := by simpa only [freshFlags_length] using h.1
  cases hf : (freshFlags a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [freshClause], (assignedFlag a rows limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := false_flag_witness ha t h.1 hf
    have hp : Slot k t = (interiorPairsOrdered k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [nested,hp] using hn)
    have hpb : (Slot k t).2 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hpa : (Slot k t).1 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ orderedSlots k := by
      unfold orderedSlots; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (mem_orderedSlots (by omega)).mp hq'
    simp only [idxPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have hr : ∀ z ∈ rawCollision (Slot k t) q, z.1 < k := by
      intro z hz
      simp [rawCollision] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (atom_iff (by omega) rows limit a h0 _ _ hr m hm').mpr
    simp [evalRaw,rawCollision,hp]
    omega

def capacityClause (limit : ℕ) (ts : List ℕ) : Clause :=
  ts.map fun t => (limit+1+t,false)

theorem capacityClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (freshFlags a k).count true ≤ k-5) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (freshFlags a k).length)
    (hc : ts.length = k-4) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (capacityClause limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,hc]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := exists_false_of_count_le (freshFlags a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (assignedFlag a rows limit t hlt).trans hff⟩


def PatternOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, MatchOK rows limit raw m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Decidable (PatternOK rows limit pattern ms) := by
  unfold PatternOK
  infer_instance

def excludeClause (ms : List AtomMatch) : Clause := ms.map fun m => (m.index,false)

theorem excludeClause_sat {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (rows : ℕ → Row (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List Raw) (ms : List AtomMatch) (hs : PatternOK rows limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, evalRaw a raw = 0) :
    SatClause (assignment rows limit (fun j => gap a j) flags) (excludeClause ms) := by
  classical
  by_contra h
  apply hNot
  intro raw hr
  obtain ⟨hi,m,hm,hm'⟩ := hs raw hr
  have hmB : assignment rows limit (fun j => gap a j) flags m.index = true := by
    cases he : assignment rows limit (fun j => gap a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (atom_iff hk rows limit a h0 flags raw hi m hm').mp hmB

def rayCoord (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def rayPattern (k : ℕ) (v : List ℕ) : List Raw :=
  (List.range' 2 (k-2)).map fun i => [(i,rayCoord v 1),(1,-(rayCoord v i : ℤ))]

theorem scaled_gcd {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def SmallRay (k : ℕ) (v : List ℕ) : Prop :=
  rayCoord v 0 = 0 ∧ 0 < rayCoord v 1 ∧ (range k).gcd (rayCoord v) = 1 ∧
    rayCoord v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (SmallRay k v) := by unfold SmallRay; infer_instance

theorem no_smallRay {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : SmallRay k v) :
    ¬ ∀ raw ∈ rayPattern k v, evalRaw a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, rayCoord v 1 * a i = a 1 * rayCoord v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have hr : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,hr,rfl⟩)
      simp only [evalRaw,neg_mul,add_zero] at HH
      have hh : (rayCoord v 1 : ℤ) * a i = (a 1 : ℤ) * rayCoord v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := scaled_gcd (range k) a (rayCoord v) (rayCoord v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def sevenPattern : List Raw :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def SevenShape (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem no_seven_pattern (a : ℕ → ℕ) (h : ¬ SevenShape a) :
    ¬ ∀ raw ∈ sevenPattern, evalRaw a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [evalRaw] at h1 h2 h3 h4
  apply h
  unfold SevenShape
  omega


inductive Source where
  | fresh (t : ℕ) (ms : List AtomMatch)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatch)
  | seven (ms : List AtomMatch)
deriving DecidableEq

def Source.clause (limit : ℕ) : Source → Clause
  | .fresh t ms => freshClause limit t ms
  | .capacity ts => capacityClause limit ts
  | .ray _ ms => excludeClause ms
  | .seven ms => excludeClause ms

def Source.good {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) : Source → Prop
  | .fresh t ms => FreshOK rows limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (interiorPairsOrdered k).length) ∧ ts.length = k-4
  | .ray v ms => SmallRay k v ∧ PatternOK rows limit (rayPattern k v) ms
  | .seven ms => k = 7 ∧ PatternOK rows limit sevenPattern ms

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good rows limit) := by cases s <;> unfold Source.good <;> infer_instance

theorem Source.sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (restrictedSumset ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ SevenShape a) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (s : Source) (hs : s.good rows limit) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit)) (s.clause limit) := by
  cases s with
  | fresh t ms => exact freshClause_sat hk a ha h0 rows limit t ms hs
  | capacity ts =>
    obtain ⟨hn,ht,hc⟩ := hs
    exact capacityClause_sat hk a (fresh_budget ha hk hsmall) rows limit ts hn
      (by simpa only [freshFlags_length] using ht) hc
  | ray v ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_smallRay hk a h0 hg hlarge v hs.1)
  | seven ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_seven_pattern a (hseven hs.1))

end FreimanLevBaseClause

namespace FLTrial
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)

structure Vec7 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ

def Vec7.zero : Vec7 := ⟨0,0,0,0,0,0,0⟩

def Vec7.get (v : Vec7) (j : Fin 7) : ℤ :=
  match j.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | _ => v.v6

def Vec7.addMul (c : ℤ) (r a : Vec7) : Vec7 :=
  ⟨c * r.v0 + a.v0, c * r.v1 + a.v1, c * r.v2 + a.v2, c * r.v3 + a.v3,
   c * r.v4 + a.v4, c * r.v5 + a.v5, c * r.v6 + a.v6⟩

def decRow (w : ℕ) : Vec7 :=
  ⟨((w % 16 : ℕ) : ℤ) - 4, (((w / 16) % 16 : ℕ) : ℤ) - 4,
   (((w / 256) % 16 : ℕ) : ℤ) - 4, (((w / 4096) % 16 : ℕ) : ℤ) - 4,
   (((w / 65536) % 16 : ℕ) : ℤ) - 4, (((w / 1048576) % 16 : ℕ) : ℤ) - 4,
   (((w / 16777216) % 16 : ℕ) : ℤ) - 4⟩

inductive RTree where
  | empty
  | node (v : Vec7) (l r : RTree)

def RTree.get : RTree → ℕ → Vec7
  | .empty, _ => Vec7.zero
  | .node v l r, i => if i = 0 then v else if i % 2 = 1 then l.get (i / 2) else r.get ((i - 1) / 2)

def RTree.put : ℕ → RTree → ℕ → Vec7 → RTree
  | 0, t, _, _ => t
  | f + 1, t, i, v =>
    let (o, l, r) := match t with | .empty => (Vec7.zero, .empty, .empty) | .node o l r => (o, l, r)
    if i = 0 then .node v l r
    else if i % 2 = 1 then .node o (l.put f (i / 2) v) r
    else .node o l (r.put f ((i - 1) / 2) v)

def buildRTree : RTree → ℕ → List ℕ → RTree
  | t, _, [] => t
  | t, i, w :: ws => buildRTree (t.put 8 i (decRow w)) (i + 1) ws

noncomputable def rowTable : List ℕ := [0x4444345,0x4443345,0x4433345,0x4333345,0x3333345,0x4443445,0x4433445,0x4333445,0x3333445,0x4434445,0x4334445,0x3334445,0x4344445,0x3344445,0x3444445,0x4443455,0x4433455,0x4333455,0x3333455,0x5555434,0x4445434,0x4455434,0x4555434,0x4434455,0x4334455,0x3334455,0x5554434,0x4454434,0x4554434,0x4344455,0x3344455,0x5544434,0x4544434,0x3444455,0x5444434,0x4434555,0x4334555,0x3334555,0x5554334,0x5554344,0x4454334,0x4554334,0x4454344,0x4554344,0x4344555,0x3344555,0x5544334,0x5544344,0x4544334,0x4544344,0x3444555,0x5444334,0x5444344,0x4345555,0x3345555,0x5543334,0x5543344,0x5543444,0x4543334,0x4543344,0x4543444,0x3445555,0x5443334,0x5443344,0x5443444,0x3455555,0x5433334,0x5433344,0x5433444,0x5434444,0x4444435,0x4444336,0x4443337,0x4433338,0x4333339,0x333333a,0x333333b,0x433333a,0x4433339,0x4443338] ++ [0x4444337,0x4444436,0x4444425,0x4444335,0x4442227,0x4433336,0x4222229,0x3333337,0x333333c,0x433333b,0x443333a,0x4444338,0x4443339,0x4444437,0x222222b,0x4333337,0x4422229,0x4443336,0x4444227,0x4444415,0x4444116,0x4443335,0x4411118,0x4111119,0x3333336,0x333333d,0x433333c,0x4444438,0x4444339,0x444333a,0x443333b,0x3333338,0x422222b,0x4442229,0x4433337,0x4444427,0x111111b,0x4333336,0x4441118,0x4411119,0x4444416,0x4444405,0x4444225,0x4440007,0x4433335,0x4000009,0x2222227]
noncomputable def rowTree : RTree := buildRTree .empty 1 rowTable
noncomputable def rows (i : ℕ) : Row 7 := (rowTree.get i).get

noncomputable def linCombV : List (ℕ × ℤ) → Vec7
  | [] => Vec7.zero
  | (i, c) :: rest => Vec7.addMul c (rowTree.get i) (linCombV rest)

theorem linCombV_get (ts : List (ℕ × ℤ)) (j : Fin 7) :
    (linCombV ts).get j = linComb rows ts j := by
  induction ts with
  | nil => fin_cases j <;> rfl
  | cons t rest ih =>
    rcases t with ⟨i, c⟩
    fin_cases j <;> simp [linCombV, Vec7.addMul, Vec7.get, linComb, rows] at ih ⊢ <;> rw [ih]

def decTermInt (z : Int) : AtomMatch :=
  let a := z.natAbs
  let m : ℤ := (a / 128 + 1 : ℕ)
  ⟨a % 128, if 0 < z then m else -m⟩

def r (v : List ℕ) (ms : List Int) : Source := .ray v (ms.map decTermInt)
def f (t : ℕ) (ms : List Int) : Source := .fresh t (ms.map decTermInt)
def cap (w : ℕ) : Source := .capacity [w % 16, (w / 16) % 16, (w / 256) % 16, (w / 4096) % 16]

def decTermNat (u : ℕ) : ℕ × ℤ :=
  let a := u / 2
  let m : ℤ := (a / 128 + 1 : ℕ)
  (a % 128, if u % 2 = 1 then m else -m)

def decTerms : ℕ → ℕ → List (ℕ × ℤ)
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, w => decTermNat (w % 2048) :: decTerms fuel (w / 2048)

def decConf1 (w : ℕ) : Clause × Conflict :=
  let h := w % 512
  let tgt := h % 128
  let sc : ℤ := (h / 128 : ℕ)
  let ts := decTerms 6 (w / 512)
  let core := (if tgt = 0 then [] else [(tgt, false)]) ++ ts.map fun p => (p.1, true)
  (core, ⟨tgt, sc, ts⟩)

noncomputable def checkConf1 (w : ℕ) : Bool :=
  let h := w % 512
  let tgt := h % 128
  let sc : ℤ := (h / 128 : ℕ)
  let ts := decTerms 6 (w / 512)
  let v := linCombV ts
  ts.all (fun p => decide (p.1 ≤ 127)) &&
  if tgt = 0 then
    decide (0 ≤ v.v0 ∧ 0 ≤ v.v1 ∧ 0 ≤ v.v2 ∧ 0 ≤ v.v3 ∧ 0 ≤ v.v4 ∧ 0 ≤ v.v5 ∧ 0 ≤ v.v6) &&
    decide (0 < v.v0 ∨ 0 < v.v1 ∨ 0 < v.v2 ∨ 0 < v.v3 ∨ 0 < v.v4 ∨ 0 < v.v5 ∨ 0 < v.v6)
  else
    let r := rowTree.get tgt
    decide (tgt ≤ 127 ∧ 0 < h / 128) &&
    decide (v.v0 = sc * r.v0 ∧ v.v1 = sc * r.v1 ∧ v.v2 = sc * r.v2 ∧ v.v3 = sc * r.v3 ∧
            v.v4 = sc * r.v4 ∧ v.v5 = sc * r.v5 ∧ v.v6 = sc * r.v6)

theorem checkConf1_sound (w : ℕ) (hw : checkConf1 w = true) :
    certifyRow rows 127 (decConf1 w) := by
  simp only [checkConf1, decConf1, certifyRow, valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw ⊢
  obtain ⟨hle, hbody⟩ := hw
  by_cases ht0 : (w % 512) % 128 = 0
  · simp only [ht0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
    obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6⟩, hpos⟩ := hbody
    refine ⟨⟨fun t ht => by simp only [List.nil_append, List.mem_map]; exact ⟨t, ht, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro j; rw [← linCombV_get]; fin_cases j <;> assumption
    · rcases hpos with hp | hp | hp | hp | hp | hp | hp
      · exact ⟨0, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨1, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨2, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨3, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨4, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨5, by rw [← linCombV_get]; exact hp⟩
      · exact ⟨6, by rw [← linCombV_get]; exact hp⟩
    · intro l hl; simp only [List.nil_append, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl; exact hle p hp
  · simp only [ht0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
    obtain ⟨⟨htle, hsc0⟩, e0,e1,e2,e3,e4,e5,e6⟩ := hbody
    have hsc : ((w % 512 / 128 : ℕ) : ℤ) ≠ 0 := by omega
    refine ⟨⟨fun t ht => List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), List.mem_append_left _ (by simp), hsc, ?_⟩, ?_⟩
    · intro j; rw [← linCombV_get]; fin_cases j <;> simp only [Vec7.get, rows] <;> assumption
    · intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
      · simp only [List.mem_singleton] at hl1; subst hl1; exact htle
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl2; exact hle p hp

def gapRowFast : Raw → Vec7
  | [] => Vec7.zero
  | (i, c) :: rest =>
    let v := gapRowFast rest
    ⟨(if 0 < i ∧ i < 8 then c else 0) + v.v0,
     (if 1 < i ∧ i < 8 then c else 0) + v.v1,
     (if 2 < i ∧ i < 8 then c else 0) + v.v2,
     (if 3 < i ∧ i < 8 then c else 0) + v.v3,
     (if 4 < i ∧ i < 8 then c else 0) + v.v4,
     (if 5 < i ∧ i < 8 then c else 0) + v.v5,
     (if 6 < i ∧ i < 8 then c else 0) + v.v6⟩

theorem gapRowFast_get (raw : Raw) (j : Fin 7) :
    (gapRowFast raw).get j = gapRow 8 raw j := by
  induction raw with
  | nil => fin_cases j <;> simp [gapRowFast, Vec7.zero, Vec7.get, gapRow, coeff]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    have step : ∀ a : ℕ, (if a < i ∧ i < 8 then c else 0) = ∑ x ∈ Finset.Ico (a + 1) 8, if i = x then c else 0 := by
      intro a
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_Ico]
      have hiff : (a + 1 ≤ i ∧ i < 8) ↔ (a < i ∧ i < 8) := by omega
      simp only [hiff]
    fin_cases j <;> simp only [gapRowFast, Vec7.get, gapRow, coeff, Finset.sum_add_distrib] at ih ⊢ <;> (rw [ih, step])

noncomputable def matchOKFast (raw : Raw) (m : AtomMatch) : Bool :=
  let g := gapRowFast raw
  let r := rowTree.get m.index
  decide (m.index ≤ 127 ∧ m.scale ≠ 0 ∧
    g.v0 = m.scale * r.v0 ∧ g.v1 = m.scale * r.v1 ∧ g.v2 = m.scale * r.v2 ∧ g.v3 = m.scale * r.v3 ∧
    g.v4 = m.scale * r.v4 ∧ g.v5 = m.scale * r.v5 ∧ g.v6 = m.scale * r.v6)

theorem matchOKFast_sound (raw : Raw) (m : AtomMatch) (h : matchOKFast raw m = true) :
    MatchOK (k := 8) rows 127 raw m := by
  unfold matchOKFast at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, e0,e1,e2,e3,e4,e5,e6⟩ := h
  refine ⟨h1, h2, fun j => ?_⟩
  rw [← gapRowFast_get]; fin_cases j <;> simp only [Vec7.get, rows] <;> assumption

noncomputable def checkSourceFast : Source → Bool
  | .fresh t ms =>
    decide (t < 15) &&
    (endpointPairs 8 ++ (interiorPairsOrdered 8).take t).all fun q =>
      !decide (nested (Slot 8 t) q) || ms.any (matchOKFast (rawCollision (Slot 8 t) q))
  | .capacity ts =>
    decide (ts.Nodup ∧ (∀ t ∈ ts, t < 15) ∧ ts.length = 4)
  | .ray v ms =>
    decide (SmallRay 8 v) &&
    (rayPattern 8 v).all fun raw =>
      raw.all (fun z => decide (z.1 < 8)) && ms.any (matchOKFast raw)
  | .seven _ => false

theorem checkSourceFast_sound (s : Source) (h : checkSourceFast s = true) :
    Source.good (k := 8) rows 127 s := by
  cases s with
  | fresh t ms =>
    simp only [checkSourceFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at h
    refine ⟨h.1, fun q hq hn => ?_⟩
    rcases h.2 q hq with hno | ⟨m, hm, hm'⟩
    · exact (hno hn).elim
    · exact ⟨m, hm, matchOKFast_sound _ m hm'⟩
  | capacity ts =>
    simp only [checkSourceFast, decide_eq_true_eq] at h
    exact h
  | ray v ms =>
    simp only [checkSourceFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at h
    refine ⟨h.1, fun raw hraw => ?_⟩
    obtain ⟨h1, m, hm, hm'⟩ := h.2 raw hraw
    exact ⟨h1, m, hm, matchOKFast_sound raw m hm'⟩
  | seven ms => simp [checkSourceFast] at h

def decTermKeys : ℕ → ℕ → KClause
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, w => (2 * ((w % 2048) / 2 % 128)) :: decTermKeys f (w / 2048)

theorem decTermKeys_eq (f w : ℕ) :
    decTermKeys f w = (decTerms f w).map fun p => 2 * p.1 := by
  induction f generalizing w with
  | zero => rfl
  | succ f ih =>
    cases w with
    | zero => rfl
    | succ w' => simp only [decTermKeys, decTerms, decTermNat, List.map_cons, ih]

def decConfK (w : ℕ) : KClause :=
  let tgt := (w % 512) % 128
  (if tgt = 0 then [] else [2 * tgt + 1]) ++ decTermKeys 6 (w / 512)

theorem decConfK_eq (w : ℕ) :
    decConfK w = ((decConf1 w).1.map Lit.flip).map Lit.key := by
  simp only [decConfK, decConf1, decTermKeys_eq, List.map_append, List.map_map]
  congr 1
  split_ifs <;> simp [Lit.flip, Lit.key]

noncomputable def allSrcs : List Source := [r [0,1,2,4,5,6,7,8] [-71,-81,-80,-79,-78,-77],r [0,2,3,4,5,6,7,8] [-83,-212,-85,-214,-87,-216],r [0,1,2,4,5,6,7,9] [-71,-81,-80,-79,-78,-89],r [0,1,2,4,5,6,8,9] [-71,-81,-80,-79,-90,-89],r [0,1,2,5,6,7,8,9] [-71,-92,-93,-91,-90,-89],r [0,1,3,5,6,7,8,9] [-82,-92,-93,-91,-90,-89],r [0,2,3,4,5,7,8,9] [-83,-212,-85,-97,-224,-95],r [0,2,3,4,6,7,8,9] [-83,-212,-226,-97,-224,-95],r [0,3,4,5,6,7,8,9] [-100,-101,-358,-103,-104,-361],r [0,2,3,4,5,7,8,10] [-83,-212,-85,-97,-224,-240],r [0,3,4,5,6,7,8,10] [-100,-101,-358,-103,-104,-117],r [0,3,4,5,6,7,9,10] [-100,-101,-358,-103,-374,-117],r [0,4,5,6,7,8,9,10] [-122,-251,-124,-509,-126,-255],f 0 [1,2,3,4,5],f 1 [6,7,8,9],f 2 [10,11,12],f 3 [13,14],f 4 [15],f 5 [16,17,18,19,-20,-21,-22,-23],f 6 [24,25,26,-27,-28,-29],f 7 [30,31,-32,-33],f 8 [34,-35],f 9 [36,37,38,-39,-40,-41,-42,-43,-44],f 10 [45,46,-47,-48,-49,-50],f 11 [51,-52,-53],f 12 [54,55,-56,-57,-58,-59,-60,-61],f 13 [62,-63,-64,-65],f 14 [66,-67,-68,-69,-70],r [0,2,3,4,5,6,7,9] [-83,-212,-85,-214,-87,-95],r [0,2,3,4,5,6,8,9] [-83,-212,-85,-214,-224,-95],r [0,2,3,5,6,7,8,9] [-83,-99,-226,-97,-224,-95],r [0,2,4,5,6,7,8,9] [-199,-99,-226,-97,-224,-95],r [0,2,3,4,5,6,7,10] [-83,-212,-85,-214,-87,-240],r [0,2,3,4,5,6,8,10] [-83,-212,-85,-214,-224,-240],r [0,2,3,4,5,6,9,10] [-83,-212,-85,-214,-113,-240],r [0,2,4,5,6,7,8,10] [-199,-99,-226,-97,-224,-240],r [0,2,4,5,6,7,9,10] [-199,-99,-226,-97,-113,-240],r [0,2,5,6,7,8,9,10] [-116,-200,-114,-243,-113,-240],r [0,3,4,6,7,8,9,10] [-100,-340,-119,-120,-374,-117],r [0,3,5,6,7,8,9,10] [-121,-340,-119,-120,-374,-117]] ++ ([0x4210,0xb210,0x4310,0x8310,0xb310,0x5410,0x6410,0x7410,0x8410,0xa410,0xb410,0xc410,0xd410,0xe410,0x8710,0xb810,0xba10,0xdb10,0xeb10,0x4320,0x8320,0xb320,0x5420,0x6420,0x7420,0x8420,0xb420,0xd420,0xb620,0x8720,0xb820,0xeb20,0x5430,0x6430,0x7430,0x8430,0x9430,0xa430,0xb430,0xd430,0xe430,0x8530,0x8630,0x8730,0xb730,0xd730,0x9830,0xa830,0xb830,0xe830,0xb930,0xba30,0xcb30,0xeb30,0x8540,0xd540,0x7640,0x8640,0xb640,0xd640,0x8740,0xb740,0xd740,0xe740,0x9840,0xa840,0xb840,0xd840,0xe840,0xb940,0xba40,0xda40,0xdb40,0xeb40,0xed40,0x8760,0xb860,0x9870,0xb870,0xe870] ++ [0xba80,0xeb80,0xba90,0xeba0,0xedb0,0x4321,0x8321,0xb321,0x5421,0x6421,0x7421,0x8421,0x9421,0xa421,0xb421,0xe421,0xb521,0xb621,0x8721,0xb821,0xba21,0xeb21,0x5431,0x6431,0x7431,0x8431,0xa431,0xb431,0xd431,0xe431,0x8531,0xb531,0x8631,0x8731,0xb731,0x9831,0xa831,0xb831,0xe831,0xeb31,0x6541,0x7541,0x8541,0xb541,0xe541,0x7641,0x8641,0xa641,0xb641,0xd641,0xe641,0x8741,0x9741,0xb741,0xd741,0xe741,0xa841,0xb841,0xd841,0xe841,0xeb41,0xed41,0x8751,0xb851,0xba51,0x8761,0xb861,0xb871,0xe871,0xeb81,0xeba1,0xedb1,0x5432,0x6432,0x7432,0x8432,0xa432,0xb432,0xc432,0xd432] ++ [0xe432,0x8532,0x8632,0x8732,0xb732,0xa832,0xb832,0xe832,0xeb32,0x8542,0xb542,0x7642,0x8642,0x9642,0xb642,0xe642,0x8742,0xb742,0xd742,0xe742,0x9842,0xb842,0xd842,0xe842,0xeb42,0xed42,0xb862,0xedb2,0xed43,0xed83,0xedb3,0xed74,0xed84,0xedb4,0xed87,0x7320,0xe420,0x7540,0x9740,0xb632,0x7542,0xa542,0xe542,0xa642,0xa842,0xba42,0x8752,0x8762,0xba62,0xeb62,0xb872,0xe872,0xeb82,0xed82,0x7543,0x8543,0x7643,0x8643,0xa643,0xb643,0xe643,0x8743,0xb743,0xe743,0xa843,0xb843,0xd843,0xe843,0xba43,0xeb43,0x8653,0x8753,0x8763,0xa863,0xb863,0xe863,0xb873,0xe873,0xba73,0xeb73] ++ [0xeb83,0x8654,0x8754,0xb754,0xd754,0xb854,0x8764,0xa864,0xb864,0xd864,0xe864,0xa874,0xb874,0xe874,0xeb74,0xba84,0xda84,0xea84,0xeb84,0xb543,0x9643,0xa743]).map cap
noncomputable def confsA : List ℕ := [0x1f02400,0x1f03800,0x1b02c00,0x2101800,0x2201a9c,0x880d01501aa1,0x1101501ac7,0x1981a01a91,0x1180f01501a91,0x4503c00,0xec1501b01800,0x2b01ac7,0x8f01895,0x2181b01895,0xf80f81b01895,0x3d03400,0x1000f01501a92,0x900d81501ad2,0x8208c0f81601800,0x4608200,0x3e03ea1,0x4707e8d,0x4207600,0x2103403e00,0x1181681e02a00,0x4104704200,0x4205200,0x2102402a00,0x2381f0289c,0x9f028d0,0x27c2384223ecd,0x4703ec7,0x1502000,0x1502400,0x800900e01501a00,0x3105e00,0x3a05200,0x3f03800,0x840b48e01501a00,0x1081681601a00,0x1d02400,0x1702000,0x3102c00,0x3605200,0x1c02603a00,0x3805a00,0x1001681c01a00,0x2002601a00,0x3105a00,0x1a82d03800,0x3104c00,0x3504c00,0x1882903800,0x3505200,0x3302c00,0x3a05e00,0x4503800,0x3d02c00,0x3d03800,0x1081c81c02a00] ++ [0x3102800,0x2103402a00,0x4602e9a,0x2384303ad3,0x2102601a00,0x4006e00,0x3f06e00,0x2102401a00,0x3502400,0x1702400,0x4507c00,0x4508200,0x1141491601a00,0x2302601a00,0x4605200,0x2102000,0x2302000,0x3305e00,0x3805e00,0x3d05e00,0x3d07600,0x4205e00,0x2502000,0x3302000,0x3102000,0x4206e00,0x3d06400,0x27cc784607ad9,0x1001781e01a00,0xe81681601a00,0x1b02000,0x4c07c0d81501ade,0x1a01abd,0x3601a93,0x3104800,0x1982d03400,0x2100800,0x1500c00,0x1a82f03c00,0xec1601b00800,0x1d81b02ad2,0x5281a0289d,0x2081f0289d,0x3281b00800,0x1840f81b20800,0x23c2e81e03400,0x4786203400,0x1c02403600,0x4782a00800,0xd00800,0xd00c00,0x1c82300800,0xe41501500800,0x2943d01a02896,0x3304800,0x3d04304200,0x1901b02ac7,0x3104400,0x4504104a00,0x4501e01a00] ++ [0x1d02603e00,0x8d03e8a,0x52036a5,0x2b00ad4,0x1581a00ab1,0x5404303600,0x5b03400,0x1c02603e00,0x1101000,0x1f01400,0x670c200,0x4907200,0x2583903400,0x4788603c00,0x4906000,0x3803699,0x4701f0369f,0x5207200,0x4786803c00,0x2983100800,0x5b07800,0x3806b08600,0x850d600,0x860d600,0x4788203c95,0x7e0d600,0x800d600,0x3585d08600,0x4203e9f,0x6b03e81,0x1701400,0x1701000,0x4784202c00,0x1301400,0x2702400,0x1101400,0x2302603600,0x3f06800,0x2303403600,0x1b02400,0xd01000,0x1b01000,0x23c3805903c00,0x780b200,0x4004f04600,0x23cc402323c00,0x28f0b248c0f91b018cd,0x51e1649191b018ce,0x1466381101a01aac,0x51e1649181b018cf,0x3282201aaa,0x11c1941101b01aab,0x3281e036b5,0x1301181f018b2,0x2a823018b2,0x3981f018b2,0x8f09e08c0f81b018d1,0x31e1441181f036dd,0x18f0a208c0f81b018dc,0x28f0a248c0f91b018da] ++ [0x28f0a248c0f81b018db,0x28f0a248c8f91b018d9,0x9d034cf,0x14620c0f81b02ace,0x3001648f01b02a00,0x31e1641501b02ad0,0x23c2c81b02ad1,0x3081f028ac,0x2602a02ab9,0x3902a02aa6,0x5e02aa6,0x5187e03c00,0x5187d03c00,0x4403103c00,0x4303103c00,0x8503c00,0x8f00ae2,0x4705f03eb2,0x1501000,0x11e1281e81501ac9,0x6209e00,0x5d0a200,0x2e85503c00,0x31e1549e91501ada,0x11e1541e91501acf,0x2a81e02aaf,0x23c2a83d02ad1,0x620b200,0x6d0b200,0x3785903c00,0x760b200,0x3a81f01800,0x8201a8f,0x8c0900e01501a00,0x4b06400,0x640b200,0x23c2681c02800,0x4703b02a00,0x4784603800,0x5b08600,0x6708e00,0x2302400,0x2102400,0x6208600,0x3d06800,0x7e08e00,0x3e84700800,0x4606e00,0x3102400,0x3302400,0x3d02400,0x3100c00,0x2383502000,0x6808e00,0x3684300c00,0x3784702000,0x7608600,0x3c01000e00,0x7e0ea00,0x3e84700c00] ++ [0xf450c1c81140ee7,0x1081c81000eab,0x2f410c9c81040ee5,0xf410c1c82700ee9,0x3900ee6,0x3504200e93,0x2f410c9c91140ee8,0x1e8a1839022e4,0x19c50c1c81140ebd,0x1cc2182700cbd,0x4504c00,0x820ea00,0x2282902000,0x3484500c00,0x4506800,0x4506e00,0x4502400,0x2502400,0x464868e415012612fc,0x460860e415812212fb,0x460860e415813212ff,0x470860e415813612fe,0x43012fd,0x8e10c1c82b026fa,0x1e82a42f04708600,0x3d05486408600,0x6708800,0x3484500800,0x2a43203802000,0x5405f08a00,0xd4d1d1a82440ad7,0x11c1a82400ad4,0x1541a8a383540a92,0xd01400,0x10c1c82b022e4,0x6502283,0x1ac21827020b2,0x7d08e00,0x1f83581601a00,0xd61502284304400,0x3504f08400,0x1ac2c04502c00,0x1ac2b04504400,0x6a0a200,0x3584d02c00,0x4785202800,0x4988e01881,0x63c3284201ac9,0x31e1702284201ac9,0x23c3085402800,0x1842c04502800,0x2584302800,0x23c3404c08400,0x1842c04505a00,0x1842a04502800,0x2e85908800,0x2e85105a00,0x1702a04505a00,0xd01302102d02a00,0x1902884505a00] ++ [0x3285405a00,0x1a42a04502c00,0x1a42b04502c00,0x1842c04504400,0x17c2c04502c00,0x5e0a200,0x2e85102c00,0x6809e00,0x3084d04400,0x2f84d02c00,0x23c4584502886,0x4702d02a00,0x4902800,0x1ac3204506400,0x1302283300800,0x3304c00,0x11e1302283320800,0x7d08800,0x8508800,0x4404404200,0x2202202a02a00,0x4304402a00,0x284c7845066d9,0x4c08a8e41982322ad0,0x981149c83322ad1,0x8608c0d81400800,0x1081681a02a00,0x3404c03600,0x4406907000,0xd21141c91501aca,0x4684507200,0x3d04800,0x2283d04c00,0x3902ac7,0x7d0d600,0x7e0d200,0x850d200,0x860d200,0x2544701401881,0x4704701ac1,0x2381a01b02a00,0x1802c81c02a00,0x4785b23800,0x640a200,0x620a200,0x23c2581c02800,0x4785d23800,0x1a02a81c02a00,0x4704103600,0x1462342e81a02800,0xa31161740d01401800,0x7a01a8d,0x7e09e00,0x5287e0d600,0x860fe00,0x2944086701800,0x2944086801800,0x7d0cc00,0x7d0d200,0x5287d0d600] ++ [0xbb018dc,0x5d81b02ada,0x1501681a01a00,0x4d06800,0x2582d03400,0x7d06800,0x4b05e00,0x5405e00,0x14a1ac3203f23400,0x6708200,0x5296223400,0x2f42581a02800,0x5905a07c8da1521ad9,0xb20b40da1521adb,0xb20b40d91521add,0x5e85d0a200,0x2f42e85903c00,0x2942e81e03400,0x5702a81,0xa51020fc0d014018ab,0x3f03e03600,0x2684102800,0xd01641992d03c00,0x6709e00,0x6703c00,0xd00900f01501a00,0x2c81500800,0x1d82300800,0xdc1601f00800,0x6a01b81f02a00,0xdc1701f00800,0x1d82500800,0x1901111520ae0,0xc80c81131540ae1,0xc80880f91520af0,0xc80c81111540ad5,0x1101500ad4,0xc80c81111500ad3,0x5200a91,0x1301981f00800,0x3305200,0x1982d03800,0x5486803800,0xd00900e01500a00,0x1a01481500800,0x3403402a00,0x1501400,0x1a82f03800,0x2303581500800,0x2203581500800,0x10a1ac1211520800,0x10c1ac1211500800,0x19c1a01c02a00,0x4401c02a00,0x11e2143581540800,0x5404103a00,0x1001681c02a00,0x2002602a00,0x5404103600,0x3f04c00] ++ [0x3986a03686,0x2a04606b02a00,0x3e86b04200,0x2383501b02aa6,0x310c786b08c00,0xa720ad5]
noncomputable def confsB : List ℕ := [0x1c00ab9,0xa900895,0x2200aa9,0x2681c00a91,0x6a45392323adf,0x29c3582303ae0,0x6a45306a038b2,0x2143581520800,0x2182381500800,0x154630a391500a00,0x2a04504702a00,0x154620a391500a00,0x2a04404702a00,0x2a04604702a00,0x2a83300800,0x2142381520800,0x2302602a00,0x6703800,0x4303303800,0x4403303800,0x2a04308302a00,0x3f01c00a00,0x2304181500800,0x8a10600,0x3a02103800,0x4603303800,0x8503800,0x2983782103800,0x2984404c22a00,0x4782302886,0x1181681c02a00,0x2202a95,0x2f83f00800,0x3181b00895,0x4505200,0x68036ae,0x670be00,0x3081b00800,0x5d08200,0x7c0a80f81b00c00,0x2100c00,0x3f01400,0x2300c00,0x1d82500c00,0xec1601b00c00,0xec1501b00c00,0x5403b03600,0x18c1501b00c00,0x5d07c00,0x3281b00c00,0x17c1501b00c00,0x320369c,0x5485605487,0x3583f064ab,0x2a02603f06200,0x6a02c83103600,0x6a02883f06200,0x2a02503103600,0x6a02a83103600,0x1b01400] ++ [0x6604303600,0x5d09800,0x5d09e00,0x4103404600,0x7045347e86800,0xc814e00,0x3084d07200,0x3805200,0x670b800,0x3f05200,0x3d02000,0x3d06e00,0x3101000a00,0xcc15200,0x19a1a823838020a1,0xd61181d81100c00,0x6a0c200,0x3585e07600,0x29c35846038af,0xad34c1a8a382b03a8b,0x6d03800,0x5383800ad6,0x4604706200,0x2a94324746200,0x6a942a4746200,0x2984504706200,0x2984404706200,0x2bc5316a23907,0x3e85386b08c00,0x29c3594601400,0x14c1a82c94703a00,0x4503303800,0x2a76d612e2301c40c00,0x14e1ac2904600c00,0x1a74d61352301c20c00,0x1a72d61512301c00c00,0x14c1a82784703a00,0x14e5ac2b14600c00,0x2381000aa7,0x2a81100c9c,0x2c81100c00,0x4900c00,0x15c2181100c9c,0x2082700c00,0x4005200,0x2d00ed4,0x6808200,0x3384100800,0x2082702000,0x1901c02600a00,0x2a8d48a724b0b,0xab208d3,0x5f03ad4,0x1281f008a6,0x2600aa7,0x4e00a93,0x3503a00a93,0x3081f00800,0x64a1d40ef5,0x6604103e00] ++ [0x6516923e00,0x1041501f00c00,0x5404103e00,0x1041501d00c00,0x2903403a00,0x2881100c00,0x4b02000,0x13c1501d00c00,0x2083502000,0x1041701f02000,0x5406b08a00,0x10c1ca1720ad7,0x8c10c1c91700ad8,0x5401700a92,0x2bc212162089c,0x2082382302c00,0x4184605a00,0xa901ae2,0x70453946238e1,0x2984004701a00,0x3b02103800,0x3c02103800,0x3902103800,0x6a45392a22ed7,0x2381d02c9c,0x2402e95,0x6605502e00,0x6605902e00,0x4b02c00,0xa902caa,0x2ac5394622f58,0xaf22cd5,0x5e09e00,0x7342b02b20ee7,0x39a15815a1d20ef5,0x7342b02b00ce4,0x3342b92b00ee5,0xcd02ef6,0x10c1501700c00,0xd01181d00800,0x1a80e01700a87,0x1781700ac8,0x2441881620800,0x7d03800,0x4101c00ab2,0x4786723800,0x5205a00,0x600a200,0x8208c0e81601800,0xd00880e01701a00,0x3e91c01a00,0x4786803800,0x4896823c00,0x2083502c00,0x4301e01a00,0x2140f01601a00,0xd01181f00800,0x560a900aab,0x1501c00,0x2383f02c00] ++ [0x11c1c01f01c00,0x2183301c00,0x2301c00,0x1b82501c00,0x2101c00,0xdc1501d01c00,0x1d82501c00,0x2181701c95,0xec1501701c00,0x2082501c00,0x1041601f01c00,0x2083501c00,0x1041d01f01c00,0x1041c01f01c00,0xf00c00,0xec1501b01c00,0x6e0a80f81b21c00,0xe41580f20ad5,0x1580f00ad6,0xac0d80f00ae0,0x5607c0d80f00af0,0x1c82b01ed3,0x10c1c01b01c00,0x6205e00,0x2d82f01c00,0xec1601b01c00,0x4786202c00,0x23c2d81601c00,0x23c0f81700af0,0x4781700ae0,0x31e1940b80f00ae1,0x31e1940b80e00ae3,0x8f02c9d,0x3684300800,0x5406507a00,0x5406307a00,0xf01000,0xe00aab,0x6a45393d21ef1,0x15229c2303d01ef0,0x3584500800,0x3101c00,0x1a82380e00a9c,0xd411c1a80e00a8e,0xd61180e80f0089a,0x4201e92,0x15a1181280e0089a,0x1c83584601e9a,0x3786b04800,0x1e01c02400a00,0x3d04601e9a,0xe08a728cdf,0xf01400,0x3081d00800,0x1041981f21c00,0x6a45393f21edf,0x29ca613f21ed5,0x5382a01c9c,0x2ac9f92b21edf,0x558a621d2b] ++ [0x2ac5312b21f56,0x558a625754,0x4405f04a00,0x2400aaa,0x900d80f00ae2,0x1201b01ec7,0x7085f01ce3,0x7085f01ee1,0x3842f91b01ef1,0x1040908d90f00af0,0x1f41a01b01c00,0x5d06800,0x5d04c00,0x2f02601e00,0x4a94ac4fc1912a036df,0x38817c2294343600,0x9101ef3,0x1064ac0e81601ed3,0x680900e81701ed3,0x618a627362,0x30d5318828800,0x4584501c00,0x3386102c00,0x2302601e00,0x29c3584601ed6,0xac34e1ac2303503895,0x2b45304701cb5,0x880d600,0x1ac2b02400aaf,0x3402601e00,0x2d83b01c00,0x6207600,0x3102601e00,0x680c200,0x7d0be00,0x7e0be00,0xad01cd4,0x4686807200,0x4501c01e00,0x4402503800,0x4286901c00,0x2690724960f80f008df,0x2690724950f80f008d7,0xd20e40f80f008d3,0x14e1a01281c01c00,0x4401c00a00,0x2343400e00a00,0x6706800,0x5405f03e00,0x5406103e00,0x1c6ea0ae11f41c00,0x6507489a0eb0f00adf,0x744988e90f00ae0,0x650748990e90f00ae3,0x650748990eb0f00ae1,0x980e80f00ae2,0x1301d01ec7,0x3100e80f00a93,0x1522982381d02cab,0x8c02e8e] ++ [0x8608e00,0x15a6a04503402e00,0x2201a02a02e00,0x8506800,0x4295206800,0x1782c83402e00,0x2281a02a02e00,0x860be00,0x2182903401e00,0x4901c00,0x1902783502c00,0x3204c08a00,0x2983204f08a00,0x5b02c00,0xca4e50b80f00ad7,0xad03ad8,0x1680f00ae2,0xc81001781c00a00,0xc84bd0b80f40af1,0x5e0740b80f00af0,0xc84bc0b80f40af2,0xc84bc0b80f00af4,0x2e82f03800,0x3043e81c41c00,0x3383b03800,0x1a01d81c02e00,0x1041c01d01c00,0x5701e82,0x20c3281d01cab,0x4787d23800,0x2682d03800,0x14e1341501c01c00,0x19c2c82d03800,0xd01641681c02e00,0x4905a00,0x14c1902782b01e00,0x1881681601e00,0x2d82d02c00,0x3e84f01c00,0x16c2c82d01c00,0x4783802c00,0x29cac91721ee1,0x14e5648e91721edf,0xa70b20a80e01701ca7,0x29c2c82a22ee0,0x5395922ee3,0xa609e0ac0e81601eac,0x2983f86705600,0x4086705600,0x20c3382b02c00,0x4505f0a800,0x530850be00,0xd01541511701c9f,0x1902a82b01ed3,0x2a81701ed6,0x14e1542282a22ef0,0x2983205103e00,0x63a6843c00,0x540672c200,0x2a04416102e00] ++ [0x6a042a6102e00,0x3143401e00800,0x2281d02601e00,0x4302601e00,0x8504c00,0x18820c1f93b02e00,0x18a1f81f03a02c00,0x7d07c00,0x1882041f93b02e00,0x1f03000,0x1b03000,0x1d03000,0x4503000,0x1902400,0x3503000,0x3303000,0x3103000,0x3d03000,0x4302600e00,0x1941c819022e9,0x19e1081c02a621b2,0x17c15019020b2,0x3f03000,0x1742391000a00,0xd411c1c01000a00,0x39a1ac23919022e8,0xd616ca323b03000,0x1181681802200,0x1820d411c1291800a00,0x2381900af6,0x7da91821839008f5,0x3b42183920af7,0x7b4a183800af8,0x7681000895,0x2382a03288,0x1981ac2183903295,0x3e82384304e00,0xfa04600,0x7d04304a00,0xfa04200,0x1901400,0x2782700c00,0x2302902600e00,0x4501802200,0x2202902600e00,0x4d03000,0x1570864988cb1100ee8,0x572860980c91120ee7,0x1570864988c81100ee5,0x1041501900c00,0x410760b40c81140ef8,0x402764b48c91140ef5,0x1681100ef6,0x402764b40c11140ef7,0x820ec16819022f9,0x1501040c81000a00,0x1001781802200,0x5486803000,0x3402600a00,0x6703000] ++ [0x1cd1905a11591802200,0x5e0069f,0x3001800600,0x640068d,0x68006a2,0x2e91800600,0x3501800600]
noncomputable def allConfs : List ℕ := confsA ++ confsB
noncomputable def initDB : Trie :=
  initialK .empty 1 ((allSrcs.map fun s => (Source.clause 127 s).map Lit.key) ++ allConfs.map decConfK)

theorem hs : allSrcs.all checkSourceFast = true := by decide +kernel
theorem hca : confsA.all checkConf1 = true := by decide +kernel
theorem hcb : confsB.all checkConf1 = true := by decide +kernel

theorem orderedBase (units : List Lit) (tr : List ℕ)
    (hr : replayK (blockedOfK ((units.map Lit.flip).map Lit.key)) initDB 1156 tr = true)
    (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 8)) (h0 : a 0 = 0)
    (hg : (range 8).gcd a = 1) (hl : 14 ≤ a 7)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 127 (fun j => gap a j) (flagAssign a 8 127)) l) :
    17 ≤ (restrictedSumset ((range 8).image a)).card := by
  by_contra! hsmall
  let x : Row 7 := fun j => gap a j
  have hx : ∀ j, 0 < x j := fun j => gap_pos ha (by have := j.isLt; omega)
  let v := assignment rows 127 x (flagAssign a 8 127)
  unfold initDB at hr
  refine replayK_sound v _ ?_ _ 1156 tr (initialK_sound v .empty 1 _ trivial ?_) hr
  · apply foldl_blockK_sound v _ 0 (fun l hl => by simp at hl)
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hl
    rw [keyToLit_key]
    exact dead_flip (hu u hu')
  · intro kc hkc
    rcases List.mem_append.mp hkc with hs' | hcf
    · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hs'
      exact satK_of_satClause (Source.sat (by decide) a ha h0 hg hl hsmall (by omega) rows 127 s
        (checkSourceFast_sound s (List.all_eq_true.mp hs s hsm)))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hcf
      rw [decConfK_eq]
      have hcw : checkConf1 w = true := by
        rcases List.mem_append.mp hw with hwa | hwb
        · exact List.all_eq_true.mp hca w hwa
        · exact List.all_eq_true.mp hcb w hwb
      exact satK_of_satClause (certifiedClause rows 127 x hx (flagAssign a 8 127) (decConf1 w)
        (checkConf1_sound w hcw))

noncomputable def tr0 : List ℕ := [0x719c32003c081d03124c4089b02604bc090ea1ce3906007d004723516,0x1c302ac257fafc27c044758e602c8600caaf3884e09848400472341e,0xe338b14c800f020740e71892620080c0e0a1a,0x5b80389980f3da640b514f2ae0080c0c38422f02c1214,0x72236f2da4084876448d5a4b32662c9cb701902a8610594202c5a4b3954023218748e81ca3885b07302521642002391a,0x719d33803ce31c52b00009c0e0216,0x33803807ac53ea640a78109120009c160701,0x3684101802361f23204fa0c,0x20560a78020a10,0xe0c8b0329110c20b02c1c83680f915220981572cf230011c840720b03,0x3add570add6e2d8028038f696c4f8640b5945692000e4061a37479094c5e05824c814,0x72236f2da40848e5bec891ab49664cc59396e03205504a1842482ca101616a2d0580ab06d234aa1672d2008e4203905,0x5111a1648485cc100f916b7dbe322692c9ce096e28a0640aa1842482ca10161c23806e0d811123cb49672ae5509848800472101c,0x122d221c1388008d830d446,0x6ce026c02d245019c4382008d832226a,0x49e9349d2fc2780640aa392ec5d49f000340c87c5cd644,0xca1841605a49c920e41b43400e480674ce4883a0008e420340c,0x650c20b0045cd646,0x328e91c81692a0088c5c086b,0x4cd52744ea528d618002a8a57d9762ea4f8c7800350b878500844,0x99aa4e8528d618031e000d42c28041489c5a42,0x286d987015930d840db4d422840e69cb4245e4a101692e7064b00e58aaa4c816b0202d45a0b01562941b08801f250e81ce3124f898c8800472101a,0x205d0a848a0040e0305,0x9343244b051004721106,0x49b023266480023908,0x92a058688d02707100949c004720d04,0x92a0582f05a2707100949c004720d00,0x92a0585009f93527a4e93838804a4e0023906,0xc1993e86605f94e92a6b4ed81193e4c0e2012938008e408c246,0x2a70d84aff5f80645e8be388abc9f01193e4c00949c004720510,0xe0766400819711d2824a8169424e0d81c426274008c9f26004a4e0023902,0x13b0758ea9e93d04dcf50180204eccc9f43301f02414e92a4c4d69db388038ce9b03a067007ca225e62408c9f26004a4e0023846,0x2a4f184aff274bf0dc8190f01e80b4a301c674ce00f944740c493e02327d579c43604e09812f025270011c,0x22c0781033a6409898939c000d4421c06,0x135766a95a2b5566051619934f868d6216b0202e85b88b01ed2da519c31e4c4c49ce372aa18b31702a70d7fb095f84f8001a0f440d004,0xb9a954ea995118a318050c99f94f868d622a94ce5ac0800f0e81183b03701d29a52815386c5d8b3095feaa17e1b9032059579b02704c49f18939c740004735c5c341e,0xab095fe001ec3c865c,0x149193036051559cc2e25ad4a00034140620e1b1b198e4cc3e,0x9a9b53a4c8001a0642c56231489c4a4a,0x540056548195f92a09e13a4f868c9f000d7170d050188386c3e368f,0xa1b600068630d1a8ec6e33,0x768ee800345706238a822,0xa9842e2001ec3c8236,0x183f0e00d6800351531994be50,0x1b10320617e1ad3320035c5c351547194be5d,0x714628d948000d050185c42a1d12a2,0xb9e962f2c53ba804fe0658ecb095e7b533aa9332930006b8b868280c89c551c4b1c194aa4d,0x17e8190309d98b2639652b4ed136618816564ae41066545a839561a83486c0ca1889f1ad2d6aa4006b8b86a11000a0310710,0xa053c1a36192b0c9a93036a553f0670c206649a3945c8b40b4b340604a5396b0011cd7170d400280c,0x9a6f4dc0713826d4f29940b02e0629997b17d6389aa520011c0d810508f081c0c84b00,0x4c5199b92c63c074b54d46698e1b62fa740079ce31264162a665ec04a53c95000691c0d0a1ae2e38,0x12ba560ac14e4f8001a20c0862351d8ce2108,0xb14b270000a0e6221e,0x74971420bc534ac45c740b599058a000d0506a3b19c220444,0x3e6b5c0749505e2a65621202d2e4e816b320b1541a08000691c1419c461102,0x124a498640c61865622e02ca080720333803e5d012970624e71d02d664162a83410c30001a470507311,0x4ae9581943100e33803e5b93e312738e800034411881c16351d8ce2108,0x1218718751772b0b8ca72966dce20129792ed8628b2d664162a83410000d2382839,0x2760eb1d53d27a0f50180f20389b13b3386b4e8199320b14db4bd3307d0ed819372abce2000348e0a4403c0c,0x9300385c03801f2f80c9433726dd579c4312738e819058a9998e26a36d2f4001a47052201e] ++ [0x135b666cc780e1460c400094701c1653168bc522513c421102,0x6d3e9c03832d03606b5040390199c01f300094bf312738e819058a9313317d638669351b697a000d2382910,0xcec1d64e275d3927326c6da5e800348e0a030884c,0x1b3a6a3c0ba5195e0603786e0e2064f6ad698493d3c26c472059411ad33299d261b39829354080e338b14e819026876a5693636d2f554800348e0a4201883,0x2760eb1d53d27a0f50180de064fa1b9330abce220398676807136276670d69d033264154ac536d2f4001a47052100c,0x12da5e800348e0a034d717,0x129a794f41e637e7a40b13898250cdb800348e0a1603c82,0x1b3de7b800a28d8790283,0x4c798c79c0903a066039589e93a064162800348e0a40a2c58,0x49801c2e41c9d0320b14001a0a0b452272145a2902,0x29e43c6788f09e002e77c3d9d73b80389b19c01f3240c1ea3126b4e71d033264133aa958a9313331c3669a8db4bd33050cdb819372abcfe1f43b6710001a470503c59,0x4c801ea0a634ca032058dcaaf3884e0c49ce982000d238281e,0x2666cc780e1480cc00094701c162d178a44a27844084716,0x165ae9acf98011c32889a89804,0x1c4dc9e40b2f029006d6a9bd0260b81a80e99a7ad699c037cb58e0cc5998bd807cc402532e60a6a334c70db17d97a99962990312738e84a4000691c14,0x49594e008b868d61e,0x2679c40006a2e1e,0x62a88d864ac42c0398a14502a8b4ba81692d254e84ae27c000d1062f0187c461a6b,0x4d83305608598e5cac02cc78e617502b2b89f216602c0c001a0342e1f11868cc8641,0x2c5d8a10022240,0x2c52b1121459a485a574d327c000d01a170f88c34d433,0x30c2d853089508900998e57e9a8d097c9a8c9668cd31042104308310221c07810606c04ce9902624f8c49ad39c000d4220206,0x61a6a98701392c210408872f8685352bf31e00840c85a0411c087d04,0xd1cce000686414,0x20e02a6ae698139ac2104188102135c07adb33863c073143526395fa6a40a684be13127c624e71d09aa000d4220232,0x58e6a2d0006a2234,0x2cbecbc8022228,0x69604db89a42be060d519631e038c6b14958709071ac300514d69d064a000d4040e3385c561a6a1b8d45242,0x17622c3d89b12620c34d52fa3746d40c4ac698be5a69963960380b3022eb2a00acdb9b536592cae9a334c4108410c2144188110e4f8d69d09ab360001a844060902,0x72403380004c040e0c,0xb524b0a90392b172ae35c2ba109016972c1cd54d82d6039628109b803e6e9ce3124c66a9d09b3290001a84406222a,0x30be654015930d840da114207040b49692e2a8548a814c4f8d69965fd34e6d2fa9bc039628109b803e6e9ce3124c66a9d00006a110188c2c4f0c,0x266495b16631e000d010522b11c2c4e3a,0x42405a564b99c137e6c16b01cb166ccda5f1378084dc01f3766a9d039c62498800350880c461627,0x59149cb0006a2226,0x69b2b24b4ae14828850ce19c53666993e9b05ac072c502137007cdd39c62498cd53a0000d4220311,0x5fa0640c2fc5432a1a699328a4f8d69965fc000d050090f8ac5c4e3a,0x4ac2d8610b580034330a4347642,0x5c2564bc9b05ad628109b84c453ce301f3766a9d039c624001a844047635,0x17d1aa030b44f6815534732734a89ca4f8d6cd832cbf8072c5021370988a71582c67180f9bb354e81ce312000d422023b,0xaad25a1390a2ce71642c4564e301cb14084dc01f3766a93127c624e71d00006a1101,0x54b7ad25a003c0806506210a7113127c624e74e80006a1026,0x14b01b956aa901aab32603e5e06b0d81881898939d3a0b5990552b16674d72867300a93e0006a110f0a1048710,0x1853ec9992c950e21c245aaa54264cd6ce8552910001a84050ba3e0f918183a,0x2494950c818e564eb9d05ae6b9cc02c5d4001a840506e5d1f07e220c,0x1853ea84c9b2664b2b24a83205e0cc07cec02d3a8e61752860565418935a73a7416b9af2b89f0003508878508243,0x9e13a01e0be7294531273a744ce9ae000d4202842,0x26a792d81740c99d549320009c282926c2e260c118aca2252594c9e64,0x2e7f94f2675526a4001a0a13626512593cc42e,0x5cff2990273c00c4ef51e6a40dcaa5385025619435a5ad33aa99ae7b4991334f84ea6700034270a1746e2926c2e1b1b89c54188340984a23b,0x6d4b2903273c5253253832d101cd001e1ac350690d81882f8319a6ab1a09702853b6544ee27c624e74e89d2000d4221e14,0x5a4ac9392403c210430880a4084f2262624e74e80006a110f,0x969254330100824c4078309e73a0e71890006a106b,0x36a59481c19e864e5620331935cb580f021366680300ce184208650cd3ce74ce8262624e70003508,0xca614baa5548a8cf5018340a84a01ed27eab00aca827a4f09d18b01e1e43b8389709f26713e3126b4e71db389340094f50006a0014,0x387c4f81f2948000f2351630,0x70ea1b426d2b27b9393e44eca718c34c05a714d901e1142382a3500427b1313127389c4d00253d6520003500,0x4dd33a7427c000340c,0x34204e56300606c050b34201c6b0c014532e50c0c1f436e660cc94e42405a714da9b22284488c11a6b4e813836076ce24d00253d67c00f9f2738c48003504,0xa9439ca6549f4d71782ee5c27c99c0427d13101f3e4e71899a004a7a800343b] ++ [0x4e05f0038c84f83a06c05c4b84f9338084fa26203e7c9ce313340a99a79f604a7a800342b,0x1ab5433f0c9cfb01c640084fa9f06c0094f53a04c4001a,0x4d015022d4e5c143260514bfa7c4113f400141d409501e,0x4961582b80102021ae110e,0x22249674d39fa00812a21040,0x248088162ea550a2015a013fc094fe354d34a297f01e4e90415029f3f400141d0a84e04,0x152a934c088310600aca297f9fa001d40a0108,0x580465c1300254093e2089fa000a0ea0500,0xb381102c24456015024b49682e99fd404d500ea0603c9d14f2a0640faac528a5fd044fd00050742a,0x9af75d25e45101602a59caa1452cc5fd7c50431ead80799c2a053e69800283a02422221c,0x1a6ad292c0544a091023416699452fe03cce15029f3f400141d0121111,0x9acf5a0d040a954022248560a3a0c514b317f5f1410c7ab601e670a814f9fa000a0e80908,0x1a181902a2784d01197050d579c426004a8380f33853ca81452fe9f1044fd000507404,0x9fab002a0642a0590232e0a1aaf3884c0a297f4f882007d0301d420c81f558a540a7cfd00050741e,0x132a2575680152a80443285f098514b317f5f14109915301f40c075083207d56295029e04a84cfd000507510,0x49192a19c3301602a59caa4d30010c7b0006422221c,0x2c5d4a201509604685cd3a1404a8480fa0603a8417f28a53ca81903eab167e800283a,0x162ea5127e802223e,0xd9c03820653c26c5029f00a04f0a012901cdd2d6640fad0c30a83d172390244e00014830f0880c,0x4d3db1c2b867ccf18f0280384808f05603e8701245c4e0a79502d6640faac5a185f8c2a0f4f4000a4187844,0x2d73e69f00a495120250b5d0c424000a4186635234080908,0x9898336bda4a94729c7100951031e5e57480f2a053c0014830bc6635129181a04,0x3892540902d05603a8880f29e540c81f558a000a4185e331a8948c0d,0x1f4030002d8791d152e984c665,0x10c314c3fa7ecfd000283c230311c54,0x5d439fe3ee99d54a4c000511d13259549a62,0xd1d23a2804ffa0051c80a7e800181e47464e658,0xb9f862f44cf5516a2a770ef1d9a287d82e05b0ba93126c9526e538e22675526ee6ed124f483cc297e3207d40014830f08c1e,0x12564884f0a004a8bcdda2405a87a7a41e614bf1903ea000a4460c3c,0x49592213c284dd3207d40014834208c0c,0x38b9972ae85c329000142301116a8,0x13354aecc014a31e000a1085227858105aa9,0x51aa36d857801b3828450849501c23c4a89405603e8cae92f253ca81903eab1400148310a1046,0x4d27b40c268414839929c200050844402454d432,0x30dc5a334b02667ccf31c2b80528e9c264a0644989011e2511d18f01e03a6e94f2a05acc81f558b430c020a41c5b0a5239000520c37214208901,0x1b3807040ca784d8a053e23900050891b8b8310638,0x6ce026c382002246d066a,0xba584ae95933aa96fe000a12c8913278b09a5c,0xba544aae0133aa96fe000a12c8913278b09a60,0x4ef4b4062915213da965bf8133008290714a4a44c8b7a6200050844485c4e2a0c118a4d02b,0x174a2941c00183da93d272534989349d5234c4066902bf2660528fa0301e1382684f0a01282482ba3c8e40b51c02470d2916c41c8280acae29e540b5a6755343269d0da30000a4460d0f,0x9342446184b0043a0d08,0x3e6e89b0ab2540b1c427004a92d2429e540c81f5000522306,0x51a354058b3811a4d3f4001488811162a,0x268f96317931eb68001c2309c5a04858ac4634,0x4cd097c0294a17c5275e006ce0cff15e2985116ba1804898179424ba57ba7c41203e6e95029e63d0821101c640faac502c59c08d269fa000a446030e,0x495148c9e8db495c6071722e25b05b80ad295c2ba00780e9ba53ca81903eab1669d0d2d2048981795d2bdc0b16702349a524fd000522301,0x5e6046934fd000522284,0x36bb548800291b40aa0fa86,0xbc00e01b5ea8429652b6f87b5a4af264e050b716c3820564a82f0600d41996ba1934e869690244c10927c412058b3811a4d4aa524fd000522302,0x2458606c804cb718026a4e90250b4884c807d2da54bdd74a092f2058091692ce4c008d2629e5427e8002911,0x495922000646e2e46,0x2bf026050b79552945b0c21802d7430992f84f84ec2f8620244c2974dd3207d40014060ac3842,0x516317c026544aead06825c00ad300ca1882f8122d25509816ba194b8994dd3207d57c27c276000a030561c,0x1464083cc296ba18000a0e61a3c,0x2a50c010f0f1047a43,0x4ef50c060f69ea4b2ab5bfb0902804cb7949386948b620e41460299caea64ac13101932aabce20120a81602b84c0b214c29011a629f17c13b2d7432971329ba640facfd00050182b,0x1640c811372abce21309fa00884011c1e,0x17508e0133aa94981a503a884c4a280884c0254d49d534a5d374c81f59fa000a030d060,0x1750e7f933aa94981a503a884c4a280884c0254d49d534a5d374c81f59fa000a030d062] ++ [0x1750c8180c537a6ca29312675529303486a50aa21449ed40e04426012a6b4ba6e9903ea4ea9a4fd000501868,0xd9c04fa7040cd386fc0443586c09880c095352754d26e9903eb4ba7e800280c,0x38b3166ac737c0444900e062048e200fa72540a7d2e3207d562ca49fa000a1a91c8b,0x525715b5a09a8b116ba1829c5616902224a9700fa72540a7cfd000521026,0x285b2570152d7430538ac2a85a408892a5c03e9c95029f3f40014840cc7241,0x2c6980050d2b412e14f0b59903eab16860a702224a9700fa72540a7d3b49899a7e8002908472286639,0x1a502a04cb531c2fa28c5618f01c0c4c81f558a550b48111254b807d392a053e9dcfd00052102d118ad1438,0x1357e684be53da7d4e8cdaf64cc28cc780e06203e9c95029f4b8c81f558b4ec091c400050d48e,0x99aa57628cc780e062640faac5a765f0d0abf5800444952e01f4e4a814f9fa000a42064a9,0x38bbd7801b5c14b1be5405d870459aee01c0c4c81f558a044490123894b807d392a053e524fd00050d432,0x38b25642c759469409ac65767b00a2cf59cab1a0970a795053e53fa76b64c781101c29c51892062048e216b3207d562d0ca5c03e9c95029f2927e800286a,0xa27c596df80cac22d7432a10a7164038189903eab1408892a5c03e9c95029f3f4001419c206e24,0x1458c5f409d432e00568d96ba1828c538aca7663caa1690222495d9aa01c0c407d392a053e971903eab167e8002833842a4522d,0x29e2cf2b80444952e01f4e4a814f9fa000a0ce102c,0x14638590ad16ba18000a0ce1a28,0x195d4b06a2546a8a044590a71254b807d392a053ea14fd000506708,0x50b64aea674c93e1b90322684c89e0226555793002551cb5d0ca5c03e9c95029f50a7e8002833,0x295d2bc576ae55c2b757a05d430186127b4f51c341c829a62e757cac69980e13a2704d02c022654981903ea99d54ac5a194b807d392a053cc2a054d55227e800281e,0x65752c102350059092025526a454201f4e69715029f3f40014,0x2f3038bad9a2ec5e40443f0102cb2927ed4a000ca1102,0x297843089374e799d02c03cb3957304040b2d4ba940019422221c,0xcecdd004041809,0x54d39e03d0a03c023530c10102cb52e7ed4a000ca1111,0x1534e780f2ae04462042a9d52cc10102cb3f6a50006508,0x5a4a83d07c040b293838804498012a9f3f6a50006500,0x1534e7802020c,0x49502c2003f80faa3540089c42704c097812a9e040c11659fb5280032,0x1a633b486039211ca000260246350408407,0x128891322544287d11800204203098707a,0xda2a43a0691455443c8650d8144488710d216aa66f0a281563e85e69d0d424706a9000130188918d50f8cc6e1a10,0x611c23746c050d5213026d840da11420039121c241c828c01452f2848e0b252e6720e4a0c41a8c2a90001301231aa370d85c542442,0x8540ad5601f554628c11843206387ea4a048e24d3a1a00068260311824188c6a,0x31f02a03ce192f024334400c69a7434000d88c120d16,0x1256abd5800034130188c120c46,0x11600e92c0651c9ca0002603118b910206b,0xd5013478570bd17b3028a51598000112161021010bc38,0x60c0a55b03003921224384c96ad20e4145140ab1f452728078c51823083f5250248bd1722d27005aacd589a7436a90001a0980c460906,0x112553000260246081084e6a,0x34c67600230404e04,0x4d2095c0288580755e1a635e4ad5d2f2848bd17b3027290b945301548000980c121046081099227,0xbb3a670cdd9b33567c92999b39aa72546b0d7028584add5f6345b8a28122608490bd520002603040e1182042,0xda115dcdf4072423940004c0438460846d0207,0x64688c0a32442d584e0c951b43506d815ac085e69d0d2d20489821202c59ea9000130188c103810,0x5d9d33866ecd99ab3e672ccd250003846899a94c06,0x1c65ecb996b2c6560519532847ed1d6d2d86f203ab1b4964ecc8b714592a0544288710420c07d62424058091692ce55c98011ab934e86ca4aa53f4000d04c062304,0x1950026be8f51f23f6deb60b68002c46021a884a6,0x35404daf23d6e0d22b2b616c06000d81511e25692811024de4e21c12d05e4b116d31e84108cfd001047e1681118086a,0x6a8012d8a50ca9aeb5c2dc581bc3690222904a012386588b6cfd000fc2d02230122c42,0x9801102426c574fd0040a2d0e,0x15a00ad6792b598b4000823f0b4088c04,0x2c0044098a4128da8093773866000ad682d058980b039fa00208fc2d02148d00d16,0x26da800161489c4223858b45e2b,0x18dd5b93746e605db636b6b15adbb223370b18b03690222885689102a0491224a389256b533e606c0407569534588b69792d0715b6cfd0002602411f85a0446,0x56b6eec0d80980000584f0b210b45206,0x1aaad6d6ccf49631e03ab6b1c2b8050ac98028a0544808fa4a250088124528b91696727005ab61c52d126808564a1b34ea94fda9400068260311,0xcaea582008b870d6a8,0x142e0dec0ab7a58c600be9662d0552a90002d0f02434382e,0x28a0540a341638590b195a2a9548003d87c343828,0xa18428b548010d1c8c46a42,0xd100ad722c057cae154000f61e0486870cc2c] ++ [0x257170000f61e36,0x2b5961348000b086162b178a45a30,0xd2eb5aae56463c00160242c562f149985a3a,0x9b782c463c0004858705625178a45a34,0x999e2b6052bbd76aeb5ceba18f6d55c2b8968aa4000b43c090b868705666,0x4ccf15c31e000242c5625178a44e38,0x2b202804ebbd7531f5e5b5552000586e0485c34382b178a44e2d,0x55a1d722c057ebd5796969880cd78ae35c1b51aaadede4aa01116429c51892ae85a27e80220168143c0908,0x2a50da1d722be001ec3c3d0d340e45835,0xab8628c732be1680005a1e1e869a0722c,0x6a9af56b694e254d16431e000b0103d0b1789c5a34,0xae45640016868e46a42,0x51591a4026da8d53536834cebfd7eafb5d0b418f6f4e15a5a62aa4000b43c081e85c34d039,0x370690d7195533714d4d869aaad66798e15cb00d2dbd26270a0644c89713c045579c426004abd98f2d13f401100b40a1e04,0x14ceb6b5035c0484b8922d05718e223004402d02878187106,0x55aa56dad628c0915b2a84c008d826385f4ae168602c0e7e80220168143c0c38,0x1458c59aa90006e311c8721a2e,0x1aa015ad75b4b43016065500016878185a1c858a45e27,0x2b5fda0162b0b612b88a7146048aa130ae85a10b583004402d02878185a1c,0x1434e58aa90006e311cc343c26,0xad6d48a9966a66052bfb0160761d0b5742d1548001687818722d85c343c35,0x1a956ba66644a3164b1161c0909912e24808d86ae85a10b30160760e7e80220168143c0c2d,0x2b9146a66d4c0909912400884087b0f188e55106,0xae429c0a81259c580aa130023629a1589b06858075819345a0e28109fb528000980c420b0f,0x98011024268564fd00442050e,0x2c658b9340004c062105,0x98012022364664fd00412210e,0x4da135459cd00001c858a44223128185e40,0x2ed55ac0136ae5814d1626accfeb9015b1f6119e33d67c858aa574ae25a4bd17b3020087872270d858407206,0x1b382df2b780039178da0cfea8,0xab45ae404ebb954ae25e8bd981b095d0b48021e1c86c2c2039020ac622d,0x65a6b4368a056b9014ae6582c9154ae85a6a90021e1c8bc3616101c8105631,0xc1d933556457737d01c90ac81ca00026030f0e45e271b86c2c2039,0x44a02d13b756e4d3d1024102b63d119542d204cad97d3025ecae17a0043c390b080a47006,0x2c89aa5dcdf407242b2a04cad97d2b9650e51812f65eab880f1a43546f8dd1bc210091692ae4c2c758dadc0006826021c,0xc23b69c0517cb0928c70d05145a66d4cd5321ae8c7cc1d520043e2b0d0f0405404,0x37544088c0a14628b4cda900eb2e60cd857463f548000980c3e2b0d0f041962a,0x42a50002f05,0x467e8003b07,0x52a9000630d1d8dc7235,0x39290008b46a150e89,0x6a2a50003c8c,0x1335cc70be95c0042c3c21118945638,0xae4518010d0f0e46242,0x2be359026d69a2b4163f678c097b2f40087c36161e081a05640,0x9961af8c7acf94638660299da0b3d661a8b1f3025ecbd01901eabce212f02433c650cb19c1fc6259ab2d63ac6d6e000341301,0x130b340481e842004022104,0x130b3404816031004022102,0x2d180f2e9666465a2000360110,0x34d9db33655e8bc4d116e000708d19211c4da20,0xc66c8ade63004ed2b6a6d0d2593b306525b8de2c62c05880ac952da5e41a02e0600d41981602459c984d3a1a5a0010088c082c1c,0x24a8163884e00902d05600804460506,0xa6cc812b4c4c2cd5a7004460102,0x2b959542c9096fb4964e5b80a8190861001f84142e86105979918058078122d259cab9309a7436d45a400036001c,0x2e803eccc8c000360705,0x49502c7109c012ab00f2d559ab536a2d20001b00,0xd46c8d119a3246204cae5724268d4c0173392831068c218204897d9a2af664e317946000040488c42,0x42a056d652502d6680922f2ae4be69d0d000222212,0x38804a4a87e10000824088d06,0x6628d4b701592a20c438122d24c2cd5aeb327180008208fe0446] ++ [0x7eb34048b393802d6bc07dada1b34cd7d9938d686d58001b11,0x1300256684207f004122102,0xc4b34048ab92f01f6c6d859938c6bed08001b01,0xb656ac000d,0x2656cc0020,0xaa36cc0101,0x1671c43874ef5fca359d34d6cc001686878d042,0xb36e18c415fad7678a09872bcd0699db66d44e80cd3555e710095740a6148260540b25a2ccda2b676d2da8022106,0x1610a917d0c55d03281226166adb968b3368ada802202e,0x1b3809f4e0a030d80489859ab6f6ceda802206a,0x1c2019b72df89d56b2bae04af05f0d75c432968b336883101226166adbdb8b676d2da8022040,0x1c101327471c2f972ae2188ab5b82de056dd168b3368832812260552cd5b7b676d2da8022068,0x36914e0819706baadd86b0d880c09130b356deccda2b676d40110,0x9a76f00040,0xa1b6f0003e,0x86c6b796ed6f0261c43001b6c84e8b717253c96d04a102f05e685b7c6dcd880b203024d24b39302d16d2dadb3b78000b190bc1c,0x9180b015923494280123896cede5bdb7d6d4003d83150446a,0x194b88e40b52f09e140091c3b805a2d9dbcb6b6f80016831504442,0x4e00b012a5f4942b055b6b6cede0020d0e,0x2e09d90265dc0b52f09e14024812274558e196f2e471cc0015b845a2d9db4b796d6df5bd00058c906,0x38819916c9db216e48886105d0b02c04adf96726166ae1968b6b6cede0002c64,0x692c9d6fc950e322db216e48942c0b0122ce4c0b45c4b6b6cede0002c1c,0x1749292d24247494db4269b23715fd1684ab8204cbb816a5e13c2813a38e5c824812386558c016f02b708b459ab8b6cedf5bdb696d6de0002c6a,0xc2614c0e02e220a41c056e159ab8a5a2df5bd0005a2a50,0xc264636c5ae220a41d5fd1684a02d4bc2785002470c0adc2b35714b45b3b7d6f6dadbc0005a2a4c,0xc25e4be9580bdc8b8edb6e220a41c134d91b8afe8b4255c14c49740cdc647204cbb816a5e13c2813a38e5c824812386558c016f02b70acd5c52d16cedf5bdb696d6de0002d15,0x275c902470c0adc2b35714b45b5b7d6f40016,0xb337280105,0x162cf4becd0430880f2de5b3b976d40108,0x25730001f,0x261734001c,0x2717340044,0x389734006a,0xb357380107,0x16b7973c0047,0x495ba57400117,0x7d72edadd1ba600]
theorem hr0 : replayK (blockedOfK ((([(1,false),(7,false),(12,false)] : List Lit).map Lit.flip).map Lit.key)) initDB 1156 tr0 = true := by decide +kernel
noncomputable def tr1 : List ℕ := [0x112604c4090101d439c7238b004723516,0x4e7dcf1aa2dcd75ae39402ada4a10162ce55008968262040070e91d038872873782ec5cdb8b004723508,0x131022040730fe02c8600caaf3884e09801290b211c5802391a,0x55dd3095fef397e1b90323f07e9c455e4f808131716008e0783510,0x1428a3e8a181936ec30e6a18424539c681690e04098938388abddb38b004703c1a,0x8600c8161a23409c1c455e04644130004703d04,0x11802a064e3b8c430538a11c455e046441302d004244b8b004703c46,0x14734e65cc17076c000f0ce1a40,0x2a50c001e1ec3c8243,0x75cf3f37e4fd00a39f354ee8c239428c5164648b01c0648b1140b44640b48a2d059408489023221579c42704c1db39b762f05c5802381e,0x5a1e36f042009d139e6b86a9cfb94798ee80111020588438,0x6505bb802d0e5eda2d398f180a48e798ee8c239428a595db0021b118b8102c42,0x55c61422d000878588646,0x54bb17502d242479680200388710c21041464851782ec5cdb8b004721106,0x48f9b7b2a47ed21b84136fa06d08aee3820380c86824f241b496d43082c0b1670224c643491025235cdbb1782008e4448616,0x79e03a0022ca16d3ed654b61db8020e1702118d4a6,0x14402a6693d01374524cbe95c76e065f02184165e4a138f722008390c2f0b87c5c0846,0x9f0150225d8ba96702d250070e11b83cc768109252440948d736ec5e0b8b004722243,0x36c05008a2d2cee38a298476c008390a1a44,0x44b73a3926edc0ca1841605a4b00e1c23607681092204a46c95736ec5e0b8b004722217,0x3e17da0660187284003a473692dc861058162ce04498c9792b2440948d736ec5e08023911,0x9b42d87b406ce0819828df17543973e6a9e6394775218959545dc044988101c12440706d93004a46bc1762e6dc58023842,0x20803001ffbfe7faff000041d070c826,0x1269a6818032fa1f3c1e83a051a4c1f5feb39cc17002b265e11540225a0b293101c040931230da3809592a931245c5bc1762e6ddb0023908,0x49b025234011c,0x7040d8192524a20e2ae030df40b3fd697269f33e07acf54b3812260f09773e77d0000e0107426,0xe54098102383680a979284550b4812260514b339371ee45c5800383a138b62c46,0x4dcab410200546f12523c05a4f1542ce5a40913028a599c9b8f722e2c001c1d09c5b16,0x660f41d69b27e0ac0293a000e0107416,0x13354d05670151b2348aa1690244c0a29667270560149d021281c7b91716000e0107510,0x650c20b02d2864fc1569b00a4e96700070083a,0x8f809ada2f2f81c7b91000108c2d1a0be162b,0x9b4328828e89cf39f354edc001c02118d42a,0x826df5b801b0204747881547eee91f4a35b5290bebb976e704aa1690244c177142423056013e0716000e0108c6a,0x7280400a8d3238550b4812260e2c001c20c58570a,0x251ac62db056013e094c06652a18416508001c021185616,0x1465528cb718071c0546d0d702129e533ed5b4550b4812261288a121282b009f001994a86105bb6716000e0108c2b,0x368080156d25b9d13e373f2a00cca543082ca11542d20489838b000700846,0xd1d6c43a6faf300dbba3820540c8d91bc37c081542d2048982ee02d2a4b3ace582ba9be1aa716000e0105417,0x9b42d8354e7c0004152c02ca6,0x3820640d921244051ed3db7452adaf165955051be2ea582e7cd53920244c1774a202d2a4b3bb600070082a,0x68204c0a91a23e550b481226005a549676d4e5256415805005d6ca271ee44001c020585f0c,0x236054099702b4550b481226005a549676d4e5256415805005d6ca271ee44001c020585e36,0x23605409b982c8550b481226005a549676d4e5256415805005d6ca271ee44001c020585e34,0x46c0a81383ec700a4af95d2b4aa1690244c00b4a92ce595b53949590560140175b289c7b9176c000e0102c2f,0x90018029058b8012260f0a5101695259da4ada958594beba474ab1a0dcb076c000e0102c40,0x9a0d41982e06092015962f660dc186f4e95d24b0728550b4812260f080b4a92ced256d4ac000700816,0x135809a8be01483ed05cc3962e128a560d21aa0425901695259c0913071ee45db38b000700840,0x1c7ecfbdfbbf1500065fc0de7caee80acb32a85a46c81096405a549670244c1d93495b52b24e38b000700834,0x1c7e0fbdf73f150006575014968f95dd18471c056598d91aa378084b2692b6a56016953289d91542ce5a409130938ed9c58003804,0x41b5042744059faa182ce0489800e96ae2de0bb1736000e0e04868,0x5e142060307090720a876055a4bed0d41a432b6802cdc12516d6da550b39690244c0071b237107d92c24790e8a104b5782ec5cd80038381a9a85416,0xf85940014c2a350702e46,0x4b802c108084b774459c0913001d2d5c5bc1762e6c001c1c0d4d42a,0x421036b7df63eb7dac9df096e02a05820844084041b54b9382550b39690244c00742096b07dc5bc1762e6c001c1c0d4486a,0xb681002c10c359670244c0074b5716f05d8b9b000706b16,0xccba5d52ec001c1c0d4d224,0xb681002c104329670244c0074b5716f05d8b9b000706b0e,0x9792d9dd01597a550b4c1f000707035,0x2ea1a07a068412d4d91b85352f9b680038380b1562664] ++ [0xc2617008290700084162fc54ca50,0x178606c8dc29a97cdb61dbed6d0dc1e442096a000e0e02c2a5344ca24f,0x7dee4328630be1700038380b0a94c58,0x13000bcbf0d41a40913001c6c8dc29a6dad261dbed6d0dc1e442096b0ce613947b72f9dd3c1762e6c001c1c1082d10,0x13000bcbf0de1b80cbe102d30e19cc2876d25f6b686e0f21edb946da59c0913001d0825a9b2370a6a5f4b65d4ee9e0bb1736000e0e08416,0xf8a5c3e12dc0580c842086042622ea96cee8b381226003a5acbe716f05d8b9b000707042,0x4c1672f6db54be1de9280ca0b0cc8600b0652ce0402081598a550b4c1f01d2d409130716f05d8b9b000707024,0x4c1672e8809cc64940650c20b020058778ee0821983281598a56e0fb1c2fa570aa1672d20489800e96ae3dc8b8b782ec5cd8003838,0x188587f9030022a5d2f8b0c258,0xdc2b51f0840c4123ee05e6424a64a7061036d0d21a8360166d331cb381226003a5aaff6930edf6ace6ff09e11bc1762e6c001c0b100586a,0x65312ae0045cd64e,0xc42a852a19c006a02cda6639670244c0074b55fed25673c1762e6c001c0b1005850,0x661342502f32e654c984709dbfc206da1a4358166d331cb381226003a5ac3b7dab39e0bb1736000e058802c,0x3708a10818380c94e08196fca1600be97cc04e663952ccd240a3415feb39cc17002aee8aa1698405942f8650d41ac360166d331cb381226003a5ab8f722ed9e0bb1736000e4342c25,0x1edbc6028da9c9b9099a59663bb6000721a16,0x3e27c2f180a16e28ae380c8154308490594202c10421043021338aa1672d20489800e96b31ddb38b782ec5cd800390d,0x1b481002c100314cf98e03a5a8122ce4c1c5b9b762f04001c,0x91d63ab3e6ea8001647011c064,0x60fa4d1752ea1d394e69c0488b907032edd0c20b0224c6680002c3987010ba46,0x221415026064c8aaf3880488810622a05a693d40224c5b51622c88b40ab983985a1ca38f7233400016158e46804,0xca1855e7100b0120aa1502580e9a6055169cc7305a008931728e6dd8bc19a0000b0ac7234,0xac8b0a814c0b143270594b401126334000162191e001e,0x54bb17502c130258129aa5a0089319a0000b10c8f00,0xa9762ea001e90e1e44,0x6e23c4689312000168d8f874c4,0x3e403932a21c45888d2c09c159b05980a31e2e25960236a01d358b6cd4729271c7b9176cf05d8b9b9a0000b0ac731786c6e163e,0x7c80726544388b111a5c0493934000160245c7426,0xcb44686d3400048b9007427,0x9b536c0a17002b3648010b2044280b4d72ca5a00893101d358b6cd4728ed9e0bb17373400016158e6110f,0x69a0640a23a4728b91481620241c834dc2ca0449880e9ac5b66a39476cf05d8b9b9a0000b0ac7308,0x885054099536d4441f337a70a0648a8112620589c2af38804a6e80e9ac5b66a39471ee45e0bb17373400016158e61c3a,0x26accad0149bcde9c2be60324408a815916594b4011262da8074d6388abca1b9402c4e0094dd2db351c7b9176cf05d8b9b9a0000b0ac730d,0x37a026e15f33976820664610f2264466f81655e7109c0129ba03a6b16d9a85a0089316d4e51c7b91736ec5e0cd0000585639,0x91922c0910f20005a6bc902ca5a0089319a0000b10e150f,0x1629c4e0091101ff384089317290b6704d000058570a,0xcb257bef988501235c059f02290273898e15c2fb381b5011263341c8b8f000585660,0x30d1a0900e9c64240b4d6024fa5f03d67aa6b9148139c4c70be95c9c0e51b5011262e6dd8bc171ee46680002c2b,0x6a9af00e096055dd1680224c6722ff612e6dd8bc19a0000b1721025,0x23902c0661cbbb7caf31ea39f7640388384b20c04498ce4613395cdbb178334000162f972110e,0x661c90a799238089319c934000161c0fe1024211acce04,0x3dd0390b9ef01702d0e5f8a804300642684c09f080074e763a70a600159cd394b436d80804498c0e370e8a722ff612c598bc9c736ec5e0cd00005870652fc54b908,0x1af34a35403a6b1c329c04a74316612eb5cace4736ec5e08002c383297e2a5c,0x490097358089319a0000b4208700,0x22a0580a819878f1df5396042075f1b5e6dcda1cf39f35403a751680224c5d14e47bec95cdbb178334000161c1821043,0x748e09e4280cbea9d604498bdf64ae6dd8bc19a0000b0e0c108,0x3ea0321640b00e29cd389c0129d8c95ef811262eb5cace4736ec5e0cd0000587060,0x6dd0e4d501901c4566b01691850dcd14e55e7109c1680224c5d6b959c8e6dd8bc19a0000b0e0861e,0x10602c0561e3c772c0840eb6f6bcdb9b44ab73ce7cd500e9d404a771680224c5d14e4736ec5e0cd0000587043,0x313a6094ed41d3bc00161c194bf15,0x123c0710d21240c27011262e6dd8bc19a0000b10a2908,0x3c403ae79cf9aa6b80382c0163865389c0129e204498bad72ae8a724ef736ec5e0cd0000587114,0x21901787cf140c9c355e710090570b2131b6811263038dc2606e203a103cc794dba1b81c796eea77c38819011d14e49a1271e0bb1736000b0e0bd10,0x13c0c8127c286105b8d02d3cdf680e6dcf321bbde0390e2063cb80804498ba29c8eea77b9b762f064e4d000058705e,0x2c8e5058022266,0x178230400b3e1494db6071b840d3c27a4f2876fb5b4370791082474ef74539000161c446266a,0xbc1050c059312180333d82684f6da04498c0e37081a784f49e403a1dbed6d0dc1e442091d3bdd14e49eaf05d8b9b9a0000b0e22308,0x2c5389c0129eeeb5cace4000587111,0x1d6e0f11b43ed9c8000b2987cac,0x26203205c2c85778b080073c9876e7e7cc3d386abce236d0224c6071b874539277a069e13d2794f8736ec5e0cd000058701e,0x370da1aa9486939e7cbe573eec80710b09804a7d4f89e8eea77ba20224c67239b762f06680002c38] ++ [0x1c811031e5c049393400016120d1165e,0xcc3f7ca0627e40b7a8ec80a00e204428261650224c5cac3a78d3ee723ed8766110520e7753c5db39b762f06680002d082a1a48510,0x7220c4080a0600b40b7a88b40a104032f94b2c040224c5cac3a78d3ee723ed8766110520e7753c67acfd841271db4d00005a105434908ac5f,0x9f902cb68164793fa723ed876eea7e8002d082a1a48456,0x9f8062031c264a0500c84a09e039d94ff9eb3f678bba41c828c21650224c5cac3a78d3ee723ed876ed9cdbb1783340001684150d242,0x11e0167caedc0ccf520e4180ab966bcec8074eaa010e4b40112633927dbed876e6dd8bc19a0000b420a83f,0x4080a0163985d4b89442ca04498b959c93eddb4d00005a103e,0x3902605817815031b8bcb6db0120742009aee94d24a0328600b22d028128b2b953093aa7dcf509813c071aa6dd406814e40224c64e4d0782ec5cdbb60005a105e,0x7206c0b02f01e0440f40c062819c2494c940ca1802ca69168149ea8390518409a1282784c09d3aa1000e354dba80d022cadb602011262e56074e49f7271db39b762f06680002d08,0x28518c24d60a6594089319f6058a73ad72b3909c012a08eda680002d00,0x1150320561c9842e25a008931388abc0b14e75ae549c353025411b71aa01d416723c1762e6e680002c36,0x17c8183868390548c2244440a50662ca6a1d34a6dcd4daf34e35403a8281629c4e00950478d3edd6b959c8044b4165262ed9cdbb17833400016,0x1071741c0105,0x2ac80c21710043c8236,0x14302a5fca2814a1322ddb0006a3986c3c3c33,0x286055e198571d4280039868d61e1e,0x50b024330658c4a10001ac407306,0x7d00600a2f96125c5db0006a392d8ce1b1502194c23e,0xf580c4db7d00517f97035ac30cb2fe76c001a8e4350d8ac5c0840,0xa18428aed800351c8ce1a42,0x7cc04de701973aad5599b755e710070121f61187b8d902a5c0ad13e71ee45cdbb178342001100d10c7e36,0x1334e54c090f71b2599c9b8f72342001101d0ac5b0e,0x28700e1bc1087a81202b42e88ba67380528813ea1ec3008d0c736ec5e0d0876d3400035880e61a3f,0x286afe32c038210f502450e8950f35ac3008d0c736ec5e0d089a0001ac40730d,0x2aee984aff79cbf0dc81955e710090e31aa3e28993e02343268508000d62039,0x1139e744e85d039f354038098461ef231cd15c2fac709f19a7469a8db39b762f05c7b91a1000880e0341e,0x1e381503cb45d13a073e6a9cf01301c3486c842025455353a33346d89f15c2fac71c7b91736ec5e0d0800440701a,0x61fcbfa7f6ecdd83af377231dd3477daca96c3f4032e69579c401c048670cc19e0f462011a2d342843c1762e6e838022038,0x145e8a0006b10,0x59c693800444701e,0xcbb54740033c5c0844,0x23768ecdcf3a273e6a809a7a2b85f58e3e071ee440038858108c3c,0x69153bd77c6f10dbae7740568d81b7787040cbbf422840a221828405a8d00e1860f0608c618e32008cf50254668c39b762f06844d0000d4701b,0x3cf5dcf3a2740e7cd501502630c6095c2fac709f19a7469a8db3b271ee468400071080d1040906,0x79ebb9e744e81cf9aa36cec800380d0107c2a,0x181e4be809d1e5f2c24ae17d6386b4cd26a36c6597f50871ee44003884068083e,0x926e880c8131b43c40ad1fa3a570beb1c27c669d1a6a36c5090c50771ee4684000ce38840688c04,0xc380c8150861061000ea40860a113e36ce8e8439b762f0400671c4203446,0x3a8d0411b535c0b5217464fa8e012a333d68c39b762f06840006a38,0xa71b702c50c9c0110243b020cd0a100088c00870e,0x26e99ce3932cc0502003f025231f02122f25080b4d76184fa91523a30e3dc8bb6a10001ac00861a,0x10c01902c7109c01207c0f27ad08004460106,0x64dc9c4024114203cea1eeea9230c0234967ad18a45422680006b00,0x143c7c9430306dccc1f4332064a721802c7109c4f5a306b58652232cbf807526a10f05d8b9b000d4341e,0x2840580acd7a1b43c6b8f61b54609f1ad619488cb2fe01d49809527a10f05d8b9b000d43516,0x65dba189eb4629100ea4cf05d8b9b000d62e46,0x7b0f340c1c277483a6b8f41a8051a68194748b914816a534a0095275fc659861ad27d3d68c52201d49a843b6782ec5cd8006a1a,0x4d730ae380a34d18430c0c8124748b91493802d4a67ad18a4403a93011a54eda844d0782ec5cd8006b17,0x50b0243c0668c6a5604695522a113400035,0x7314b00040,0x3994b0003e,0x41f4b0003c,0x45b4b00044,0x518090151bc3ee8452ea5f4b6960022d10,0x5180a81219a31a8452ea5f4b6960022d06,0x29901139a05a98cd0a594c00116,0x7a8bf0088cc02c8624601928cabce252c9a14229852da5f4cc001e,0x254d00109,0x39a0440b0c31b34b268530a6b420010e,0x569752fa5b4d80043] ++ [0x4154dc005a,0x41d4dc0062,0x7754dc0025,0x257a0f3de8bd2036700e08195fa0617e2fe32cf35ea00e1be1087a81679cf4ce6d3aa674e69c52c736ec5e0d35a114c0001a,0x119a14ec0107,0x62508a6b4f00110,0x525a7b4f00100,0x9eb4f40066,0x16a614f40047,0x39e0bb17374f80005,0x4315000068,0xee2964d0a81504006a,0x334fe99d42a8600]
theorem hr1 : replayK (blockedOfK ((([(1,false),(7,true),(12,false)] : List Lit).map Lit.flip).map Lit.key)) initDB 1156 tr1 = true := by decide +kernel
noncomputable def tr2 : List ℕ := [0x251280109,0x118971300107,0x80e250001882,0x745935e1440ca1821c82c0a1458a2054a110820a8480b10c8d313642c848af14a27c50004700e10,0x1c73cce00f90e1444b46989d216420023807,0x262a4718e090521a208c916807a23448676440148a25140c8154308490594202c4388610820a25a2745089f14a2bc4d909214011c,0xe46d8d91ae22c5391200130400c52,0x2e4b59e014440514c245167d1ba424858a113c004208018b24f25944a657,0x1289911c5444ecfe38c708df22e453566af1a90324248600211a84c10,0xdc40c34b68c03911c6446b18e3281602824c4909001f230b7b2528a61228a0a41c70a34c4d8a113e4248589c00809a88426,0x271a231c668cec70ae0160282484808f01e8d4e794530061228c4d8a113e4248589c002109c2208,0x45d03604d08a108c66798e15c02c0504a89212023c0799c31e03a471c128a600c245144923626c5089f21242c4e8d200809a88411,0x4d8e15c8ac0500c1022004240b33b698039211af3025ecbd48f449234e120e415144c218028ac962844f90921626c6900404d442,0x47835403a390150264188017a2f6604d795c2fac7234c528af212428020243138407110,0x44603991c5902d246481af8d313401013509c2038,0x519221642514227800d4101c91a1a06,0x33b69803a4990102a50a481af9251a6424858a515c01013509c2046,0x132be6a80a47869a5e8bd9812e0d063cc5089e003509c203985c348004,0x288ef1d9a14758e91cc000620040742c,0x4960260523921601d2563cb412e00548310220005a4a49235e604bd97a92114227c698a515e4248589a00809a84e10,0x5080b01512424626c528af212428008702,0x71cf33a67234802020c,0x22d818028dc62c45964260da580e484c94d792e2028480b10602ad164b80f9332624845089f1a626c8590915e2944e00404d407,0x32344724e4d0162024180ab4592e03e4c490933136424858a515e27002026a,0x251322244f1c63846f4468800010031087026,0x2512c5444f155bab7248204e4e220446050c014502a41c8212c0331710c2124165e4a117a2f66050b45089f14a2bc8490a00358400c46,0x663ec7c48204d11c916385f4ae17a2f66048510002d2764dc859091340101080184e38,0x28610a2c5089e0018c347242,0x24b0130291ca3cb412e00564fc9e2f45ecc0a162004088301693b26e2844f8a515e42c8489a00808400c27,0x93927c0ab459404188101693a85a4dc528af21242c4d004042006,0x9cd52418c517e304618bc0580a90a20e0663e47b68b13629457909214006b080104c38,0xca184160588210289b21242800d70c,0x24fc51004347242,0xca184160588390689b21242800d70e,0xcb446864280b14202b2964d80e9426be4248589b14a2bc69004042043,0x47a35404c0c9002140599db4c9451f18e15c9486025300e9426bcc097b2f528e4dc8490b136348020210,0x328610581612824807ca793726626c8490b1380101,0x15c8490b2a00102,0x24c859092a0010a,0x254859092a0010c,0x25c859092a0010e,0x264859092a00110,0x274859092a00114,0x27c859092a00116,0x284859092a0011a,0x1689b2b40047,0x2852c40040,0x2f32c40028,0x4172c40066,0x4312c40068,0x56564578a52c80043,0xccb495f2d4006b,0x3012d8002e,0x4152d8005a,0x41d2d80062,0x1c296f2d8005c,0x64b2dc0060,0x4a49572d80039,0x3832dc0080,0x2b92f4002c] ++ [0x1b420912434b097d2c4000c,0x7c4e9533000011,0x2f53040020,0x2f73040022,0x3033040024,0x2464b696f3040026,0x4e554b89892ce62cc297f30c002b,0x1124b696f3140006,0x24298331c0064,0x189772ea574bc973320005f,0x8ad31a60cc899200]
theorem hr2 : replayK (blockedOfK ((([(1,false),(7,false),(12,true)] : List Lit).map Lit.flip).map Lit.key)) initDB 1156 tr2 = true := by decide +kernel
noncomputable def tr3 : List ℕ := [0x251280109,0x118971300107,0x90112c0064,0x9031340068,0x8fd15c005e,0xcc8390f1f00117,0x83c85909224010e,0x854859092240110,0x86c859092240114,0x1689b22c0047,0x2852340040,0x56454578a52380043,0x41523c005a,0x41d23c0062,0x62434919212224647f90400]
theorem hr3 : replayK (blockedOfK ((([(1,true),(12,true)] : List Lit).map Lit.flip).map Lit.key)) initDB 1156 tr3 = true := by decide +kernel

theorem br_atom (idx : ℕ) (raw : Raw) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hraw : ∀ t ∈ raw, t.1 < 8 := by decide)
    (hm : matchOKFast raw ⟨idx, 1⟩ = true := by decide +kernel) :
    assignment rows 127 (fun j => gap a j) (flagAssign a 8 127) idx = true ↔ evalRaw a raw = 0 :=
  atom_iff (k := 8) (by decide) rows 127 a h0 (flagAssign a 8 127) raw hraw ⟨idx, 1⟩ (matchOKFast_sound raw ⟨idx, 1⟩ hm)

theorem S8_a : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 8) → a 0 = 0 → (Finset.range 8).gcd a = 1 → 14 ≤ a 7 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ a 1 + a 3 = a 5 ∧ ¬ (a 1 + a 4 = a 7)) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 5) ∧ a 1 + a 4 = a 7) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 4 = a 7)) →
    17 ≤ (restrictedSumset ((Finset.range 8).image a)).card := by
  intro a ha h0 hg hl hb
  have b1 : assignment rows 127 (fun j => gap a j) (flagAssign a 8 127) 1 = true ↔ a 1 + a 2 = a 3 := by
    have hv := br_atom 1 [(1,1),(2,1),(3,-1)] a h0; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  have b7 : assignment rows 127 (fun j => gap a j) (flagAssign a 8 127) 7 = true ↔ a 1 + a 3 = a 5 := by
    have hv := br_atom 7 [(1,1),(3,1),(5,-1)] a h0; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  have b12 : assignment rows 127 (fun j => gap a j) (flagAssign a 8 127) 12 = true ↔ a 1 + a 4 = a 7 := by
    have hv := br_atom 12 [(1,1),(4,1),(7,-1)] a h0; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  rcases hb with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1⟩
  · apply orderedBase _ _ hr0 a ha h0 hg hl
    intro lit hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 fun h => c0 (b1.1 h)
    · exact Bool.eq_false_iff.2 fun h => c1 (b7.1 h)
    · exact Bool.eq_false_iff.2 fun h => c2 (b12.1 h)
  · apply orderedBase _ _ hr1 a ha h0 hg hl
    intro lit hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 fun h => c0 (b1.1 h)
    · exact b7.2 c1
    · exact Bool.eq_false_iff.2 fun h => c2 (b12.1 h)
  · apply orderedBase _ _ hr2 a ha h0 hg hl
    intro lit hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 fun h => c0 (b1.1 h)
    · exact Bool.eq_false_iff.2 fun h => c1 (b7.1 h)
    · exact b12.2 c2
  · apply orderedBase _ _ hr3 a ha h0 hg hl
    intro lit hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact b1.2 c0
    · exact b12.2 c1

end FLTrial

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1_H3_R1.H1 := FLTrial.S8_a
