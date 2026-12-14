import OMAReductions.R_arxiv_2402_01471_R3_H4_R1_H3_R1
import Mathlib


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

def rupGo (blocked : Nat) : List Clause → Bool
  | [] => false
  | c :: rest =>
    match c.filter (fun l => !blocked.testBit l.key) with
    | [] => true
    | [l] => rupGo (block blocked l.flip) rest
    | _ => false

theorem dead_flip {v : Nat → Bool} {l : Lit} (h : TrueLit v l) : ¬ TrueLit v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLit, Lit.flip]

theorem rupGo_sound (v : Nat → Bool) (db : List Clause) (blocked : Nat)
    (hb : Dead v blocked) (hd : ∀ c ∈ db, SatClause v c) (h : rupGo blocked db = true) :
    False := by
  induction db generalizing blocked with
  | nil => simp [rupGo] at h
  | cons c db ih =>
    obtain ⟨l,hl,ht⟩ := hd c (by simp)
    have hmem : l ∈ c.filter (fun x => !blocked.testBit x.key) :=
      List.mem_filter.mpr ⟨hl, by
        have hn : blocked.testBit l.key ≠ true := fun k => hb l k ht
        simp [Bool.eq_false_iff.mpr hn]⟩
    cases he : c.filter (fun x => !blocked.testBit x.key) with
    | nil => rw [he] at hmem; simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
        have hlx : l = x := by rw [he] at hmem; simpa using hmem
        have ht' : TrueLit v x := hlx ▸ ht
        exact ih (block blocked x.flip) (block_sound hb (dead_flip ht'))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simpa only [rupGo, he] using h)
      | cons y ys => simp only [rupGo, he, Bool.false_eq_true] at h

def blockedOf (c : Clause) : Nat := c.foldl block 0

theorem foldl_block_sound (v : Nat → Bool) (c : Clause) (b : Nat) (hb : Dead v b)
    (hc : ∀ l ∈ c, ¬ TrueLit v l) : Dead v (c.foldl block b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons l c ih =>
    exact ih _ (block_sound hb (hc l (by simp))) (fun x hx => hc x (by simp [hx]))

def fallback : Clause := [(0,true),(0,false)]

theorem fallback_sat (v : Nat → Bool) : SatClause v fallback := by
  cases h : v 0 with
  | false => exact ⟨(0,false),by decide,h⟩
  | true => exact ⟨(0,true),by decide,h⟩

inductive Trie where
  | empty
  | node (c : Clause) (left right : Trie)

def Trie.get : Trie → Nat → Clause
  | .empty, _ => fallback
  | .node c left right, i =>
    if i = 0 then c
    else if i % 2 = 1 then left.get (i/2) else right.get ((i-1)/2)

def Trie.put : Nat → Trie → Nat → Clause → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,l,r) := match db with
      | .empty => (fallback,.empty,.empty)
      | .node old l r => (old,l,r)
    if i = 0 then .node c l r
    else if i % 2 = 1 then .node old (l.put fuel (i/2) c) r
    else .node old l (r.put fuel ((i-1)/2) c)

def Trie.Sound (v : Nat → Bool) : Trie → Prop
  | .empty => True
  | .node c l r => SatClause v c ∧ l.Sound v ∧ r.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    SatClause v (db.get i) := by
  induction db generalizing i with
  | empty => exact fallback_sat v
  | node c l r ihl ihr =>
    obtain ⟨hc,hl,hr⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact hc
    · exact ihl hl _
    · exact ihr hr _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : Clause) (hc : SatClause v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨hc,trivial,trivial⟩
    · exact ⟨fallback_sat v,ih Trie.empty trivial _,trivial⟩
    · exact ⟨fallback_sat v,trivial,ih Trie.empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2⟩
    · exact ⟨h.1,ih _ h.2.1 _,h.2.2⟩
    · exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

def initial (db : Trie) (i : Nat) : List Clause → Trie
  | [] => db
  | c::cs => initial (db.put 20 i c) (i+1) cs

theorem initial_sound (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List Clause)
    (hd : db.Sound v) (hc : ∀ c ∈ cs, SatClause v c) :
    (initial db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def decLits : Nat → Nat → Clause × Nat
  | 0, n => ([], n)
  | f+1, n =>
    let k := n &&& 511
    if k == 0 then ([], n >>> 9)
    else let r := decLits f (n >>> 9); ((k >>> 1, k &&& 1 == 1) :: r.1, r.2)

def decHints : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n =>
    let h := n &&& 1023
    if h == 0 then [] else h :: decHints f (n >>> 10)

def decStep (n : Nat) : Step :=
  let (c, m) := decLits 24 n
  (c, decHints 80 m)

def replay (u : Nat) (db : Trie) (i : Nat) : List Nat → Bool
  | [] => false
  | s :: rest =>
    let (c, hints) := decStep s
    if rupGo (u ||| blockedOf c) (hints.map db.get) then
      if c.isEmpty then true else replay u (db.put 20 i c) (i+1) rest
    else false

theorem replay_sound (v : Nat → Bool) (u : Nat) (hu : Dead v u) (db : Trie) (i : Nat)
    (steps : List Nat) (hd : db.Sound v) (h : replay u db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replay] at h
  | cons next rest ih =>
    simp only [replay] at h
    rcases hd_eq : decStep next with ⟨c, hints⟩
    rw [hd_eq] at h
    dsimp only at h
    split at h
    next hr =>
      have hc : SatClause v c := by
        by_contra hn
        apply rupGo_sound v (hints.map db.get) (u ||| blockedOf c)
        · apply dead_lor hu
          apply foldl_block_sound
          · intro l hl; simp at hl
          · intro l hl ht; exact hn ⟨l,hl,ht⟩
        · intro e he
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
          exact db.get_sound v hd j
        · exact hr
      cases c with
      | nil => simp [SatClause] at hc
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

def decTerms : Nat → Nat → List (ℕ × ℤ)
  | 0, _ => []
  | f+1, n =>
    if n == 0 then []
    else
      let c := (n >>> 8) &&& 15
      (n &&& 255, if c < 6 then (c : ℤ) else -((c - 5 : ℕ) : ℤ)) :: decTerms f (n >>> 12)

def decConf (n : Nat) : Conflict :=
  let tgt := n &&& 255
  ⟨tgt, if tgt == 0 then 0 else if (n &&& 256) != 0 then 2 else 1, decTerms 10 (n >>> 9)⟩

def Conflict.clause (w : Conflict) : FreimanLevFastRup.Clause :=
  (if w.target = 0 then [] else [(w.target, true)]) ++ w.terms.map (fun t => (t.1, false))

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def assignment {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dot (rows i) x = 0) else external i

def checkConflict {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (w : Conflict) : Bool :=
  let comb := linComb rows w.terms
  w.terms.all (fun t => decide (t.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      decide (w.target ≤ limit) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem certifiedConflict {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (w : Conflict)
    (hw : checkConflict rows limit w = true) :
    SatClause (assignment rows limit x external) w.clause := by
  classical
  unfold checkConflict at hw
  dsimp only at hw
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  by_contra hn
  have hz : dot (linComb rows w.terms) x = 0 := by
    apply linComb_zero
    intro t ht
    have hmem : (t.1, false) ∈ w.clause :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have nh : assignment rows limit x external t.1 ≠ false := fun h => hn ⟨(t.1, false), hmem, h⟩
    have htr : assignment rows limit x external t.1 = true := Bool.eq_true_of_not_eq_false nh
    simpa [assignment, hw.1 t ht] using htr
  have hb := hw.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hn', j, _, hj⟩ := hb
    have hp : 0 < dot (linComb rows w.terms) x := by
      unfold dot
      apply Finset.sum_pos'
      · intro i _; exact mul_nonneg (hn' i (List.mem_finRange i)) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · rw [if_neg ht] at hb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hle, hs⟩, he⟩ := hb
    have hrow : linComb rows w.terms = fun j => w.scale * rows w.target j :=
      funext fun j => he j (List.mem_finRange j)
    rw [hrow] at hz
    simp only [dot, mul_assoc, ← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hmem : (w.target, true) ∈ w.clause := by simp [Conflict.clause, ht]
    have nh : assignment rows limit x external w.target ≠ true := fun h => hn ⟨(w.target, true), hmem, h⟩
    exact nh (by simp [assignment, hle, dot, hzero])

theorem no_model {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List Clause)
    (units : List Lit) (confs : List Conflict) (trace : List Nat)
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x external) c)
    (hu : ∀ l ∈ units, TrueLit (assignment rows limit x external) l)
    (hconf : confs.all (checkConflict rows limit) = true)
    (hcheck : replay (blockedOf (units.map Lit.flip))
      (initial .empty 1 (base ++ confs.map Conflict.clause))
      (base.length + confs.length + 1) trace = true) :
    False := by
  refine replay_sound (assignment rows limit x external) _ ?_ _ _ trace
    (initial_sound _ .empty 1 _ trivial ?_) hcheck
  · apply foldl_block_sound
    · intro l hl; simp at hl
    · intro l hl
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hl
      exact dead_flip (hu u hu')
  · intro c hc
    rcases List.mem_append.mp hc with hh | hh
    · exact hbase c hh
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hh
      exact certifiedConflict rows limit x hx external w (List.all_eq_true.mp hconf w hw)

end FreimanLevCertified

/-!
Bridge from a normalized finset to explicit index pairs (for the Freiman–Lev base certificate).
Self-contained; the restricted sumset is the site's definition, copied verbatim.
Indices are natural numbers; `a` is strictly increasing on `[0, k)`.
-/

namespace OMA.FLBridge

open Finset

/-- The site's restricted sumset (same as `OMA.S_arxiv_2608_04760.restrictedSumset`). -/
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

def rowTable : List ℕ := [
  0x294a5290a6,0x294a5210a6,0x294a4210a6,0x29484210a6,0x29084210a6,0x21084210a6,0x294a5214a6,0x294a4214a6,
  0x29484214a6,0x29084214a6,0x21084214a6,0x294a4294a6,0x29484294a6,0x29084294a6,0x21084294a6,0x29485294a6,
  0x29085294a6,0x21085294a6,0x290a5294a6,0x210a5294a6,0x214a5294a6,0x294a5214c6,0x294a4214c6,0x29484214c6,
  0x29084214c6,0x21084214c6,0x318c631485,0x294a531485,0x294a631485,0x294c631485,0x298c631485,0x294a4294c6,
  0x29484294c6,0x29084294c6,0x21084294c6,0x318c629485,0x294a629485,0x294c629485,0x298c629485,0x29485294c6,
  0x29085294c6,0x21085294c6,0x318c529485,0x294c529485,0x298c529485,0x290a5294c6,0x210a5294c6,0x318a529485,
  0x298a529485,0x214a5294c6,0x314a529485,0x294a4298c6,0x29484298c6,0x29084298c6,0x21084298c6,0x318c629085,
  0x318c6290a5,0x294a629085,0x294c629085,0x298c629085,0x294a6290a5,0x294c6290a5,0x298c6290a5,0x29485298c6,
  0x29085298c6,0x21085298c6,0x318c529085,0x318c5290a5,0x294c529085,0x298c529085,0x294c5290a5,0x298c5290a5,
  0x290a5298c6,0x210a5298c6,0x318a529085,0x318a5290a5,0x298a529085,0x298a5290a5,0x214a5298c6,0x314a529085,
  0x314a5290a5,0x29485318c6,0x29085318c6,0x21085318c6,0x318c521085,0x318c5210a5,0x318c5214a5,0x294c521085,
  0x298c521085,0x294c5210a5,0x298c5210a5,0x294c5214a5,0x298c5214a5,0x290a5318c6,0x210a5318c6,0x318a521085,
  0x318a5210a5,0x318a5214a5,0x298a521085,0x298a5210a5,0x298a5214a5,0x214a5318c6,0x314a521085,0x314a5210a5,
  0x314a5214a5,0x290a6318c6,0x210a6318c6,0x318a421085,0x318a4210a5,0x318a4214a5,0x318a4294a5,0x298a421085,
  0x298a4210a5,0x298a4214a5,0x298a4294a5,0x214a6318c6,0x314a421085,0x314a4210a5,0x314a4214a5,0x314a4294a5,
  0x214c6318c6,0x3148421085,0x31484210a5,0x31484214a5,0x31484294a5,0x31485294a5,0x294a529486,0x294a529087,
  0x294a521088,0x294a421089,0x294842108a,0x290842108b,0x210842108c,0x210842108d,0x290842108c,0x294842108b,
  0x294a42108a,0x294a521089,0x294a529088,0x294a529487,0x294a529466,0x294a529086,0x294a518c68,0x294a421087,
  0x2946318c6a,0x2908421088,0x18c6318c6c,0x210842108e,0x290842108d,0x294842108c,0x294a42108b,0x294a52108a,
  0x294a529089,0x294a529488,0x2108421089,0x28c6318c6c,0x2948421088,0x294a318c6a,0x294a521087,0x294a528c68,
  0x294a529446,0x294a528847,0x294a521086,0x294a210849,0x294421084a,0x2908421087,0x108421084c,0x210842108f,
  0x290842108e,0x294842108d,0x294a52908a,0x294a52108b,0x294a42108c,0x294a529489,0x18c6318c6e,0x2908421089,
  0x2946318c6c,0x294a421088,0x294a518c6a,0x294a529468,0x108421084d,0x288421084c,0x2948421087,0x294a21084a,
  0x294a510849,0x294a529447,0x294a529426,0x294a528c66,0x294a508428,0x294a421086,0x294210842a,0x28c6318c68,
  0x84210842c,0x2108421090,0x290842108f,0x294a52948a,0x294a52908b,0x294a52108c,0x294a42108d,0x294842108e,
  0x210842108a,0x28c6318c6e,0x294a318c6c,0x2948421089,0x294a528c6a,0x2108421088,0x288421084d,0x294421084c,
  0x294a528849,0x294a51084a,0x2108421087,0x284210842c,0x294a10842a,0x2946318c68,0x294a528428,0x294a529406,
  0x294a528007,0x294a500008,0x294a000009,0x2948421086,0x280000000b,0xc
]

def rows (i : ℕ) : Row 8 := fun j =>
  match rowTable[i-1]? with
  | none => 0
  | some w => (((w >>> (5 * j.val)) &&& 31 : ℕ) : ℤ) - 5

def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)

def R (v rs : List ℕ) : Source := .ray v (rs.map (⟨·, -1⟩))
def F (t : ℕ) (rs : List ℤ) : Source := .fresh t (rs.map fun z => ⟨z.natAbs, if 0 < z then 1 else -1⟩)
def C := Source.capacity

theorem orderedBase (srcs : List Source) (units : List Lit) (confs trace : List ℕ)
    (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9))
    (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l)
    (hs : srcs.all checkSource = true := by decide +kernel)
    (hc : (confs.map decConf).all (checkConflict rows 222) = true := by decide +kernel)
    (hr : replay (blockedOf (units.map Lit.flip))
      (initial .empty 1 (srcs.map (Source.clause 222) ++ (confs.map decConf).map Conflict.clause))
      ((srcs.map (Source.clause 222)).length + (confs.map decConf).length + 1) trace = true := by decide +kernel) :
    20 ≤ (restrictedSumset ((range 9).image a)).card := by
  by_contra! hsmall
  refine no_model rows 222 (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 9 222) (srcs.map (Source.clause 222)) units (confs.map decConf) trace ?_ hu hc hr
  intro c hc'
  obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hc'
  exact Source.sat (by decide) a ha h0 hg hl hsmall (by omega) rows 222 s
    (of_decide_eq_true (List.all_eq_true.mp hs s hs'))

theorem br (a : ℕ → ℕ) (h0 : a 0 = 0) (raw : List (ℕ × ℤ)) (idx : ℕ)
    (hr : ∀ t ∈ raw, t.1 < 9 := by decide)
    (hm : MatchOK (k := 9) rows 222 raw ⟨idx, 1⟩ := by decide +kernel) :
    assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) idx = true ↔ evalRaw a raw = 0 := by
  simpa using atom_iff (k := 9) (by decide) rows 222 a h0 (flagAssign a 9 222) raw hr ⟨idx, 1⟩ hm

def srcs0 : List Source := [
  R [0,1,2,3,4,5,6,7,8] [127,128,129,130,131,132,133],R [0,1,2,3,4,5,6,7,9] [127,128,129,130,131,132,134],
  R [0,1,2,3,4,5,7,8,9] [127,128,129,130,136,135,134],R [0,1,3,4,5,6,7,8,9] [140,139,138,137,136,135,134],
  R [0,1,2,3,4,5,6,7,10] [127,128,129,130,131,132,148],R [0,1,2,3,4,5,7,8,10] [127,128,129,130,136,135,148],
  R [0,1,2,3,4,5,8,9,10] [127,128,129,130,150,149,148],R [0,1,3,4,5,6,7,8,10] [140,139,138,137,136,135,148],
  R [0,1,3,4,5,6,8,9,10] [140,139,138,137,150,149,148],R [0,1,4,5,6,7,8,9,10] [154,153,152,151,150,149,148],
  R [0,1,2,3,4,5,6,7,11] [127,128,129,130,131,132,168],R [0,1,2,3,4,5,7,8,11] [127,128,129,130,136,135,168],
  R [0,1,2,3,4,5,8,9,11] [127,128,129,130,150,149,168],R [0,1,2,3,4,5,9,10,11] [127,128,129,130,170,169,168],
  R [0,1,3,4,5,6,7,8,11] [140,139,138,137,136,135,168],R [0,1,3,4,5,6,8,9,11] [140,139,138,137,150,149,168],
  R [0,1,3,4,5,6,9,10,11] [140,139,138,137,170,169,168],R [0,1,4,5,6,7,8,9,11] [154,153,152,151,150,149,168],
  R [0,1,4,5,6,7,9,10,11] [154,153,152,151,170,169,168],R [0,1,5,6,7,8,9,10,11] [174,171,172,173,170,169,168],
  R [0,1,2,3,4,5,6,7,12] [127,128,129,130,131,132,194],R [0,1,2,3,4,5,7,8,12] [127,128,129,130,136,135,194],
  R [0,1,2,3,4,5,8,9,12] [127,128,129,130,150,149,194],R [0,1,3,4,5,6,7,8,12] [140,139,138,137,136,135,194],
  R [0,1,3,4,5,6,8,9,12] [140,139,138,137,150,149,194],R [0,1,4,5,6,7,8,9,12] [154,153,152,151,150,149,194],
  R [0,1,4,5,6,7,9,10,12] [154,153,152,151,170,169,194],R [0,1,5,6,7,8,9,10,12] [174,171,172,173,170,169,194],
  R [0,1,6,7,8,9,10,11,12] [196,197,198,199,200,195,194],F 3 [16,17,18],
  F 5 [21],F 6 [22,23,24,25,26,-27,-28,-29,-30,-31],
  F 7 [32,33,34,35,-36,-37,-38,-39],F 8 [40,41,42,-43,-44,-45],
  F 9 [46,47,-48,-49],F 10 [50,-51],
  F 12 [64,65,66,-67,-68,-69,-70,-71,-72],F 14 [79,-80,-81],
  F 15 [82,83,84,-85,-86,-87,-88,-89,-90,-91,-92,-93],F 17 [102,-103,-104,-105],
  F 19 [116,-117,-118,-119,-120],F 20 [121,-122,-123,-124,-125,-126],
  C [3,5,6,7,9],C [3,5,6,7,14],
  C [3,5,6,8,14],C [3,5,6,9,10],
  C [3,5,6,9,14],C [3,5,6,9,15],
  C [3,5,6,9,17],C [3,5,6,10,14],
  C [3,5,6,14,17],C [3,5,6,14,19],
  C [3,5,7,8,9],C [3,5,7,8,14],
  C [3,5,7,9,10],C [3,5,7,9,14],
  C [3,5,7,9,17],C [3,5,7,10,14],
  C [3,5,7,10,19],C [3,5,7,12,14],
  C [3,5,7,14,19],C [3,5,7,14,20],
  C [3,5,8,9,10],C [3,5,8,9,12],
  C [3,5,8,9,14],C [3,5,8,9,20],
  C [3,5,8,10,12],C [3,5,8,10,14],
  C [3,5,8,10,19],C [3,5,8,10,20],
  C [3,5,8,12,14],C [3,5,8,12,15],
  C [3,5,8,12,20],C [3,5,8,14,20],
  C [3,5,9,10,12],C [3,5,9,10,14],
  C [3,5,9,10,19],C [3,5,9,10,20],
  C [3,5,9,12,14],C [3,5,9,12,15],
  C [3,5,9,12,17],C [3,5,9,14,17],
  C [3,5,9,14,19],C [3,5,10,12,14],
  C [3,5,10,14,17],C [3,5,10,14,19],
  C [3,5,10,17,20],C [3,5,12,14,17],
  C [3,6,7,9,10],C [3,6,8,9,10],
  C [3,6,9,10,19],C [3,6,9,10,20],
  C [3,7,8,9,10],C [3,7,8,10,19],
  C [3,7,8,10,20],C [3,7,9,10,12],
  C [3,7,9,10,19],C [3,7,9,10,20],
  C [3,8,9,10,12],C [3,8,9,10,19],
  C [3,8,12,15,20],C [3,8,12,19,20],
  C [3,8,14,19,20],C [3,9,10,12,15],
  C [3,9,10,12,20],C [3,9,10,15,20],
  C [3,9,14,19,20],C [5,6,7,10,14],
  C [5,6,9,10,14],C [5,7,8,9,10],
  C [5,7,8,9,14],C [5,7,8,9,17],
  C [5,7,8,10,14],C [5,7,8,14,17],
  C [5,7,9,10,14],C [5,7,10,14,17],
  C [5,8,9,10,14],C [5,8,9,10,17],
  C [5,8,9,10,19],C [5,8,9,14,17],
  C [5,8,9,14,19],C [5,8,9,17,19],
  C [5,8,10,14,20],C [5,9,10,14,17],
  C [5,9,10,14,19],C [5,9,10,14,20],
  C [5,10,14,17,19],C [5,10,14,19,20],
  C [6,7,8,9,10]
]
def confs0 : List ℕ := [
  0x226c2200,0x22cc0e00,0xc56c3420e00,0xc5623ec2a21800,0x23822a22622021840e20285,0xc38226220218c0ec0236,
  0x23820e20280,0x23821840e20282,0x23840e20281,0x23822021840e20283,0x23822622021840e20284,0x23820e7f,
  0x300c0ec021c,0x28c226220c0ec021c,0x302e0ec021c,0x26622ac0e1c,0x262226c0e1c,0x252c30c2620e00,
  0xc30c2620e2023c,0xc30c2ac2621820e20243,0xc3042041840e20288,0x23022a226c0ec0237,0xc3022021820e8c,0x250c2000,
  0x240c1800,0x25cc2600,0xc4222ec262025b,0x242226c0236,0xc42c2621820246,0xc422202187f,
  0x24223c00,0x242c3000,0xe42c3822662061820284,0xe42c3862061820283,0xc2620e65,0xc442023c,
  0xc442262202182028b,0xc4442642041820e20287,0xc4422622041820e20289,0xc4422642041820e20288,0xc2020e5c,0x244c2620e18,
  0x24ac26c2021820246,0x24ac2ac262182024b,0x44a22e21820281,0x24a21820280,0xc2e2181c,0x24c22021820e2028a,
  0x24cc2ac2621820243,0x24cc262023c,0x24c42041820e20288,0x24c2202182028b,0x24c22041820e20289,0x24c22642041820e20287,
  0xc4c20e18,0xc5623600,0xc6023cc2ac2621820e00,0xc5e2024b,0x4fec8c21820e40284,0x28025600,
  0xd0025a22620200,0xd0022a2262022f,0xc5020245,0xc26c2020e2025b,0xc2020247,0x300c20c022c,
  0x26426000,0x25e25600,0xc4823600,0x24623600,0x24623ec2a00,0x290226c0200,
  0x250226c0241,0xc182023d,0x4fe25022a22621820e20286,0x4fe25021820e20288,0x4fe25022621820e20287,0xc962022f,
  0x25e45862021820e20285,0x264c2a00,0x226c2400,0x2ccc6400,0x4fe26422622021820e20286,0x518c6022021820e20286,
  0x252c3400,0xc66c5422000,0xc6626000,0x264c5e00,0x286252c0200,0xc5220246,
  0x51829422021820e402a8,0xc8c27800,0x29ec5e00,0x5182a2c6022021820e87,0x318c18c0e1d,0xc5a21822,
  0xc602202a,0x3182a222a21820e89,0x31621820e89,0x310c20c18c0e8b,0xd1827021820e56,0x254c2a21822,
  0xd18c6e22021820e61,0x33222622021820e95,0x27822622021820e8a,0x314c0e8b,0x33022a22622021894,0xd18cd2c9c22021820e37,
  0x2e8c9e00,0xceac9e20e00,0x3182ec29ec18c0e00,0x3162ee29ec18c0e00,0xcce2a000,0x2cc2a000,
  0x29e26600,0x2e8c6400,0xceac6421800,0x32a316ca0c2,0x2a0c2620e60,0x316310ca0226a8,
  0x31631029e226c2,0x32a318c66a8,0x2f2ccc00,0xd16310ef4eccc0e00,0x518d102f62cc20e00,0x516d102f82cc00,
  0x516d102fa2cc00,0x516d102fc2cc00,0xcea2ce00,0x3182ecccec1800,0x3162eeccec1800,0x2e82ce00,
  0xcec2d000,0x518d162d0c0e33,0xc8cc6e21800,0x32cc20c18c0e99,0xc8420e55,0x28023c00,
  0x2d0c7a26423a00,0xca026600,0x294c6e00,0x26ac3200,0xc8ac3020e00,0x28027800,
  0xc9628600,0x29428600,0xcfe21820e17,0x2fec1825,0x29ec6400,0xcc020e4a,
  0x280c3000,0xc4e23600,0x24423600,0xc5624800,0xc4c23600,0x25023c00,
  0xc8a25800,0xc8c25a00,0x28025a00,0x25024c00,0x24223e00,0x24223600,
  0x242c3200,0xc6225a00,0x250c3400,0xc6025600,0xc6225600,0x25223cc2600,
  0x25223e00,0x25424800,0x254c4600,0x25ec5400,0x25ec4600,0x250c4200,
  0x250c4400,0xc62c5422a00,0xc5822629,0x262c5822610,0xc522262c,0x250c3200,
  0x250c3000,0xc5e22a2267f,0xc522262207f,0x2a2c5442a2262208b,0xc302201d,0xc5422a2262208c,
  0x2aac665b,0x25423600,0xcce26600,0x2fe20280,0xcfe2ca26620261,0xc66c5422600,
  0x252c3200,0xc6625600,0x29e26000,0xccec5e20200,0x29425600,0xcfe25a22600,
  0xc8a23c00,0xc8c23cc2620e00,0xc8a27800,0xc8ac4422600,0x25223600,0x2cc26600,
  0x2e826600,0xcea26600,0xc3821817,0xc6c21846,0xc60c4621800,0xcee2d200,
  0xcb025a00,0x2a425a00,0x254c3400,0x25024e00,0x28024e00,0xc8a24e00,
  0xc8a24c00,0x26225210,0xc8a25a00,0x26425600,0x2a6c5200,0xcb2c5220200,
  0x2a4c5200,0xcb0c5220200,0x264c5400,0x2a2264c0200,0xc5420243,0xc862022a,
  0x2ba226c0e00,0x2a8c6e00,0x29ec8400,0xca0c8422600,0x24ec3a226c0e00,0xc8a23e00,
  0xc8ac3220e00,0x288226c0200,0x2a625a00,0xcb225a00,0xc46c3a22a226c0e00,0x248c3a22ac0e00,
  0x28423ec2a00,0x28423cc2ac2620200,0x2ae22ac0e00,0x2ac22a226c0ec0200,0x28425600,0x29ec5400,
  0x26025423c21840e20298,0x26025423c41840e20297,0xc60c54c2620e2025b,0x26025423c21820e20299,0x46065443c61860e202a8,0x46045423c22641840e20295,
  0x46045423c41840e20296,0x254218c0237,0x26025423c21820e9a,0x2d0c6023e218c0200,0x2d2c6023e00,0xca226022620e4028a,
  0xca22602262028c,0x32aca220294,0x23a41840e20289,0x23a22041840e20288,0xc54c3a226220c18c0e20251,0x25043a22661860e202a9,
  0x25043a61860e202aa,0x25043a22a22661860e202a8,0xcfcc2ac2620e2025b,0xcf423ac2a20e00,0x242226c1829,0x24243a22641860e20295,
  0xc2a20251,0xcc2c2620e20215,0x260c3ac1820261,0x32c22695,0x33220e98,0x332c029a,
  0x316314c7887,0x32cc2097,0x24e22622021820299,0xcb6c2620e20210,0xc8e20210,0x484460c3022641840e602a9,
  0x284260c3021820e40299,0x284260c3041840e40297,0x484460c3041840e602aa,0x684460e3061860e802c2,0x2fe2d0c0e50,0x294c2620232,
  0x3102fe29420294,0x3102fecce22620e202a8,0xcec2d200,0xcea2d200,0x2e82d200,0x3102fe29e226202a8,
  0xc64c2620e20260,0x26423600,0x25024800,0x250c4600,0x3162d225ec26c0ec0200,0x354d162f2c5e22620200,
  0x354d16cf4c5e22620200,0x310f00c18c0e20228,0x300cb421840e20288,0x500c8a21820e88,0x50026a20e88,0x500cb2c2621840e88,
  0xcfc280c6400,0xcf8280c6400,0xcf6280c6400,0x2f2280c6400,0xcfa280c6400,0xcf4280c6400,
  0x284266c2620210,0xca2266242c1820210,0xc8cc2621820221,0xcd026620e4028b,0x6ca24243a62641820296,0x4ca23a4262182028a,
  0x2ca23a2262182028b,0x8cac6624263aa26618202a8,0x2ca23a2262188c,0x3162ccc5ec3a226c1800,0x71625ec3a220e0294,0x2d225ec30c2621800,
  0x2f0c1820251,0x8fe28025ec3821840294,0x6fe280c3822621840295,0x282c2620228,0xd18c4422621820247,0xcfec4221820247,
  0x2fec2631,0x3182b822a22642021820286,0x3182b822642021820287,0xcb8c5422a22640e2028a,0x2b8c262025b,0xcb4c5422a22640e40298,
  0xeb4e5423062a62640e602a8,0xeb4e5423042a62640e602a9,0xeb4e5423042a42640e602aa,0xcb4c5422a22620e40299,0xcb4e5423042a42620e40297,0xc8a25600,
  0x28023e00,0xcf4cb4c2a20e00,0xcf4c2a20200,0xcaa25600,0x25622a22622020e20298,0xcee25623200,
  0x25ac2a20243,0x330c7a20297,0x23e42642041840e202a9,0x23e22622021840e202ac,0x23e22622041840e202ad,0x23e22a42642041840e202a8,
  0x23e22622021820e202ab,0x23e22642041840e202aa,0x23e22622021820eae,0x352e26e20e18e0ec021f,0x24822ac0e1f,0xc70c2a20e20219,
  0x246c2a20e19,0x23622a22622041840e202c7,0x23622a42642041840e202c3,0x23622a22622021840e202c6,0x23642a42642041840e202c2,0x23622a22622021820e202c5,
  0x23622a22642041840e202c8,0x23622a22622021820ec4,0xc3422a42642041840e202a9,0x4e6c3262642040e20296,0x330c0ec029a,0xc3a226220c0e22,
  0x302c2ac0ec0233,0x25622a22622020299,0x256c1820238,0x300c18c0225,0x4b823c82041820296,0xc44c3a2025b,
  0xcb8c44c3a2024e,0xc442182d,0x2b624e42642021898,0x2a624e00,0x2a424e00,0xcb224e00,
  0xcb0c3220200,0x26222620280,0xca027000,0x23cc2ac2621820e2b,0xc6e22a2262202188b,0xc6e22a22642041820e88,
  0xcfecac21820e37,0xc8621837,0xc3c22a226c0e23,0x24e226c0e1e,0xc3220e27,0xcd0270c3c00,
  0x24e2262202189a,0x316c26c20c183c,0x31421889,0x31422021888,0x2fec2a33,0x316c028c,
  0x33422021820e20296,0xcb6c522021c,0xc8ac5422a00,0xc5823e00,0x516c8c21820e95,0x31620e8a,
  0x516c8c22a21820e94,0x32a28cc18c0f8b,0x258220c0e1c,0x88d07aa5243a60e95,0xc6222029,0x2a4c3000,
  0xc66c3421800,0xc8ac6c22600,0x25023e00,0xc3020e26,0x286c78c3022ac2620e2d,0x278226c0226,
  0xc6024800,0x30020e81,0x302c0e80,0x318c4cc1810,0xcaac6e21800,0x26022a226c18c0e1d,
  0xccac42c38c2621820247,0xcb624cc262021d,0xcf4c2a21800,0xcf6c2a20e00,0xcfac2a21800,0xcf8c2a21800,
  0x4fe2a421840e402aa,0x4fe2a422a22621840e402a8,0x4fe2a422621840e402a9,0x4fe2a6c2621840e40296,0x2a8c2ac2621820e35,0xcb022653,
  0xc5824a21810,0x29622ac0231,0x31831424296,0xcf4c2a20200,0x2f2c2a00,0x30430028096,
  0xca220215,0xcfc26625000,0x2fec6615,0x2fcc6c2184b,0xcfa2d2218c0e00,0xcf82d200,
  0xcd2296c2020e46,0xccec6420e00,0x294c5400,0xc2621873,0xcb227800,0x2a627800,
  0x242c3400,0x312c66c4442642021894,0xc6623600,0x296284c3021820e8c,0x316e96266230c26c18c0e42,0x532c8e25e21820ec2,
  0xc2e20e25,0x2d225e23ac2600,0xc8a25a00,0x28225a00,0x29e25600,0x6fe29e22e22622040294,
  0x3042fecce22622020e20294,0x3042fe2cc22622020e202a8,0x29ec4600,0x2d026425a220c0ec0200,0x25a22622020e2028a,0xcd02a0c26c2020e20246,
  0x2d2ca0c0e20200,0x2f22d200,0xcf62d200,0xcf42d200,0xcea2266b,0x500cea22622041840ea8,
  0xcfecec21820e4f,0xcf82ee00,0xd00cee22621820e4a,0x5002e822622041840ec2,0x532d302ee29ec1800,0x534d302ec29ec1800,
  0x29e24800,0xccec5420200,0x53225421820ec02a8,0xcce25600,0x2cc25600,0x2e825600,
  0x2d625600,0x556c5621820ec02c2,0x3322ee264c18c0ec0200,0x3322ec264c18c0ee0200,0x264c3400,0x32c2fe264226a8,
  0x2aa264226c0ec0200,0x2ae264c0e00,0x354efecf6c6400,0x354cfecf4c6400,0x3552ff0f9064c0200,0x2f2c6400,
  0xca82645b,0x354efecfac64c0ec0200,0x354efecfcc64c18c0ec0200,0x2ae264c3000,0x2ac264c30218c0200,0x2d0cb4264c3000,
  0x2ae264c0e00,0x2ac264226c0ec0200,0x2d0cb4264c4200,0x2ccc5400,0xca0c5420200,0x300c027f,
  0x25023600,0xcf626625000,0xcf826625000,0xcfa26625000,0x25e24800,0xc66c4622600,
  0x300cfeca032,0x30e30029ea8,0xc6624800,0x27a866e4ac3882a82,0x264c4600,0x26424800,
  0x30e3002cc20ec2,0x32a2fe29e202c2,0x30e2fe26494,0x2d2264c0e00,0x5002a621840e95
]
def trace0 : List ℕ := [
  0x216658007880,0x430cb000e8c8d0,0x500a40030dfc66,0x29065800788a,
  0x6f8a4004b47442,0x37e520022a3a,0x380520022e3a,0xe094800a88e88466,
  0x38452002323a,0x3be658025f30,0x10e99600958e8a48c,0x8b0a4000e0848f,
  0x143996007b1411466,0x1441960028229f066,0x1449960028229f466,0x28f32c0105150e09466,
  0x246116431124511a00150e20020,0x3502400a992308b2362824001d3618820902,0x8cd93109b00744c664,0x26434f40028fb666,
  0x10df35611841396118338990000805460,0x9b846e613600e88a8c263,0x338036be032248a234920018a1910,0xf1eb90e39124511a001c400bc80,
  0x1d8564e032248a2349200288c52c,0x1c9094c05b4c90021d1e8546a07ae8b,0x332ad6be0323492000a8c510,0xcc1156066b6358d5cde2b71c376dd3340f3ed53bf25faca4691501a629424a49320411a400f37905462,
  0x4499000a3cf2b954b653,0x9a6e1a861bc36eb377a103ad658ad8460d7a49eac1a4666641e642b2208d20079bc9d215147ac21,0x8500a3a5f4a80ec7dddc000a84056,0x3e4103ce5841905c0b5a90600150e440311df2c6e3f,
  0x51e6795e478de2785e0000a8403e,0x75f17c1ef7b9ed7b1eb000a84036,0x40d6c10d70f456ef541905d6702d6a739c35630e5a1524b2704fd5646b9856c724d003a42a319462220,0x49410840f541905960f41565c134418005439258dc77cbe68fc623d,
  0x1582e6a4d2f5d2ca7395600150e4968b47f5c6e3be5f347e31,0x9be8eb3aaea3a6e93a213aa9152ceb2c93244490f92e4a928ba2eae82cc00152dfba30,0x450ba54429ce70d7655d78320c22d8d55645646b9856c735903cccb355a1806910400f3793a42a458846e3b,0x986a9b63c9e61a9ca769f000a87442,
  0x224c85e36c216f2be7e0e7384e68a5fba7d715c16a5d41e6649a3488200793a42a25944423a,0x4230a468e2348c98e635595ec575f83c56c73591804d10469003cde4e90a91621,0x11cd65a1984e0f390e5ae4aab00c0ac801e6f2748548b,0xe583eb926401d21518cf220,
  0x22c5b14c4c2075c56c230759d582f0c20f5841093af53d09a4430b3aeb62d6ae2b4aca96a523d6095b1cd64c81046913400f3793a42a,0x28c09a94a340c018ce225b1a1627238af085ab6a94b5655a2762126800a3edf351450,0x6bdb100228a300,0x46a21bc131f08bb43549360051f6fa263,
  0x1621800051f6f9a50,0x26a11770028fb654,0x165528ca25408d228894ce03249346f0db001493c62,0x1e13538b19cc208d200793a5c851f6ca463,
  0x6a5180104c519444691444d9299c0649594de2686d803c9d2e428fb652,0x12a04c0f1f026a2f6328c9410469003c9d2e428fb656,0x43c0f58c228ef6590469003c9d2e428fb7ce,0x131f47c83007930549505394d2d03c26d8c55a4a7090469003c9d2e428fb65a,
  0xec1eb1c99aceceb36ccb2ec82023e07ec3348820079bc9d2,0x2980a0202c0390ac8db19cc07d9034da991672a551d4d53688ac70789920cd220800a3ed990a063,0xcd119cd891a4511301925681808bb500051f6cc850,0xd9ce3d72025125bcacc9c56d9a6641eaa2c55408d2288980d252481f645655750a9d1c95b4c9208d20079ba62b2a990a262,
  0x421984ce486d9300232a12c,0xa08270a0300c4d391674a55d09ea80a056600720c9d0e229d66a558adc85ca,0x193de9ba869fa769c61820b51bc855615815f579424a92936c936a67245da82c08300720c8a0e80e78852,0x4fe1404e288a1583353d3a0609a722d2a854e93ecfcb3003906443f4117c446a0562a553acc60b7,
  0x1f207930549505394d2d3336b156b7adcaaaa8901c2de566c75aa212caae803cdc82a9914051e80e517c4,0x1f207930549505394c55cb470d663d0512d91e9c11a00f2720aacd2bb3da6a028bffa020,0x1295676bdaa2103d6c11b63399695a21352b22aba8b1a6125915559e0fb20411a400f379147db,0xdc03c982a4a829ca62ae5a386b34e0990787914d17aa5a85895d7308234801e4e4768c664,
  0x92c08260a92a0a7298ab968e100198405a,0x34fd541279d307416ff330108e414488de97709847169c03cbeb59bfb6d91e9c13e61182551324695f42b986c27ca0a86a6d17471344d803c9c8ed18ccc20,0x8557486b3639fd268004b2a95c8e49e7f34b653,0x169d374f040de284952526d9265844126106001c99b9652,
  0x37a1449ce28b055d60ae24070b796eb1d6f1761187a1a0d633b74cd03d6e2cb47516a6a86a0a7c6c0496d15f4291ae659e0fb216c936411a400f37914663,0x6688ce33517b49a858824a648d2288980c92b7d91642cf0079bc8a3,0x46b9848d641247cb1dc167803cde4,0x1f0420f2ae9825e9093345d1c57d0a0fd551f12246934411a400f3199fe50,
  0x38a11850de89e2c42758394dd33455db6ae24070d666d9b09f286a6acaa0936003318f91da28f139e8d,0x52d22a6a729e00f2999e2d2,0x207dc750c433099c8de85019dbd6eb788fdc62507c9f282a1a9b45d1c4915f4283f555c57238d1f12246dc200f3199ffc4,0x1a7eaa093ce983a0b7f998084231c8780a1bd84e2d381f57f422b6e1c4e09f308c12a81eb96e4b8aaa71a3e07caf24492a148db84d84f94150d4da2e8e2689b208d200798ccff,
  0x746919c64138cb1bd611ac6d59b789e3a15799ad9b64d8b60adb76dd334cc83d57320baae958d4e5fd4c5716120398a3a7e8aa29732caa1a82b310469003cc66,0x5a41208d59a8e943980fc2573803ccfe28f10a655,0x29699a598977992464fc01e57f3c4a8d2,0x5282a04145d22ab41324c41259142507232eeb15c29f83ee347d095ce00f33fb8854,
  0x132342149a932cc20102a05cc44597964ab66da7ee615c8a9125822800f2bf9e252,0x52d334a143402bcc53251812524d3b46d15280b0180319c66dd17503d0f5d6e31131f03e57161093989fa2a8a5c37390469003ccfe,0x2413ad1b183e07d90b9c922341e2642155dab4bd214c0afa16ec6a89a3488200798a0a3,0x8b16c5313081d715b08c18463126e1247cb1dda1083cd5b54aba6097a424cdce4911a57d0b761364d10469003cc50,
  0x1599c26daf4fdb78ccd7d55c56938462f8c44911b77048b1dce9bc7d7613600f371145cc,0xfd842ccd7d14c1755c5713308a91751f1340025a8b9a60,0x10ae2b82d4559704d000962ae68c4863a,0x82c21828ab2e09a0012c55cd1890c9247,
  0x16caedea320c7234afa1400ff1573797d7478c47646,0x1583b0b92d6f45e579de2de15f42aca73956007f8ab9bcbeba3c6243,0x2bb886be48d22276f4af19a6648d2be85003fc55cdeef2fae21,0x1cd01213391963a8e5b0ab92aaf51a45c1aaacbc2ef0923e58ee72488d2be85bb2ee0079b88a2,
  0x5209828b5e59572dd4e08d2be85bb2ee108d34595d58a45a4291a54241381f642f6b9c01e6e2737a020,0x4a903796eb1c57d0b76393772cab699200f37379e572a91c928547a2fae53,0x81424a92924ef8a60281484f0bc26b5cb0236ecbb84234d16575626a6459ca90a469542a740904e07d90bdae766af720c01e6e2737a08b,0x449a2b88f5f2b12ba12084275cf7703ec85ec00f37139bd0,
  0x8d273149b0018fa256,0x126b955815600eba1d1a4440a2d2c8f,0x87113a260a92a0a729a5a66afc2ed20570ab38401d7439691a5e,0x6d956519f6799d6719b000c0c084,
  0x5fd58334710477e956ae24070b7959b1d775f64911b762ca4d803cdd1e7f5caa53,0x28515c36b10708e9fa7592b9c92236ec26c01e661f47c23a,0x20531424a929358b020c0039e58ec6252,0x49805f97d5f17b5e57800150c03c,
  0xc0a0b08c214b52c4aeb363b01384b82acafa16eebec92236ec26c9a0079b9bd1e7f2c7631,0x8d7a4b62dbfe2324f03c00540c8570904aaa6c6beae72488dbb01f64590bd89b0079b89cd,0x112b88f5ab6b84caea2c120842758d6407d8203ec85ed7392446dd977003cdc4,0x3e40f260a929ca8298ab968e100081405a,
  0x299c6703d4f67196300794c932,0x10c5a383eb59bfa57d0b771824fa70aed2148d524911b7633183dc20f60a4d1a441003cc55e4193c05b,0x3700f260a929ca8298ab968e100081285a,0x3784c10cb716850fae1159bfb84b3183a2f54d2b48d2122b50b1aba8b1a77092457d0b771824fa704783d8291b761346910400f31579064,
  0x86689606e09ac61ecafa149f8fac28962d7d4c107b052488dbb09a348820079b91d2509149fce,0x130fd2a5f64911b7603d829a441003cdc8e92854656,0x5333ccc779dcff41ccc04d858f759e18e347d6144b16beafedc24911b771829c03d82dd8125ce7c22ed0e146910400f3157905b,0x7e08c26710fa060082613a8f8a929ca8298ab969de3870d3e117091a1c2ae72488dbb1653881ec149b3488200798abc8,
  0x58512848591a20fe1cb2dce4911b7603d829a441003cc55,0x8e739a71c0f0339e9db205503d82aff879a441003cc2a,0x2860582080741b0218320bc08232987e8b49884ec8620e88f99107f1009269a0d7f589564f52d4b12bc3c9f3041ec14af2c092a148dbb2e720c9a26c8234801e6,0x2860582080231d06c1cc21839fa7ce142a92b4b12d4f556a0e690916235d8e878da59087546502b108b20988b5888f8c129a133a1915fc8326c9a91c0020e4150572d,
  0x129a9956519764d0900080a92c,0x4739cd38e07819cf4ed90c4b135fcaa000839054,0x2a780c92000805462,0x910908db09ccc56252c8d1000810e2a,
  0x1aa824f3a5fa7fa0e6620b084231c8780a2e4b72b36f6aaa3a8b535434f8992a8c1308e271a3ec5965c509f4e0afa15cc83e25384ab88c9a26c0020e418c9a66,0x9879b60998fb16597140008390ff66a7caecf69f439de4,0x25b0a0261c06f08598c1f18acea9a5691a42455751634c24c5ce12ae232663ec5965c509f4e08f234afa15cc2680020e474cc64d,0x1a845c243724b03c087d4982dcb42c4b62d62d2e0c100083a64c,
  0xaa08a22492c671a64716597140008391d3,0x2a97e5e976439082868241a30cf1fe5735256342cb02c0201401bacc32308b21c8d2288987a03249c68fb1659714c6f11000839062,0x1da743f84c27455954001030da444,0x130053374da111c38e8fa3a8465dc88d22a64c9c4c8b8d1f62cb2e298da7047c3846b998e1360010723b4d2,
  0x3937bccf2bc8f13c2f0040ee85306a0d30051374db364d6fc17242044368f83a932e347d8b2cb8a6369c1610e11ae66398f1c29d3ea4180041c8ed117cbd0,0x1aa824f3a5fa7fa0e6620b08471a292eacc23bec992a8c238b14c6c9f4e0afa15ccc70e18b5f53049a26c0020e47688bd1,0x18f8fb906360010723b445,0x15202801fc7e9f8144c682622001034e2d108c347c2ee,
  0x15202801fe7f1fa7e622008b44230cc,0x14a0a81a0414647910f83e84683b884c275259525414c55e438f1c4e347d8b2cb8a6378e136001072253da,0x3e818260ea2a4a72a0a62aca5000813c44,0x14ccf333fd07330108dc3bc5b59bea70e4b344b12a1de7704d6313260b8d1f62cb2e298d93e9c15f42b998e134001072143db,
  0x8260ea2a4a72a0a62aca5c93210008391da,0xed59850fc60d2dc092e1e67964d6364e47a7046b998e6371f62cb2e284c80041c8,0x11ce734e381d3973d3b82565c599007f282a80020,0x1e34882ca401c5,
  0x199ca400b6,0x19aca4008e,0x1d0cac00b8,0x17a0ba2d0c6ed47611a6e49456c68484891b170551e31918c61179a39665595e224d80055ce,
  0x13c0500c00ffc6d793b30621e340c0f484afc3b6ebaec8d97a11392ba2ea57d0a11a6e49456c69c2991b6de3b41212246c5c68aca739571d8551e31918c6117e5d96e56b3654b6e5864e224d8005451,0x1642108286889ab6a9574d5264772f090232bc912c0922e0ab4de852362b8ee2e7698d0a98c8f2318c22f3472a2688326f11cac002a,0x1fcc001c9,0x191cc000c2,
  0x23ecc000a2,0x1c6ccc00f0,0xa4f03c69fa74ee3bf34007953c3a,0x2b07616bcb00087eba350a3e,
  0x4b4d52eb6e58648010fd741a350a3c,0x10604105e6f9b66a131607c11a8bb98bb28c94172425666dacb643927095641e6600edf9797cfeb944628d,0xf709819cd69b63e9fa769c61b01a898e6f338cb3330079797cfebf6ca231,0x4cb4ad199803b684,
  0x6721f85c26e5598803b7d2eb94463d0,0x14982ee447a4691444c064958d9da3158180b2d919d66796003b7d2eba353c8b,0x2c680f3bb1510ccc01dbe975d1451,0x30ce69db12348a2260324ac60dec7cf73ccc72accc01d2ebf6d1a9e,
  0x54dbb7301d8d9db70db36ada2315867b68b428b9f01367cb2d919d62399e5800edf4bae8d,0x2c656f3b6392f251bc3773fca7330076fa5d7,0x1334f460196899c66d664691444ab701a50929256309621e816466794e5598803b7d2,0xaa7c9ee799e2779db1100191fd54,
  0x4f1bce93d65b95acc00322bd5ab559f754aa7,0x3673a5a35d0e32d08486cdb082275acdaf2348a2255b80d2524ac8576d1439176a024d06aacab31ca7330076fac62,0x16b156b7adcae2aaaa24070b7959b1d6a88046d8ce6688b2d90aeda21322c126835565595e6399803b7d6,0x955c48165b233a726d109341aab455b72c327330076d1a5a,
  0x56088ab4598421ad66fee8d05e6ede31d6ad8c579254291ab2d919d2bb485221322ce4da2126835568b9613598e5599803b6ff,0x2a6ddb96e1b66d5b4ac1bcb15cb4ff47d16d109341ce965aaac8c472cccc01db,0xa9b76e6036e1b66d5b4aa711007450064,0x15f428432051d45849a4966ac2222206c209359869198e5400e710c8a80,
  0x124e8dd21594803a684,0x4347516125530195f62ab5586941b08305e6fa5888e4b784d65998e9195003afce2890d0e45,0x951152ca5d334b111c96f16dcb0c9cc748ca801d7e71448687,0x122c4a0803a654,
  0x4954dbcadd44c70882085b94e59a4663950039c42,0x14a00c1219d4c912d8d0b1391c57842d5b54aba6090981a6e9eb2e9c1b0899913595663a4003afce,0x6688ce6c48d22889220c000250a038,0xe021aa4af2488ed45574c121a429145da8cab31d209a001908650,
  0x560ae24159ea46db79a82c8aea153a65800eba1cc843,0x298080280bc52aa55b272a263924488a128353a5672915a934c83cab31d2329caf2c0075d0e64,0xb78240bc4c63aa2cab31d232c0019485d0,0xa1c3945451550708c24a7e9d64ade080a02852248d2492aa22713456d8ed572acc74826f3220f29caf2c0019485cb,
  0x207dc750c433099c8de8517229a9f048198641a6ac4f66995663a4000ca42,0x2fdb74232bc92a148d9028ea2d43360240bc2c0cb50590db6f357d509bcc32acc7480075d0fca,0xa9ae6b4230e29d62821082a38fea5a91574d9354c121474c0b8caf2c092a148d9028ea2e4c880d8cd824d2f506f357d5358c449bcab31d209a20f300075d0fd3,0x16edfb4525da82c86db79abea81d15e475f649099ace639569000eba1c725e,
  0xbf8252ae5357120386dd8995208f5abecaf2488ed416436dbcd5f541303ad656dcb0c926f48cc72a0075d0e39,0x14b4cd2cc41434ed1d240b0186719b59a50d03993217c4691444911ad8aa2b6b26db79ab9f08bb43aa2c9a866995663a4003ae87,0x29415020a262682e99908d80c9208c551584cd397aa12835dcbb5951344b3426f2acc748cac0086,0x164d740054,
  0x35cd7401d7,0x13f48cc72ad7c01d0,0x15331cab48d7c01d2,0x11f31d232ad7c01ce,
  0xf348cc72ad7c01cc,0x159ea494048e65325f11a4413c6debdb16c3990011a38,0x25332addb8e8ea2c24beea92bc9223b6436f62d8f5ecab31d2361d80008d,0x1bcd940043,
  0x18ed980053,0x357d980065,0x56f29d9c0062,0x154ec1b46d200
]
theorem ob0 (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hu : ∀ l ∈ scl [1,7,12,19], TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card :=
  orderedBase srcs0 (scl [1,7,12,19]) confs0 trace0 a ha h0 hg hl hu
def srcs1 : List Source := [
  .ray [0,2,3,4,5,7,8,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨155,-2⟩],.ray [0,2,3,4,5,7,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,7,8,9,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨157,-2⟩,⟨156,-1⟩,⟨201,-2⟩],.ray [0,2,3,4,5,7,9,10,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  F 0 [1,2,3,4,5,6],F 1 [7,8,9,10,11],
  F 3 [16,17,18],F 4 [19,20],
  F 5 [21],F 7 [32,33,34,35,-36,-37,-38,-39],
  F 8 [40,41,42,-43,-44,-45],F 9 [46,47,-48,-49],
  F 10 [50,-51],F 11 [52,53,54,55,-56,-57,-58,-59,-60,-61,-62,-63],
  F 12 [64,65,66,-67,-68,-69,-70,-71,-72],F 13 [73,74,-75,-76,-77,-78],
  F 14 [79,-80,-81],F 15 [82,83,84,-85,-86,-87,-88,-89,-90,-91,-92,-93],
  F 17 [102,-103,-104,-105],F 18 [106,107,-108,-109,-110,-111,-112,-113,-114,-115],
  F 19 [116,-117,-118,-119,-120],F 20 [121,-122,-123,-124,-125,-126],
  C [0,1,3,4,5],C [0,1,3,4,10],
  C [0,1,3,5,7],C [0,1,3,5,8],
  C [0,1,3,5,9],C [0,1,3,5,10],
  C [0,1,3,5,19],C [0,1,4,5,7],
  C [0,1,4,5,8],C [0,1,4,5,9],
  C [0,1,4,5,10],C [0,1,4,5,11],
  C [0,1,4,5,12],C [0,1,4,5,13],
  C [0,1,4,5,14],C [0,1,4,5,15],
  C [0,1,4,5,18],C [0,1,4,5,20],
  C [0,1,4,7,10],C [0,1,4,8,10],
  C [0,1,4,9,10],C [0,1,4,10,11],
  C [0,1,4,10,12],C [0,1,4,10,13],
  C [0,1,4,10,14],C [0,1,4,10,17],
  C [0,1,5,7,9],C [0,1,5,7,10],
  C [0,1,5,7,19],C [0,1,5,8,9],
  C [0,1,5,8,10],C [0,1,5,9,10],
  C [0,1,5,9,11],C [0,1,5,9,13],
  C [0,1,5,9,14],C [0,1,5,9,19],
  C [0,1,5,10,14],C [0,1,5,10,19],
  C [0,1,5,10,20],C [0,1,5,12,14],
  C [0,1,5,13,14],C [0,1,5,14,19],
  C [0,1,14,19,20],C [1,3,4,5,10],
  C [1,3,4,5,14],C [1,3,4,5,19],
  C [1,3,4,7,10],C [1,3,4,8,10],
  C [1,3,4,9,10],C [1,3,4,10,13],
  C [1,3,4,10,14],C [1,3,4,10,20],
  C [1,3,5,7,10],C [1,3,5,7,19],
  C [1,3,5,8,19],C [1,3,5,9,10],
  C [1,3,5,9,19],C [1,3,5,9,20],
  C [1,3,5,10,14],C [1,3,5,10,17],
  C [1,3,5,10,19],C [1,3,5,14,19],
  C [1,3,5,19,20],C [1,3,7,10,20],
  C [1,3,9,10,20],C [1,3,10,17,20],
  C [1,4,5,7,10],C [1,4,5,7,14],
  C [1,4,5,7,19],C [1,4,5,7,20],
  C [1,4,5,8,10],C [1,4,5,8,14],
  C [1,4,5,8,19],C [1,4,5,8,20],
  C [1,4,5,9,10],C [1,4,5,9,14],
  C [1,4,5,9,19],C [1,4,5,10,13],
  C [1,4,5,10,14],C [1,4,5,10,17],
  C [1,4,5,10,19],C [1,4,5,10,20],
  C [1,4,5,13,19],C [1,4,5,14,19],
  C [1,4,5,14,20],C [1,4,7,8,10],
  C [1,4,7,9,10],C [1,4,7,10,13],
  C [1,4,7,10,20],C [1,4,8,9,10],
  C [1,4,9,10,20],C [1,4,9,19,20],
  C [1,4,10,14,20],C [1,4,10,17,20],
  C [1,4,10,19,20],C [1,4,14,19,20],
  C [1,5,7,9,10],C [1,5,7,9,19],
  C [1,5,7,10,14],C [1,5,7,10,17],
  C [1,5,7,10,19],C [1,5,7,14,19],
  C [1,5,7,19,20],C [1,5,8,10,14],
  C [1,5,8,14,19],C [1,5,8,19,20],
  C [1,5,9,10,14],C [1,5,9,10,19],
  C [1,5,9,14,19],C [1,5,10,14,17],
  C [1,5,10,14,19],C [1,5,10,14,20]
]
def confs1 : List ℕ := [
  0x22ac2400,0x22ac2800,0x218c1000,0x250c2000,0x240c1800,0xc422202187f,
  0x24ac3821807,0x218c1200,0x25e25600,0x252c2200,0x250c2200,0x264c2a00,
  0x264c2800,0x25cc2200,0xc66c5422000,0x25224800,0xc6224800,0x25c24800,
  0xc62c4622000,0xc6626000,0x264c5e00,0x26426000,0xc96c6e21800,0xc8827200,
  0xc9cc6e26400,0xc8c27800,0xc9027e00,0xc9c27e00,0x29ec5e00,0xc5a21822,
  0x2a2c6045a220c183c,0xc602202a,0x2a2c6025a22001,0xc2a2207e,0x284278c2a00,0xc9627cc52c2a42000,
  0xc9827ec2a22000,0x254c2a21822,0xc9ac6e22000,0xc8c27000,0x284c5400,0xc9027200,
  0xca0c6e21800,0x29e26600,0xca227025200,0x268c1800,0xca026600,0xc9027cc2221800,
  0xc8e270254e2221800,0x294c6e00,0xc96c6e21800,0x29427000,0x28027800,0x29227800,
  0xc9a27800,0xc9c27e00,0xc9627ec5421800,0x254c2400,0x28427cc64c2221800,0xc9628600,
  0xc9c28626400,0x29428600,0xc9c270c6600,0xc9cc6ec6621800,0xc9c27026400,0xc9627ec6421800,
  0xc9627e26600,0x294266c2200,0x294c2400,0x264c2400,0xca0c8422000,0x2fec1825,
  0x2a026401,0x29ec6400,0xca229800,0x218c1600,0xc8e27e00,0xc8e27c00,
  0x26cc4400,0x28025800,0xc6ec662223d,0xc7824e00,0xca228800,0xca227200,
  0x284266c2200,0xc5624800,0x25224e00,0x252c2400,0x218c1400,0xc8a25800,
  0xc5824c00,0xc9c278c5800,0xc9c29000,0xca2286c5800,0xc9627000,0xc9625600,
  0x2a2c9625a00,0x224c0c00,0x26e24800,0x26ec4600,0x25024c00,0x2382048e,
  0xcc2c2420400,0x31cc9cc66c2400,0xc58c4621800,0xc4622e224c0400,0x284c2400,0x218c0800,
  0x218c0600,0x218c0a00,0x25ec2400,0xc6225a00,0x250c2400,0xc6025600,
  0xc6225600,0x228c2400,0x25424800,0x254c4600,0x25e25ac2a00,0x25ec5400,
  0x25e24ec2a00,0x25ec4600,0x250c4200,0xc62c4622a00,0x294c5e00,0x29226200,
  0xc9c27024200,0x292c5e00,0xc9ac5e22a00,0xc9a26200,0xc4422225,0x262c542282228d,
  0x276254c283d,0x25424cc2800,0x26ac4200,0x25ec2800,0xc66c6244cc2822000,0xcfcc2822000,
  0xc9c27c26224200,0xc9c27824200,0x282262c2000,0xc6c25ec2a2203d,0x25ec44c2a22000,0x282c5e22ac2000,
  0x292c5c00,0xc62c4422000,0xce426222e00,0x2acca225223800,0x2a82a2c5200,0xca2c6e25200,
  0xca2278252c2a00,0x2a2c522204b,0x25222ac202f,0x2aac665b,0x26625ec2200,0x2a222ac0400,
  0x24e22ec0400,0x2e8c5400,0xceac5422200,0x222c0c00,0x33ec047f,0x2ba25223800,
  0x25cc5200,0x25c25a00,0xcd0c2420400,0xc6625600,0xc5824800,0x2d029e23800,
  0x2ccc9e00,0xd1a2ce29e23800,0xca029800,0x29e286c2200,0x28227800,0xca028600,
  0x28427ec5e00,0x284c4600,0x51c31a42e42a422af,0x26cc4600,0x284c6e00,0xd1e31c4d249e00,
  0xc8c27200,0x25cc2400,0x31cc9cc58c2400,0xcee266c3800,0xd1c2a226400,0x29e29800,
  0x29ec2800,0x294c2800,0x25cc2800,0xcb627822e00,0xcb627c26222e00,0xc9a27000,
  0x29227000,0xc8a27800,0xc9626000,0x260c58228c2200,0xca227200,0x284c42c2821800,
  0x28227c26200,0xc8c27c26200,0x2f222f02822000,0x2e8e2821800,0xc96278c2821800,0xc3821817,
  0xc6c262c384224189d,0xc6cc3822221802,0xc662222a,0xc98278c62c2821800,0x274c3821802,0x2662622284048f,
  0x2622282222182049b,0x2622222182049d,0x2662622284224184049c,0xc2820461,0x2662622284184049e,0x26a266228c22c1800,
  0x2742188e,0xcecc2821800,0x2e82aae2221800,0xceac2821800,0xc8e278c6200,0xd1c2e8c2821800,
  0x33ac424182049e,0x33ac424224182049c,0x33ac422048f,0x33ac42c048d,0x33ac22c18c0431,0xd1c24821800,
  0xc60c4621800,0xceec2821800,0x2602282049f,0xcee2d200,0xcd0c2820400,0x28424ce2821800,
  0xd1cc4622821800,0xd1c24c21800,0x31cc8ec424226184049c,0x31cc8e2182049d,0xd1c22221836,0x31c242c22c184e,
  0x2a2228c2247,0xc9c27cc2221800,0xc9c276242c2200,0x260254c2200,0xcf0c2821800,0x31c2d2c2255,
  0x2ccc2800,0xd1c24822800,0xccec2820400,0x26a24c00,0x282c2200,0x31ee048d,
  0x29cc542224b,0xcd2c282044e,0xc6624ee2822021800,0x228c0c00,0xc6224e00,0xd1c28622800,
  0x290c7cc6224c00,0xc8a24c00,0x28227000,0x31cc284b,0x26225210,0xc582282a,
  0x31ef1c31ae62e2969,0x2a22622288e,0xc542282c,0x31ac62254c2811,0x250c4600,0xd1ccea26622e00,
  0xf1c2e826622e00,0xcf4c2820400,0x26ac4400,0x292c4400,0xc4422e220c0400,0xc66c44c2822021800,
  0x25224ce2821800,0xceac2821800,0x2e8e2821800,0x252c4600,0xefa266c62c2822000,0x31cc2045,
  0xcf6c2822000,0xc6625ac2822000,0xca227024400,0x26425600,0x264c5400,0x25c25600,
  0x25cc5400,0x29625ec0400,0xd1c29620461,0x2a2c8e26425800,0x2a2c8c26426225800,0x29ec2a00,
  0x28427000,0xc9c28800,0x294c8400,0xca022242,0x2cce2420400,0xc8e27825ec2a00,
  0xc6224800,0xc442182d,0x294262c2a00,0xc6cc622203d,0x29427ec2a00,0xc8621837,
  0x28822ac183f,0xca227cc2a21800,0x27a21801,0x2e22666c,0xcb824cc3800,0x28e22001,
  0x290c7822021,0x24c22e220e0400,0x26a258c1800,0x258220c1825,0x26622ac1825,0xc8ac4421800,
  0xca025ac2a22000,0x280c2000,0xc7624c00,0xc9627ec2a21800,0xf1cc4622a22021800,0x31cc9cc522204048f,
  0x31cc9c22a220218204c9,0x31cc9c220218204b0,0x31cc9cc52620418404b1,0x31cc9cc522204184049e,0xcda2a226222e00,0xc8c27cc5222000,
  0xc6222029,0xcf4c5e21800,0xd1ccf8c5e22221800,0x2f2c5e218c0400,0xd1ccfac5e22221800,0xd1ccf6c5e22221800,
  0xd1c26022a00,0x33b0f502a00,0x33ad1cef8e2a00,0xcf6c2a21800,0x2f2c2a00,0x280c4200,
  0x27ec7800,0xcfac2a21800,0x29826e21,0x28427cc5e00,0x284276c2ac2221800,0xc9627cc5e21800,
  0xc9627ec5e21800,0xc8c276c2221800,0xc8e27625ec2ac2221800,0x2cc276c5ec38c2221800,0xcce276c5ec3821800,0xc90278242c2200,
  0x25e24cc2ac2221800,0xd1c29622a00,0xcf6242c2a00,0xcf8242c2a00,0xcf4242c2a00,0x2f2242c2ac0400,
  0xd1c2fcc4222a21800,0xc5e22a2222182049d,0x2d2cb822ac2200,0x29822ac0400,0x25024800,0x22ac0c00,
  0x25cc4400,0x2fcc6c2184b,0xcf82d200,0xc9627cc5421800,0xcd2260c3800,0xcce2a200,
  0xd1a2cc2a200,0xcd02a200,0xd1ccf02a221800,0xd1acec2a221800,0xd1acea2a221800,0xcd02a200,
  0x29e460242c22c1800,0x2cc660242c38c22c1800,0xcaa260c42c3821800,0xcec266c3800,0x33831a465c9,0xcdec2421800,
  0xcdcc2421800,0xce6c2421800,0x31c51ac66c62242c389b,0xd1ccf026621800,0x2aec6625224c23800,0x2a427c44cc3800,
  0xcb044cc3800,0x2a427825244cc3800,0xc6224cc2221800,0xc9ac4421800,0x218c0c00,0x264c0c00,
  0xc84c7c26425224c00,0xc84c7826424c00,0xc9027cc2421800,0xc8e272c2421800,0x282272e2421800,0xce0c2421800,
  0x2d4e2421800,0xcd8c2421800,0x2d6e2421800,0xc96276c2421800,0xc9c276c66c2421800,0xc96276266242c2200,
  0xc90278c62c2221800,0x284278c64c62c2221800,0x296c76264c4200,0x294276c64242c2200,0xc9627826624200,0x28427200,
  0x2d2cc227824200,0xcb427c00,0xcb227c26200,0x2a627c26200,0xcb4278c6200,0xcb227800,
  0x2a627800,0xc66c5e25224c00,0xc66c62c5424c21800,0xc9a25a00,0x2a2c9cc6625a00,0x25e24800,
  0xc9628800,0x25c24e00,0x220c0c00,0xcd027622ec2a00,0xc222045b,0x28427c262c2a00,
  0xcd0276c58c2a21800,0x2cc276c2ac2221800,0x2d2c5823822ac2200,0xcce276c2a21800,0x28427ec2ac2221800,0x260c5822ac2200,
  0xc6624800,0xca024800,0x290c7c25224c00,0xc8c27cc5e22a00,0xca0278c5e45224c00,0x278244c183d,
  0xc9cc6e24200,0x264c4600,0x26424800,0x258c385c,0x31cca015,0xcce460c3800,
  0x292c5e00,0x25cc4600,0x24822ec0400,0x24c22ec0400,0x292c2400,0xc9a26000,
  0xc8c27e00,0x31cc9ac2200,0x292c2200
]
def trace1 : List ℕ := [
  0xce23400fe,0x18d22388937c01c1,0x212468004444,0x24f29000093e,
  0x6515200471d466,0x6555200470cce8,0x66552000808804,0x70152000809804,
  0x384468004058,0x386468005466,0x73d520018944da,0x468a9000442a2c179a076,
  0x484dd8008878,0x92d52000909004,0x498a90009804,0x750340896c92222530079bc82a,
  0x3b13f01411848d033cf33c8f4006ffb664,0x2aa7e00e051dada35273c7a762473011646aa400e6f14cca20210c4296,0x554073f0f054801c5330104246,0x21008352061dc76c9a9e1ea6593476003a3d9330113224,
  0x8f3a200511892e20,0xc1aecaa81403cc93347a76247303687b11646aa400e6f14cca202094c497,0x41200ad0b3acab32b53180e764ce00e6f14cca202094c421,0xa2648c9a1b43da3d48e6022c8d94952007378a66510104a62,
  0x2d9e2900a256589688c2292c8f5239808b2365254801cde79980820,0x3121250079aa69994d101411844b52c89a036621a4761c8281a07d20055026613ccf23d2530079bc9c6,0x1770457420d690310e50543268b53b253007939028111980863,0x2ad2baadab2ac215361d8aa803c9c814088cc04,
  0x32006022ba87420aa802cda5a93404cc287282a1b0c044d7299e6791e800f37904466,0x5665a1675955a5640a0317e5c56d9825548cec014820f00d9ba541f4099849343943618089ac8b235523ccf23d2530079bc822,0x289925e5898123030052083c2308b235523ccf23d25394801e4e4734be5d06880c3d2,0x299e66c0b8f5a2669854b00d9c0a66465a2308a01e6f61943438fa24c089ac552007d94e522348b0079bc9c8,
  0x13881330803cde4,0xd00502cec0319e5c49922a5a8cc9a4b0954394368a533ccf23d001c8101985046,0x340300502d0f9659b22a5a8cc9a4b0954394368a533ccf23d001c810198504c,0xaac4a827d022f600f29985062,
  0x5657958ec014310327502a749cd9a6157b50d0e232332693e8123d3ccf23d25322c8d94801e5e4080cc28,0x4d4028c02e050044ed39466799e47a4a600f37204066,0x13101a35850344a600f3720cfc6,0x559d671845b8135817f0307a1dc0a5f97d5c6585be6048cec0143d2980d6457b50d0e24c089e2778ce5a2327294c8b235523ccf23d2520079b9020,
  0xce02ac22dcb2026ad2c0bf818038f43b8ad394f27d21ca1af6b6caab7afa7600a1e81a49b0c044f1299e8791e600f3720cfcc,0x2c00e09aecc21f4b7afa764a600f308451d2021099e9d,0x5b0156759c9ed605fe725ecec007984228e90108462,0x2e8b4aee038ae064f8054f4da1ce08b18bf2e323adb304aa919d80287a4301ac3286a0a1c7d126044f13cca64591aa91e6791e800f37205667,
  0x15495244fa0455401e5333c44404,0x82a27117a5e01c6a1a65b9b4bb9a2088701b872aa00aabcfc85b226baaaaf00e280193aaf6a1a84871f5394f24d1645ac225a377299e6791e800f3720cc28,0x1582a57958ec014280227f846044fa723ccf23d2530079b9066,0x220089f6780079b9067,
  0x50340003cdc8,0x3e0b48183881a494b604110eb9d804d044a4a600f30104463,0x4dc025996859d6556a83029385d6541bcec48e608f81148873020880349296dac026825488b23653007980822,0x53932c11803d091f022914c0919d843b58378e62501a494b60411004d044591b292a529803cc04,
  0xc8c9873fc710349296c0822009a0a5300798c24e,0x6980b0311f1c42a016857d0082200d24a5b22a5a290a62b009a0a533d0f23cc01e610114c65f,0x73a09d95c07b5c71944ab8581680b42be804110069252d8134137ce33705a377299e8791e600f3081066d291ad167737a14f29c,0x7a765801d18b907295408510dc4826696298aae1605a1700b42be804110069252db7ce32068320e8b22804d04c0314e3968ddca67a1e479803cc202f14898a0,
  0xe401c8e1668f23aa5b7408d12e3b0005017182288011ed60de39aae1605402d0afa0104401a494b6451192d1494314c5601341168dd91646ca5299e8791e600f30808a5e,0x7468747e8a02682007984045,0x894a0638b2f3eada2308ad16d60e63881a494b60411004d0529803cc20,0x5c787c05402d0afa12048948564a803d182501a494b60411043813414a67a1e479803cc60,
  0x397990d11414be55c2c5500a83d021bdb3a1a8d7040b3e4ac0a805a15f4292542409101e8c1280d24a5b0208821c09a08b46ee533d0f23cc8d22c01e6311ccf29c,0x4e3a8e2371d23902cf92b02a016857d0a49509024407a304a0349296c08220870268294cf43c8f300798c476,0x1f1b29c6a16c16b026b1c06c9c8059f25605402d0afa1492a1204880f46094069252d8104410e04d05299e8791e600f3189447c,0x1f27c766994216b026b1c06c9c8059f25605402d0afa1492a1204880f46094069252d8104410e04d05299e8791e600f3189447e,
  0x71ca5c821472ae1605caa2088436ae08167c9581500b42be8524a848123479a26d00f46094069252d8104410e04d05485225a377299e8791e600f31894479,0xf87d632a4a0a48e43642d6040a83d021bdb3a1a8d358e002cf92b02a016857d0a49509024407a304a0349296c08220870268294cf43c8f32348b00798c4a2,0x74771b448d6a7254b6008d2747b82059f2d60e6ab8581500afa12048aa942948564a803d182501a494b6041104381341168ddca67a1e479803cc62,0x39e1891e06b5394d5570b154029e94006f8c2867040b23c0ca528d1c4942b02a016857d0a49509024407a304a0349296c0822087026822d1bb94cf43c8f32348b00798f284,
  0x1090cb90b805a15f440d0641c0a7a5001be548c00ca507125007a304a0349296c082208702682a1a8d94c8d22cf43c8f300799326e,0x10414e50b805a15f440d0641c0a7a5001be548c00ca507125007a304a0349296c082208702682a1a8d94c8d22cf43c8f3007993270,0x272ebcef30e8f8c8c0591e5605402d0afa14848122053d2800df2a46006528389294351a03d182501a494b60411043813414a6469167a1e479803cc76,0xf900d42d82d604d6380d9390116c0736b00b23c0ca528d1c4942b02a016857d0a49509024407a304a0349296c08220870268294cf43c8f3007990a7c,
  0x7c9e69942075334bd2c721b46c9a208b614ab5839aae1605ac0aa86b1c0e0816478194a51a389285605402d0afa1492a1204880f46094069252d8104410e04d054c168ddca67a1e479803cc79,0xe40440f6e5b07a1dd6c8a92829a380d60280b8c1e94008f03294a1a8d2b0a4606542509124007a302a0b405a1471128731bc0d021f496dac2488821c09a088b236533ccf23d001e6,0x210200d504d02ca53006fb909e,0xab01808294711785e92887284003c0892fd1ec8a0cc58,
  0x1915569d000892fd1ec9e05066,0x14f01a498101f8761c84a08d3804c62dc9b2ee80b1aa88934a67a1e479aa4003c0894288,0x64ea1c88008aee4a1345924204cb72980045be50a3ccc28,0x543f078181003c045407e012aaa431ecb64d1b12f12802c6aa224c4591b299e8791e6a9000f02250a3d2066,
  0xa87e0f032459109c26c0d0841e3625e250058d5444988b236533d0f23cd52001e0449033f1ba3c8,0x543f07b66811b12f11646800f022480ab9a62,0x5c787c12048800b622151579e60,0x14f4460f4a0006549518541481a5612404d446c1492f12802c6aa224c4591b299e8791e6a9000f0224819f8dd1,
  0x2480d0242b082a5016355112694cf43c8f3548007811240cfc6,0x3b0440d025775049322008a9aa1016355112694cf43c8f35480078112851e90,0xbb8220407d4e0472980045be50a3fadc8,0xb40d0225b24888026a894c01be508891fd6,
  0xaa40fa9ca02ed33520058d54449a9f6c0f43c8f35480078438890a8f,0x2d0340896c9222253006fbac2a,0xd1044100e03960c0c5549a2f0bd2529c016355112643942546533d0f23cd52001e044a131f205066,0x5af4a51f00606a1b01b5621c499492f1204892802c6aa224d299e8791e6a9000f0225098f9028,
  0x184e136002e98fa264,0x31212680dab82108008ab494016355112694cf43c8f3548007811284c7c8,0x1520181505606810d91592d9244401357ac755360524bc4a00b1aa88934a67a1e479aa4003c21c4485,0x151041f5748a068421003c6c4bc4a00b1aa88931b69b0125491646ca67a1e479aa4003c08909c6,
  0x3700b028350c80d6397053093022b10253636caf2a6b00163549891240d8510a49788b236533ccf23d152001e10e22,0x53364b932e8818533232d1180386c190386c4bc7d21ca191646ca529800f023df72051d2,0x1a01c0b9cd9e64cfc3bcfa4b2530016c47bee40a0cc46,0xf3b032199f52980047bee40a0cdcc,
  0x1a01c0b9d19b430eb384fa4b2530016c47bee40a0cc4c,0x327506c1d01c8c02ab6ad6b48f49a036b350d0e3e893360a497a539488b234007811efb9028,0x6882008c465a81a6619603a24461785eca4003c08d3fd9edf17a642,0x14779c205c7a9601a7b9bc661806c1492f11646800f1cde7f4c8624,
  0x1148180941d1641706b7a0533c94a508d236058224aa411ea585a9346c28915456524bc454b44591aa9000f09fedf37a3cfee90c4066,0x7c630a23c0501608c8b2234ad219e06d74dfcb4df11403d735c04c1083e0b8400f04a120460456f4e1405d9b099a90524bd5911646ca6003c21f7dc8,0xf6fdbe230070600d022ab6e4a996c9222087026bb280bb4cd48776b294a53001e10fbe,0x6494812000015187a246,
  0x167b1ee7b5eb7bc0aaf63e044451244701da075d22980ec0140d021f477a5b6b092220873614897ab2af29b22c8d94cf33c8f4001e10e2a,0x8a8068820d4c8e769d8029d06580e891185e17b595795f1e6791e929000f087e2f6fb242,0x54be7800a7400ed02e46c2912f5655e11646aa4799e47a000f087e2f34871c,0xf199d0029d96057e2c8c8328855957804d7c799e47a4a6003c21f8dd2,
  0x78cce80008f8a0c,0x560a95e568113e034cc16c07b01a03b005b0948acabc026beb06533ccf23d0007843f1887c5,0x560a95e563b005846044f80d98843110f33c8f494c01bfe471ba7c4,0x2b81a46a0560a95e568113e2c80d330073b08c016c3b0ac4b06b2af009afa53948f33c8f4001e10fc6,
  0x1301502a5795a238113e3625e026be5ee605c57e63007680ec01586af148ac8fa022c594c8b234f43c8f3001e10e66,0x2712afe05018258a42701b6300ebf2fab8b40b7adaae4c12a9d802b0ca1a1c7d1260458a04d7d5e5646c2912f11646ca6799e47a000f087,0x1d802b10c301021038799e47a4a6004371391d2,0x61808016c43ccf23d001c4e474c0bbf,
  0x1ae06d6e498100bb716458eddca6003c71391be,0x620ec022c9b12cab22c7001e389c8,0x89020053e53000a228900c01a043e92d92444013659785e9b12f184621d27537163916469e6791e929800f1c4,0x1da08d4ec51148b3152001e04a04,
  0x31a623c0b9991d044b129a5a228a4309b8b1dac2b25e0bc2b0a805b34877d00d96c920208894cf43c8f3001e05420,0x61f24781672023522684a1224800f670541585e02d9a06810563e92db5849110439492f58f664a6799e47a000f02a,0x30c0d04021090085dcd12f0bd308c435db8016355112658eaf4d2c7026cf94cf43c8f3549bb001e044a2,0x126068101d84a08da002a689946a6ba4ca23716381367ca6799e47a376a9000f022,
  0x8096b7026cfb4653001e3b5be,0x2b054af2b4089f01a350ca04198c459a7600b6958e04d9f615a3664a6799e47a000f1da,0x9946918cd10541182a5795a044f8b2026d3b3647b3c08620ecb1e53001e00866,0x8a8068820890142c8c806da80431123cc0764c4029785e9b12f184621d2753716381367d8568d996991646ca6799e47a000f1bf,
  0xd3189f01c10ae5dfae02107c1e09008ade9cb56d3b4409b3ecc6e0c430ac72f4bc94c0078,0x2ae45d0400744c892,0x1295700e8415a08186dc188611996b8038bd9e89913286,0xb9688a01d29252ae8b908331a469401c5e8f3cc89a,
  0x5cb44500e952524a198d234a00e2f3cc85c,0xe2d8a103e226bcba2e1812d2d66ec01d5eb990ea8731088da8939909028b35a351e94,0x4e40e03d79444e331cbe042db6a9ab704e03580a02e0f368d9551812458d01e66331a469644914d13b15f4fd876d0f62d2d66ec8b23401d5e2f679bcfeb991449343a6cc497,0x79825b01d10b54d5b82701ac05017079b4aa30248920d234b2248a762be9fb0eda1ec5c99072c625a5acdd91646803abcde7f5cc8a2439892c22,
  0x7c26c4a9c0738ec53000536c89ba2a5b8cdf11803dbb189ca641736e368c39ed575b56cdb16babe9f9a208c8b2219e661696b3764591b29003b69feaf17b3cde8f3fae64,0x92411444f13418a281d06b6ca5c168d236c6a50af81716b8edeb00b91d670a587b172649caa91696b37600eaf3fba66511892c4c,0x1ee038164cb3c7e1de7b0038bcf2b9884646,0x3e155394d351dc3c401d7331890e8921091167c,
  0x3e178593b2c1dc3c401d7331890e89210911672,0x28de4310dc350c81d715c2702ae05c390440f034ca6031a03a1a80918055bf189ca649845cc7a68a32c3cb8da1ed702585a5acddca44591aa9003abc5ecf37a3cfeef8fae66511884696,0x146f21886e1a8651981a07821520078ccc626d890846c,0x2e22780eb921d4440a314c62f8e4704e1381570400b994f732cc06340799ae3b812c8f4d14110861e5c6d0f62d2d66ec8b23401d5e2f679bd1e7f77c7d733288c423,
  0x10394c500764cc9949a6d2a70,0x421e5e504420ca00764cc99310888476,0x205f97c00eca65269b11254a87e,0x83f08881d745cf7321aaa2ae054d27e180aa995079b46bdcada30e842087b47a689696b3764591a00eaf17b3cde8f3fbbe3eb9994462,
  0x62424a13400e8998c622,0x422f8b80b4792c3448a96801d9e799944554aa4c4097,0x15161ba05b6873dd72d1184500f24a06801fc7aa591e91646ca400e2f679bcf33288465e,0x5cb44500ed3a7895252065d9755d208a585a93406dbc1184e130420f8400f0480b8454e4a600e476f7dc6,
  0xa9d273669852323d22c8d94801c81419b9a20,0xc9d41b0750e50c9a94c01c8df0a0cdc4,0xbb807ad4fabbc01c8df0a0cc23,0x1caa2af3f06e1d1ae5a5acddca600e46f9e266111ccd677389fcfbd0,
  0x136aa8bab213a819789a86996e85abd502aa6d5e00896a4d53887286bd81176b7600e476f7c66,0x56859d655cd5902953551715a975641779518783c8b2340028e6888c4a2,0xb638af6c011bccf924091292540076d3e28e6f3c4462,0x2d7a528f8032f42925424490439430076d3e28e6f479e22,
  0x66c0a25d18746e061cf9030a66465a23007bd4350d8320700dbc943438fa24c08bb69c22c8d94a5300723b7be,0xab3ace308b7026298a4bdadebeafeb01d92980390280218b89d2,0x16c732426b053aab006deec680e809187d1ccc61d929ca400e419446280216cc442,0x166859f53d107dc0763c4c60a75575583e8ec65a9b54a530072046280218b9866,
  0x156759c6116e04c7b1e80dbe40abe1605fd7b48e605bd715f57e3b1b494c8b2355200720ca2314010b662,0x4600e0509c3bca44591b2980390231293c9a4724917a1d2,0x3ddc278f00acaf2b4089f01b7d8197d36873822b6b18bf2e323cc12aa467600ac32f6a1a82871f4444c57b4a6a91e6791e800e476c4628,0x3cd5328be2d8d23182b2bcad051d86880a08c230227c5a9656201b315ec045f9299e6791e800e476c47d3,
  0x324a5ad0000744c646,0xb3ecdc2580a292589688c229239808b2365254801cde78108e20,0x11500d10076d4298,0x9bf29594805c909e8218049c7c3520648ed89db26a787b9ea6f1966010e03dff7f1d8a9003b623e8f67c3cde7f140863,
  0x104f7006a40b91ced3dccb3008763407bfee0421043e4f6c04ec016c21085d1646619061bf408bf2f63ccf23d25300723b623,0x68b265014082ed314a891cc1284a2b5270ba810c61d802a4d815ed29916469e8791e6a900391db4cf652e9d,0x2affbfcfeac208af8b727400ed88a38a1f2c7a34d2,0x9bf8fdbf400f0c69a6a2,
  0x9a6097a5c08e0b822d0b39d800ed88808a1f0f94853a,0x19009464a000451ce8908c69e,0x4d7c80203922020008a389cf09094460,0x16755d6751d274c0cc2011c1d5ac180a19c59198610355560f03021f6632622525448e605a9385d4ec01526bdb02c029b22c8d94cf43c8f354801c8eda87b297,
  0x1832b405018338b2330c24a4a891cc0b5270ba9d8a4b5002a4d815ec4591b299e8791e6a900391db50a5ba5c6,0x19c055845b8131ec7a5817fbcd69591745dc115f56f5ed410230a3b00549b02bda533d0f23cc01c8eda852dd2,0x1348182d8c762011368233f4145901b859dad4b50a4cc44a1d802a4d815ed299e8791e600e476d4296,0x27e8280d1a464023096330c988ec01526c0af694cf43c8f300723b6a1,
  0x2cf63dcf6bd6050b2fb010f53bc4401b2396b86a70b52eb302467600a934a9814c57b1e8791e6a94a6469174d80391db,0x19c055845b813591605fd5a01c0cbfd6d5f5715be553b0056197b50d0e3e8081f879204852103b1446594cf43c8f30076b91d2,0x26a01c541f07f9b41595e563b0fa5ed3e8100d24f0fc3a53007205004,0x5d53ade01c88002e2006b0c49e1f874a6799e47a0039028,
  0x584930038a0c,0x2ff01e443305a17805c484309408c470e94cf43c8f3007204664,0xacaf2b4150227c351d802e242184a04623874a67a1e4798039066,0x702accb42ceb2814ad4a8066276d48b221384d81b8a4c0919d802e242f0b43104a2181188e1f299e8791e6a911a45803b5c8,
  0x315c3801c8,0x9c58002b,0x87c5c0024,0x88c5c0028,
  0x92c5c0064,0x1acc5c009e,0x25bc5c0066,0x1dec5c00fa,
  0x1f4c5c000c,0x8c6401c7,0x371ac7001d3,0xb3d8f73daf5d378ee2e008e011fa42,
  0x15a031db75094c5c00610208ba2f2,0x15a031d874894c5c00610208ba2f4,0x3b405ab47c818eb3ae481224a148560d83681590becf52d49c2ea91ae52a62f9063f2991aa9116008e01044f6,0x315a74dd905b24c8f221b40ac85f64e16a5d6542517275dea48f17a6f1d94f1fc808b23552004700822,
  0xc3f4f67d5b402a3e046bd1244711407c84a85c9d748d22c971722c8dc6e53c831fc61520047008fd,0x4602c077cd2d261294a9a669e53c7f20c63170008cb848,0x5cb44500e228d80564efab4ed325494e3129e418f916468009a4f1190c8e5c,0x8c139ce6b9405cb445398e580e0808a370d8053691820e832067f1fa478199457ab93aef5246f964af7e4d8be3129e418f91646aa4008e010c7d1,
  0x726ff01c701b447c9717c6253c7f200047009d0,0x8c139ce6b94e8b98e580e0808a37014da36ad9a10821ed94d7b953df9364af9246b93aef562f8c4a79063e4591aa90023804,0x29b361d720a6bd0ac05cadd7231c46808b2371794b1fc8253c78f43c8f3004704062,0x2300300aca1720a6bd0add7231c46832c01c180172b22c8dc6320c7e53c78f43c8f394b1700470464f,
  0x19191ff96e5803bae0c05602e578be318fe4129e3c7a1e4798023823,0x1545d72ecac011c,0xeccbc0004,0x15fcbc0074,
  0x5c78f43c8f3cc001bf,0xaaf17cc801d6,0x6320c7e53cc801c4,0xbf1fc8253cc801da,
  0xb320c7e53cc801d4,0xaf1fc8253cc801d0,0xc31fc8253cc801e0,0xa71fc8253cc801cc,
  0xab1fc8253cc801ce,0xbb1fc8253cc801d8,0x39e1891e06b5394d55402a30af6a43fde97040b23cac29254240912d331cdad66ef17ceb392373722f3000088bc84,0x3de57900e416435e0e32f9815500a8c2bda90ff7a4d6381c1364da390116c33c02c8f2b0a49509024733c5cb4cc736b59bbceb35c6f392373722f3000088bc9c,
  0x272ebcef301cf13c6729720867a6d023803619e3e32338205017183d283a0c819fe4792048aa95ed48521592a6718b96998e6d6b3779de379a91646e739d66f98000445e,0x271bc751c472059f2481220667c4a548521592a6718be759b8004476,0x1090cb9411086d40a6cebd61e0f0333e252a4290ac9533bc5f39ceb372348b00089326e,0x10414e5411086d40a6cebd61e0f0333e252a4290ac9533bc5f39ceb372348b000893270,
  0x3e4f34ca1604d6380d9390116c00b3e40ccf894a90ac2925424091ccf3ac5f37cd71b000890a7e,0x7a9c6a16c07685a0e80721b46c82380360c0aa86b1c0e08167c8199f12952158524a8481239fe665a6639b5acdde379ae758be6f980004485,0xe8ee36891ad4e743cfdc102cf90333ea90ac2915495094244902d331cdad66ef17ceb37cc00022,0x7c6334d100021,
  0x8ad140050,0x23252d140042,0x1bed14008e,0x25ad140058,
  0x1c6d140080,0x18d311e0594c561493323c089624ee6fa4e75a368b8be6b8d800dc45,0x30a77d5b44574b998112c49dcdf45c5f1bcd4006e,0x1b8d300086,
  0x1a602c0c47ca4298acd273ad1b37c5f4500114c65f,0x54607fb015e94c5632e45e8e46e738be6fa2800d45e,0x7474e47f4f65f45c5c006a,0x7182007a62c5022054ccd9b0e5717472a8ca3b16d6d7a531599de91a569b99e379a917a391b9ce8b8be6e00449c08a62,
  0x40e34c40f0458a4780a02e303fc8fd3b51af4a62b0a42b8ba3954651d8b6b73bd234ad3733c6f35d148bd1c8dce749ceb46c5f3700224e045,0x8b8ad1b69a968b8be6b8d8011270,0x18a03c0a458ffaf4a62b348d2b4dccc8bd1c8dce717d173700225228d429248a5e,0x3a3a723faa62fa2801228d429251245,
  0x6aada38b1f023122969d960076a6dce2fa2e379a96998e6d6b698ddea0003b9b4fa7f,0xe8e9c8fe8b8b8008a5f,0x390080151820e831ffabd7a5315851156dbe2fa2e7645e8e46e739b800fc45,0x14903010841f566118457586dcab28b37cef45c5c007e,
  0x6e717d640088,0x23fd540a02e40400ff23f572b1b4714cd8f8116eb5a22f4723739d273ad1b17d171bcd4007c,0x357450d56ef45c5c006c,0x356d6f59d700077,
  0x1c7d74004c,0x2a30400ffd5c8bd1c8dd7b39c5c0045,0x115d1717d7c005e,0x46345d7c0062,
  0x1b4d7c005b,0x1f5d7c005c,0x1c5d1717d8800a0,0x3361cdf60d8c0061,
  0x11cd71bd9000a3,0x52e8bb15adb36ca00
]
theorem ob1 (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hu : ∀ l ∈ scl [-1,-7,12,-19,28], TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card :=
  orderedBase srcs1 (scl [-1,-7,12,-19,28]) confs1 trace1 a ha h0 hg hl hu
def srcs2 : List Source := [
  .ray [0,2,3,4,5,6,8,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨156,-1⟩,⟨175,-1⟩],.ray [0,2,4,5,6,7,9,10,12] [⟨127,-2⟩,⟨160,-1⟩,⟨159,-2⟩,⟨158,-1⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  F 0 [1,2,3,4,5,6],F 1 [7,8,9,10,11],
  F 2 [12,13,14,15],F 4 [19,20],
  F 6 [22,23,24,25,26,-27,-28,-29,-30,-31],F 7 [32,33,34,35,-36,-37,-38,-39],
  F 8 [40,41,42,-43,-44,-45],F 9 [46,47,-48,-49],
  F 10 [50,-51],F 11 [52,53,54,55,-56,-57,-58,-59,-60,-61,-62,-63],
  F 12 [64,65,66,-67,-68,-69,-70,-71,-72],F 13 [73,74,-75,-76,-77,-78],
  F 14 [79,-80,-81],F 17 [102,-103,-104,-105],
  F 19 [116,-117,-118,-119,-120],C [0,1,2,4,6],
  C [0,1,2,4,7],C [0,1,2,4,8],
  C [0,1,2,4,9],C [0,1,2,4,10],
  C [0,1,2,4,11],C [0,1,2,4,12],
  C [0,1,2,4,13],C [0,1,2,4,14],
  C [0,1,2,4,17],C [0,1,2,4,19],
  C [0,2,4,6,7],C [0,2,4,6,9],
  C [0,2,4,6,10],C [0,2,4,7,8],
  C [0,2,4,7,9],C [0,2,4,7,10],
  C [0,2,4,7,14],C [0,2,4,8,9],
  C [0,2,4,8,10],C [0,2,4,9,10],
  C [0,2,4,9,14],C [0,2,4,9,17],
  C [0,2,4,10,11],C [0,2,4,10,12],
  C [0,2,4,10,13],C [0,2,4,10,14],
  C [1,2,4,6,7],C [1,2,4,6,9],
  C [1,2,4,6,10],C [1,2,4,6,14],
  C [1,2,4,7,8],C [1,2,4,7,9],
  C [1,2,4,7,10],C [1,2,4,7,14],
  C [1,2,4,8,9],C [1,2,4,8,10],
  C [1,2,4,9,10],C [1,2,4,9,14],
  C [1,2,4,10,11],C [1,2,4,10,12],
  C [1,2,4,10,13],C [1,2,4,10,14],
  C [2,4,6,7,14],C [2,4,6,8,10],
  C [2,4,6,9,10],C [2,4,6,9,14],
  C [2,4,6,10,14],C [2,4,7,8,10],
  C [2,4,7,8,14],C [2,4,7,9,10],
  C [2,4,7,9,14],C [2,4,7,10,12],
  C [2,4,7,10,13],C [2,4,7,10,14],
  C [2,4,7,12,14],C [2,4,7,13,14],
  C [2,4,8,9,10],C [2,4,8,9,14],
  C [2,4,8,10,13],C [2,4,8,10,14],
  C [2,4,9,10,13],C [2,4,9,10,14],
  C [2,4,9,12,14],C [2,4,10,12,14],
  C [2,4,10,13,14]
]
def confs2 : List ℕ := [
  0x22ac1600,0x22ac1e00,0x22ac2800,0x220c1a00,0x250c2000,0x24223c00,
  0x24223ac2000,0x242c3000,0x25e25600,0x22ec1000,0x22cc1000,0x244c3200,
  0xc4c23c00,0x24423e00,0x24023a00,0x24c230c1000,0x240c3000,0x24cc3a220c1000,
  0x24cc38220c1000,0x220c1200,0x220c1c00,0x264c2a00,0x25cc3200,0xc66c5422000,
  0xc6626000,0x2a228425a00,0xc602202a,0x284c5400,0xca026600,0xc9628600,
  0xca0c8422000,0xca229800,0x2fe2a2c66c2047,0xc9027e00,0xc8827200,0xc8627000,
  0x24423600,0xc5a24e00,0x244c3400,0xc90270c6600,0x27a23841090,0x27a21002,
  0x27a2382108e,0xc7424a00,0x26824a00,0x240c1000,0xc4c23e00,0xc5624800,
  0xc4c23600,0xc8a27c00,0x220c1400,0xc8a25800,0xc5824c00,0xc9c29000,
  0xc9c278c4a00,0xc8ac3221000,0xca2286c5800,0xc9627000,0x210c0600,0xc102043d,
  0x29c24a210c0431,0x29cc3021046,0x2382048e,0xc5824e00,0x24e230c1000,0xc8a24e00,
  0xc4a23c00,0x24223e00,0x24223600,0xc66c3421000,0x242c3200,0x22cc0400,
  0xc4a23e00,0x25424ec2a00,0x25223e00,0x25424800,0x254c4600,0xc5ac4622a00,
  0x25e25ac2a00,0x25ec5400,0x25e24ec2a00,0x25ec4600,0x25224800,0x252c4400,
  0x294c5e00,0x268c4000,0xc8827024000,0xc9c27024200,0x292c5e00,0x240c2e00,
  0xc9ac5e22a00,0x26ac4200,0x26a24ac2000,0x268c4200,0xc74c4222000,0xc8827e26624000,
  0xc9cc6c24000,0x284c6c26624000,0xc6c25ec2a2203d,0xc9c27ac5e24000,0xcf026624000,0x2e8240c2a00,
  0xcd226622c00,0xc6624cc2a22000,0x25ec44c2a22000,0x26624222ac200c,0xc4a22021,0x2e826624000,
  0x28427ec2a00,0x2e826624000,0x28427224000,0xc8a26622ac2000,0x282c5e22ac2000,0xc9627826624000,
  0xc96c6e24000,0xc96276c5e24000,0xc9627cc5e22000,0xc9627ac5e24000,0xc9627224000,0xc9627e26624000,
  0xca229625c00,0xca229c26625c00,0x292c5c00,0xc9a276c5c24000,0x2cc22cc2a00,0xcce26600,
  0xcd026622c00,0xcea240c2a00,0xcec240c2a00,0xc9ac6e24000,0xc9a27cc5c22000,0x29427c266c5c24000,
  0x28227224000,0x294c6e24000,0x29427826624000,0xc9a27824000,0x294276c5c240c2a00,0x29427a266c5c24000,
  0xc9a27ac5c24000,0xc9ac6c24000,0x294c6c26624000,0xc9c27824000,0x25c24800,0x276242c2047,
  0xc4222025,0x2a2c522204b,0x25222ac202f,0xc302201d,0x2feca0c2a00,0x266c3822ac0600,
  0x22ec0600,0x2a222ac0400,0x24a206a3,0x25a232c0600,0xc5423222ac0600,0x23a2107f,
  0x2fe2049f,0xc8c27800,0xc8627200,0x24a2382108d,0xd1c29a25c00,0x256232c0600,
  0xc4a23600,0x252c3200,0x22cc0600,0x25c25a00,0xc6625600,0xc58c4622a00,
  0xc5824800,0xca029800,0x33ce10a0,0x28227800,0x392c84c10a0,0xcc027000,
  0xc9027200,0x28427ec5e00,0x284c4600,0xc8a23c00,0x284c6e00,0xc8c27200,
  0x282c4400,0xcee266c3800,0x340d3ecfec4421046,0x33e2fe244b0,0xc5a21019,0xc9626000,
  0xc6cc6223822041090,0xc6cc622384204109d,0xc96272220c1000,0x33ac422048f,0x31a2422049d,0x31ac38c1025,
  0xd2031c456246c3800,0x23a2068e,0x26a24c00,0xc562101a,0xc302102c,0x240c0600,
  0x24c230c0600,0x31ee048d,0x28227e00,0xc8a24c00,0x28227000,0xc8c27000,
  0x24023e00,0xc4422e220c0400,0xd1c27622000,0x31cc2045,0x33ad1cc2008,0x33c420b1,
  0x220c0a00,0xc8a27e00,0xc8a274240c2000,0xc8ac6a24000,0x290220c0400,0x36028c2109e,
  0xd1ac9c27e22000,0x29c25223cc0400,0x25223600,0xc5a24800,0x25c25600,0x25cc5400,
  0x252210c0436,0x29625ec0400,0x284278c2a00,0x29ec2a00,0x286c7822ac1000,0x28427000,
  0xc9c28800,0x2a2284c4400,0x294c8400,0xd1cc9425c22a00,0x282c6c00,0x282c5400,
  0xc8cc5422a00,0xd1c26622a00,0xc3a22018,0x2fec2a33,0x240c3400,0xc4ac3422000,
  0x252c3400,0x28e22001,0x290c7822021,0x220c0800,0x24cc38220c0600,0x2fec202c,
  0xc8225cc2a22051,0x266c3822ac1000,0xca025ac2a22000,0xc8627cc5422000,0xc8ac5422a00,0xc5424422ac1000,
  0xc8627e24cc2a22000,0x268c1000,0x28626ec1000,0x280c2000,0xc7424c00,0xc7624c00,
  0xc96278242c2a00,0x71ae6c85244242ae20410af,0xc9627cc52c2a42000,0xd1ac8a27222a00,0xc96c6e24200,0xd1a286c7c252c4222a00,
  0xc5424422ac0600,0x286254c0400,0x111c27025224022a00,0xf1cc6e25224022a00,0xf1c27c24022000,0x31cc7a20490,
  0x71d07a45224a4049c,0xd1c27c22000,0xf1c27225222a00,0xc6623cc2a22000,0x25223600,0xc5823e00,
  0x25cc3200,0x25ec32c2a22000,0xc5823600,0xc58c3422a00,0xc4623022ac0400,0x31cc9cc522204048f,
  0x294290c2a00,0xca0258c2a22000,0xc8c27cc5222000,0x28427cc52c2a22000,0x28ac424202102048f,0xc5424222ac1000,
  0xd3e2fe28c25ec2a22000,0xf3e4fe28c25c22000,0xf3e4fec8425c22a22000,0x28822a220e0400,0xd3e28622a22000,0x36022ac9,
  0xca024cc2a22000,0xc6222029,0xca023ac2a20400,0x282c6e00,0x28a26ac1000,0xc8426c22ac1000,
  0xc8a27600,0x29426000,0xc6024800,0x28626c22ae1000,0xc4cc3422a00,0xd1c29622a00,
  0x29822ac0400,0x240c3200,0x22ac0c00,0x25cc4400,0x242c3400,0xc9a28c00,
  0xc5821018,0x28c26c0c,0x25e24800,0xc9628800,0x25c24e00,0xd462a222a00,
  0xc5e20460,0xc6624800,0xd462a022a00,0x2a022ac041c,0xca024800,0xc9cc6e24200,
  0x29226000,0x25cc4600,0x25c23600,0x25cc3400,0xc9a26000,0xc3420438,
  0x24023600,0xc8c27e00
]
def trace2 : List ℕ := [
  0x615801c7,0x5154571a001c3,0x20bc294e400734824d2493c965e,0x29305ec093985800744b659e7984aa5f,
  0x1449573cd61589325c99523cbe00280208a2514a3804,0xc65cab2280e2d82b0a47d00da45918558cfd02c702397e600a82b0ae1fc802f927681a151d266206900280208a2f128a51c,0x632e559143f9005f000d677251fcf7d5369f4e69c,0x18ad2ac4681cd32b27990a0396c0f856148fa018ba2f11c45a0abf30054158570fe401385f1eca1a4ed0342a3a4cc400133d2080ec628a2f128a405,
  0x124cab4ed29fa058e0779d08c2de348014010451789452,0x1c7a1206730a9d924004c840c7d92e010704a,0x24995002823a04,0x98b46052f673003a25b2cf3cbe61,
  0x315055554458773c8007beaa18f27d349bcda4c,0x5f010002390c93cd209149e4d,0x1ad5cdac60d525454d4d80d4e0890394f4f93d2809d671986050d1b88154d45007350a9924841167beaf5fb260,0x4b00c038f21dc7100264207beaf652a934d9b4d6693a9dc711a3e9e4de86,
  0x731e9c00133d94aa4d3688,0x18cfa3e8395e5896471a8a003df54da423e9e4de8c,0x2340e0310222475035b16bdb02bcb12c8e354d45002153210459efabd7eca55269b419b484388d1f4f26f,0x1ccbab4004cf652a934d90a346e,
  0x39562280099eca55269b2112a3478,0x4481a072e0adab0d9368d99e6038b2d135a2e8bc4094852978622d25b13c97288d815c56150a9a8a00e6a153249080ec628b3df57afd9e5978a44d,0x3b0842104330ca318c02e8bc000872c664c,0x12dab182d8b4d6b6cc72d25e14a52146510b8408b000e6843abd7ecf2f9e993da2d0a5e,
  0x35cc10039a10eaf5fb2993da2d0a60,0x35adb0b6c6356ccb20c49c4351f205370bd9ccdb90200e8f3421d5ebf6797cf4c9ed1685,0x16dad630fc24c8820401cd0811c8a58,0x22003818719604b1003fb5ad12e272a889713cdb01281b1cb49482e1ded5a30a4b74372fe9ca6e9a20c820de368ba2f1023e9d6a28b000e8f3421d5e5f3d4484,
  0xd3812d131c520b8d59de372188c292a723a4590edcb763e9d63981e1283e1605615052408b09ab40d0803a3cd50f4821be,0x557589113cc7e43d0e01c904c92e278ef6752d6b5a20251852501039b66e9924cd8e5a4bc2b8ac2a0a5290a32885c1745e2058623c58007342004ecf2f9e5e,0x355d5393e4f46f4a97754d4500013ae54,0x3001c04480ad20464189ad66d9a6659062568681a119c8615001cd2690c7a49ed0b4725c,
  0x2f6051cc00e8984ba5f,0x1800e0233ca124056902320c4d12d252380df9244d97cd03423390c2a003a3cd30934871d1e927b404,0x688a4701bf3a5193e0037046c2ed3f595932f8bd51d2662001d1e699b7fda,0x344520039a4d2492c825e,
  0x1ad66590625c070cbe007479a612690c9241,0x10348d1340ba0019bc22c,0x38de374ce1cccc3341900ceb464042045421867681a16212651c006620171447a,0xc380dc368d935ca91d8aa2cc006620173aa6b3a9ed1094,
  0x186f9b66b1aa6781ce3966550ec5499c0033100b8994ba77abd9359d4f688,0x186e1b26b81ccfb1ac5a3e839e25499c0033100b8994ba77abd9359d4f68c,0xc37cd6354cf0396e519021ec752f4a933800662017132974ef57b258359d4f690,0xc358cf2a4ff4711e4f17d360006620173aa6b3a9ed049a,
  0x186e1ae073966c2fa9e23c8e1fe5499c0033100b8994ba77abd9359d4f682,0x186b19e071846016a9d26e9a20c06b98e5392e438c6097e089a869a1203b8a463560c8300b828090360199a661d639986b28c43215256a3290284c3b3c5c0084099c7cb80362a6a2b42d028e933102a10c33803cbd133100bea2,0xe103402102e23265e97636342d00a8430ce00e8f34cdda,0xe9713c04ad2510d67d2ca2e8bc4ca96c61ce2c000cdcfe5840765e,
  0x3e5ab701cf630e73bc04074130806c19c86151a068401d1e6199ffbe,0x59c076ad9b669683e5c01b16539c01d1330bc5a391df3f965f,0xeb5ad4b39ce001e8bc5a391df2c6658,0x3acca213c04ba4b4944e885a189ce0222a749f07511c359f49faca2c340d08ce430a800e8f30cc06,
  0x1d6078061a0269aa8e93310d034200e62840fc0,0x5d0f0245403bc0e73d332b8ac2a186001982004e7f67965e,0x1abb2f0ba9e077a94e8b80ea87a250922181ebba54758d8618ba2f296023a8e98e0a9a8ad03429a8a8430ce00e8f30cc04,0x7403dd008c03759d31c1454d5a06854749988007479866,
  0x2494fe5e400107f4fac13c,0x1ad284792ecbd64c0066e69048a5a,0xeb00c0f0844575c7051d2662135681a1001980fcc,0x25d93998c205cf0104c0e0e71acfa1606721854681a1001147666e6f2fa1da,
  0x12ec9ccc6102e78081202a019d607bb6738d6381f4ed0b03390c2a340d0a8e933109a8008a3b3301f97d0,0xdb8a0180e7595a0201ecf30ea124040b9ce23b8738d8381765eacac9bb4d0b40a3a4cc40ce430a89a8008a3b3301c73cb,0x6091d60201e40b9ce20d8381765eb26ed28e93310d0b403390c2a26a003301f95d1,0xeb00c0f078407787051d2662135681a1001980fca,
  0x5b01865196649906398c6291a071726097e5715854022e68320b838398060201e5c1526a1a649212a5b9ce23baee3beed0d8381765ea7ec9b42d028e933103390c2a26a00228eccc07,0x711d71b0bb2f5930019883d1,0x6b4fb24c09399d970c350c9e101119239e02f9933e8bd2ec6b161a06846721854001147666,0x1ad2809d1b9c40011483cde89249a43,
  0x1eca3229a803b746,0x93d4ee3b4f701d845208821082180e73a8f8160003b0372f9e4c,0x252f3f0a627c8378de5390ec7903c0dc360cc2f011192380b78858681a119c8615069001147606,0xc57ce12dcb44a528579602a5c44491b49d645b5240240e475bd2b8ac2a05c61523489ab6a9965bd4c1b80f6f9863ac030f03b0e8390dc360cc2f058584d54749988681a1007480fc0,
  0x1b90ac2a0a4031f89248da83f472011e7681a151d266205421867007480fd1e692b9e5e2972c70a0,0x2981ede9d601b78f400e2e8bc2c92e4c1c8d58dc04ae686134c61ce8bb14023ced03429aa8e933102a10c338b0001df480fd1e690b9fcb,0x48daa6a00f3ac0307c417a4096ad8c39ce44309a1b97345d8a011e74d54749988681a11605421867000efa407e8f3485cf,0x1c5715854380d4920bdb48c2a4607924c31d6038061f04a2709af50dcc52e6721344c12e2c9ce2e8bc023ce9aa8e93310d03422a10c3380077d203f479a42,
  0x1ebd1d60184a27008f3a6aa3a4cc4340d08a8430ce00e901c99ce,0xdc856150520f8fa01b2a7e8e433008f3a3af6340d0a8e933102a10c33803a407e8f3498a0,0x380370d4deb7c038a629082079d601b78f6bd8c2108410cc301ce2e8bc023ced03429aa8e933102a10c3380077d203f479a4c,0x380c730471003a248,
  0xf1bdcf5902023cef3016f13de2a10c338d200228efa3cd,0x46d135b5a4038092b8ac2a05c615236adaa6554c1b80f6f9863ac031082212047119f06300479de602de239c584d54749988681a11508619c690011477d1,0x35ac52288b8124aa9c918f8d52f4cab2ca61cc07b7a479d6018962207e130a027be2c6102023cef3016f11ce2c26aa3a4cc4340d08ce430a8348008a3b,0x6e96c46003010260dd407c9474998819c86151a06840045e87340fd2,
  0x7db5a8c1282d0c4a03e45db260022f34cc10,0x7581e018700a808fa0e005be6348a8430ced0b40c424ca3a6a00e81179a07,0x2c374fc044548e1a5a06846721854000eba006,0xb111da7d5a16806900117a007,
  0xfbbecf90008bd0,0x469e379c33010ef5040b7bde17e1401885a7c9a068467218541a40045,0x5f7e40032,0x617e4003e,
  0x787e40036,0x7a7e40034,0xa77e40052,0xbc7e4005e,
  0x1087e40082,0x1897e4005c,0x1e70115c53c0b1b86c19c86151f91a40060,0x1c07fe0180801d1,
  0xf5f0eb00c261413551d26621a0686030001c75d2,0x8001a85256ec2f2bc216781de020a21c01ebba5475aa70028afc8ce430a8d034301a6a001d2851604,0x1de3a0080782a138070298638017020d2c424ca3c06d03429a8a8430cea28000e3a,0x3a962eaca0238a0583c0a850131cefd3f6fe3fa3390c2a0d2d03430180077be,
  0x3924efaca9f9ce4da4201c0f033f4fdbf8febf2c424ca38000e66,0x953d0c45d8c0104b0dc0b820e7818587f9f97e9fd19c86151a0686031a40007,0x8e8240010,0xea824002e,
  0xf8824002c,0x7da03824003a,0x10542186782801c1,0xe78340030,
  0xde03685a083801d2,0xba03685a083801ca,0x2c698400067,0x165848003c,
  0x3a6098480038,0x3c1905c1efec1afe3f708bf509c2800
]
theorem ob2 (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hu : ∀ l ∈ scl [-1,-7,-12,-19,16,21], TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card :=
  orderedBase srcs2 (scl [-1,-7,-12,-19,16,21]) confs2 trace2 a ha h0 hg hl hu
def srcs3 : List Source := [
  R [0,1,2,3,4,5,6,8,9] [127,128,129,130,131,135,134],R [0,1,2,3,4,5,6,8,10] [127,128,129,130,131,135,148],
  R [0,1,2,3,4,5,6,9,10] [127,128,129,130,131,149,148],R [0,1,2,3,4,5,7,9,10] [127,128,129,130,136,149,148],
  R [0,1,2,3,4,5,6,8,11] [127,128,129,130,131,135,168],R [0,1,2,3,4,5,6,9,11] [127,128,129,130,131,149,168],
  R [0,1,2,3,4,5,6,10,11] [127,128,129,130,131,169,168],R [0,1,2,3,4,5,7,9,11] [127,128,129,130,136,149,168],
  R [0,1,2,3,4,5,7,10,11] [127,128,129,130,136,169,168],R [0,1,2,3,4,5,8,10,11] [127,128,129,130,150,169,168],
  R [0,1,2,3,4,5,6,8,12] [127,128,129,130,131,135,194],R [0,1,2,3,4,5,6,9,12] [127,128,129,130,131,149,194],
  R [0,1,2,3,4,5,6,10,12] [127,128,129,130,131,169,194],R [0,1,2,3,4,5,6,11,12] [127,128,129,130,131,195,194],
  R [0,1,2,3,4,5,7,9,12] [127,128,129,130,136,149,194],R [0,1,2,3,4,5,7,10,12] [127,128,129,130,136,169,194],
  F 3 [16,17,18],F 4 [19,20],
  F 5 [21],F 8 [40,41,42,-43,-44,-45],
  F 9 [46,47,-48,-49],F 10 [50,-51],
  F 12 [64,65,66,-67,-68,-69,-70,-71,-72],F 13 [73,74,-75,-76,-77,-78],
  F 14 [79,-80,-81],F 16 [94,95,-96,-97,-98,-99,-100,-101],
  F 17 [102,-103,-104,-105],F 18 [106,107,-108,-109,-110,-111,-112,-113,-114,-115],
  F 19 [116,-117,-118,-119,-120],F 20 [121,-122,-123,-124,-125,-126],
  C [3,4,5,8,9],C [3,4,5,8,10],
  C [3,4,5,8,12],C [3,4,5,8,13],
  C [3,4,5,8,14],C [3,4,5,8,20],
  C [3,4,5,9,10],C [3,4,5,9,13],
  C [3,4,5,9,14],C [3,4,5,9,16],
  C [3,4,5,9,19],C [3,4,5,9,20],
  C [3,4,5,10,13],C [3,4,5,10,14],
  C [3,4,5,10,19],C [3,4,5,10,20],
  C [3,4,5,13,20],C [3,4,5,17,20],
  C [3,4,8,9,20],C [3,4,8,12,20],
  C [3,4,8,19,20],C [3,4,9,13,20],
  C [3,4,9,19,20],C [4,5,9,10,13],
  C [4,5,9,10,14],C [4,5,9,13,14],
  C [4,5,9,13,16],C [4,5,9,13,20],
  C [4,5,9,14,17],C [4,5,9,14,20],
  C [4,5,10,13,14],C [4,5,10,13,19],
  C [4,5,10,14,17],C [4,5,10,14,19],
  C [4,5,10,14,20],C [4,5,10,17,20],
  C [4,5,13,17,20],C [4,9,13,16,18],
  C [4,9,13,16,19],C [4,9,13,16,20],
  C [4,9,13,19,20],C [4,9,14,19,20],
  C [5,10,14,17,19],C [5,10,14,19,20]
]
def confs3 : List ℕ := [
  0x22ac2400,0x22ac2800,0x23821840e20282,0x23840e20281,0x23822021840e20283,0x23820e7f,
  0x300c0ec021c,0x304f0020217,0x300c20c022c,0xc182023d,0x4fe25021820e20288,0xc962022f,
  0x25c45862021820e20287,0xcfe26022a00,0x2fec66c2800,0x264c2800,0x25cc2200,0x2d2264c0e00,
  0x2ccc6400,0xc6626000,0x264c5e00,0x26426000,0x29ec5e00,0x2e8c6400,
  0xceac6421800,0xcea2a000,0xcea2ce00,0x2e82ce00,0xcd2c2820e00,0x294c6e00,
  0x2fe29227b02221800,0x29428600,0x296c7a264c1800,0x2fe498e7a264e1800,0x29427ac64c2221800,0x294266c2200,
  0x294c2400,0x264c2400,0x2fec66c2400,0x6fe4a029266422021820ea8,0x2fec1825,0xcfe29a20e64,
  0xcfe26220e65,0x2feca8ca0220c0e31,0x2fe2c0ca0c0e31,0x2bec9400,0x2bcc9426400,0xcc8c9426400,
  0xcc6c9426400,0x29ec6400,0xd044fe298c6621820e00,0xca229800,0x294220c0e54,0x6fe4a2294c6622021820e87,
  0x8fe4a2294e6622021820e86,0xcc020e4a,0xcc8c6620e4a,0x8fe4a2292e6622021820e95,0xafe4a229306622021820e94,0x2a2c7a264c2e00,
  0x2c4c6623800,0xca0c2420200,0x29ee2420200,0x294c5e00,0xc4a22021,0x2fecc8c38e2220200,
  0x4fe2bcc3922220200,0x4fecc6c3902220200,0x2fec9ae2220200,0x2fe2c2c66c0265,0x4fe2be2a2c3902200,0xcd0c2820e00,
  0x25cc5200,0x25c25a00,0x28c25cc0200,0xc6625600,0xcfe25622a00,0x28822ac0200,
  0x29425ac2a00,0x29225a00,0x292c5400,0x294c52c2a20200,0x292c5200,0xca026000,
  0x29e26000,0xccec5e20200,0xcfecd0c5e20e20200,0x29425600,0x2c229423800,0x2bec64e2220e20200,
  0xca029800,0x2a0294c2200,0x2feca0c2800,0x2feccec2800,0x3032fe2cc86000,0x3030fecce66000,
  0x2fe2e902820e00,0x2feceae2820e00,0x2c422ac0e00,0x2fe4c4264e0e00,0xd004fe2c2264c0e00,0x25cc2400,
  0x29e29800,0x29ec2800,0x294c2800,0x2fe2cd02820e00,0xcee2d200,0x302d00ceee2821800,
  0xcf0c2821800,0xca2c2820200,0x26425600,0x264c5400,0x25c25600,0x25cc5400,
  0xc862022a,0xf006fe49025c00,0xd002fec8426425c00,0xd0028826425c00,0x294c8400,0x250218c0235,
  0xc2a20251,0xc8e20210,0x2fe2d0c0e50,0x3102fe29420294,0x2fe2eeccec1800,0xcea2d200,
  0x2e82d200,0x310f00c18c0e20228,0x500c8a21820e88,0xcfc280c6400,0xcf8280c6400,0xcf6280c6400,
  0x2f2280c6400,0xcfa280c6400,0xcf4280c6400,0x2f0c1820251,0x2c222ac0265,0x302c2ac0ec0233,
  0xc9c20213,0x25c22ac024a,0xcfec9022a21837,0xc9a2022e,0x2e4c1820264,0x2da26642ac20c1859,
  0x5022d6c2a220418a9,0x5022d422a220418c2,0x5022d4220418c3,0x35222aa8,0x302cd8c66e2a218c0249,0x2e22666c,
  0x502ce0220418a9,0x2de22ac1800,0x2b2c2a22060,0xcbc21870,0x302cc6c66c2ac0249,0xcbe22a63,
  0xcca20e13,0xcfec5e22a20e65,0xcfece622a2182f,0x2dc22ac0e73,0xc8226625c22ac022c,0x29426000,
  0xcf4c2a21800,0xcf6c2a20e00,0xcfac2a21800,0xcf8c2a21800,0x2f2c2a00,0x294c2ac2220200,
  0xc5824a21810,0x29622ac0231,0x2c4294c2e00,0x294c2a2022e,0x30450028025cc02a9,0x30430028096,
  0x300cfcc2ac022c,0x8fe292250c38218402a9,0xca220215,0x2fec6615,0x2e82a000,0xccec6420e00,
  0x294c5400,0xcfecec21820e4f,0x3114ff2f68a0c0200,0xcf42a000,0x310cfe2f22a0c0200,0xcd227ac5e258c4a20e46,
  0x4fe28221820e40287,0x2fec8225cc022c,0x3102fe25c95,0x3104fe26425ca8,0xc9426425cc0200,0x300cfeca032,
  0x30e30029ea8,0x27aa66c58e4ac38a2a83,0xc8cc4221820213,0x30e3002cc20ec2,0x32a2fe29e202c2,0x2ccc5e00,
  0x30e2fe26494,0xcf826ac6400,0x29ec9400,0x30630029295,0x32ad06d0049,0x306300cc620e95,
  0x300cbeca022ec18c0e64,0x352300ca0c2,0x306d00cc822ee18c0e41
]
def trace3 : List ℕ := [
  0x4d1440105,0x4e1440103,0x5014400ff,0x52468002f,
  0xaa8e0022250,0xb08e0005460,0xb28e0005066,0xb88e000c8d2,
  0x34a382a0004492,0xd62a000c896,0x362382a000c898,0x1b45400088c894,
  0xe28e0004866,0x724700151101914092,0x73470004b,0xe88e001929a,
  0xea8e0019662,0x3b238001018d50a0,0x1dd1c0018d80a0,0x1e51c001917894,
  0x1ed1c001918c94,0x3ea348e000cc98,0x80470010f10288cc94,0x81470010d10288cc94,
  0x84470012b10288cc92,0x85470012910288cc92,0x4323a2a000c8a2,0x10e288018866,
  0x116940008620,0x460a28e00044c8,0x468a28e00044bc,0x470a28e00044c6,
  0x11e8e000449a,0x2411c0032d8466,0x911451c000897ca2,0x12e8e0005456,
  0x1428e000bcd0,0x146288018494,0x14e8e00050a0,0x1508e00050ce,
  0x54a368e000c0cc,0x552368e000c0ce,0x1568e00050e8,0x1588e00050ea,
  0x15c8e000c8c4,0x15e8e000c8c2,0x1688e00050cc,0x16c8d80050ee,
  0x17c8e000b890,0x2fd1c00170c884,0x3011c00170c888,0x18a8e00142d0,
  0x3191c004a62094,0x18e8e001dcce,0x1908e001d4d2,0x1928e001a4e8,
  0x1a88d8005467,0x35d1c000a8de90,0x6da3600a988054d6,0x6e23600c288054d4,
  0x3751b0061c40d4,0x6fa36001524db066,0x3851b0054c40e0,0x72a36001524d8c66,
  0x12a39c0062,0x741ce8e000545e,0x3a51c000a8bee6,0x1da8e00054f4,
  0x1e28e00054f2,0x3c851000885494,0x1e6940004258,0x1e8ad0005496,
  0x1ea8e8018894,0x3dd1a0054cb880,0x1f08d0025a80,0xfa1451c0054ca092,
  0x1f88e0005666,0x7e8a28e001d0a0,0x2008e0013eec,0x4051c003da20a0,
  0x4091c00441e8a0,0x40d1c00441e4a0,0x208940a8002c1791ad2,0x20a8e0021e82,
  0x4191c001710459,0x41d1c004acb910,0x8423800a8970c910,0x2148e000caa0,
  0x860a2940a800838a8b066,0x43d1c00616549e,0x882368e000bccc,0x4451c004a4c90e,
  0x45d1d003257ca0,0x4651d0020e0cc8,0x490641b058b8520b2505402486716920007939028,0x42c0515c5313c1116c894691b47051007153c5c,
  0x1730311413c114881836179159132c4891851a46d1c144d500717b29e,0x6451270607f4aca548d714691b470d556801d9504193620,0x18299220457b220a548d7135401c5eca820c9b,0xba804b6aee94af8b8a348da3800e2f654106,
  0x182993a4881113d7d48d71294880657a0f82d128125e0d514401e6f272147d2,0x450601a054a42993a4e5384dd2216c5f181234914651d2c354e756801e4e31914022,0x2ea010ae0a88ebe8a6278222f8c0382fe8d2368e2b428803cde4e319141c5,0x1750085714c4f4691b4705100190b820,
  0x85c16f478145818125093054350cc5f180b92e91a46d1c56801e6f2718c9c4,0x22c08b60a8900cb00c10f8380c02f82cbf1f6a9024bc2b400f37939067,0x45bd4e478140cc11358bc2509316c125e1262596660d604691b47001e6f2720425c,0x910220c0522382a7b1b0c2024bc0bc9325eadac2b33066aab400f37939021,
  0xd334c8c35984f4691b47051001984092,0x238300aa526b106092f02f25eadac2b330cc2b066aab400f37939095,0x14c53061c4f614c3599831451c46d1a0079bc9c8,0x5314c04f30d524691b47051000a92820,
  0x116f5391e0503304560624ff3d89c2646e12d3d54812130136211a46d1c0079bc894,0x22c32440c06a2382a949ac41b143f024b0ab6a91868f89825826c42b46a803cde4,0x8c0d0309e2729c2444125e9aa760924061ac2949060a9acadacc2f1ce6aab400f3254cc22,0x6f012b2a3c0a13a4d9340c0621a022b024c9792c09240b0a524182a6b2b6b30bcc62348da386aab400f3254cc21,
  0x7379583901a118e6061596184f634154a4d65855b048835993b4d52f179202091a46d1c39cd51455a007992a66,0x820c82c4f93c300267daa400f319f8c60,0x6d6c5d13e280534353600083c25e,0x1910571059815e4156402f10c3a04cfb5498f56801e6338838dd8,
  0x650b104055c41615d8104cfb5484f14d1a46d1c14401e6338838c5c,0x420599017c1354801e6338838c5e,0x2f40c8541e02ac9af66c324c8b1e099f6a909ead0a200f319c41c6,0x5a01d524b25154400795e228,
  0x208320b2ce310260932a691f6a931600f319d3ee8,0x208320b0c8318260932a691f6a931600f319d3eea,0x222d8600a836380be2e82c1e0820ca9a09b1eca024ca96aa783acbb16691f6a92d0cb2b400f319d3ea1,0x42e0b7a3c0a04808928498b609ac0ca024ca9a47daa4c59105c974b8a348da3800f319d405c,
  0x122044180a83a054d86652317d712948804d8f65012654d23ed5262d8e3555a007992aa0,0x2a1d2f2bd05c0b0f830b30cd31e0932a691f609aa4c7316ad003cc95,0x2a0441529999651981bc8a3b113048b366d5a0079b9067,0x8b7a9c8f028122c008b127b1384c8dcb3338379447f82459b368d2368e003cdc8,
  0x8b7a9c7b026ceb368d2368e003cd10,0x28de5916305c32050cb4799e3ad603109504553624f657c9c2655226013674123fcc12cca21bc6a1a19b4691b47001e6,0x1f2b003cc4abc781de772bacf801282a,0x1d545502d56844cd23eda000253cad2,
  0x1d53c661956844cd23eda000253cace,0x21c058362b8a6d1342278221607e2002c0ca9ab8a122d8de89824598267daccd02348da3828801285c,0x27822be94c0c86c1b84a37a2609166099f6d002ad19d8450a2ad00129d2,0x27afa0887214034960de3c27eb1024598260ab467611492a5a3d25c0b348b3340289cead00128a0,
  0x3b06c19535a53f85d484166901568d663ec136801244cec2cc8a5680094,0x8269800c0,0xd9fc2ea420b0761b80391c6ed344cfd0,0x156046017d5a00083a264,
  0xeaa2a816a0076bc7cad2,0x870162b82aa109e29a348da38ad0a20010744becc,0x754f1986506dab6a9901003f059a96a166348c3007238dda10345daa3,0xe018054d8618d65855b5491f3ec7e698d556801c8e376840a2,
  0xaaf24f8c2d42d0d62cc61b5aad00391c6ed0838ad1,0x386a57d5c54d6b84f14401c8e376841c5,0xd482c13858d7acc61b5a00e3723b420,0x42e0b7a3c0a1284982a5d172300be8d2368e2b4002cf479e64,
  0xa9acadacc2f2b4d3003a266,0x36a1a840068f85a660,0x112c05b000878a5c,0x1b5d0a0055b46cdaa5a17a0f4400b03f534165c5b0348fb549b256801c8e376ba265,
  0xda0460ab62300bedaac0d82b400e471bb5d1,0x4881106070490d86d1a63540021ecf152e64,0x488180452f498166dcd86d1a63540021e9f678a97,0x2cc0b2c291b7000e9f6443c5,
  0x6e4270e0376d9b0007238dda,0x3c7cabc781de772bacf800b22a,0xdba46b8832bd1f6ddac000ed8878bd9,0x68a44e5384dc390441551d461c06017db46f1ba69ce756801c8e30878a64,
  0xa93e3086c0c82cb8b7ade368dd1f6b3376b02b400e471843c5,0x3620b0441584cb3376b037c00e471843d8,0x1960bad66797a5d0011e645075d1a9142a2506f2,0x1960bad46897a5d0011e645075d1a9142a2506f4,
  0x1960bad26717a5d0011e645075d1a9142a2506f6,0xca32cc205d12334bd2e8008f3275d1a9142a2506f8,0x21705bd1a46d1c00190b910,0x1e340cc05ccb711c3709c17016e5314b52895084156c4c46f85f180191f0fb6ed606e8bd2e99f56801c8e3084c9d1,
  0x23c0a3884a1265c974002c9939e5c,0x230082ca8f0284e9340c1b0e303ee28325d1723e24891b747db76b037cdfa348da38d31aa00e47184264,0x5cc0f5bd1e050bc2ec9424c1527c6108025064165c5c76f9663edbb581ba4691b4715a007238c21,0x2160c80a7d8ae6b09e29a348da38d30a200ed881425c,
  0x2f41286c0a82c4f8c2b303261b92b8b90dd2b400e4718caa3,0x1cde560e406839398185658620c155855b548d32b51f3ec7e728d8725716e84f7211a46d1c69ce7698d556851007238c65,0xd2ec722eeac22cb680e0300a27b4e73a348da382880040c561a83bf50,0x697669ce70031586a0efb1d7ac9,
  0x25d51a46d1c00418c90e,0x1a8c2b07239abbadae722c8aa4ee6072bd9b00cb52c0a8ea32683e39627b90dd0a28e2368d00391c6,0x655782dc1273c01c8,0x13740002b,
  0x4c7440028,0x11f7440060,0xad74400c4,0xc374400a3,
  0x34ce774400c2,0x1527440067,0xe274400de,0x15b744005e,
  0x1617440096,0x359a6744005c,0x571d974400e6,0x3a9dc74400dc,
  0x1bb7440059,0x1274801c7,0x555a76dd974c01d1,0x7e7540098,
  0x20da675c00c8,0xd876c009a,0x1607780021,0x17275dd17780107,
  0xd978800e4,0xe369dd179000b2,0x619d77900092,0x369e475dd179c00da,
  0x159745d77a000c6,0x60d5769e3785a67a001d9,0x157745d77a000d8,0x399d17a800be,
  0x381d77b000e2,0x1cde4691b471e57440152,0x561e47bc00e0,0x154791d17bc00d6,
  0xe47c000bc,0x68e77a9d4759ed69de27c801df,0x111e07addf7cc01e2,0x71dc775ee7c1d87c5e97b1e67d000d5,
  0x155791d17d40185,0x559e47d40187,0x1cf2a388da34fb3ee00
]
theorem ob3 (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9)) (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hu : ∀ l ∈ scl [1,7,12,-19,128], TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card :=
  orderedBase srcs3 (scl [1,7,12,-19,128]) confs3 trace3 a ha h0 hg hl hu

theorem S9_P1 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ a 1 + a 6 = a 7) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 4 = a 2 + a 3) ∨
      (¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ a 1 + a 5 = a 6 ∧ a 1 + a 7 = a 8) ∨
      (a 1 + a 2 = a 3 ∧ a 1 + a 3 = a 4 ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  have b1 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
    have hv := br a h0 [(1,1),(2,1),(3,-1)] 1; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  have b7 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
    have hv := br a h0 [(1,1),(3,1),(4,-1)] 7; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  have b12 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
    have hv := br a h0 [(1,1),(4,1),(5,-1)] 12; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  have b19 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
    have hv := br a h0 [(1,1),(6,1),(7,-1)] 19; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
  rcases hb with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3, c4⟩ | ⟨c0, c1, c2, c3, c4, c5⟩ | ⟨c0, c1, c2, c3, c4⟩
  · apply ob0 a ha h0 hg hl
    intro lit hmem; simp only [scl, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact b1.2 c0
    · exact b7.2 c1
    · exact b12.2 c2
    · exact b19.2 c3
  · have b28 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
      have hv := br a h0 [(1,1),(2,-1),(3,-1),(4,1)] 28; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    apply ob1 a ha h0 hg hl
    intro lit hmem; simp only [scl, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 (b1.1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 (b7.1 h))
    · exact b12.2 c2
    · exact Bool.eq_false_iff.2 (fun h => c3 (b19.1 h))
    · exact b28.2 c4
  · have b16 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 16 = true ↔ a 1 + a 5 = a 6 := by
      have hv := br a h0 [(1,1),(5,1),(6,-1)] 16; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    have b21 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 21 = true ↔ a 1 + a 7 = a 8 := by
      have hv := br a h0 [(1,1),(7,1),(8,-1)] 21; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    apply ob2 a ha h0 hg hl
    intro lit hmem; simp only [scl, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bool.eq_false_iff.2 (fun h => c0 (b1.1 h))
    · exact Bool.eq_false_iff.2 (fun h => c1 (b7.1 h))
    · exact Bool.eq_false_iff.2 (fun h => c2 (b12.1 h))
    · exact Bool.eq_false_iff.2 (fun h => c3 (b19.1 h))
    · exact b16.2 c4
    · exact b21.2 c5
  · have b128 : assignment rows 222 (fun j => gap a j) (flagAssign a 9 222) 128 = true ↔ 3 * a 1 = a 3 := by
      have hv := br a h0 [(1,3),(3,-1)] 128; norm_num [evalRaw] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    apply ob3 a ha h0 hg hl
    intro lit hmem; simp only [scl, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact b1.2 c0
    · exact b7.2 c1
    · exact b12.2 c2
    · exact Bool.eq_false_iff.2 (fun h => c3 (b19.1 h))
    · exact b128.2 c4

end FLTrial

theorem OMA.solution : OMA.R_arxiv_2402_01471_R3_H4_R1_H3_R1.H1 := FLTrial.S9_P1
