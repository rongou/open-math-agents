import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1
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

def replay (db : Trie) (i : Nat) : List Step → Bool
  | [] => false
  | (c,hints) :: rest =>
    if rupGo (blockedOf c) (hints.map db.get) then
      if c.isEmpty then true else replay (db.put 20 i c) (i+1) rest
    else false

theorem replay_sound (v : Nat → Bool) (db : Trie) (i : Nat) (steps : List Step)
    (hd : db.Sound v) (h : replay db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replay] at h
  | cons next rest ih =>
    obtain ⟨c,hints⟩ := next
    simp only [replay] at h
    split at h
    next hr =>
      have hc : SatClause v c := by
        by_contra hn
        apply rupGo_sound v (hints.map db.get) (blockedOf c)
        · apply foldl_block_sound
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

def clauses (base : List Clause) (data : List (Clause × Conflict)) : List Clause :=
  base ++ data.map fun row => row.1.map Lit.flip

theorem no_model {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict)) (trace : List Step)
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x external) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row)
    (hcheck : replay (initial .empty 1 (clauses base data)) ((clauses base data).length+1) trace = true) :
    False := by
  refine replay_sound (assignment rows limit x external) _ _
    trace (initial_sound _ .empty 1 _ trivial ?_) hcheck
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx external row (hdata row hr)

def checkRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) : Bool :=
  let (core,w) := row
  let comb := linComb rows w.terms
  w.terms.all (fun t => core.contains (t.1,true)) &&
    core.all (fun l => decide (l.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      core.contains (w.target,false) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem checkRow_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict)
    (h : checkRow rows limit row = true) : certifyRow rows limit row := by
  obtain ⟨core,w⟩ := row
  unfold checkRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    ] at h
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  have hb := h.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb ⊢
    simpa [List.all_eq_true, List.any_eq_true] using hb
  · rw [if_neg ht] at hb ⊢
    simpa [List.all_eq_true, and_assoc] using hb

end FreimanLevCertified

namespace FreimanLevFastRup

end FreimanLevFastRup

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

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

theorem site_card_ge (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  have := card_ge_two_mul_sub_three (sortedFn_strictMonoOn A) hk
  rwa [image_sortedFn] at this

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

namespace FLTrial.K6LAll
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0],
  [1,0,-1,-1,0],
  [1,0,-1,-1,-1],
  [1,0,0,-1,0],
  [1,0,0,-1,-1],
  [1,0,0,0,-1],
  [1,1,0,-1,0],
  [1,1,0,-1,-1],
  [0,-1,0,1,1],
  [0,-1,0,1,0],
  [1,1,0,0,-1],
  [0,-1,0,0,1],
  [1,1,1,0,-1],
  [0,-1,-1,0,1],
  [0,0,-1,0,1],
  [1,-1,0,0,0],
  [2,-1,-1,0,0],
  [3,-1,-1,-1,0],
  [4,-1,-1,-1,-1],
  [5,-1,-1,-1,-1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [4,-1,-1,-1,0],
  [2,-1,0,0,0],
  [3,-1,-1,0,0],
  [1,-2,0,0,0],
  [1,-1,-1,0,0],
  [3,-2,-2,-2,0],
  [2,-1,-1,-1,-1]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1].flatten
noncomputable def rows (i : ℕ) : Row 5 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  [(16,false),(17,false),(18,false),(19,false)],
  [(16,false),(17,false),(18,false),(20,false)],
  [(16,false),(17,false),(21,false),(20,false)],
  [(22,false),(23,false),(21,false),(20,false)],
  [(24,false),(25,false),(26,false),(27,false)],
  [(28,true),(1,true),(2,true),(3,true)],
  [(29,true),(4,true),(5,true)],
  [(30,true),(6,true)],
  [(31,true),(7,true),(8,true),(9,true),(10,true)],
  [(32,true),(11,true),(12,true)],
  [(33,true),(13,true),(14,true),(15,true)],
  [(28,false),(30,false)],
  [(28,false),(32,false)],
  [(28,false),(33,false)],
  [(29,false),(30,false)],
  [(29,false),(31,false)],
  [(29,false),(32,false)],
  [(29,false),(33,false)],
  [(30,false),(31,false)],
  [(30,false),(32,false)]
]
noncomputable def baseTableC1 : List Clause := [
  [(30,false),(33,false)],
  [(31,false),(32,false)],
  [(32,false),(33,false)]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  ([(17,true),(25,true)], ⟨0, 0, [(17,1),(25,-2)]⟩),
  ([(24,true),(16,true)], ⟨0, 0, [(16,1),(24,-1)]⟩),
  ([(5,true),(6,true)], ⟨0, 0, [(5,-1),(6,1)]⟩),
  ([(7,true),(4,true)], ⟨0, 0, [(4,-1),(7,1)]⟩),
  ([(4,true),(9,true),(11,true)], ⟨0, 0, [(9,1),(11,1)]⟩),
  ([(8,true),(4,true),(11,true)], ⟨0, 0, [(8,-1),(11,1)]⟩),
  ([(6,true),(11,true)], ⟨0, 0, [(6,-1),(11,1)]⟩),
  ([(6,true),(4,true),(1,true),(10,true),(19,false)], ⟨19, 1, [(1,1),(4,2),(6,1),(10,1)]⟩),
  ([(4,true),(1,true),(10,true),(17,false)], ⟨17, 1, [(1,1),(4,1),(10,1)]⟩),
  ([(4,true),(1,true),(10,true),(18,false)], ⟨18, 1, [(1,1),(4,2),(10,1)]⟩),
  ([(4,true),(10,true),(16,false)], ⟨16, 1, [(4,1),(10,1)]⟩),
  ([(4,true),(1,true),(17,true),(10,false)], ⟨10, 1, [(1,-1),(4,-1),(17,1)]⟩),
  ([(6,true),(4,true),(12,true),(10,false)], ⟨10, 1, [(4,-1),(6,1),(12,1)]⟩),
  ([(6,true),(8,true),(10,false)], ⟨10, 1, [(6,1),(8,-1)]⟩),
  ([(6,true),(4,true),(1,true),(9,true),(21,false)], ⟨21, 1, [(1,1),(4,2),(6,1),(9,1)]⟩),
  ([(6,true),(4,true),(1,true),(9,true),(20,false)], ⟨20, 1, [(1,1),(4,2),(6,2),(9,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  ([(6,true),(4,true),(1,true),(9,true),(23,false)], ⟨23, 1, [(1,1),(4,1),(6,1),(9,1)]⟩),
  ([(6,true),(4,true),(9,true),(22,false)], ⟨22, 1, [(4,1),(6,1),(9,1)]⟩),
  ([(8,true),(4,true),(1,true),(15,true),(17,false)], ⟨17, 1, [(1,2),(4,1),(8,-1),(15,-1)]⟩),
  ([(5,true),(8,true)], ⟨0, 0, [(5,-1),(8,1)]⟩),
  ([(5,true),(7,true)], ⟨0, 0, [(5,-1),(7,1)]⟩),
  ([(1,true),(12,true),(13,true)], ⟨0, 0, [(12,1),(13,1)]⟩),
  ([(1,true),(14,true),(12,true)], ⟨0, 0, [(12,1),(14,-1)]⟩),
  ([(6,true),(7,true),(1,true),(12,true),(20,false)], ⟨20, 1, [(1,1),(6,3),(7,1),(12,2)]⟩),
  ([(6,true),(7,true),(1,true),(12,true),(21,false)], ⟨21, 1, [(1,1),(6,2),(7,1),(12,2)]⟩),
  ([(6,true),(1,true),(12,true),(17,false)], ⟨17, 1, [(1,1),(6,1),(12,1)]⟩),
  ([(6,true),(12,true),(16,false)], ⟨16, 1, [(6,1),(12,1)]⟩),
  ([(9,true),(12,true)], ⟨0, 0, [(9,1),(12,-1)]⟩),
  ([(6,true),(1,true),(10,true),(12,true),(18,false)], ⟨18, 1, [(1,1),(6,2),(10,-1),(12,2)]⟩),
  ([(6,true),(1,true),(10,true),(12,true),(19,false)], ⟨19, 1, [(1,1),(6,3),(10,-1),(12,2)]⟩),
  ([(1,true),(16,true),(10,true),(11,true),(20,false)], ⟨20, 1, [(1,1),(10,-1),(11,1),(16,3)]⟩),
  ([(5,true),(11,true)], ⟨0, 0, [(5,-1),(11,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  ([(5,true),(1,true),(15,true),(10,true),(12,true)], ⟨0, 0, [(1,1),(5,-1),(15,-1)]⟩),
  ([(1,true),(16,true),(10,true),(12,true),(19,false)], ⟨19, 1, [(1,1),(10,-1),(12,-1),(16,3)]⟩),
  ([(16,true),(15,true),(12,true),(1,false)], ⟨1, 1, [(12,-1),(15,1),(16,1)]⟩),
  ([(5,true),(3,true)], ⟨0, 0, [(3,-1),(5,1)]⟩),
  ([(6,true),(16,true),(13,true)], ⟨0, 0, [(6,-1),(13,1)]⟩),
  ([(6,true),(16,true),(14,true)], ⟨0, 0, [(6,-1),(14,-1),(16,1)]⟩),
  ([(3,true),(16,true),(10,true)], ⟨0, 0, [(3,-1),(10,-1),(16,1)]⟩),
  ([(4,true),(3,true)], ⟨0, 0, [(3,-1),(4,1)]⟩),
  ([(4,true),(2,true)], ⟨0, 0, [(2,-1),(4,1)]⟩),
  ([(2,true),(10,true),(25,false)], ⟨25, 1, [(2,1),(10,1)]⟩),
  ([(5,true),(2,true),(10,true),(12,true),(26,false)], ⟨26, 1, [(2,2),(5,1),(10,1),(12,1)]⟩),
  ([(5,true),(2,true),(10,true),(27,false)], ⟨27, 1, [(2,1),(5,1),(10,1)]⟩),
  ([(5,true),(10,true),(12,true),(24,false)], ⟨24, 1, [(5,1),(10,1),(12,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  ([(33,false)],[14,18,21,23,8,26,30,7,10,63,64,36,50,6,32,33,53,1]),
  ([(4,false),(12,false),(6,false)],[69,50,60,61,11,58,49,36,33,53,1]),
  ([(7,false),(12,false),(6,false)],[69,50,60,61,11,58,49,47,48,3]),
  ([(10,true),(7,true),(9,true),(6,false),(31,true)],[37,9]),
  ([(6,false),(31,true),(32,true)],[69,30,10,50,51,60,61,11,58,49,71,72,52,53,1]),
  ([(16,false),(17,false),(10,false),(12,false),(30,false)],[24,65,15,12,25,62,68,6,7,57,33,1]),
  ([(17,false),(10,false),(12,false),(30,false)],[69,15,12,24,65,74,34,7,59,6,45,46,56,11]),
  ([(1,false),(5,false),(10,false),(12,false)],[69,45,46,56,11]),
  ([(5,false),(10,false),(12,false),(28,true)],[59,68,76,6,65,66,67,5]),
  ([(10,false),(12,false),(30,false)],[15,12,75,77,7,63,64,32,6]),
  ([(4,false),(1,true),(28,true)],[63,64,6]),
  ([(5,false),(10,true),(9,true),(31,true)],[43,44,9]),
  ([(12,false),(30,false),(31,true)],[69,15,12,51,78,80,7,27,79,9,45,46,35,42,11]),
  ([(31,true),(32,true)],[73,8,12,15,81,10,55,7,27,28,29,79,9,32,33,34,2,54]),
  ([(32,true)],[82,16,19,8,26,30,7,10,70]),
  ([(28,false)],[83,13]),
  ([(29,false)],[83,17]),
  ([(30,false)],[83,20]),
  ([(31,false)],[83,22]),
  ([(6,true)],[86,8]),
  ([(5,false)],[88,26]),
  ([(4,true)],[89,85,7]),
  ([(7,false)],[90,27]),
  ([(1,true)],[90,84,79]),
  ([(10,false)],[92,90,88,34,32,33,31,1]),
  ([(9,true)],[93,91,88,87,72]),
  ([(22,true)],[94,88,90,41]),
  ([(21,true)],[94,88,90,92,38])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  ([(20,true)],[94,88,90,92,39]),
  ([(23,true)],[94,88,90,92,40]),
  ([],[95,98,96,97,4])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 27 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checkRow_sound rows 27 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 27 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 27 row (List.all_eq_true.mp okconflictTableC2 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 5) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 27 x b) c) : False :=
  no_model rows 27 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K6LAll
namespace FLTrial.K6LAll
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 6) rows 27 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5] [⟨16,-1⟩,⟨17,-1⟩,⟨18,-1⟩,⟨19,-1⟩],
  .ray [0,1,2,3,4,6] [⟨16,-1⟩,⟨17,-1⟩,⟨18,-1⟩,⟨20,-1⟩],
  .ray [0,1,2,3,5,6] [⟨16,-1⟩,⟨17,-1⟩,⟨21,-1⟩,⟨20,-1⟩],
  .ray [0,1,3,4,5,6] [⟨22,-1⟩,⟨23,-1⟩,⟨21,-1⟩,⟨20,-1⟩],
  .ray [0,2,3,4,5,6] [⟨24,-1⟩,⟨25,-2⟩,⟨26,-1⟩,⟨27,-2⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩],
  .fresh 1 [⟨4,1⟩,⟨5,1⟩],
  .fresh 2 [⟨6,1⟩],
  .fresh 3 [⟨7,1⟩,⟨8,1⟩,⟨9,-1⟩,⟨10,-1⟩],
  .fresh 4 [⟨11,1⟩,⟨12,-1⟩],
  .fresh 5 [⟨13,1⟩,⟨14,-1⟩,⟨15,-1⟩],
  .capacity [0,2],
  .capacity [0,4],
  .capacity [0,5],
  .capacity [1,2],
  .capacity [1,3]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .capacity [1,4],
  .capacity [1,5],
  .capacity [2,3],
  .capacity [2,4],
  .capacity [2,5],
  .capacity [3,4],
  .capacity [4,5]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 6) rows 27 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
noncomputable def units : List Lit := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 27) ++ units.map (fun l => [l]) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 6))
    (h0 : a 0 = 0) (hg : (range 6).gcd a = 1) (hl : 10 ≤ a 5)
    (hseven : 6 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 27 (fun j => gap a j) (flagAssign a 6 27)) l) :
    11 ≤ (restrictedSumset ((range 6).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 6 27) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 27 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K6LAll

namespace FLTrial.K7LAll
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0],
  [1,0,-1,-1,0,0],
  [1,0,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1],
  [1,0,0,-1,0,0],
  [1,0,0,-1,-1,0],
  [1,0,0,-1,-1,-1],
  [1,0,0,0,-1,0],
  [1,0,0,0,-1,-1],
  [1,0,0,0,0,-1],
  [1,1,0,-1,0,0],
  [1,1,0,-1,-1,0],
  [1,1,0,-1,-1,-1],
  [0,-1,0,1,1,1],
  [0,-1,0,1,0,0],
  [0,-1,0,1,1,0],
  [1,1,0,0,-1,0],
  [1,1,0,0,-1,-1],
  [0,-1,0,0,1,1],
  [0,-1,0,0,1,0]
]
noncomputable def rowTableC1 : List (List Int) := [
  [1,1,0,0,0,-1],
  [0,-1,0,0,0,1],
  [1,1,1,0,-1,0],
  [1,1,1,0,-1,-1],
  [0,-1,-1,0,1,1],
  [0,0,-1,0,1,1],
  [0,-1,-1,0,1,0],
  [0,0,-1,0,1,0],
  [1,1,1,0,0,-1],
  [0,-1,-1,0,0,1],
  [0,0,-1,0,0,1],
  [1,1,1,1,0,-1],
  [0,-1,-1,-1,0,1],
  [0,0,-1,-1,0,1],
  [0,0,0,-1,0,1],
  [1,-1,0,0,0,0],
  [2,-1,-1,0,0,0],
  [3,-1,-1,-1,0,0],
  [4,-1,-1,-1,-1,0],
  [5,-1,-1,-1,-1,-1]
]
noncomputable def rowTableC2 : List (List Int) := [
  [6,-1,-1,-1,-1,-1],
  [5,-1,-1,-1,-1,0],
  [4,-1,-1,-1,0,0],
  [3,-1,-1,0,0,0],
  [2,-1,0,0,0,0],
  [1,-2,0,0,0,0],
  [1,-1,-1,0,0,0],
  [3,-2,-2,-2,0,0],
  [2,-1,-1,-1,-1,0],
  [5,-2,-2,-2,-2,-2],
  [7,-1,-1,-1,-1,-1],
  [6,-1,-1,-1,-1,0],
  [3,-1,0,0,0,0],
  [4,-1,-1,0,0,0],
  [5,-1,-1,-1,0,0],
  [3,-1,-1,-1,-1,-1],
  [5,-2,-2,-2,-2,0],
  [3,-2,-2,0,0,0],
  [2,-1,-1,-1,0,0],
  [1,-3,0,0,0,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [2,-3,-3,0,0,0],
  [1,-1,-1,-1,0,0],
  [4,-3,-3,-3,-3,0],
  [5,-3,-3,-3,-3,-3],
  [8,-1,-1,-1,-1,0],
  [9,-1,-1,-1,-1,-1],
  [5,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,0],
  [4,-1,-1,-1,-1,-1],
  [2,0,-1,-1,0,0],
  [2,1,-1,-1,-1,0],
  [3,1,-1,-1,-1,-1]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3].flatten
noncomputable def rows (i : ℕ) : Row 6 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-36,-37,-38,-39,-40],
  scl [-36,-37,-38,-39,-41],
  scl [-36,-37,-38,-42,-41],
  scl [-36,-37,-43,-42,-41],
  scl [-36,-44,-43,-42,-41],
  scl [-45,-44,-43,-42,-41],
  scl [-46,-47,-48,-49,-50],
  scl [-36,-37,-38,-39,-51],
  scl [-36,-37,-38,-42,-51],
  scl [-36,-37,-38,-52,-51],
  scl [-36,-37,-43,-42,-51],
  scl [-45,-44,-43,-42,-51],
  scl [-53,-54,-55,-52,-51],
  scl [-46,-47,-48,-49,-56],
  scl [-46,-47,-48,-57,-56],
  scl [-46,-58,-59,-57,-56],
  scl [-36,-58,-59,-57,-56],
  scl [-60,-61,-62,-63,-64],
  scl [-1,-70,-71,-72],
  scl [73,1,2,3,4]
]
noncomputable def baseTableC1 : List Clause := [
  scl [74,5,6,7],
  scl [75,8,9],
  scl [76,10],
  scl [77,11,12,13,14,15,16],
  scl [78,17,18,19,20],
  scl [79,21,22],
  scl [80,23,24,25,26,27,28],
  scl [81,29,30,31],
  scl [82,32,33,34,35],
  scl [-73,-74,-75],
  scl [-73,-74,-76],
  scl [-73,-74,-79],
  scl [-73,-74,-81],
  scl [-73,-75,-76],
  scl [-73,-75,-77],
  scl [-73,-75,-78],
  scl [-73,-75,-79],
  scl [-73,-75,-81],
  scl [-73,-75,-82],
  scl [-73,-76,-77]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-73,-76,-78],
  scl [-73,-76,-79],
  scl [-73,-76,-80],
  scl [-73,-76,-81],
  scl [-73,-76,-82],
  scl [-73,-78,-79],
  scl [-73,-79,-80],
  scl [-73,-79,-81],
  scl [-73,-79,-82],
  scl [-73,-80,-81],
  scl [-73,-81,-82],
  scl [-74,-75,-76],
  scl [-74,-75,-77],
  scl [-74,-75,-78],
  scl [-74,-75,-79],
  scl [-74,-75,-81],
  scl [-74,-75,-82],
  scl [-74,-76,-77],
  scl [-74,-76,-78],
  scl [-74,-76,-79]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-74,-76,-80],
  scl [-74,-76,-81],
  scl [-74,-76,-82],
  scl [-74,-77,-79],
  scl [-74,-77,-81],
  scl [-74,-77,-82],
  scl [-74,-78,-79],
  scl [-74,-79,-82],
  scl [-74,-81,-82],
  scl [-75,-76,-77],
  scl [-75,-76,-78],
  scl [-75,-76,-79],
  scl [-75,-76,-80],
  scl [-75,-76,-81],
  scl [-75,-76,-82],
  scl [-75,-77,-79],
  scl [-75,-77,-81],
  scl [-75,-78,-79],
  scl [-75,-78,-80],
  scl [-75,-78,-81]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-75,-78,-82],
  scl [-75,-79,-80],
  scl [-75,-79,-81],
  scl [-75,-79,-82],
  scl [-75,-81,-82],
  scl [-76,-77,-78],
  scl [-76,-77,-79],
  scl [-76,-77,-81],
  scl [-76,-78,-79],
  scl [-76,-78,-80],
  scl [-76,-78,-81],
  scl [-76,-78,-82],
  scl [-76,-79,-80],
  scl [-76,-79,-81],
  scl [-76,-79,-82],
  scl [-76,-81,-82],
  scl [-77,-78,-79],
  scl [-78,-79,-81],
  scl [-78,-79,-82],
  scl [-79,-81,-82]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [19,18], ⟨0, 0, [(18,1),(19,1)]⟩),
  (scl [22,21], ⟨0, 0, [(21,1),(22,1)]⟩),
  (scl [36,46], ⟨0, 0, [(36,1),(46,-1)]⟩),
  (scl [10,7], ⟨0, 0, [(7,-1),(10,1)]⟩),
  (scl [10,9], ⟨0, 0, [(9,-1),(10,1)]⟩),
  (scl [6,8], ⟨0, 0, [(6,-1),(8,1)]⟩),
  (scl [5,11], ⟨0, 0, [(5,-1),(11,1)]⟩),
  (scl [5,1,-70], ⟨70, 1, [(1,1),(5,1)]⟩),
  (scl [1,12,-71], ⟨71, 1, [(1,1),(12,1)]⟩),
  (scl [1,10,12,-72], ⟨72, 1, [(1,1),(10,1),(12,1)]⟩),
  (scl [5,1,10,25,-12], ⟨12, 1, [(1,1),(5,1),(10,-1),(25,-1)]⟩),
  (scl [5,20,-12], ⟨12, 1, [(5,1),(20,-1)]⟩),
  (scl [17,8], ⟨0, 0, [(8,-1),(17,1)]⟩),
  (scl [8,15,-12], ⟨12, 1, [(8,1),(15,-1)]⟩),
  (scl [5,1,15,-38], ⟨38, 1, [(1,1),(5,2),(15,1)]⟩),
  (scl [28,1,-8], ⟨8, 1, [(1,1),(28,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [5,17,1,15,-42], ⟨42, 1, [(1,1),(5,3),(15,2),(17,1)]⟩),
  (scl [5,17,1,10,15,-41], ⟨41, 1, [(1,1),(5,3),(10,1),(15,2),(17,1)]⟩),
  (scl [5,1,15,-37], ⟨37, 1, [(1,1),(5,1),(15,1)]⟩),
  (scl [5,15,-36], ⟨36, 1, [(5,1),(15,1)]⟩),
  (scl [6,15,36], ⟨0, 0, [(6,-1),(15,-1),(36,1)]⟩),
  (scl [19,22,8], ⟨0, 0, [(19,1),(22,-1)]⟩),
  (scl [19,21,8], ⟨0, 0, [(19,1),(21,1)]⟩),
  (scl [19,6,10,15], ⟨0, 0, [(6,-1),(10,1),(15,-1),(19,1)]⟩),
  (scl [6,12], ⟨0, 0, [(6,-1),(12,1)]⟩),
  (scl [5,17,10,13], ⟨0, 0, [(13,-1),(17,1)]⟩),
  (scl [5,22,13], ⟨0, 0, [(5,1),(13,-1),(22,-1)]⟩),
  (scl [5,21,13], ⟨0, 0, [(13,-1),(21,1)]⟩),
  (scl [5,1,8,10,13,-43], ⟨43, 1, [(1,1),(5,2),(8,1),(10,1),(13,-1)]⟩),
  (scl [5,19,14], ⟨0, 0, [(14,1),(19,-1)]⟩),
  (scl [5,22,8,14], ⟨0, 0, [(14,1),(22,-1)]⟩),
  (scl [18,14], ⟨0, 0, [(14,1),(18,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [18,8,11,35], ⟨0, 0, [(11,1),(18,-1),(35,-1)]⟩),
  (scl [18,1,8,10,-37], ⟨37, 1, [(1,1),(8,1),(10,1),(18,-1)]⟩),
  (scl [18,1,8,10,11,-41], ⟨41, 1, [(1,1),(8,3),(10,3),(11,1),(18,-2)]⟩),
  (scl [18,8,10,-36], ⟨36, 1, [(8,1),(10,1),(18,-1)]⟩),
  (scl [1,25,-18], ⟨18, 1, [(1,1),(25,-1)]⟩),
  (scl [1,8,10,37,-18], ⟨18, 1, [(1,1),(8,1),(10,1),(37,-1)]⟩),
  (scl [22,8,-18], ⟨18, 1, [(8,1),(22,-1)]⟩),
  (scl [18,1,10,12,-70], ⟨70, 1, [(1,1),(10,1),(12,1),(18,-1)]⟩),
  (scl [18,6,10,36], ⟨0, 0, [(6,-1),(10,-1),(18,1),(36,1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,1),(19,-1)]⟩),
  (scl [6,11], ⟨0, 0, [(6,-1),(11,1)]⟩),
  (scl [20,10,13], ⟨0, 0, [(10,1),(13,-1),(20,-1)]⟩),
  (scl [19,6,13], ⟨0, 0, [(6,-1),(13,1),(19,1)]⟩),
  (scl [8,10,13,36], ⟨0, 0, [(8,1),(10,1),(13,-1),(36,-1)]⟩),
  (scl [18,13], ⟨0, 0, [(13,-1),(18,1)]⟩),
  (scl [18,10,16], ⟨0, 0, [(10,-1),(16,1),(18,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [17,16], ⟨0, 0, [(16,1),(17,1)]⟩),
  (scl [20,16], ⟨0, 0, [(16,1),(20,-1)]⟩),
  (scl [19,6,10,16], ⟨0, 0, [(6,-1),(10,1),(16,-1),(19,1)]⟩),
  (scl [5,24,1,10,16], ⟨0, 0, [(10,-1),(16,1),(24,1)]⟩),
  (scl [5,23,1,16], ⟨0, 0, [(16,1),(23,1)]⟩),
  (scl [5,1,8,16,-44], ⟨44, 1, [(1,1),(5,1),(8,1),(16,1)]⟩),
  (scl [5,1,8,16,-43], ⟨43, 1, [(1,1),(5,2),(8,1),(16,1)]⟩),
  (scl [5,1,8,16,-42], ⟨42, 1, [(1,1),(5,2),(8,2),(16,1)]⟩),
  (scl [5,8,16,-45], ⟨45, 1, [(5,1),(8,1),(16,1)]⟩),
  (scl [9,7], ⟨0, 0, [(7,-1),(9,1)]⟩),
  (scl [19,6,9,15], ⟨0, 0, [(6,-1),(9,1),(15,-1),(19,1)]⟩),
  (scl [5,19,12], ⟨0, 0, [(5,-1),(12,1),(19,1)]⟩),
  (scl [19,21], ⟨0, 0, [(19,1),(21,1)]⟩),
  (scl [19,22], ⟨0, 0, [(19,1),(22,-1)]⟩),
  (scl [5,1,9,36,42], ⟨0, 0, [(1,-1),(5,-1),(9,-2),(36,-1),(42,1)]⟩),
  (scl [5,22,1,9,12,31], ⟨0, 0, [(1,1),(9,-1),(31,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [22,1,29], ⟨0, 0, [(22,1),(29,1)]⟩),
  (scl [22,1,30], ⟨0, 0, [(22,1),(30,-1)]⟩),
  (scl [21,8,7], ⟨0, 0, [(7,-1),(21,1)]⟩),
  (scl [22,8,7], ⟨0, 0, [(7,-1),(8,1)]⟩),
  (scl [38,43], ⟨0, 0, [(38,-1),(43,1)]⟩),
  (scl [21,1,29], ⟨0, 0, [(21,-1),(29,1)]⟩),
  (scl [5,21,1,8,12,-41], ⟨41, 1, [(1,1),(5,3),(8,3),(12,-2),(21,1)]⟩),
  (scl [1,8,-28], ⟨28, 1, [(1,1),(8,-1)]⟩),
  (scl [5,1,8,12,-39], ⟨39, 1, [(1,1),(5,2),(8,2),(12,-1)]⟩),
  (scl [5,1,8,12,-38], ⟨38, 1, [(1,1),(5,2),(8,1),(12,-1)]⟩),
  (scl [5,1,8,12,-37], ⟨37, 1, [(1,1),(5,1),(8,1),(12,-1)]⟩),
  (scl [5,8,12,-36], ⟨36, 1, [(5,1),(8,1),(12,-1)]⟩),
  (scl [5,16,36], ⟨0, 0, [(5,1),(16,1),(36,-1)]⟩),
  (scl [21,9,36], ⟨0, 0, [(9,-2),(21,1),(36,1)]⟩),
  (scl [21,9], ⟨0, 0, [(9,-1),(21,1)]⟩),
  (scl [18,9,36], ⟨0, 0, [(9,-2),(18,1),(36,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [18,9], ⟨0, 0, [(9,-1),(18,1)]⟩),
  (scl [21,10], ⟨0, 0, [(10,-1),(21,1)]⟩),
  (scl [5,19,1,8,10,-41], ⟨41, 1, [(1,1),(5,1),(8,2),(10,2),(19,1)]⟩),
  (scl [5,19,1,8,10,-43], ⟨43, 1, [(1,1),(5,1),(8,1),(10,1),(19,1)]⟩),
  (scl [5,19,1,8,10,-42], ⟨42, 1, [(1,1),(5,1),(8,2),(10,1),(19,1)]⟩),
  (scl [19,1,8,10,-44], ⟨44, 1, [(1,1),(8,1),(10,1),(19,1)]⟩),
  (scl [5,19,10,-16], ⟨16, 1, [(5,-1),(10,1),(19,1)]⟩),
  (scl [18,1,10,70,-12], ⟨12, 1, [(1,-1),(10,-1),(18,1),(70,1)]⟩),
  (scl [1,10,35,-70], ⟨70, 1, [(1,1),(10,1),(35,1)]⟩),
  (scl [18,1,8,32], ⟨0, 0, [(18,-1),(32,1)]⟩),
  (scl [18,1,8,33], ⟨0, 0, [(1,1),(18,-1),(33,-1)]⟩),
  (scl [1,10,34], ⟨0, 0, [(1,1),(10,-1),(34,-1)]⟩),
  (scl [5,1,8,10,14,-54], ⟨54, 1, [(1,1),(5,1),(8,1),(10,1),(14,1)]⟩),
  (scl [5,1,8,10,14,-51], ⟨51, 1, [(1,1),(5,2),(8,2),(10,2),(14,1)]⟩),
  (scl [5,1,8,10,14,-55], ⟨55, 1, [(1,1),(5,2),(8,1),(10,1),(14,1)]⟩),
  (scl [5,1,8,10,14,-52], ⟨52, 1, [(1,1),(5,2),(8,2),(10,1),(14,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [5,8,10,14,-53], ⟨53, 1, [(5,1),(8,1),(10,1),(14,1)]⟩),
  (scl [1,70,11], ⟨0, 0, [(1,1),(11,1),(70,-1)]⟩),
  (scl [1,44,-45], ⟨45, 1, [(1,-1),(44,1)]⟩),
  (scl [1,8,10,13,44,-5], ⟨5, 1, [(1,-1),(8,-1),(10,-1),(13,1),(44,1)]⟩),
  (scl [1,8,10,35,44,-13], ⟨13, 1, [(1,1),(8,1),(10,2),(35,1),(44,-1)]⟩),
  (scl [10,32,44], ⟨0, 0, [(10,-1),(32,1),(44,1)]⟩),
  (scl [10,33,44], ⟨0, 0, [(10,-3),(33,-3),(44,1)]⟩),
  (scl [7,12], ⟨0, 0, [(7,-1),(12,1)]⟩),
  (scl [21,1,31], ⟨0, 0, [(1,-1),(21,1),(31,1)]⟩),
  (scl [20,1,8,12,-39], ⟨39, 1, [(1,1),(8,2),(12,1),(20,2)]⟩),
  (scl [20,1,8,-37], ⟨37, 1, [(1,1),(8,1),(20,1)]⟩),
  (scl [20,1,12,-70], ⟨70, 1, [(1,1),(12,1),(20,1)]⟩),
  (scl [20,21,1,8,12,-41], ⟨41, 1, [(1,1),(8,3),(12,1),(20,3),(21,1)]⟩),
  (scl [20,1,8,12,-38], ⟨38, 1, [(1,1),(8,1),(12,1),(20,2)]⟩),
  (scl [8,12,-15], ⟨15, 1, [(8,1),(12,-1)]⟩),
  (scl [20,8,-36], ⟨36, 1, [(8,1),(20,1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [1,30,-21], ⟨21, 1, [(1,1),(30,-1)]⟩),
  (scl [20,1,8,12,29,-51], ⟨51, 1, [(1,2),(8,3),(12,1),(20,3),(29,1)]⟩),
  (scl [20,8,12,31,32], ⟨0, 0, [(31,1),(32,1)]⟩),
  (scl [20,24,31], ⟨0, 0, [(20,1),(24,1),(31,1)]⟩),
  (scl [1,12,31,-72], ⟨72, 1, [(1,2),(12,1),(31,-1)]⟩),
  (scl [18,1,31,-20], ⟨20, 1, [(1,1),(18,-1),(31,-1)]⟩),
  (scl [18,1,8,11,34], ⟨0, 0, [(11,1),(18,-1),(34,-1)]⟩),
  (scl [8,7], ⟨0, 0, [(7,-1),(8,1)]⟩),
  (scl [5,31,32,45], ⟨0, 0, [(31,1),(32,1),(45,1)]⟩),
  (scl [5,31,33], ⟨0, 0, [(31,1),(33,-1)]⟩),
  (scl [5,31,34], ⟨0, 0, [(31,1),(34,-1)]⟩),
  (scl [5,1,8,13,31,-41], ⟨41, 1, [(1,3),(5,2),(8,2),(13,-1),(31,-2)]⟩),
  (scl [5,1,8,13,31,-43], ⟨43, 1, [(1,2),(5,2),(8,1),(13,-1),(31,-1)]⟩),
  (scl [1,13,31,-16], ⟨16, 1, [(1,1),(13,-1),(31,-1)]⟩),
  (scl [5,1,8,31,43,-13], ⟨13, 1, [(1,2),(5,2),(8,1),(31,-1),(43,-1)]⟩),
  (scl [19,1,8,29], ⟨0, 0, [(19,1),(29,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [5,18,8,35,45], ⟨0, 0, [(5,-1),(8,-1),(18,1),(35,1),(45,1)]⟩),
  (scl [5,18,1,45,-51], ⟨51, 1, [(1,1),(5,1),(18,1),(45,2)]⟩),
  (scl [5,21,1,34,45], ⟨0, 0, [(1,-1),(5,-1),(21,1),(34,1),(45,1)]⟩),
  (scl [5,21,35,45], ⟨0, 0, [(5,-1),(21,1),(35,1),(45,1)]⟩),
  (scl [21,1,32], ⟨0, 0, [(21,-1),(32,1)]⟩),
  (scl [21,1,33], ⟨0, 0, [(1,1),(21,-1),(33,-1)]⟩),
  (scl [21,8,11,36,37,-51], ⟨51, 1, [(8,1),(11,1),(21,1),(36,2),(37,1)]⟩),
  (scl [8,11,36,37,-42], ⟨42, 1, [(8,1),(11,1),(36,1),(37,1)]⟩),
  (scl [11,36,37,-43], ⟨43, 1, [(11,1),(36,1),(37,1)]⟩),
  (scl [21,8,13], ⟨0, 0, [(13,-1),(21,1)]⟩),
  (scl [21,14,37,42], ⟨0, 0, [(14,1),(21,1)]⟩),
  (scl [21,8,14], ⟨0, 0, [(14,1),(21,1)]⟩),
  (scl [22,9,36], ⟨0, 0, [(9,-1),(22,-1),(36,1)]⟩),
  (scl [5,22,14], ⟨0, 0, [(14,1),(22,-1)]⟩),
  (scl [5,22,9,16], ⟨0, 0, [(5,1),(9,-1),(16,1),(22,-1)]⟩),
  (scl [17,22,9], ⟨0, 0, [(9,-1),(17,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [17,22,7], ⟨0, 0, [(7,-1),(17,1)]⟩),
  (scl [17,6], ⟨0, 0, [(6,-1),(17,1)]⟩),
  (scl [1,9,31], ⟨0, 0, [(1,1),(9,-1),(31,-1)]⟩),
  (scl [22,1,31,-37], ⟨37, 1, [(1,2),(22,1),(31,-1)]⟩),
  (scl [22,1,15,31,-38], ⟨38, 1, [(1,3),(15,-1),(22,2),(31,-2)]⟩),
  (scl [17,22,1,15,31,-42], ⟨42, 1, [(1,4),(15,-1),(17,1),(22,3),(31,-3)]⟩),
  (scl [22,1,15,31,-5], ⟨5, 1, [(1,1),(15,-1),(22,1),(31,-1)]⟩),
  (scl [17,12], ⟨0, 0, [(12,-1),(17,1)]⟩),
  (scl [22,24,1,6], ⟨0, 0, [(1,1),(6,-2),(22,1),(24,1)]⟩),
  (scl [26,31], ⟨0, 0, [(26,1),(31,-1)]⟩),
  (scl [22,23,1,6,31], ⟨0, 0, [(1,2),(6,-3),(22,1),(23,1),(31,-1)]⟩),
  (scl [5,22,1,32], ⟨0, 0, [(22,1),(32,1)]⟩),
  (scl [5,22,1,31,-15], ⟨15, 1, [(1,1),(5,-1),(22,1),(31,-1)]⟩),
  (scl [5,22,27,1,31,-41], ⟨41, 1, [(1,5),(5,1),(22,2),(27,-1),(31,-3)]⟩),
  (scl [5,22,27,1,31,-42], ⟨42, 1, [(1,4),(5,1),(22,2),(27,-1),(31,-2)]⟩),
  (scl [5,22,1,31,42,-27], ⟨27, 1, [(1,4),(5,1),(22,2),(31,-2),(42,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [24,1,31,-27], ⟨27, 1, [(1,1),(24,-1),(31,-1)]⟩),
  (scl [5,22,23,1,31,-51], ⟨51, 1, [(1,5),(5,1),(22,2),(23,1),(31,-3)]⟩),
  (scl [5,22,23,1,31,-52], ⟨52, 1, [(1,4),(5,1),(22,2),(23,1),(31,-2)]⟩),
  (scl [1,7,31], ⟨0, 0, [(1,1),(7,-1),(31,-1)]⟩),
  (scl [20,1,6,-59], ⟨59, 1, [(1,1),(6,1),(20,1)]⟩),
  (scl [20,22,1,9,-58], ⟨58, 1, [(1,2),(9,1),(20,1),(22,1)]⟩),
  (scl [20,22,1,6,9,-57], ⟨57, 1, [(1,2),(6,2),(9,1),(20,1),(22,1)]⟩),
  (scl [20,1,6,9,-56], ⟨56, 1, [(1,1),(6,1),(9,1),(20,1)]⟩),
  (scl [22,6,-13], ⟨13, 1, [(6,1),(22,-1)]⟩),
  (scl [20,22,9,-46], ⟨46, 1, [(9,1),(20,1),(22,1)]⟩),
  (scl [5,20,22,9,35], ⟨0, 0, [(5,1),(9,-1),(35,-1)]⟩),
  (scl [5,22,1,33], ⟨0, 0, [(22,1),(33,-1)]⟩),
  (scl [5,20,22,1,9,34], ⟨0, 0, [(1,1),(5,1),(9,-2),(34,-1)]⟩),
  (scl [20,23,1], ⟨0, 0, [(20,1),(23,1)]⟩),
  (scl [5,20,21,24,1,-15], ⟨15, 1, [(1,1),(5,-1),(20,1),(21,-1),(24,1)]⟩),
  (scl [5,21,26,1,12], ⟨0, 0, [(1,-1),(21,1),(26,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [21,36,42,-51], ⟨51, 1, [(21,1),(36,1),(42,1)]⟩),
  (scl [18,21], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [7,13], ⟨0, 0, [(7,-1),(13,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,1),(17,1)]⟩),
  (scl [7,11], ⟨0, 0, [(7,-1),(11,1)]⟩),
  (scl [17,7,15], ⟨0, 0, [(7,-1),(17,1)]⟩),
  (scl [20,14], ⟨0, 0, [(14,1),(20,-1)]⟩),
  (scl [20,21,7,15], ⟨0, 0, [(7,-1),(21,1)]⟩),
  (scl [20,21,24,1,15,59], ⟨0, 0, [(1,2),(20,1),(21,-1),(24,1),(59,-1)]⟩),
  (scl [26,1,10], ⟨0, 0, [(1,-1),(10,1),(26,1)]⟩),
  (scl [5,27,1,16], ⟨0, 0, [(16,1),(27,-1)]⟩),
  (scl [27,6,37], ⟨0, 0, [(6,-2),(27,-2),(37,1)]⟩),
  (scl [27,1,6], ⟨0, 0, [(1,1),(6,-1),(27,-1)]⟩),
  (scl [1,10,29], ⟨0, 0, [(10,-1),(29,1)]⟩),
  (scl [10,59,33], ⟨0, 0, [(10,-2),(33,-2),(59,1)]⟩),
  (scl [10,59,32], ⟨0, 0, [(10,-1),(32,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [5,2], ⟨0, 0, [(2,-1),(5,1)]⟩),
  (scl [15,36,2], ⟨0, 0, [(2,-1),(15,-1),(36,1)]⟩),
  (scl [8,3], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [8,10,4], ⟨0, 0, [(4,-1),(10,1)]⟩),
  (scl [5,3], ⟨0, 0, [(3,-1),(5,1)]⟩),
  (scl [5,10,4], ⟨0, 0, [(4,-1),(5,1)]⟩),
  (scl [26,8,29,36], ⟨0, 0, [(26,1),(29,1)]⟩),
  (scl [8,25,29], ⟨0, 0, [(25,1),(29,1)]⟩),
  (scl [26,8,30,36], ⟨0, 0, [(26,1),(30,-1)]⟩),
  (scl [5,28,8,36,-38], ⟨38, 1, [(5,1),(8,1),(28,1),(36,1)]⟩),
  (scl [5,28,8,36,-39], ⟨39, 1, [(5,1),(8,2),(28,1),(36,1)]⟩),
  (scl [5,28,8,10,36,-40], ⟨40, 1, [(5,1),(8,2),(10,1),(28,1),(36,1)]⟩),
  (scl [8,36,-20], ⟨20, 1, [(8,-1),(36,1)]⟩),
  (scl [28,8,-1], ⟨1, 1, [(8,1),(28,1)]⟩),
  (scl [24,8,10,36], ⟨0, 0, [(8,-1),(10,-1),(24,1),(36,1)]⟩),
  (scl [8,25,30], ⟨0, 0, [(25,1),(30,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [8,10,25,-37], ⟨37, 1, [(8,1),(10,1),(25,1)]⟩),
  (scl [5,8,10,25,-38], ⟨38, 1, [(5,1),(8,1),(10,1),(25,1)]⟩),
  (scl [5,4], ⟨0, 0, [(4,-1),(5,1)]⟩),
  (scl [6,3], ⟨0, 0, [(3,-1),(6,1)]⟩),
  (scl [6,4], ⟨0, 0, [(4,-1),(6,1)]⟩),
  (scl [10,11,32,36,37], ⟨0, 0, [(10,-1),(11,1),(32,1)]⟩),
  (scl [10,11,33,36,37], ⟨0, 0, [(10,-1),(11,1),(33,-1)]⟩),
  (scl [8,36,37,-28], ⟨28, 1, [(8,-1),(36,-1),(37,1)]⟩),
  (scl [26,6,15,30], ⟨0, 0, [(26,1),(30,-1)]⟩),
  (scl [26,30,46], ⟨0, 0, [(26,1),(30,-1)]⟩),
  (scl [23,6,9,13,46], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [5,23,12], ⟨0, 0, [(12,-1),(23,1)]⟩),
  (scl [28,6,9,13,-49], ⟨49, 1, [(6,2),(9,1),(13,-1),(28,1)]⟩),
  (scl [28,6,9,13,-47], ⟨47, 1, [(6,1),(9,1),(13,-1),(28,1)]⟩),
  (scl [5,28,9,12,32,46], ⟨0, 0, [(5,1),(9,-1),(32,1),(46,-1)]⟩),
  (scl [5,28,9,12,30,46], ⟨0, 0, [(5,-1),(9,-1),(12,1),(30,-1),(46,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [5,27,12], ⟨0, 0, [(5,1),(12,-1),(27,-1)]⟩),
  (scl [27,6,9,13,46], ⟨0, 0, [(6,-1),(9,-1),(13,1),(27,-1),(46,1)]⟩),
  (scl [24,9,46], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [6,9,25,-49], ⟨49, 1, [(6,1),(9,1),(25,1)]⟩),
  (scl [6,13,25,-28], ⟨28, 1, [(6,-1),(13,1),(25,1)]⟩),
  (scl [18,24], ⟨0, 0, [(18,-1),(24,1)]⟩),
  (scl [5,12,25,30,46], ⟨0, 0, [(25,1),(30,-1)]⟩),
  (scl [12,25,32,46], ⟨0, 0, [(12,1),(25,1),(32,1),(46,-2)]⟩),
  (scl [5,18,12,-10], ⟨10, 1, [(5,1),(12,-1),(18,1)]⟩),
  (scl [5,38,45], ⟨0, 0, [(5,1),(38,-1),(45,1)]⟩),
  (scl [5,26,16,30,45], ⟨0, 0, [(26,1),(30,-1),(45,1)]⟩),
  (scl [5,23,16], ⟨0, 0, [(16,1),(23,1)]⟩),
  (scl [5,27,16], ⟨0, 0, [(16,1),(27,-1)]⟩),
  (scl [5,26,16,29,45], ⟨0, 0, [(26,1),(29,1),(45,1)]⟩),
  (scl [9,13,47,-2], ⟨2, 1, [(9,-1),(13,1),(47,1)]⟩),
  (scl [36,47], ⟨0, 0, [(36,1),(47,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [5,21,35,36], ⟨0, 0, [(5,-1),(21,1),(35,1)]⟩),
  (scl [21,24,8,-1], ⟨1, 1, [(8,1),(21,1),(24,-1)]⟩),
  (scl [24,8,10,45], ⟨0, 0, [(8,-1),(10,-1),(24,1),(45,1)]⟩),
  (scl [5,26,8,10,36,-42], ⟨42, 1, [(5,1),(8,2),(10,1),(26,1),(36,1)]⟩),
  (scl [5,26,8,10,36,-43], ⟨43, 1, [(5,1),(8,1),(10,1),(26,1),(36,1)]⟩),
  (scl [5,26,8,10,36,-41], ⟨41, 1, [(5,1),(8,2),(10,2),(26,1),(36,1)]⟩),
  (scl [26,8,10,36,-44], ⟨44, 1, [(8,1),(10,1),(26,1),(36,1)]⟩),
  (scl [10,30,36], ⟨0, 0, [(10,-1),(30,-1),(36,1)]⟩),
  (scl [10,29,36], ⟨0, 0, [(10,-1),(29,1)]⟩),
  (scl [5,8,10,31,36,-72], ⟨72, 1, [(5,1),(8,1),(10,2),(31,1),(36,-1)]⟩),
  (scl [5,10,31,36,-38], ⟨38, 1, [(5,1),(10,1),(31,1),(36,1)]⟩),
  (scl [5,8,10,31,36,-71], ⟨71, 1, [(5,1),(8,1),(10,1),(31,1),(36,-1)]⟩),
  (scl [5,10,31,-70], ⟨70, 1, [(5,1),(10,1),(31,1)]⟩),
  (scl [8,10,31,-28], ⟨28, 1, [(8,-1),(10,1),(31,1)]⟩),
  (scl [5,12,-20], ⟨20, 1, [(5,1),(12,-1)]⟩),
  (scl [22,10,-36], ⟨36, 1, [(10,1),(22,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [5,12,36,-8], ⟨8, 1, [(5,-1),(12,1),(36,1)]⟩),
  (scl [5,18,10,-12], ⟨12, 1, [(5,1),(10,-1),(18,1)]⟩),
  (scl [5,17,10,31,36,-41], ⟨41, 1, [(5,1),(10,2),(17,1),(31,1),(36,2)]⟩),
  (scl [5,17,10,31,36,-42], ⟨42, 1, [(5,1),(10,1),(17,1),(31,1),(36,2)]⟩),
  (scl [10,31,36,-37], ⟨37, 1, [(10,1),(31,1),(36,1)]⟩),
  (scl [10,4,31], ⟨0, 0, [(4,-1),(10,1)]⟩),
  (scl [7,4], ⟨0, 0, [(4,-1),(7,1)]⟩),
  (scl [9,4], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [20,15,3,46], ⟨0, 0, [(3,-1),(15,-1),(20,-1),(46,1)]⟩),
  (scl [20,22,7,15,3,30], ⟨0, 0, [(22,1),(30,-1)]⟩),
  (scl [18,7,15], ⟨0, 0, [(7,-1),(18,1)]⟩),
  (scl [18,22,3], ⟨0, 0, [(3,-1),(18,1),(22,1)]⟩),
  (scl [20,22,7,15,3,29], ⟨0, 0, [(7,-1),(29,1)]⟩),
  (scl [20,22,7,15,3,-61], ⟨61, 1, [(3,3),(7,-1),(15,2),(20,2),(22,-1)]⟩),
  (scl [20,22,7,15,3,-64], ⟨64, 1, [(3,3),(7,2),(15,2),(20,2),(22,-1)]⟩),
  (scl [20,22,7,15,3,-63], ⟨63, 1, [(3,3),(7,1),(15,1),(20,1),(22,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [20,3,-62], ⟨62, 1, [(3,1),(20,1)]⟩),
  (scl [20,22,7,15,-60], ⟨60, 1, [(7,1),(15,1),(20,1),(22,1)]⟩),
  (scl [11,62,46], ⟨0, 0, [(11,1),(46,2),(62,-3)]⟩),
  (scl [20,22,13,62], ⟨0, 0, [(13,1),(20,1),(22,1),(62,-1)]⟩),
  (scl [20,12,62,46], ⟨0, 0, [(12,1),(20,1),(46,1),(62,-2)]⟩),
  (scl [62,36], ⟨0, 0, [(36,1),(62,-1)]⟩),
  (scl [22,8,4], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [8,4], ⟨0, 0, [(4,-1),(8,1)]⟩),
  (scl [3,36,37], ⟨0, 0, [(3,-1),(36,-1),(37,1)]⟩),
  (scl [36,37,2], ⟨0, 0, [(2,-1),(36,-1),(37,1)]⟩),
  (scl [20,6,10,15,35], ⟨0, 0, [(6,-1),(10,1),(35,1)]⟩),
  (scl [6,15,2,-49], ⟨49, 1, [(2,1),(6,1),(15,1)]⟩),
  (scl [20,6,15,2,-48], ⟨48, 1, [(2,2),(6,1),(15,1),(20,1)]⟩),
  (scl [15,2,-47], ⟨47, 1, [(2,1),(15,1)]⟩),
  (scl [6,10,15,2,-56], ⟨56, 1, [(2,1),(6,1),(10,1),(15,1)]⟩),
  (scl [20,6,15,-46], ⟨46, 1, [(6,1),(15,1),(20,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [18,10,-20], ⟨20, 1, [(10,1),(18,-1)]⟩),
  (scl [19,8,10,15,2], ⟨0, 0, [(2,-2),(8,1),(10,1),(15,-1),(19,1)]⟩),
  (scl [19,13,2], ⟨0, 0, [(2,-1),(13,1),(19,1)]⟩),
  (scl [19,10,16,2], ⟨0, 0, [(2,-1),(10,1),(16,-1),(19,1)]⟩),
  (scl [21,6,13], ⟨0, 0, [(13,-1),(21,1)]⟩),
  (scl [20,21,6,30,46,2], ⟨0, 0, [(2,-1),(21,1),(30,1)]⟩),
  (scl [20,21,6,29,46,2], ⟨0, 0, [(21,-1),(29,1)]⟩),
  (scl [20,21,6,31,2], ⟨0, 0, [(2,-1),(21,1),(31,1)]⟩),
  (scl [20,22,46,2,-50], ⟨50, 1, [(2,2),(20,-2),(22,-2),(46,3)]⟩),
  (scl [46,2,-48], ⟨48, 1, [(2,2),(46,1)]⟩),
  (scl [20,46,2,-49], ⟨49, 1, [(2,1),(20,-1),(46,1)]⟩),
  (scl [20,6,46,2,-47], ⟨47, 1, [(2,1),(6,-1),(20,-1),(46,1)]⟩),
  (scl [2,48,-46], ⟨46, 1, [(2,-2),(48,1)]⟩),
  (scl [20,6,2,47,-46], ⟨46, 1, [(2,-1),(6,1),(20,1),(47,1)]⟩),
  (scl [20,22,6,35,-46], ⟨46, 1, [(6,1),(20,1),(22,1),(35,-1)]⟩),
  (scl [20,22,6,34,2], ⟨0, 0, [(2,1),(6,-1),(20,-1),(22,1),(34,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [23,6,2], ⟨0, 0, [(6,-1),(23,1)]⟩),
  (scl [20,27], ⟨0, 0, [(20,1),(27,-1)]⟩),
  (scl [22,24,6,2], ⟨0, 0, [(6,-1),(22,1),(24,1)]⟩),
  (scl [20,22,25,60,47], ⟨0, 0, [(20,1),(22,1),(25,-1),(47,1),(60,-1)]⟩),
  (scl [20,23,60,47], ⟨0, 0, [(20,1),(23,1),(47,1),(60,-2)]⟩),
  (scl [22,60,30,47], ⟨0, 0, [(22,1),(30,-1),(47,1),(60,-1)]⟩),
  (scl [22,60,29,47], ⟨0, 0, [(22,1),(29,1),(47,1),(60,-2)]⟩),
  (scl [20,28,60,47], ⟨0, 0, [(20,1),(28,-1),(47,1),(60,-1)]⟩),
  (scl [18,22,7,16], ⟨0, 0, [(7,-1),(16,1),(18,1)]⟩),
  (scl [11,2], ⟨0, 0, [(2,-1),(11,1)]⟩),
  (scl [27,16,2], ⟨0, 0, [(16,1),(27,-1)]⟩),
  (scl [22,26,8,16,2], ⟨0, 0, [(2,-2),(8,2),(16,1),(22,-1),(26,1)]⟩),
  (scl [22,8,25,2], ⟨0, 0, [(2,-1),(8,1),(22,-1),(25,1)]⟩),
  (scl [23,16,2], ⟨0, 0, [(2,-1),(16,1),(23,1)]⟩),
  (scl [22,33,2], ⟨0, 0, [(22,1),(33,-1)]⟩),
  (scl [22,32,2], ⟨0, 0, [(2,-1),(22,1),(32,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [8,12,31,2,-56], ⟨56, 1, [(2,2),(8,2),(12,-1),(31,-1)]⟩),
  (scl [22,8,12,31,2,-48], ⟨48, 1, [(2,3),(8,1),(12,-1),(22,1),(31,-1)]⟩),
  (scl [22,8,12,31,2,-57], ⟨57, 1, [(2,3),(8,3),(12,-1),(22,1),(31,-1)]⟩),
  (scl [18,8,30], ⟨0, 0, [(8,1),(18,-1),(30,-1)]⟩),
  (scl [18,8,29], ⟨0, 0, [(18,-1),(29,1)]⟩),
  (scl [27,6,2], ⟨0, 0, [(2,1),(6,-1),(27,-1)]⟩),
  (scl [9,31,2,49,47,-50], ⟨50, 1, [(2,1),(9,1),(31,-1),(47,1),(49,1)]⟩),
  (scl [9,31,2,49,47,-48], ⟨48, 1, [(2,1),(9,-1),(31,-1),(47,1),(49,1)]⟩),
  (scl [9,30,2,49], ⟨0, 0, [(2,-1),(9,-1),(30,-1),(49,1)]⟩),
  (scl [9,30,47], ⟨0, 0, [(9,-1),(30,-1),(47,1)]⟩),
  (scl [13,30,2], ⟨0, 0, [(2,1),(13,-1),(30,-1)]⟩),
  (scl [9,29], ⟨0, 0, [(9,-1),(29,1)]⟩),
  (scl [26,9,2], ⟨0, 0, [(2,-1),(9,1),(26,1)]⟩),
  (scl [9,16,30,2], ⟨0, 0, [(2,1),(9,-1),(16,1),(30,-1)]⟩),
  (scl [6,9,16,31,2,-58], ⟨58, 1, [(2,1),(6,1),(9,1),(16,2),(31,1)]⟩),
  (scl [6,9,16,31,2,-57], ⟨57, 1, [(2,1),(6,3),(9,1),(16,2),(31,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [6,16,2,-59], ⟨59, 1, [(2,1),(6,1),(16,1)]⟩),
  (scl [6,9,16,2,-56], ⟨56, 1, [(2,1),(6,1),(9,1),(16,1)]⟩),
  (scl [6,16,-36], ⟨36, 1, [(6,1),(16,1)]⟩),
  (scl [9,31,46,2,49,-28], ⟨28, 1, [(2,2),(9,1),(31,1),(46,1),(49,-2)]⟩),
  (scl [9,31,46,2,49,-6], ⟨6, 1, [(2,-1),(9,-1),(31,-1),(46,-1),(49,2)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-81,-82],[51,69,85,96,100,23,104,105,182,22,26,106,295,296,139,356,21,389,112,293,211,20,172,134,115,206,304,1]),
  (scl [-5,-8,-31,-36,-10],[354,306,350,352,353,19]),
  (scl [-8,-22,-10,-82],[356,348,442,349,28,361,104,106,139,146,354,132,148,306,443,21,251,66,211,24,236,237,135,4]),
  (scl [-5,-1,78,8,-31,-22,-10],[356,361,162,357,351,257,358,112,25,117,118,3]),
  (scl [-10,79,-82],[442,104,105,182,26,162,356,348,349,28,361,362,382,381,444,22,39,57,81,20,445,21,141,246,269,25,144]),
  (scl [-22,-36,75,74,10],[241,22,106,168,139,305,21,112,333]),
  (scl [-36,75,74,73,10,79],[447,26,178,22,106,167,295,380,305,21,112,293,211,20,115,207,171,206,2]),
  (scl [-21,36,78,75],[161,179,278,22,113,212,25]),
  (scl [-8,-22,36,74,73,81],[106,168,295,379,139,21,424,425,120,293,28,257,20]),
  (scl [-5,-20,-9,-22,21,73,81],[432,364,293,297,112,20,213,164,28]),
  (scl [-1,-9,21,81],[432,213,247,28]),
  (scl [79,-82],[442,446,23,45,63,75,92,448,449,26,162,450,22,158,181,364,244,25,270,451,21,312,452,20,397,399,400,398,7]),
  (scl [-19,-1,-5,-8,-10],[183,184,185,186,6,199]),
  (scl [-82],[442,453,49,68,84,95,99,23,104,105,182,22,106,113,295,296,21,293,20,290,213,28,443,136,212,25,454]),
  (scl [-43,-42,-41,-31,-5,-1,-8],[227,226,157,154,6]),
  (scl [43,-19,-5,-1,-8],[228,123,213,122,26,454,23,94,28,87,160,114,130,107,155,225,24]),
  (scl [-43,-31,-8,-1,-5],[227,226,156,224,456]),
  (scl [-19,-5,-1,-8],[122,123,454,228,26,213,23,94,28,457,458]),
  (scl [-29,20,19,-1,-8],[113,165,170,290,425,26,23,25,89]),
  (scl [-30,38,-5,-1,-8],[455,172,302,212,115,174,459,107,113,213,424,182,238,240,233,234,25,23,86,24,157,232,231,29]),
  (scl [-76,-43,-5,-1,-8],[459,172,169,302,212,460,458,461,28,115,174,107,113,88,91,25,132,147,24,157,154,156,230,12]),
  (scl [-43,-5,-1,-8],[459,172,113,169,458,302,212,460,461,28,462,23,182,356,136,26,25,98]),
  (scl [-22,-10,-5,-1,-8],[172,356,139,302,303,304,134,1]),
  (scl [-18,-10,-5,-1,-8],[172,136,134,302,303,304,1]),
  (scl [-10,-81,-5,-1,-8],[459,113,182,464,26,98,465,138,25,207]),
  (scl [-81,-5,-1,-8],[463,155,107,466,23,44,62,74,88,91,94,448,449,26,120,176,127,131,24]),
  (scl [-22,30,10,-5,-1,-8],[467,139,165,333,28,114,257]),
  (scl [20,78,30,-5,-1,-8],[467,459,113,460,25,218,28])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [21,10,-5,-1,-8],[23,467,108,172,213,468,26,89,469,212,112,207,206,302,109,8,19,214,217,28]),
  (scl [-12,-21,-5,-1,-8],[467,170,205,28,461,176,175,173,171,2]),
  (scl [10,-5,-1,-8],[463,155,459,107,113,23,470,278,238,240,471,114,112,24,25,86]),
  (scl [-5,-1,-8],[113,107,459,463,155,472,182,129,464,465,26,138,175,207,119,25,97,24,197,193,194,195,196,13]),
  (scl [-18,-10,12,-1,-8],[455,192,190,191,188,29,189]),
  (scl [-10,12,21,-1,-8],[455,220,106,473,21,113,192,474,139,138,26,207,67,25,186,202,203,200,29,201]),
  (scl [12,21,-1,-8],[455,213,220,106,473,21,114,475,23,62,60,58,26,139,165,132,147,190,191,28,218,150,24,133,219,29]),
  (scl [-76,-15,21,-74,5,-1],[213,62,60,26,165,251,28]),
  (scl [21,-1,-8],[455,220,106,473,21,113,476,211,109,477,23,192,110,19,140,208,189,139,26,67,25,186,202,203,29]),
  (scl [-12,-1,-8],[113,478,161,278,220,106,473,21,182,23,59,25,207,52,449,206,209,210,2]),
  (scl [-1,-8],[220,113,106,473,21,478,161,182,278,238,240,23,59,58,52,25,449,150,207,479,114,24,236,237,235,11]),
  (scl [-20,-21,12,-8],[182,23,240,238,114,480,380,295,220,106,150,112,21,31,58,20,24,414]),
  (scl [-21,12,-8],[480,380,295,220,113,106,161,182,278,23,481,25,59,41,21,20,293]),
  (scl [-76,-5,12,-8],[455,295,380,480,293,20,107,482,114,40,42,44,26,139,127,131,424,425,24,28,157,222,223,229,221,29]),
  (scl [-5,20,12,-8],[305,482,480,306,380,295,113,293,20,483,23,358,354,356,26,48,46,47,25,187,157,336,337,343,334,310,27,335,338,28]),
  (scl [-10,20,12,-8],[220,106,484,21,305,482,114,480,380,295,113,389,356,26,32,64,67,20,25,414,391,392,142,24]),
  (scl [20,12,-8],[482,114,480,306,380,295,220,106,484,21,485,23,60,31,58,61,26,20,139,414,417,132,147,330,24,415,418,416,27]),
  (scl [-76,12,-8],[220,106,486,112,21,283,150,482,114,480,380,295,60,31,58,26,20,139,414,147,24]),
  (scl [12,-8],[480,306,380,295,220,106,114,486,150,212,283,112,21,487,23,354,144,348,349,28,33,65,20,24,414]),
  (scl [-2,-10,-74,-8],[182,488,211,113,294,390,212,356,136,26,25,67]),
  (scl [-10,-74,-8],[480,306,380,295,182,354,489,20,32,33,26,356,348,349,28]),
  (scl [-74,-8],[488,211,480,380,295,490,23,62,60,59,31,52,20,294,386,449,26,139,424,425,28,422,423,421,401,15]),
  (scl [-31,35,-8],[455,488,220,106,491,21,355,222,223,215,29]),
  (scl [-30,24,80,-8],[488,220,106,491,21,325,320,176,480,306,308,301,27]),
  (scl [-21,-76,-8],[295,380,480,220,106,491,21,293,20,44,43,488,325,320,176,306,342,341,492,493,28,299,300,27]),
  (scl [-76,-8],[295,380,480,220,106,491,21,293,20,488,176,306,42,44,34,494,26,139,447,424,425,354,28]),
  (scl [-26,-5,-8,-10,-36],[344,345,346,347,5]),
  (scl [-8],[106,220,295,380,480,306,488,491,21,293,176,320,325,20,316,495,23,354,348,349,307,309,28,50,27,496])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-5,73,1,-10],[293,297,298,20]),
  (scl [-26,-10,-36],[497,105,22,349,348,182,104,254,286,28,56,80,38,83,26,162,498,21,141,246,269,25,144]),
  (scl [-81,5,-10,-36],[497,105,22,182,104,56,80,83,21,26,141,246,269,162,25,144]),
  (scl [-6,-22,-31,-10,-36],[497,162,361,381,382,362,499,105,22,141,246,269,288,144,25,36,79,20,116,253,255,137,27]),
  (scl [-11,-1,-37,-10,-36],[455,192,314,315,198,29,189]),
  (scl [-14,18,78,19],[280,283,25]),
  (scl [-16,18,78,19],[149,150,25]),
  (scl [-12,18,-1,78,19,-10],[252,109,110,25,19,208]),
  (scl [18,11,15,-1,77,78,19,-31,-10],[503,504,505,226,24]),
  (scl [11,15,-10,-1,77,78,19,-31],[506,132,147,148,389,24,208,109,110,19]),
  (scl [-22,5,-10,-36],[497,349,348,500,28,361,381,382,362,105,22,104,162,501,21,30,54,53,20,251,502,507]),
  (scl [5,-10,-36],[497,105,22,349,348,182,104,500,28,362,361,382,381,508,26,55,78,37,76,21,20,121,125,143,507,142,145,151,24]),
  (scl [78,77,15,12,16,-5,-10],[358,112,187,107,503,25,24,126]),
  (scl [-78,15,-5,29,30,-10],[497,105,22,182,36,78,80,498,26,28,257]),
  (scl [15,12,16,-5,29,30,-10],[497,105,22,182,511,510,76,77,35,26,28,498,445]),
  (scl [-1,-17,-10,-36],[497,348,349,509,177,357,512,115,119,117,118,3]),
  (scl [-17,-10,-36],[497,509,298,297,293,105,22,349,348,513,20,38,28,361,351,359,360,3]),
  (scl [-42,-10,-36],[497,509,348,349,177,357,512,105,22,358,112,187,514,25,36,498,119,115,80,28,182,78,26,3,260,258]),
  (scl [-10,-36],[497,105,182,348,349,22,499,509,177,357,187,112,358,512,514,25,36,78,80,79,498,26,28,116,111,115,119,515,259,261,27,262,263,10]),
  (scl [-31,42,-1,20,-5,-76],[497,205,247,218,22,71,72,26,162,257,250,25]),
  (scl [-22,31,-1,-36],[497,516,23,241,165,166,22,28,74]),
  (scl [-75,22,42,-1,12,16,-5,-76],[112,107,70,71,72,26,161,278,128,503,25,24,117]),
  (scl [42,-1,-5,-36],[497,357,112,177,516,23,517,518,519,22,178,452,26,94]),
  (scl [-21,-37,-1,-5,-36],[497,516,23,520,163,22,70,357,177,107,128,239,277,24,9,115]),
  (scl [-37,-1,-5,-36],[497,516,23,520,163,22,72,70,357,177,107,521,26,127,242,518,260,24,249,258,3]),
  (scl [-22,37,-1,-36],[518,248]),
  (scl [-1,-5,-36],[497,357,177,107,516,23,520,163,22,70,71,72,522,119,523,26,161,278,128,503,24]),
  (scl [-73,-36],[497,516,23,34,42,31,22,447,178,26])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-14,18,78],[142,503]),
  (scl [-13,-6,-2,18,-9,78,80,81,47],[426,405,246,433,432,391,431,322,25,28,329,216,27]),
  (scl [-2,-79,-36],[497,516,23,89,72,22,180,526,432,158,93,87,60,94,340,293,414,294,21,125,527,24,434,437,438,28,435,436,17]),
  (scl [-79,1,-36],[497,525,516,23,60,72,22,158,364,528,20,297,312,21]),
  (scl [-3,78,77,74,18,19,62],[503,504,297,312,373,21,25,204,279,281,282,24]),
  (scl [-7,15,11,14,16,77],[204,279,24]),
  (scl [-2,-21,-36],[497,278,161,516,23,179,22,71,503,504,70,52,293,414,294,531,21,125,393,24]),
  (scl [-21,1,-36],[497,525,516,23,378,161,179,278,22,52,70,71,530,532,20,311,313,363,21]),
  (scl [-4,7,74],[311,313,21]),
  (scl [-3,78,77,74,-22,62],[162,368,530]),
  (scl [7,1,-36],[497,455,378,529,533,26,516,23,241,22,52,70,71,535,162,525,103,534,20,293,419,420,21,246,269,147,25,403,404,29]),
  (scl [18,15,-7,78,77,19],[281,504,503,531]),
  (scl [1,-36],[497,525,516,23,378,529,533,26,162,241,22,52,70,71,535,536,281,363,20,294,537,132,413,531]),
  (scl [21,22,-36],[497,538,516,23,26,94,72,452,22]),
  (scl [-7,78,77,-21],[278,161,537,282,284,25]),
  (scl [-21,-36],[497,538,524,516,23,161,179,278,22,52,70,71,504,503,540,21,121,125,143,393,24]),
  (scl [-36],[497,516,23,538,116,524,541,539,241,518,523,22,254,264,52,73,21,269,288,253,255,329,27]),
  (scl [-1,-13,16,81,-22],[165,166,226,28]),
  (scl [-6,4,18,-75,-22],[542,455,356,23,71,162,504,74,34,246,269,312,25,543,20,419,420,404,29,403,398,399,397,400,7]),
  (scl [7,18,-75,-22],[542,356,23,74,34,52,534,544,21,293,297,20,165,166,28,120,257]),
  (scl [-1,-7,81,-22],[165,166,264,28]),
  (scl [-29,1,-20,-15,-7,73,-22],[374,363,411,369,386,20]),
  (scl [-30,1,-20,-15,-7,73,-22],[374,363,410,366,386,20]),
  (scl [-3,-20,-15,-7,-22],[374,373,370,371,372,18]),
  (scl [18,-75,-22],[542,356,23,74,73,71,70,34,162,545,363,245,537,25,374,406,546,547,548,28,254,216,549,20,386,412,408,409,27]),
  (scl [-7,-75,-22],[542,550,147,132,356,23,70,204,281,367,413,24]),
  (scl [-75,-22],[542,356,23,52,34,74,550,147,368,269,551,534,21,293,333,112,20,218,165,166,28]),
  (scl [-81,12,6,-22],[542,497,552,22,244,181,158,356,23,162,62,91,21,25,112])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-3,77,-46,-20,12,13],[283,150,373,365,375,24]),
  (scl [-20,12,13,-22],[542,497,102,552,22,269,553,452,432,364,158,356,23,112,270,21,31,58,554,20,399,441,429,28]),
  (scl [12,13,-22],[497,542,269,552,22,244,181,158,356,23,162,555,25,86,59,21,107,120,243,242,24]),
  (scl [20,13,-22],[542,497,556,269,552,22,244,181,158,356,23,162,355,25,21,59]),
  (scl [-74,13,-22],[542,497,557,556,552,22,270,377,373,269,432,364,356,23,102,31,62,452,20,399,441,429,28]),
  (scl [-30,80,-5,-46,27,-12,-9],[320,327,331,318,324,27]),
  (scl [-73,13,-22],[542,497,455,556,552,22,158,269,558,21,320,557,271,270,327,406,432,356,23,44,43,559,28,254,222,223,29,332,323,27]),
  (scl [13,-22],[497,455,552,22,364,158,269,556,557,270,377,373,558,21,293,271,560,20,273,256,272,29]),
  (scl [6,-46,73,-22],[542,497,561,127,552,22,244,432,364,181,158,356,23,162,102,21,59,62,25,452,376,373,20,431,399,441,28]),
  (scl [-20,-2,-6,-46,-22],[398,399,397,400,7]),
  (scl [-49,-2,-6,-46,-22],[542,497,552,22,432,561,431,356,23,181,162,244,563,25,91,28,398,440,322,7,427]),
  (scl [-2,-6,-46,-22],[542,497,561,552,22,326,319,327,244,181,356,23,162,433,563,25,90,564,321,328,27]),
  (scl [-46,73,-22],[542,497,552,22,244,364,181,356,23,162,102,562,312,565,20,452,91,25,268,267,265,266,16]),
  (scl [49,73,-22],[542,497,552,22,158,561,127,356,23,181,162,244,566,270,25,59,21,312,364,102,91,452,20,433,407,426,405,90,321,328,27]),
  (scl [73,-22],[542,497,561,127,552,22,244,432,364,181,158,356,23,162,102,566,270,25,59,90,91,21,452,312,20,405,426,407,431,433,401,28,567,428,322,329,27]),
  (scl [-22],[542,497,162,356,23,552,22,158,181,432,244,561,127,568,44,41,31,43,25,21,406,270,319,565,327,339,322,329,27,254,318,28]),
  (scl [-9,-73],[569,105,179,23,26,42]),
  (scl [-75,-73],[569,34,37,23,26,182]),
  (scl [-73],[497,570,22,571]),
  (scl [-13,-6,-10],[569,497,246,105,22,182,26,78,147,144,145,25]),
  (scl [20,-6,-10],[569,497,542,573,439,246,143,125,105,22,182,26,76,78,389,25,526,124,24]),
  (scl [-2,-49,-6,-10],[569,497,542,574,439,125,573,105,22,182,26,76,143,283,24,388,398,400,387,14]),
  (scl [-1,-6,-10],[569,497,542,455,574,439,125,573,105,22,182,26,76,143,283,24,383,192,265,291,292,29]),
  (scl [-6,-10],[497,569,542,572,104,182,26,105,22,55,534,76,125,143,312,439,573,574,283,24,388,576,20,399,575]),
  (scl [-10],[569,542,572,497,104,105,182,22,26,55,78,76,82,83,577,21,107,120,498,116,290,286,213,28,507,101,187,137,153,287,152,27]),
  (scl [76],[578,23]),
  (scl [21,-1],[569,579,497,26,94,72,452,22]),
  (scl [77,12,13,15,-21,6],[497,579,179,22,71,161,278,503,504,52,537,21,24,107])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [15,12,-21,6],[497,579,179,22,70,52,278,71,161,537,581,21,128]),
  (scl [-21,20,6],[497,579,542,161,179,22,71,278,25,52,70,252,582,540,120,21]),
  (scl [21,6],[569,579,497,572,26,580,60,72,22,158,364,21,293,297,20]),
  (scl [6],[579,542,572,497,584,179,278,583,22,406,70,71,73,52,540,21,534,293,297,120,112,20,276,320,116,137,275,27]),
  (scl [-12],[585,125]),
  (scl [-11],[585,143]),
  (scl [-17],[585,246]),
  (scl [-3],[585,312]),
  (scl [-4],[585,313]),
  (scl [-16],[585,542,439]),
  (scl [-1],[497,579,588,587,586,591,585,116,289,580,170,205,161,179,278,393,22,137,70,71,73,74,503,25,28,24,265,274,317,285,27]),
  (scl [2],[592,572,590,589,20]),
  (scl [-21],[497,579,588,587,586,591,593,585,161,179,278,393,22,70,71,74,503,25,24,396,388,394,395,28]),
  (scl [79],[594,569,26]),
  (scl [-81],[595,579,94]),
  (scl [-75],[595,579,72]),
  (scl [-77],[595,579,87]),
  (scl [-80],[595,579,93]),
  (scl [-78],[595,579,89]),
  (scl [9],[597,497,22]),
  (scl [-18],[601,181]),
  (scl [-29],[601,432]),
  (scl [-14],[602,600,526]),
  (scl [-15,-20],[601,593,596,603,585,388,386,385,384,430,7,28,427]),
  (scl [-20],[587,586,598,604,591,602,600,599,603,596,585,593,601,605,24,431,527,28,402,398,399,7,427]),
  (scl [19],[606,602,588,600,25]),
  (scl [-13],[607,585,145]),
  (scl [-15],[607,601,585,159])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  ([],[609,608,591,604,598,586,587,24])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 72 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 72 row (List.all_eq_true.mp okconflictTableC21 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : Row 6) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 72 x b) c) : False :=
  no_model rows 72 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K7LAll
namespace FLTrial.K7LAll
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 7) rows 72 s)
noncomputable def source0 : List Source := [
  .ray [0,1,2,3,4,5,6] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩,⟨40,-1⟩],
  .ray [0,1,2,3,4,5,7] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩,⟨41,-1⟩],
  .ray [0,1,2,3,4,6,7] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨42,-1⟩,⟨41,-1⟩],
  .ray [0,1,2,3,5,6,7] [⟨36,-1⟩,⟨37,-1⟩,⟨43,-1⟩,⟨42,-1⟩,⟨41,-1⟩],
  .ray [0,1,2,4,5,6,7] [⟨36,-1⟩,⟨44,-1⟩,⟨43,-1⟩,⟨42,-1⟩,⟨41,-1⟩],
  .ray [0,1,3,4,5,6,7] [⟨45,-1⟩,⟨44,-1⟩,⟨43,-1⟩,⟨42,-1⟩,⟨41,-1⟩],
  .ray [0,2,3,4,5,6,7] [⟨46,-1⟩,⟨47,-2⟩,⟨48,-1⟩,⟨49,-2⟩,⟨50,-1⟩],
  .ray [0,1,2,3,4,5,8] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩,⟨51,-1⟩],
  .ray [0,1,2,3,4,6,8] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨42,-1⟩,⟨51,-1⟩],
  .ray [0,1,2,3,4,7,8] [⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨52,-1⟩,⟨51,-1⟩],
  .ray [0,1,2,3,5,6,8] [⟨36,-1⟩,⟨37,-1⟩,⟨43,-1⟩,⟨42,-1⟩,⟨51,-1⟩],
  .ray [0,1,3,4,5,6,8] [⟨45,-1⟩,⟨44,-1⟩,⟨43,-1⟩,⟨42,-1⟩,⟨51,-1⟩],
  .ray [0,1,4,5,6,7,8] [⟨53,-1⟩,⟨54,-1⟩,⟨55,-1⟩,⟨52,-1⟩,⟨51,-1⟩],
  .ray [0,2,3,4,5,6,8] [⟨46,-1⟩,⟨47,-2⟩,⟨48,-1⟩,⟨49,-2⟩,⟨56,-2⟩],
  .ray [0,2,3,4,5,7,8] [⟨46,-1⟩,⟨47,-2⟩,⟨48,-1⟩,⟨57,-1⟩,⟨56,-2⟩],
  .ray [0,2,3,5,6,7,8] [⟨46,-1⟩,⟨58,-1⟩,⟨59,-2⟩,⟨57,-1⟩,⟨56,-2⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .ray [0,2,4,5,6,7,8] [⟨36,-2⟩,⟨58,-1⟩,⟨59,-2⟩,⟨57,-1⟩,⟨56,-2⟩],
  .ray [0,3,4,5,6,7,8] [⟨60,-1⟩,⟨61,-1⟩,⟨62,-3⟩,⟨63,-1⟩,⟨64,-1⟩],
  .seven [⟨1,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩],
  .fresh 1 [⟨5,1⟩,⟨6,1⟩,⟨7,1⟩],
  .fresh 2 [⟨8,1⟩,⟨9,1⟩],
  .fresh 3 [⟨10,1⟩],
  .fresh 4 [⟨11,1⟩,⟨12,1⟩,⟨13,1⟩,⟨14,-1⟩,⟨15,-1⟩,⟨16,-1⟩],
  .fresh 5 [⟨17,1⟩,⟨18,1⟩,⟨19,-1⟩,⟨20,-1⟩],
  .fresh 6 [⟨21,1⟩,⟨22,-1⟩],
  .fresh 7 [⟨23,1⟩,⟨24,1⟩,⟨25,-1⟩,⟨26,-1⟩,⟨27,-1⟩,⟨28,-1⟩],
  .fresh 8 [⟨29,1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 9 [⟨32,1⟩,⟨33,-1⟩,⟨34,-1⟩,⟨35,-1⟩],
  .capacity [0,1,2],
  .capacity [0,1,3],
  .capacity [0,1,6]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,8],
  .capacity [0,2,3],
  .capacity [0,2,4],
  .capacity [0,2,5],
  .capacity [0,2,6],
  .capacity [0,2,8],
  .capacity [0,2,9],
  .capacity [0,3,4],
  .capacity [0,3,5],
  .capacity [0,3,6],
  .capacity [0,3,7],
  .capacity [0,3,8],
  .capacity [0,3,9],
  .capacity [0,5,6],
  .capacity [0,6,7],
  .capacity [0,6,8]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,6,9],
  .capacity [0,7,8],
  .capacity [0,8,9],
  .capacity [1,2,3],
  .capacity [1,2,4],
  .capacity [1,2,5],
  .capacity [1,2,6],
  .capacity [1,2,8],
  .capacity [1,2,9],
  .capacity [1,3,4],
  .capacity [1,3,5],
  .capacity [1,3,6],
  .capacity [1,3,7],
  .capacity [1,3,8],
  .capacity [1,3,9],
  .capacity [1,4,6]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,4,8],
  .capacity [1,4,9],
  .capacity [1,5,6],
  .capacity [1,6,9],
  .capacity [1,8,9],
  .capacity [2,3,4],
  .capacity [2,3,5],
  .capacity [2,3,6],
  .capacity [2,3,7],
  .capacity [2,3,8],
  .capacity [2,3,9],
  .capacity [2,4,6],
  .capacity [2,4,8],
  .capacity [2,5,6],
  .capacity [2,5,7],
  .capacity [2,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [2,5,9],
  .capacity [2,6,7],
  .capacity [2,6,8],
  .capacity [2,6,9],
  .capacity [2,8,9],
  .capacity [3,4,5],
  .capacity [3,4,6],
  .capacity [3,4,8],
  .capacity [3,5,6],
  .capacity [3,5,7],
  .capacity [3,5,8],
  .capacity [3,5,9],
  .capacity [3,6,7],
  .capacity [3,6,8],
  .capacity [3,6,9],
  .capacity [3,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [4,5,6],
  .capacity [5,6,8],
  .capacity [5,6,9],
  .capacity [6,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 7) rows 72 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
noncomputable def units : List Lit := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 72) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 7))
    (h0 : a 0 = 0) (hg : (range 7).gcd a = 1) (hl : 12 ≤ a 6)
    (hseven : 7 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 72 (fun j => gap a j) (flagAssign a 7 72)) l) :
    14 ≤ (restrictedSumset ((range 7).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 7 72) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 72 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K7LAll

namespace FreimanLevBase

open OMA.FLBridge

theorem add_mem_restricted {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : x+y ∈ restrictedSumset A :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,rfl⟩

theorem baseFiveList {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hg : ({0,a,b,c,d} : Finset ℕ).gcd id = 1) (hd : 8 ≤ d) :
    8 ≤ (restrictedSumset {0,a,b,c,d}).card := by
  let A : Finset ℕ := {0,a,b,c,d}
  let T : Finset ℕ := {a,b,c,d,a+d,b+d,c+d}
  have hT : T ⊆ restrictedSumset A := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    have h0A : 0 ∈ A := by simp [A]
    have haA : a ∈ A := by simp [A]
    have hbA : b ∈ A := by simp [A]
    have hcA : c ∈ A := by simp [A]
    have hdA : d ∈ A := by simp [A]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using add_mem_restricted h0A haA (by omega)
    · simpa using add_mem_restricted h0A hbA (by omega)
    · simpa using add_mem_restricted h0A hcA (by omega)
    · simpa using add_mem_restricted h0A hdA (by omega)
    · exact add_mem_restricted haA hdA (by omega)
    · exact add_mem_restricted hbA hdA (by omega)
    · exact add_mem_restricted hcA hdA (by omega)
  have hcardT : T.card = 7 := by
    have h1 : a ∉ ({b,c,d,a+d,b+d,c+d} : Finset ℕ) := by simp; omega
    have h2 : b ∉ ({c,d,a+d,b+d,c+d} : Finset ℕ) := by simp; omega
    have h3 : c ∉ ({d,a+d,b+d,c+d} : Finset ℕ) := by simp; omega
    have h4 : d ∉ ({a+d,b+d,c+d} : Finset ℕ) := by simp; omega
    have h5 : a+d ∉ ({b+d,c+d} : Finset ℕ) := by simp; omega
    have h6 : b+d ∉ ({c+d} : Finset ℕ) := by simp; omega
    simp [T, Finset.card_insert_of_notMem, h1,h2,h3,h4,h5,h6]
  change 8 ≤ (restrictedSumset A).card
  by_contra! h
  have he : T = restrictedSumset A := Finset.eq_of_subset_of_card_le hT (by omega)
  have hx : a+b ∈ T := he.symm ▸ add_mem_restricted (by simp [A]) (by simp [A]) (by omega)
  have hy : a+c ∈ T := he.symm ▸ add_mem_restricted (by simp [A]) (by simp [A]) (by omega)
  have hz : b+c ∈ T := he.symm ▸ add_mem_restricted (by simp [A]) (by simp [A]) (by omega)
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  have hb : b = 2*a ∧ c = 3*a ∧ d = 4*a := by omega
  have hdiv : a ∣ ({0,a,b,c,d} : Finset ℕ).gcd id := by
    apply Finset.dvd_gcd
    intro x hx
    change a ∣ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact ⟨2,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨4,by omega⟩
  rw [hg] at hdiv
  have ha1 := Nat.dvd_one.mp hdiv
  omega

theorem baseFive (A : Finset ℕ) (l : ℕ) (hcard : A.card = 5) (h0 : 0 ∈ A)
    (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l) (hg : A.gcd id = 1) (hlarge : 8 ≤ l) :
    8 ≤ (restrictedSumset A).card := by
  let e := A.orderEmbOfFin hcard
  have hfirst : e 0 = 0 := by
    have he := Finset.orderEmbOfFin_zero hcard (by decide)
    change e 0 = _ at he
    rw [he]
    exact le_antisymm (Finset.min'_le _ _ h0) (Nat.zero_le _)
  have hlast : e 4 = l := by
    have he := Finset.orderEmbOfFin_last hcard (by decide)
    change e 4 = _ at he
    rw [he]
    exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' _ _ hl)
  have hsets : A = {0,e 1,e 2,e 3,e 4} := by
    ext x
    rw [← Finset.image_orderEmbOfFin_univ A hcard, Finset.mem_image]
    change (∃ i : Fin 5, i ∈ Finset.univ ∧ e i = x) ↔ _
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ]
    simp [hfirst, eq_comm]
  have h1 : 0 < e 1 := hfirst ▸ e.strictMono (show (0 : Fin 5) < 1 by decide)
  have h2 : e 1 < e 2 := e.strictMono (by decide)
  have h3 : e 2 < e 3 := e.strictMono (by decide)
  have h4 : e 3 < e 4 := e.strictMono (by decide)
  rw [hsets] at hg ⊢
  exact baseFiveList h1 h2 h3 h4 hg (hlast.symm ▸ hlarge)

end FreimanLevBase

namespace FLTrial

open OMA.FLBridge FreimanLevBaseClause
open Finset (range)

def SevenFamily (p q : ℕ) : Finset ℕ :=
  {0,p,q,p+q,2*p+q,p+2*q,2*p+2*q}

theorem sevenImage (a : ℕ → ℕ) (h0 : a 0 = 0) (hs : SevenShape a) :
    (range 7).image a = SevenFamily (a 1) (a 2) := by
  obtain ⟨h3,h4,h5,h6⟩ := hs
  ext x
  simp only [Finset.mem_image, Finset.mem_range, SevenFamily, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    interval_cases i <;> simp [h0,h3,h4,h5,h6]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,h3⟩
    · exact ⟨4,by decide,h4⟩
    · exact ⟨5,by decide,h5⟩
    · exact ⟨6,by decide,h6⟩

theorem sevenCoprime (a : ℕ → ℕ) (h0 : a 0 = 0) (hs : SevenShape a)
    (hg : (range 7).gcd a = 1) : (a 1).Coprime (a 2) := by
  let d := Nat.gcd (a 1) (a 2)
  have hp : d ∣ a 1 := Nat.gcd_dvd_left ..
  have hq : d ∣ a 2 := Nat.gcd_dvd_right ..
  have hd : d ∣ (range 7).gcd a := by
    apply Finset.dvd_gcd
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨h3,h4,h5,h6⟩ := hs
    interval_cases i
    · rw [h0]; exact dvd_zero _
    · exact hp
    · exact hq
    · rw [h3]; exact dvd_add hp hq
    · rw [h4]; exact dvd_add (dvd_mul_of_dvd_right hp _) hq
    · rw [h5]; exact dvd_add hp (dvd_mul_of_dvd_right hq _)
    · rw [h6]; exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  rw [hg] at hd
  exact Nat.dvd_one.mp hd

theorem baseSeven (A : Finset ℕ) (l : ℕ) (hcard : A.card = 7)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l) (hg : A.gcd id = 1)
    (hlarge : 12 ≤ l) :
    14 ≤ (restrictedSumset A).card ∨
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧ A = SevenFamily p q := by
  let a := sortedFn A
  have ha := sortedFn_strictMonoOn A
  have hz := sortedFn_zero A h0 (by omega)
  have hm := sortedFn_last A l hl hle (by omega)
  have hImg := image_sortedFn A
  change StrictMonoOn a (Set.Iio A.card) at ha
  change a 0 = 0 at hz
  change a (A.card-1) = l at hm
  change (range A.card).image a = A at hImg
  rw [hcard] at ha hm hImg
  have hG : (range 7).gcd a = 1 := by rw [Finset.gcd_eq_gcd_image,hImg,hg]
  by_cases hs : SevenShape a
  · right
    have h01 : a 0 < a 1 := ha (by decide) (by decide) (by decide)
    have h12 : a 1 < a 2 := ha (by decide) (by decide) (by decide)
    exact ⟨a 1,a 2,by omega,h12,sevenCoprime a hz hs hG,hImg.symm.trans (sevenImage a hz hs)⟩
  · left
    have h := K7LAll.orderedBase a ha hz hG (by simpa [hm] using hlarge)
      (fun _ => hs) (by simp [K7LAll.units])
    rwa [hImg] at h

end FLTrial

namespace FLTrial

open OMA.FLBridge FreimanLevBaseClause
open Finset (range)

theorem baseSix (A : Finset ℕ) (l : ℕ) (hcard : A.card = 6)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l) (hg : A.gcd id = 1)
    (hlarge : 10 ≤ l) : 11 ≤ (restrictedSumset A).card := by
  let a := sortedFn A
  have ha := sortedFn_strictMonoOn A
  have hz := sortedFn_zero A h0 (by omega)
  have hm := sortedFn_last A l hl hle (by omega)
  have hImg := image_sortedFn A
  change StrictMonoOn a (Set.Iio A.card) at ha
  change a 0 = 0 at hz
  change a (A.card-1) = l at hm
  change (range A.card).image a = A at hImg
  rw [hcard] at ha hm hImg
  have hG : (range 6).gcd a = 1 := by rw [Finset.gcd_eq_gcd_image,hImg,hg]
  have h := K6LAll.orderedBase a ha hz hG (by simpa [hm] using hlarge)
    (fun h => absurd h (by decide)) (by simp [K6LAll.units])
  rwa [hImg] at h

end FLTrial

namespace FLTrial.Step

theorem baseLe7 : ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (OMA.FLBridge.restrictedSumset A).card ∨
        (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
          A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q}) := by
  intro A l h3 h7 h0 hl hle hg hsz
  have hc : A.card ≤ 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by omega
  rcases hc with hc | hc | hc | hc
  · left; exact OMA.FLBridge.base_le_four A hc
  · left; have := FreimanLevBase.baseFive A l hc h0 hl hle hg (by omega); omega
  · left; have := FLTrial.baseSix A l hc h0 hl hle hg (by omega); omega
  · rcases FLTrial.baseSeven A l hc h0 hl hle hg (by omega) with h | ⟨p, q, hp, hq, hpq, hA⟩
    · left; omega
    · right; exact ⟨hc, p, q, hp, hq, hpq, hA⟩

end FLTrial.Step

section FBlock

-- ===== Common.lean =====
/-!
Project Freiman–Lev, FL/Common.lean (lead, interface v0). Shared API for every step file.
Sets are `Finset ℕ`, normalized (`0 ∈ A`, max `l`), `R A := restrictedSumset A` (sums of two
distinct elements). Conditions of the papers are stated in counting form where possible
(e.g. `a_i < 2i` ⇔ `i + 1 ≤ #(A ∩ [0, 2i))`), so signatures avoid sorted-index plumbing.
-/

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

theorem R_mono {A B : Finset ℕ} (h : A ⊆ B) : R A ⊆ R B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
  exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩

/-- Locally dense prefix in counting form: `a_i < 2i` for `1 ≤ i ≤ k − 2`. -/
def LocallyDense (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

end OMA.FL

-- ===== S2_Defs.lean =====
/-!
Stage two (R2.H2.R2.H4), proposed interface (211925 draft for the lead to fix): hypothesis shapes, the
three inverse inputs `InvT2`, `InvT7a`, `InvT7b` (forward family lists at `|2^A| = 3k - 7`,
`k ≥ 8`; consequences of Wang–Tang LL3-4 and LL3-3), and the six forward statements of
Wang–Tang 2608.04760v2 §4 (P2, P2-1, P2-2 = Propositions 4.20-4.22; P7-1, P7, P7-2 = 4.23-4.25). Paper proofs: graph://f0d32db4-28a.
-/

namespace OMA.FL.S2
open Finset OMA.FL

/-- Sporadic members of LL3-4 (v2 Lemma 4.18) with top two `2k - 4, 2k - 3` (k = 8, 9, 10). -/
def S2 : Finset (Finset ℕ) :=
  {{0, 1, 2, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 11, 12, 13},
   {0, 3, 4, 7, 8, 9, 12, 13}, {0, 1, 2, 6, 7, 8, 9, 14, 15}, {0, 1, 6, 7, 8, 9, 13, 14, 15},
   {0, 3, 4, 7, 8, 10, 11, 14, 15}, {0, 1, 2, 7, 8, 9, 10, 15, 16, 17},
   {0, 1, 5, 6, 7, 10, 11, 12, 16, 17}, {0, 1, 5, 6, 9, 10, 11, 14, 15},
   {0, 1, 4, 5, 6, 9, 10, 14, 15}, {0, 4, 5, 6, 9, 10, 11, 14, 15}}

/-! ### The six forward statements (proofs: B2-style files `S2_P2.lean`, `S2_P7.lean`) -/

end OMA.FL.S2

-- ===== S2_Iface.lean =====
/-!
Stage two (R2.H2.R2.H4), fixed interface v8 (lead; v8 adds CritK8; v7 added P6_31, Ctx6, NF, Claim2, Claim3, Claim4top; v6 added P6_30; v5 added BC; v4: P12 from `k ≥ 8`, as G is; v2 added FactA; v3 corrects the direction of
`l − a₁ ≥ 2k − 4` in P17, P10 and FactA, and of the two `a₂` bounds in P10). Extends 211925's `S2_Defs` (hash 111e6a32: Top2, Top7,
A12, GenA2/GenA3, GenI, InvT2/InvT7a/InvT7b, P2…P7_2), same Finset style, same namespace.
Statements of 212016's SIGNATURES.md (16:53 UTC). Signatures change only through the lead.
Ordered-form transcriptions of the same statements are checked on small cases in
`fl_trial/s2sig.py` (k ≤ 13, 0 violations); the Finset forms here by `fl_trial/s2iface.py`.
Proof theorems take their inputs as explicit `Prop` premises, e.g.
`theorem p17 (h1 : P1) (h2 : P2) (h4 : P4) (h71 : P7_1) : P17`.
-/

namespace OMA.FL.S2
open Finset OMA.FL

/-- Normalized: `0, l ∈ A ⊆ [0, l]`, `gcd A = 1`. -/
def Normal (A : Finset ℕ) (l : ℕ) : Prop :=
  0 ∈ A ∧ l ∈ A ∧ (∀ a ∈ A, a ≤ l) ∧ A.gcd id = 1

/-- Locally dense (`a_i < 2i` for `0 < i < k − 1`) with `l ≥ 2k − 2`; the index of `a` is
`#{x ∈ A | x < a}`. -/
def LD (A : Finset ℕ) (l : ℕ) : Prop :=
  (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) ∧ 2 * A.card ≤ l + 2

/-- **E** (critical, repaired at `k ≤ 7`). Stage one: R2.H2.R2.H1 for `k ≥ 8`, R2.H2.R2.H2.R1.H1 below. -/
def E : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

/-- **F** (Theorem F with the forward equality shapes). -/
def F : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → LD A l →
    3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      (A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (· % 3 = 0) ∪
        (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
      (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (· % 3 = 0) ∪
        (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

end OMA.FL.S2

-- ===== B3_LocalCore.lean =====
namespace OMA.FL

open Finset

def foldAt (b x : ℕ) : ℕ := min x (b - x)

theorem foldAt_le_half {b x : ℕ} (hx : x ≤ b) : foldAt b x ≤ b / 2 := by
  unfold foldAt
  rcases le_total x (b - x) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

theorem foldAt_eq_or_sum {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b)
    (h : foldAt b x = foldAt b y) : x = y ∨ x + y = b := by
  unfold foldAt at h
  rcases le_total x (b - x) with h₁ | h₁ <;>
    rcases le_total y (b - y) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_left h₁, min_eq_right h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_right h₂] at h
    omega

theorem foldAt_injOn {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    Set.InjOn (foldAt b) (↑(A.filter (· ≤ b)) : Set ℕ) := by
  intro x hx y hy heq
  have hx' := mem_filter.mp (show x ∈ A.filter (· ≤ b) from hx)
  have hy' := mem_filter.mp (show y ∈ A.filter (· ≤ b) from hy)
  rcases foldAt_eq_or_sum hx'.2 hy'.2 heq with h | h
  · exact h
  · by_contra hne
    exact hb (mem_R.mpr ⟨x, hx'.1, y, hy'.1, hne, h⟩)

theorem card_le_half_of_missing {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    (A.filter (· ≤ b)).card ≤ b / 2 + 1 := by
  have hsub : (A.filter (· ≤ b)).image (foldAt b) ⊆ range (b / 2 + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  simpa [card_image_of_injOn (foldAt_injOn (A := A) hb)] using card_le_card hsub

theorem card_subset_card {A : Finset ℕ} {x y : ℕ} (h : x ≤ y) :
    (A.filter (· < x)).card ≤ (A.filter (· ≤ y)).card :=
  card_le_card (fun _ hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.le.trans h⟩)

def DensePrefix (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

theorem densePrefix_erase {A : Finset ℕ} {l : ℕ} (hl : l ∈ A)
    (hlarge : 2 * A.card ≤ l + 2) (hd : LocallyDense A) :
    DensePrefix (A.erase l) := by
  intro i hi hic
  rw [card_erase_of_mem hl] at hic
  have hcount := hd i hi (by omega)
  have heq : (A.erase l).filter (· < 2 * i) = A.filter (· < 2 * i) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, hx⟩
      exact ⟨ha, hx⟩
    · rintro ⟨ha, hx⟩
      exact ⟨⟨by omega, ha⟩, hx⟩
  rwa [heq]

theorem missing_even {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ} (hb : b ∉ R A)
    (htop : b + 2 ≤ 2 * A.card) : b % 2 = 0 := by
  by_contra hodd
  have hc := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    have he : 2 * (b / 2 + 1) = b + 1 := by omega
    simp only [he, Nat.lt_succ_iff]
  rw [heq] at hc
  have hupper := card_le_half_of_missing hb
  omega

theorem missing_card_eq {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).card = b / 2 + 1 := by
  have hEven := missing_even hd hb htop
  have hcount := hd (b / 2) (by omega) (by omega)
  have hle : 2 * (b / 2) ≤ b := by omega
  exact le_antisymm (card_le_half_of_missing hb)
    (hcount.trans (card_subset_card (A := A) hle))

theorem missing_fold_image {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).image (foldAt b) = range (b / 2 + 1) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  · rw [card_range, card_image_of_injOn (foldAt_injOn (A := A) hb),
      missing_card_eq hd hb hpos htop]

theorem missing_pair_hit {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) : x ∈ A ∨ b - x ∈ A := by
  have hm : foldAt b x ∈ range (b / 2 + 1) :=
    mem_range.mpr (by have := foldAt_le_half hx; omega)
  rw [← missing_fold_image hd hb hpos htop] at hm
  obtain ⟨y, hy, heq⟩ := mem_image.mp hm
  have hya := mem_filter.mp hy
  rcases foldAt_eq_or_sum hx hya.2 heq.symm with h | h
  · exact Or.inl (h ▸ hya.1)
  · have : b - x = y := by omega
    exact Or.inr (this ▸ hya.1)

theorem missing_pair_iff {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) (hne : 2 * x ≠ b) : x ∈ A ↔ b - x ∉ A := by
  constructor
  · intro hxa hba
    apply hb
    exact mem_R.mpr ⟨x, hxa, b - x, hba, by omega, by omega⟩
  · intro h
    exact (missing_pair_hit hd hb hpos htop hx).resolve_right h

theorem missing_half_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    b / 2 ∈ A := by
  have he := missing_even hd hb htop
  have hh : b - b / 2 = b / 2 := by omega
  simpa [hh] using missing_pair_hit hd hb hpos htop (x := b / 2) (by omega)

theorem missing_succ_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 4 ≤ 2 * A.card) :
    b + 1 ∈ A := by
  by_contra h
  have he := missing_even hd hb (by omega)
  have hcount := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    by_cases hh : x = b + 1
    · subst x
      simp [h]
    · exact and_congr_right (fun _ => by omega)
  rw [heq, missing_card_eq hd hb hpos (by omega)] at hcount
  omega

theorem missing_gap {A : Finset ℕ} (hd : DensePrefix A) {b c : ℕ}
    (hb : b ∉ R A) (hc : c ∉ R A) (hb0 : 0 < b)
    (hbc : b < c) (htop : c + 2 ≤ 2 * A.card) :
    2 * b + 2 ≤ c := by
  have hbe := missing_even hd hb (by omega)
  have hce := missing_even hd hc htop
  by_contra hh
  have hmid : c / 2 ≤ b := by omega
  have hcm := missing_half_mem hd hc (by omega) htop
  let holes := (range (b + 1)).filter (· ∉ A)
  have hholes : holes.card = b / 2 := by
    have hsplit := card_filter_add_card_filter_not (s := range (b + 1)) (p := (· ∈ A))
    have heq : (range (b + 1)).filter (· ∈ A) = A.filter (· ≤ b) := by
      ext x
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      exact and_comm
    rw [heq, missing_card_eq hd hb hb0 (by omega), card_range] at hsplit
    change b / 2 + 1 + holes.card = b + 1 at hsplit
    omega
  let right := (A.filter (· ≤ c)).filter (c - b ≤ ·)
  have himage : (insert (c / 2) holes).image (c - ·) = right := by
    ext x
    simp only [mem_image, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff, holes, right]
    constructor
    · rintro ⟨y, hy | ⟨hy, hyn⟩, rfl⟩
      · subst y
        have heq : c - c / 2 = c / 2 := by omega
        change (c - c / 2 ∈ A ∧ c - c / 2 ≤ c) ∧ c - b ≤ c - c / 2
        rw [heq]
        exact ⟨⟨hcm, by omega⟩, by omega⟩
      · have hneq : 2 * (c - y) ≠ c := by
          intro he
          exact hyn (show y ∈ A from (show y = c / 2 by omega) ▸ hcm)
        have hmem := (missing_pair_iff hd hc (by omega) htop (x := c - y)
          (by omega) hneq).mpr (by simpa [Nat.sub_sub_self (show y ≤ c by omega)] using hyn)
        change (c - y ∈ A ∧ c - y ≤ c) ∧ c - b ≤ c - y
        exact ⟨⟨hmem, by omega⟩, by omega⟩
    · rintro ⟨⟨hx, hxc⟩, hxlow⟩
      refine ⟨c - x, ?_, Nat.sub_sub_self hxc⟩
      by_cases h : 2 * x = c
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, (missing_pair_iff hd hc (by omega) htop hxc h).mp hx⟩
  have hinj : Set.InjOn (c - ·) (↑(insert (c / 2) holes) : Set ℕ) := by
    intro x hx y hy he
    change c - x = c - y at he
    change x ∈ insert (c / 2) holes at hx
    change y ∈ insert (c / 2) holes at hy
    simp only [mem_insert, holes, mem_filter, mem_range] at hx hy
    rcases hx with rfl | ⟨hx, _⟩ <;> rcases hy with rfl | ⟨hy, _⟩ <;> omega
  have hright : right.card = b / 2 + 1 := by
    rw [← himage, card_image_of_injOn hinj, card_insert_of_notMem, hholes]
    simp [holes, hcm]
  have hsplit := card_filter_add_card_filter_not (s := A.filter (· ≤ c)) (p := (c - b ≤ ·))
  have hleft : (A.filter (· ≤ c)).filter (fun x => ¬ c - b ≤ x) =
      A.filter (· < c - b) := by
    ext x
    simp only [mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, _⟩, hxl⟩
      exact ⟨hx, hxl⟩
    · rintro ⟨hx, hxl⟩
      exact ⟨⟨hx, by omega⟩, hxl⟩
  rw [hleft, missing_card_eq hd hc (by omega) htop] at hsplit
  change right.card + (A.filter (· < c - b)).card = c / 2 + 1 at hsplit
  rw [hright] at hsplit
  have hstrict := hd ((c - b) / 2) (by omega) (by omega)
  have he : 2 * ((c - b) / 2) = c - b := by omega
  rw [he] at hstrict
  omega

end OMA.FL

-- ===== S2_Order.lean =====
namespace OMA.FL.S2
open Finset

abbrev entry (A : Finset ℕ) : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl

theorem entry_mem (A : Finset ℕ) (i : Fin A.card) : entry A i∈A :=
  orderEmbOfFin_mem _ _ _

theorem exists_entry {A : Finset ℕ} {x : ℕ} (hx : x∈A) : ∃ i, entry A i=x := by
  have h : x∈Set.range (entry A) := by rwa [range_orderEmbOfFin]
  exact h

theorem card_below_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (· < entry A i)).card=i.val := by
  have heq : A.filter (· < entry A i)=(Iio i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Iio]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Iio]

theorem card_above_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (entry A i < ·)).card=A.card-(i.val+1) := by
  have heq : A.filter (entry A i < ·)=(Ioi i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Ioi]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Ioi]
  omega

theorem local_dense_of_LD {A : Finset ℕ} {l : ℕ} (hA : Normal A l) (hd : LD A l) :
    LocallyDense A := by
  intro i hi hk
  let j : Fin A.card := ⟨i,by omega⟩
  have ha := entry_mem A j
  have hc := card_below_entry A j
  have hcu := card_above_entry A j
  have hnon0 : entry A j≠0 := by
    intro he
    simp [he,j] at hc
    omega
  have hnmax : entry A j≠l := by
    intro he
    have hnone : A.filter (l<·)=∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      intro ⟨hx,hx'⟩
      exact (not_lt_of_ge (hA.2.2.1 x hx)) hx'
    rw [he,hnone,card_empty] at hcu
    dsimp [j] at hcu
    omega
  have hh := hd.1 (entry A j) ha hnon0 hnmax
  rw [hc] at hh
  dsimp [j] at hh hc
  have hsub : insert (entry A j) (A.filter (· < entry A j)) ⊆ A.filter (·<2*i) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨ha,hh⟩
    · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hx'.trans hh⟩
  have hcard := card_le_card hsub
  rwa [card_insert_of_notMem (by simp),hc] at hcard

end OMA.FL.S2

-- ===== B3_LocalMiddle.lean =====
namespace OMA.FL
open Finset

def middle (A : Finset ℕ) (b c : ℕ) : Finset ℕ :=
  A.filter (fun x => b < x ∧ x + b < c)

theorem foldAt_middle_image {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).image (foldAt c) = Icc (b + 1) (c / 2) := by
  have hbe := missing_even hd hb hbtop
  have hcardb := missing_card_eq hd hb hb0 hbtop
  have hsub : (middle A b c).image (foldAt c) ⊆ Icc (b + 1) (c / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hx₁, hx₂⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa, _, hx₂⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa, by omega⟩
  have hs := card_filter_add_card_filter_not (s := A.filter (fun x => x < c - b))
    (p := (· ≤ b))
  have hleft : (A.filter (fun x => x < c - b)).filter (· ≤ b) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hxb⟩
      exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨hx, by omega⟩, hxb⟩
  have hright : (A.filter (fun x => x < c - b)).filter (fun x => ¬ x ≤ b) =
      middle A b c := by
    ext x
    simp only [middle, mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, hxc⟩, hxb⟩
      exact ⟨hx,hxb,by omega⟩
    · rintro ⟨hx,hxb,hxc⟩
      exact ⟨⟨hx,by omega⟩,hxb⟩
  rw [hleft, hright, hcardb] at hs
  have hdensity := hd ((c - b) / 2) (by omega) (by omega)
  have hbound : (A.filter (fun x => x < 2 * ((c - b) / 2))).card ≤
      (A.filter (fun x => x < c - b)).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
  apply eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc, card_image_of_injOn hinj]
  omega

theorem missing_middle_pair_hit {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) : x ∈ A ∨ c - x ∈ A := by
  have hmem : foldAt c x ∈ Icc (b + 1) (c / 2) :=
    mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  rw [← foldAt_middle_image hd hb hc hb0 hbtop hbc hctop] at hmem
  obtain ⟨y, hy, he⟩ := mem_image.mp hmem
  obtain ⟨hya, _, hyc⟩ := mem_filter.mp hy
  rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with h | h
  · exact Or.inl (h ▸ hya)
  · have : c - x = y := by omega
    exact Or.inr (this ▸ hya)

theorem missing_middle_pair_iff {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) (hne : 2 * x ≠ c) :
    x ∈ A ↔ c - x ∉ A := by
  constructor
  · intro hx hc'
    exact hc (mem_R.mpr ⟨x,hx,c-x,hc',by omega,by omega⟩)
  · intro h
    exact (missing_middle_pair_hit hd hb hc hb0 hbtop hbc hctop hx₁ hx₂).resolve_right h

end OMA.FL

-- ===== B3_LocalCount.lean =====
namespace OMA.FL

open Finset

theorem R_insert_eq (A : Finset ℕ) (l : ℕ) (hl : l ∉ A) :
    R (insert l A) = R A ∪ A.image (l + ·) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_R.mp hs
    rcases mem_insert.mp ha with h | ha
    · subst a
      have hba := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact mem_union_right _ (mem_image.mpr ⟨b,hba,rfl⟩)
    · rcases mem_insert.mp hb with h | hb
      · subst b
        exact mem_union_right _ (mem_image.mpr ⟨a,ha,Nat.add_comm l a⟩)
      · exact mem_union_left _ (mem_R.mpr ⟨a,ha,b,hb,hab,rfl⟩)
  · intro hs
    rcases mem_union.mp hs with hs | hs
    · exact R_mono (subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      exact mem_R.mpr ⟨l, mem_insert_self _ _, a, mem_insert_of_mem ha,
        fun h => hl (h ▸ ha), rfl⟩

def lowSums (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) ∩ R A

def lowMissing (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) \ R A

theorem lowSums_card_add_missing (A : Finset ℕ) :
    (lowSums A).card + (lowMissing A).card = 2 * A.card - 2 := by
  have h := card_filter_add_card_filter_not (s := Icc 1 (2 * A.card - 2)) (p := (· ∈ R A))
  simp only [filter_mem_eq_inter, filter_notMem_eq_sdiff, Nat.card_Icc] at h
  simpa [lowSums, lowMissing] using h

theorem low_disjoint_top {A : Finset ℕ} {l : ℕ} (hl : 2 * A.card ≤ l) :
    Disjoint (lowSums A) (A.image (l + ·)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hlo : 1 ≤ x := (mem_Icc.mp (mem_inter.mp hx).1).1
  have hlow : x ≤ 2 * A.card - 2 := (mem_Icc.mp (mem_inter.mp hx).1).2
  obtain ⟨y, _, hxy⟩ := mem_image.mp hy
  change l + y = x at hxy
  omega

theorem low_upper_count {A : Finset ℕ} {l : ℕ} (hl : 2 * A.card ≤ l) (hn : l ∉ A) :
    (lowSums A).card + A.card ≤ (R (insert l A)).card := by
  rw [← card_image_of_injective A (show Function.Injective (l + ·) from fun _ _ h => Nat.add_left_cancel h),
    ← card_union_of_disjoint (low_disjoint_top hl), R_insert_eq A l hn]
  exact card_le_card (union_subset_union (inter_subset_right) (Subset.refl _))

theorem local_at_most_two {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2) :
    3 * (insert l A).card - 7 ≤ (R (insert l A)).card := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_at_most_one_strict {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 1) :
    3 * (insert l A).card - 6 ≤ (R (insert l A)).card := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_two_eq_imp {A : Finset ℕ} {l : ℕ}
    (hA : 2 ≤ A.card) (hl : 2 * A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2) (heq : (R (insert l A)).card = 3 * (insert l A).card - 7) :
    (lowMissing A).card = 2 ∧ R (insert l A) = lowSums A ∪ A.image (l + ·) := by
  have h := low_upper_count hl hn
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn] at heq
  refine ⟨by omega, (eq_of_subset_of_card_le (s := lowSums A ∪ A.image (l + ·)) ?_ ?_).symm⟩
  · rw [R_insert_eq A l hn]
    exact union_subset_union inter_subset_right (Subset.refl _)
  · rw [card_union_of_disjoint (low_disjoint_top hl),
      card_image_of_injective A (show Function.Injective (l + ·) from fun _ _ h => Nat.add_left_cancel h)]
    omega

def localEqualityShape (A : Finset ℕ) : Prop :=
  6 ≤ A.card ∧
      ((A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (3 ∣ ·) ∪
          (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
       (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (3 ∣ ·) ∪
          (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

instance (A : Finset ℕ) : Decidable (localEqualityShape A) := by
  unfold localEqualityShape
  infer_instance

end OMA.FL

-- ===== B3_LocalPacking.lean =====
namespace OMA.FL
open Finset

def highOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∈ R A)

def missingOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∉ R A)

theorem missing_middle_step {A : Finset ℕ} {b c d x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A) (hd' : c+d ∉ R A)
    (hb0 : 0 < b) (hbtop : b+2 ≤ 2*A.card)
    (hbc : 2*b+2 ≤ c) (hctop : c+d+2 ≤ 2*A.card+b)
    (hx₁ : b < x) (hx₂ : x+b < c) (hn₁ : 2*x ≠ c) (hn₂ : 2*x+d ≠ c) :
    x ∈ A ↔ x+d ∈ A := by
  have h₁ := missing_middle_pair_iff hd hb hc hb0 hbtop hbc (by omega) hx₁ hx₂ hn₁
  have h₂ := missing_middle_pair_iff hd hb hd' hb0 hbtop (by omega) hctop
    (x := x+d) (by omega) (by omega) (by omega)
  have heq : c+d-(x+d) = c-x := by omega
  rw [heq] at h₂
  exact h₁.trans h₂.symm

end OMA.FL

-- ===== B3_LocalGapTwo.lean =====
namespace OMA.FL
open Finset

theorem period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2))) {x : ℕ}
    (ha : a ≤ x) (hz : x ≤ z) : P x ↔ P (a+(x-a)%2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < a+2
    · have hm : a+(x-a)%2=x := by omega
      rw [hm]
    · have he : (x-2)+2=x := by omega
      have hh := h (x-2) (by omega) (by omega)
      rw [he] at hh
      have hh' := ih (x-2) (by omega) (by omega) (by omega)
      have hm : (x-2-a)%2=(x-a)%2 := by omega
      rw [hm] at hh'
      exact hh.symm.trans hh'

theorem parity_of_period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2)))
    (hP : P a) (hnot : ∃ y, a ≤ y ∧ y ≤ z ∧ ¬P y) :
    ∀ x, a ≤ x → x ≤ z → (P x ↔ x%2=a%2) := by
  obtain ⟨y,hy₁,hy₂,hyn⟩ := hnot
  have hp := period_two h hy₁ hy₂
  have hyo : (y-a)%2=1 := by
    by_contra hn
    have he : a+(y-a)%2=a := by omega
    rw [he] at hp
    exact hyn (hp.mpr hP)
  have hnext : ¬P (a+1) := by
    rw [hyo] at hp
    exact fun hP' => hyn (hp.mpr hP')
  intro x hx₁ hx₂
  have hp := period_two h hx₁ hx₂
  by_cases hmod : (x-a)%2=0
  · have he : a+(x-a)%2=a := by omega
    rw [he] at hp
    exact ⟨fun _ => by omega,fun _ => hp.mpr hP⟩
  · have he : a+(x-a)%2=a+1 := by omega
    rw [he] at hp
    exact ⟨fun h => (hnext (hp.mp h)).elim,fun h => by omega⟩

theorem high_missing_no_gap_two {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+4 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+2 ∉ R A) : False := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  let z := if c%2=0 then c/2 else c-b-1
  have hstep : ∀ x, b+1 ≤ x → x+2 ≤ z → (x ∈ A ↔ x+2 ∈ A) := by
    intro x hx₁ hx₂
    have hbtop : b+2 ≤ 2*A.card := by omega
    by_cases hce : c%2=0
    · have hxx : x+2 ≤ c/2 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
    · have hxx : x+2 ≤ c-b-1 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
  have hnP : ∃ y, b+1 ≤ y ∧ y ≤ z ∧ y ∉ A := by
    by_cases hce : c%2=0
    · have he : (c+2)/2 = c/2+1 := by omega
      have hmid := missing_middle_pair_hit (x := c/2+1) hd hb hc' hb0
        (by omega) (by omega) hcmax (by omega) (by omega)
      have hm' : c+2-(c/2+1)=c/2+1 := by omega
      rw [hm'] at hmid
      refine ⟨c/2-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨c/2-1,hy,c/2+1,hmid.elim id id,by omega,by omega⟩)
    · refine ⟨c-b-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨b+1,hs,c-b-1,hy,by omega,by omega⟩)
  have hp := parity_of_period_two hstep hs hnP
  have hzh : r/2 ≤ z := by
    dsimp [z]
    split <;> omega
  have hrpar := (hp (r/2) (by omega) hzh).mp hrh
  by_cases hreq : r/2=b+1
  · have hm := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hbnot : b ∉ A := by
      intro h
      exact hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hnext : b+2 ∈ A := by
      have he : r-b=b+2 := by omega
      rw [he] at hm
      exact hm.resolve_left hbnot
    have hz' : b+2 ≤ z := by
      dsimp [z]
      split <;> omega
    have := (hp (b+2) (by omega) hz').mp hnext
    omega
  · have hright : r/2+2 ≤ z := by
      dsimp [z]
      split
      · rename_i he
        have hq := missing_middle_pair_hit (x := c/2) hd hb hc hb0
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hh : c-c/2=c/2 := by omega
        rw [hh] at hq
        have hcpar := (hp (c/2) (by omega) (by simp [z,he])).mp (hq.elim id id)
        omega
      · omega
    have h₁ := (hp (r/2-2) (by omega) (by omega)).mpr (by omega)
    have h₂ := (hp (r/2+2) (by omega) hright).mpr (by omega)
    exact hr (mem_R.mpr ⟨r/2-2,h₁,r/2+2,h₂,by omega,by omega⟩)

end OMA.FL

-- ===== B3_LocalGapOne.lean =====
namespace OMA.FL
open Finset

theorem middle_card {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).card = c/2-b := by
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa,_,hxc⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa,by omega⟩
  have h := congrArg Finset.card (foldAt_middle_image hd hb hc hb0 hbtop hbc hctop)
  rw [card_image_of_injOn hinj,Nat.card_Icc] at h
  omega

theorem high_missing_gap_one_shape {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+3 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+1 ∉ R A) :
    r=2*b+2 ∧ c=3*b+2 ∧ (∀ x ≤ b, x ∈ A ↔ x ≤ b/2) ∧
      ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  have hnotR : r ∉ A := fun h => hr (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have hce : c%2=0 := by
    by_contra hh
    have hcard := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
    have hcard' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
    have hbound : c-b ∈ A := by
      by_contra hn
      have he : middle A b c = middle A b (c+1) := by
        ext x
        simp only [middle,mem_filter]
        constructor
        · rintro ⟨hx,hxb,hxc⟩
          exact ⟨hx,hxb,by omega⟩
        · rintro ⟨hx,hxb,hxc⟩
          have hne : x ≠ c-b := fun h => hn (h ▸ hx)
          exact ⟨hx,hxb,by omega⟩
      rw [he,hcard'] at hcard
      omega
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b,hbound,by omega,by omega⟩)
  have hlo : ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
    intro x hx hxc
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : x=b+1
      · exact he ▸ hs
      · have hprev := ih (x-1) (by omega) (by omega) (by omega)
        have hstep := missing_middle_step (x := x-1) (d := 1) hd hb hc hc' hb0
          (by omega) (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
        have he' : x-1+1=x := by omega
        rw [he'] at hstep
        exact hstep.mp hprev
  have hhi : ∀ x, c/2 < x → x ≤ c-b → x ∉ A := by
    intro x hx hxc hm
    have hy := hlo (c+1-x) (by omega) (by omega)
    exact hc' (mem_R.mpr ⟨x,hm,c+1-x,hy,by omega,by omega⟩)
  have hr₀ : r=2*b+2 := by
    by_contra h
    have hx := hlo (r/2-1) (by omega) (by omega)
    have hy := hlo (r/2+1) (by omega) (by omega)
    exact hr (mem_R.mpr ⟨r/2-1,hx,r/2+1,hy,by omega,by omega⟩)
  have hrc : c-b ≤ r := by
    by_contra! h
    have hq : c/2 < r := by
      by_contra! hn
      exact hnotR (hlo r (by omega) hn)
    have hnext := missing_succ_mem hd hr (by omega) (by omega)
    exact hhi (r+1) (by omega) (by omega) hnext
  let d := r-(c-b)
  have hdlim : d ≤ b := by dsimp [d]; omega
  have hdform : d+c=r+b := by dsimp [d]; omega
  have hdu : ∀ x, d ≤ x → x ≤ b → (x ∈ A ↔ x < r-c/2) := by
    intro x hx hxb
    have hm := missing_pair_iff (x := x) hd hr (by omega) hrtop (by omega) (by omega)
    constructor
    · intro h
      by_contra! hn
      exact hm.mp h (hlo (r-x) (by omega) (by omega))
    · intro h
      exact hm.mpr (hhi (r-x) (by omega) (by omega))
  have hd₀ : d=0 := by
    by_contra hdz
    have hpart := card_filter_add_card_filter_not (s := A.filter (· ≤ b)) (p := (· < d))
    have he₁ : (A.filter (· ≤ b)).filter (· < d) = A.filter (· < d) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hx,_⟩,hxd⟩
        exact ⟨hx,hxd⟩
      · rintro ⟨hx,hxd⟩
        exact ⟨⟨hx,by omega⟩,hxd⟩
    have he₂ : (A.filter (· ≤ b)).filter (fun x => ¬ x < d) =
        Ico d (r-c/2) := by
      ext x
      simp only [mem_filter,not_lt,mem_Ico]
      constructor
      · rintro ⟨⟨hx,hxb⟩,hxd⟩
        exact ⟨hxd,(hdu x hxd hxb).mp hx⟩
      · rintro ⟨hxd,hxu⟩
        have hxb : x ≤ b := by omega
        exact ⟨⟨(hdu x hxd hxb).mpr hxu,hxb⟩,hxd⟩
    rw [he₁,he₂,Nat.card_Ico,missing_card_eq hd hb hb0 (by omega)] at hpart
    have hstrict := hd (d/2) (by omega) (by omega)
    have hdf : 2*(d/2)=d := by omega
    rw [hdf] at hstrict
    omega
  refine ⟨hr₀,by omega,?_,hlo⟩
  intro x hx
  have h := hdu x (by omega) hx
  have he : r-c/2=b/2+1 := by omega
  rw [he] at h
  exact h.trans Nat.lt_succ_iff

theorem interval_sums {A : Finset ℕ} {a b s : ℕ}
    (h : ∀ x, a ≤ x → x ≤ b → x ∈ A) (hlo : 2*a+1 ≤ s) (hhi : s+1 ≤ 2*b) :
    s ∈ R A := by
  by_cases hs : s ≤ a+b
  · exact mem_R.mpr ⟨a,h a (by omega) (by omega),s-a,
      h (s-a) (by omega) (by omega),by omega,by omega⟩
  · exact mem_R.mpr ⟨s-b,h (s-b) (by omega) (by omega),b,
      h b (by omega) (by omega),by omega,by omega⟩

end OMA.FL

-- ===== B3_LocalTotals.lean =====
namespace OMA.FL
open Finset

theorem local_count_extra {A : Finset ℕ} {l x : ℕ}
    (hlarge : 2*A.card ≤ l) (hn : l ∉ A)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    (lowSums A).card + A.card + 1 ≤ (R (insert l A)).card := by
  let U := lowSums A ∪ A.image (l+·)
  have hsub : insert x U ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    exact insert_subset (mem_union_left _ hx) (union_subset_union inter_subset_right (Subset.refl _))
  have hnx : x ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · have hhi : x ≤ 2*A.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
      omega
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      change l+a=x at ha
      omega
  have h := card_le_card hsub
  rw [card_insert_of_notMem hnx] at h
  dsimp [U] at h
  rw [card_union_of_disjoint (low_disjoint_top hlarge),
    card_image_of_injective A (show Function.Injective (l+·) from fun _ _ he => Nat.add_left_cancel he)] at h
  omega

theorem local_two_strict_of_extra {A : Finset ℕ} {l x : ℕ}
    (hA : 2 ≤ A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    3 * (insert l A).card - 6 ≤ (R (insert l A)).card := by
  have h := local_count_extra hl hn hx hx₁ hx₂
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

theorem local_count_high {A : Finset ℕ} {l b : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hb₀ : 0 < b)
    (hbtop : b+2 ≤ 2*A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    {E : Finset ℕ} (hE : E ⊆ R A)
    (hElo : ∀ e ∈ E, 2*A.card-2+b < e)
    (hEhi : ∀ e ∈ E, e ≤ 2*A.card+b) :
    (lowSums A).card + (highOffsets A b).card + E.card + (A.card-(b/2+1)) ≤
      (R (insert l A)).card := by
  let H := (highOffsets A b).image (2*A.card-2+·)
  let L := lowSums A
  let T := (A.filter (b < ·)).image (l+·)
  have hLi : ∀ e ∈ L, e ≤ 2*A.card-2 :=
    fun _ h => (mem_Icc.mp (mem_inter.mp h).1).2
  have hHi : ∀ e ∈ H, 2*A.card-2 < e ∧ e ≤ 2*A.card-2+b := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : 1 ≤ x ∧ x ≤ b := mem_Icc.mp (mem_filter.mp hx).1
    change 2*A.card-2+x=e at hex
    omega
  have hTi : ∀ e ∈ T, 2*A.card+b < e := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : b < x := (mem_filter.mp hx).2
    change l+x=e at hex
    omega
  have hdLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro e he hf
    have hi := hLi e he
    have hj := (hHi e hf).1
    omega
  have hdE : Disjoint (L ∪ H) E := by
    apply disjoint_left.mpr
    intro e he hf
    have h₃ := hElo e hf
    rcases mem_union.mp he with h | h
    · have := hLi e h
      omega
    · have := (hHi e h).2
      omega
  have hdT : Disjoint (L ∪ H ∪ E) T := by
    apply disjoint_left.mpr
    intro e he hf
    have ht := hTi e hf
    rcases mem_union.mp he with h | h
    · rcases mem_union.mp h with h | h
      · have := hLi e h
        omega
      · have := (hHi e h).2
        omega
    · exact Nat.not_lt_of_ge (hEhi e h) ht
  have hsubset : L ∪ H ∪ E ∪ T ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    apply union_subset
    · intro e he
      apply mem_union_left
      apply (union_subset (union_subset inter_subset_right ?_) hE) he
      intro x hx
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd').2
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩)
  have h := card_le_card hsubset
  rw [card_union_of_disjoint hdT, card_union_of_disjoint hdE, card_union_of_disjoint hdLH] at h
  have htcard : T.card = A.card-(b/2+1) := by
    dsimp [T]
    rw [card_image_of_injective _ (show Function.Injective (l+·) from
      fun _ _ he => Nat.add_left_cancel he)]
    have ht' := card_filter_add_card_filter_not (s := A) (p := (· ≤ b))
    rw [missing_card_eq hd hb hb₀ hbtop] at ht'
    simp only [not_le] at ht'
    omega
  have hhcard : H.card = (highOffsets A b).card := by
    dsimp [H]
    exact card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
  rwa [htcard,hhcard] at h

end OMA.FL

-- ===== B3_LocalLarge.lean =====
namespace OMA.FL
open Finset

theorem lowMissing_facts {A : Finset ℕ} {b : ℕ} (hb : b ∈ lowMissing A) :
    0 < b ∧ b+2 ≤ 2*A.card ∧ b ∉ R A := by
  obtain ⟨h,hb⟩ := mem_sdiff.mp hb
  obtain ⟨hl,hh⟩ := mem_Icc.mp h
  exact ⟨by omega,by omega,hb⟩

theorem missingOffsets_facts {A : Finset ℕ} {b x : ℕ} (hx : x ∈ missingOffsets A b) :
    0 < x ∧ x ≤ b ∧ 2*A.card-2+x ∉ R A := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact ⟨by omega,h₂,h⟩

theorem local_gap_one_strict {A : Finset ℕ} {l b r x : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hb : b ∈ lowMissing A) (hr : r ∈ lowMissing A) (hbr : b < r)
    (hpen : ∀ z ∈ lowMissing A, b < z → z = r)
    (hx : x ∈ missingOffsets A b) (hx' : x+1 ∈ missingOffsets A b) :
    3*(insert l A).card-6 ≤ (R (insert l A)).card := by
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hxl',hxt',hxn'⟩ := missingOffsets_facts hx'
  have hk : 2 ≤ A.card := by omega
  let c := 2*A.card-2+x
  have hc' : c+1 = 2*A.card-2+(x+1) := by dsimp [c]; omega
  have hcn' : c+1 ∉ R A := hc'.symm ▸ hxn'
  obtain ⟨hrform,hcform,hbelow,habove⟩ := high_missing_gap_one_shape hd h0 hbn hrn
    hb₀ hbr hrtop (c := c) (by dsimp [c]; omega) (by dsimp [c]; omega) hxn hcn'
  have heven := missing_even hd hbn hbtop
  have hlow : (lowMissing A).card ≤ 2 := by
    apply (card_le_card (t := ({b,r} : Finset ℕ)) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz₀,_,hzn⟩ := lowMissing_facts hz
    by_cases hzb : z < b
    · exact (hzn (interval_sums (a := 0) (b := b/2) (s := z)
        (fun y _ hy => (hbelow y (by omega)).mpr hy) (by omega) (by omega))).elim
    · by_cases hz' : z=b
      · simp [hz']
      · simp [hpen z hz (by omega)]
  have hcmod : c%2=0 := by omega
  have hsum : 2*A.card-1 ∈ R A := interval_sums habove (by omega) (by dsimp [c] at *; omega)
  exact local_two_strict_of_extra hk hl hn hlow hsum (by omega) (by omega)

theorem highOffsets_lower_three {A : Finset ℕ} {b : ℕ}
    (hgap : ∀ x ∈ missingOffsets A b, ∀ y ∈ missingOffsets A b, x < y → x + 3 ≤ y) :
    b - (b+2)/3 ≤ (highOffsets A b).card := by
  have hinj : Set.InjOn (fun x : ℕ => (x-1)/3) (missingOffsets A b : Set ℕ) := by
    intro x hx y hy he
    change (x-1)/3 = (y-1)/3 at he
    change x ∈ missingOffsets A b at hx
    change y ∈ missingOffsets A b at hy
    have hxl := (missingOffsets_facts hx).1
    have hyl := (missingOffsets_facts hy).1
    rcases lt_trichotomy x y with h | h | h
    · have hh := hgap x hx y hy h
      omega
    · exact h
    · have hh := hgap y hy x hx h
      omega
  have hsub : (missingOffsets A b).image (fun x : ℕ => (x-1)/3) ⊆ range ((b+2)/3) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy₁,hy₂,_⟩ := missingOffsets_facts hy
    exact mem_range.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_range,card_image_of_injOn hinj] at hc
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2 * A.card - 2 + d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card + (missingOffsets A b).card = b + 1 - 1 at h
  omega

theorem local_large_penultimate {A : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hb : b ∈ lowMissing A) (hr : r ∈ lowMissing A) (hbr : b < r)
    (hpen : ∀ z ∈ lowMissing A, b < z → z = r)
    (hbig : 6*(lowMissing A).card ≤ b) :
    3*(insert l A).card-6 ≤ (R (insert l A)).card := by
  by_cases ha : ∃ x ∈ missingOffsets A b, x+1 ∈ missingOffsets A b
  · obtain ⟨x,hx,hx'⟩ := ha
    exact local_gap_one_strict hd h0 hl hn hb hr hbr hpen hx hx'
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  have hbe := missing_even hd hbn hbtop
  have hk : 2 ≤ A.card := by omega
  have hgap : ∀ x ∈ missingOffsets A b, ∀ y ∈ missingOffsets A b, x<y → x+3 ≤ y := by
    intro x hx y hy hxy
    by_contra! h
    have hcases : y=x+1 ∨ y=x+2 := by omega
    rcases hcases with rfl | rfl
    · exact ha ⟨x,hx,hy⟩
    · obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
      obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
      exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrtop
        (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
          rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
  have hh := highOffsets_lower_three hgap
  have hc := local_count_high hd hbn hb₀ hbtop hl hn
    (E := ∅) (empty_subset _) (by simp) (by simp)
  have hp := lowSums_card_add_missing A
  simp only [card_empty,add_zero] at hc
  rw [card_insert_of_notMem hn]
  omega

end OMA.FL

-- ===== B3_LocalEndpoint.lean =====
namespace OMA.FL

open Finset

theorem initial_interval_of_pred {P : ℕ → Prop} {a q : ℕ}
    (h : ∀ x, a ≤ x → x < q → P (x+1) → P x) {x y : ℕ}
    (hxa : a ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) (hy : P y) : P x := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases he : x=y
    · exact he ▸ hy
    · have hdec : y-1+1=y := by omega
      apply ih (y-1) (by omega) (by omega) (by omega)
      exact h (y-1) (by omega) (by omega) (hdec.symm ▸ hy)

theorem endpoint_tail_shape {P : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix P) (hb : b ∉ R P) (hb₀ : 0<b) (hbtop : b+4≤2*P.card)
    (hcb : c=2*P.card-1+b) (hbound : ∀ x∈P, x<2*P.card-2)
    (hc : c∉R P) (hc' : c+1∉R P) :
    ∃ j, b+1≤j ∧ j≤c/2 ∧
      ∀ x, b+1≤x → x≤2*P.card-2 →
        (x∈P ↔ x≤j ∨ c/2<x ∧ x≤c-j-1) := by
  have hbe := missing_even hd hb (by omega)
  have hhead := missing_succ_mem hd hb hb₀ hbtop
  have hq : c%2=1 := by omega
  let F := P.filter (b<·)
  have hF : F.card=P.card-(b/2+1) := by
    have h := card_filter_add_card_filter_not (s := P) (p := (·≤b))
    rw [missing_card_eq hd hb hb₀ (by omega)] at h
    simp only [not_le] at h
    change b/2+1+F.card=P.card at h
    omega
  have hloc : ∀ x∈F, x∈P ∧ b+1≤x ∧ x≤c-b-1 := by
    intro x hx
    obtain ⟨hm,hxl⟩ := mem_filter.mp hx
    have := hbound x hm
    exact ⟨hm,by omega,by omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhigh⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have hsurj : F.image (foldAt c) = Icc (b+1) (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hy₁,hy₂⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hy₁ (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      omega
  have hflip : ∀ x, b+1≤x → x≤2*P.card-2 → (x∈P ↔ c-x∉P) := by
    intro x hx₁ hx₂
    constructor
    · intro hx hy
      exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by omega,by omega⟩)
    · intro hn
      have hx : foldAt c x ∈ Icc (b+1) (c/2) :=
        mem_Icc.mpr ⟨le_min hx₁ (by omega),foldAt_le_half (by omega)⟩
      rw [← hsurj] at hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hx
      obtain ⟨hyP,hy₁,hy₂⟩ := hloc y hy
      rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with hp | hp
      · exact hp ▸ hyP
      · exact (hn ((show c-x=y by omega) ▸ hyP)).elim
  have hd₀ : ∀ x, b+1≤x → x<c/2 → x+1∈P → x∈P := by
    intro x hx₁ hx₂ hp
    apply (hflip x hx₁ (by omega)).mpr
    intro hrefl
    exact hc' (mem_R.mpr ⟨x+1,hp,c-x,hrefl,by omega,by omega⟩)
  let C := P.filter (fun x => b+1≤x ∧ x≤c/2)
  have hCne : C.Nonempty := ⟨b+1,mem_filter.mpr ⟨hhead,by omega,by omega⟩⟩
  let j := C.max' hCne
  obtain ⟨hj,hjlo,hjhi⟩ := mem_filter.mp (max'_mem C hCne)
  have Hlow : ∀ x, b+1≤x → x≤c/2 → (x∈P ↔ x≤j) := by
    intro x hxl hxu
    constructor
    · intro hx
      exact le_max' C x (mem_filter.mpr ⟨hx,hxl,hxu⟩)
    · intro hx
      exact initial_interval_of_pred hd₀ hxl hx hjhi hj
  refine ⟨j,hjlo,hjhi,?_⟩
  intro x hx₁ hx₂
  by_cases hxc : x≤c/2
  · rw [Hlow x hx₁ hxc]
    omega
  · rw [hflip x hx₁ hx₂,Hlow (c-x) (by omega) (by omega)]
    omega

theorem endpoint_both_strict {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hmax : ∀ x∈P, x<2*P.card-2)
    (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hpen : ∀ x∈lowMissing P, b<x → x=r)
    (he₁ : 2*P.card-1+b∉R P) (he₂ : 2*P.card+b∉R P) :
    (lowMissing P).card=2 ∧ 3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  have hbe := missing_even hd hbn hbtop
  have hre := missing_even hd hrn hrtop
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrtop
  let L := 2*P.card-2
  let c := 2*P.card-1+b
  let q := c/2
  let t := r/2
  have hL : L+2=2*P.card := by dsimp [L]; omega
  have hc : c=L+b+1 := by dsimp [c,L]; omega
  have hq : 2*q+1=c := by dsimp [q,c]; omega
  have ht : r=2*t := by dsimp [t]; omega
  have htq : t≤q := by omega
  have hnotB : b∉P := fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
  have hnotR : r∉P := fun h => hrn (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have htP : t∈P := missing_half_mem hd hrn hr₀ hrtop
  have he₂' : c+1∉R P := by rwa [show c+1=2*P.card+b by omega]
  obtain ⟨j,hjl,hjq,hshape⟩ := endpoint_tail_shape hd hbn hb₀ (by omega)
    (c := c) rfl hmax he₁ he₂'
  change j≤q at hjq
  change ∀ x, b+1≤x → x≤L → (x∈P ↔ x≤j ∨ q<x ∧ x≤c-j-1) at hshape
  have htj : t≤j := by
    rcases (hshape t (by omega) (by omega)).mp htP with h | ⟨h,_⟩ <;> omega
  have hlast : t=b+1 ∨ j=t := by
    by_contra! h
    have hf : t-1∈P := (hshape (t-1) (by omega) (by omega)).mpr (Or.inl (by omega))
    have hf' : t+1∈P := (hshape (t+1) (by omega) (by omega)).mpr (Or.inl (by omega))
    exact hrn (mem_R.mpr ⟨t-1,hf,t+1,hf',by omega,by omega⟩)
  have hreflect : ∀ x, x≤b → (x∈P ↔ r-x∉P) := by
    intro x hx
    exact missing_pair_iff hd hrn hr₀ hrtop (by omega) (by omega)
  suffices H : (∀ x≤b, x∈P ↔ x≤b/2) ∧ L+1∈R P by
    have hsub : lowMissing P ⊆ {b,r} := by
      intro x hx
      obtain ⟨hxp,_,hxn⟩ := lowMissing_facts hx
      by_cases hxb : x<b
      · exact (hxn (interval_sums (a := 0) (b := b/2)
          (fun y _ hy => (H.1 y (by omega)).mpr hy) (by omega) (by omega))).elim
      · by_cases he : x=b
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hpen x hx (by omega))))
    have hrev : ({b,r} : Finset ℕ) ⊆ lowMissing P := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hb
      · exact (mem_singleton.mp h) ▸ hr
    have heq : lowMissing P={b,r} := Subset.antisymm hsub hrev
    have h₂ : (lowMissing P).card=2 := by rw [heq,card_pair (by omega)]
    exact ⟨h₂,local_two_strict_of_extra (by omega) hl hn (by omega) H.2
      (by omega) (by omega)⟩
  by_cases hrL : r=L
  · by_cases htb : t=b+1
    · have hjform : j=q := by
        by_contra! h
        let p := j-b
        have hp : 1≤p := by dsimp [p]; omega
        have hp₂ : p≤b/2 := by dsimp [p]; omega
        have ha : p-1∈P := (hreflect (p-1) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(p-1)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        have hb' : b+1-p∈P := (hreflect (b+1-p) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(b+1-p)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        exact hbn (mem_R.mpr ⟨p-1,ha,b+1-p,hb',by omega,by omega⟩)
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
        exact mem_R.mpr ⟨b+1,ha,b+2,ha',by omega,by omega⟩
    · have hjt := hlast.resolve_left htb
      have hp : ∀ x≤b, (x∈P ↔ ¬ (t-b≤x ∧ x<t-b/2)) := by
        intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      have hbmem : t-b≤b ∧ b<t-b/2 := by
        by_contra h
        exact hnotB ((hp b (by omega)).mpr h)
      have hI : (range (b+1)).filter (·∉P) = Icc (t-b) b := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc]
        constructor
        · rintro ⟨hx,hnx⟩
          exact ⟨by
            by_contra! h
            exact hnx ((hp x hx).mpr (by omega)),hx⟩
        · rintro ⟨hx₁,hx₂⟩
          exact ⟨hx₂,fun h => (hp x hx₂).mp h ⟨hx₁,by omega⟩⟩
      have hfilter : (range (b+1)).filter (·∈P) = P.filter (·≤b) := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff]
        exact and_comm
      have hcards := card_filter_add_card_filter_not (s := range (b+1)) (p := (·∈P))
      rw [hfilter,hI,missing_card_eq hd hbn hb₀ hbtop,card_range,Nat.card_Icc] at hcards
      have htf : t=b+b/2+1 := by omega
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hp x hx]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
        exact mem_R.mpr ⟨b+1,ha,q+1,ha',by omega,by omega⟩
  · have hnext := missing_succ_mem hd hrn hr₀ (by omega)
    have hqr : r=q := by
      have h₁ := (hshape (r+1) (by omega) (by omega)).mp hnext
      have h₂ : ¬(r≤j ∨ q<r ∧ r≤c-j-1) := fun h => hnotR
        ((hshape r (by omega) (by omega)).mpr h)
      omega
    have htb : t=b+1 := by
      by_contra h
      have hjt := hlast.resolve_left h
      exact hnotB ((hreflect b (by omega)).mpr (by
        intro h
        have hf := (hshape (r-b) (by omega) (by omega)).mp h
        omega))
    have hp : ∀ x≤b, (x∈P ↔ x<r-j) := by
      intro x hx
      rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
      omega
    have hI : P.filter (·≤b) = range (r-j) := by
      ext x
      simp only [mem_filter,mem_range]
      constructor
      · rintro ⟨h,hx⟩
        exact (hp x hx).mp h
      · intro hx
        have hxb : x≤b := by
          have hn : ¬ b<r-j := fun h => hnotB ((hp b (by omega)).mpr h)
          omega
        exact ⟨(hp x hxb).mpr hx,hxb⟩
    have hcard := missing_card_eq hd hbn hb₀ hbtop
    rw [hI,card_range] at hcard
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hp x hx]
      omega
    · have ha := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
      have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
      exact mem_R.mpr ⟨b+2,ha,q+1,ha',by omega,by omega⟩

end OMA.FL

-- ===== B3_LocalEqualityTwo.lean =====
namespace OMA.FL
open Finset

theorem local_two_top_closed {P : Finset ℕ} {l r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (h2 : 2 ∉ R P) (hr : r ∉ R P) (h2r : 2 < r) (hrt : r+2 ≤ 2*P.card)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    l=2*P.card ∧ 0 ∈ insert l P ∧ 1 ∈ insert l P ∧ 2 ∉ insert l P ∧
      (∀ x ∈ insert l P, 3 ≤ x → x-3 ∈ insert l P) := by
  obtain ⟨_,hR⟩ := local_two_eq_imp (by omega) hl hn hm he
  have hnoj : ∀ x ∈ R P, 2*P.card-2 < x → x ∈ P.image (l+·) := by
    intro x hx hxlo
    have hxa := R_mono (subset_insert l P) hx
    rw [hR] at hxa
    refine (mem_union.mp hxa).resolve_left ?_
    intro h
    have hhi : x ≤ 2*P.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
    omega
  have hl' : l=2*P.card := by
    by_contra hh
    have hn₁ : 2*P.card-1 ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by omega))
      change l+a=2*P.card-1 at ha
      omega
    have hn₂ : 2*P.card ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by omega))
      change l+a=2*P.card at ha
      omega
    have hne : 2*P.card-1+1=2*P.card := by omega
    have hn₂' : 2*P.card-1+1 ∉ R P := hne.symm ▸ hn₂
    obtain ⟨_,ho,_,_⟩ := high_missing_gap_one_shape hd h0 h2 hr
      (b := 2) (r := r) (c := 2*P.card-1) (by decide) h2r hrt
      (by omega) (by omega) hn₁ hn₂'
    omega
  let c := 2*P.card-1
  let m := 2*P.card-3
  have hc : c ∉ R P := by
    intro hx
    obtain ⟨a,_,ha⟩ := mem_image.mp (hnoj _ hx (by dsimp [c]; omega))
    change l+a=c at ha
    dsimp [c] at ha
    omega
  have hpcard : (P.filter (· ≤ 2)).card = 2 := missing_card_eq hd h2 (by decide) (by omega)
  have hMcard : (middle P 2 c).card = P.card-3 := by
    rw [middle_card hd h2 hc (by decide) (by omega) (by dsimp [c]; omega)
      (by dsimp [c]; omega)]
    dsimp [c]
    omega
  have hPtop : m ∈ P := by
    by_contra h
    have hsub : P ⊆ (P.filter (· ≤ 2)) ∪ middle P 2 c := by
      intro x hx
      by_cases hxl : x ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hxl⟩)
      · have hh := hmax x hx
        have hn' : x ≠ m := fun e => h (e ▸ hx)
        exact mem_union_right _
          (mem_filter.mpr ⟨hx,by omega,by dsimp [c,m] at *; omega⟩)
    have hdis : Disjoint (P.filter (· ≤ 2)) (middle P 2 c) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hi : x≤2 := (mem_filter.mp hx).2
      obtain ⟨_,hj,_⟩ := mem_filter.mp hy
      omega
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdis,hpcard,hMcard] at hcard
    omega
  have hn2 : 2 ∉ P := fun h => h2 (mem_R.mpr ⟨0,h0,2,h,by decide,by decide⟩)
  have hstep : ∀ x ∈ P, 3 ≤ x → x ≠ m → x-3 ∈ P := by
    intro x hx hxl hxnm
    have hs : m+x ∈ R P := mem_R.mpr ⟨m,hPtop,x,hx,Ne.symm hxnm,rfl⟩
    have h : 2*P.card-2 < m+x := by dsimp [m]; omega
    obtain ⟨y,hy,hey⟩ := mem_image.mp (hnoj _ hs h)
    change l+y=m+x at hey
    have hxy : x-3=y := by dsimp [m] at hey; omega
    exact hxy ▸ hy
  have h5n : 5 ∉ P := by
    intro h5
    exact hn2 (hstep 5 h5 (by decide) (by dsimp [m]; omega))
  have hmt : m-3 ∈ P := by
    have hh := missing_middle_pair_hit (x := 5) hd h2 hc (by decide) (by omega)
      (by dsimp [c]; omega) (by dsimp [c]; omega) (by decide) (by dsimp [c]; omega)
    have heq : c-5=m-3 := by dsimp [c,m]; omega
    rw [heq] at hh
    exact hh.resolve_left h5n
  refine ⟨hl',mem_insert_of_mem h0,?_,?_,?_⟩
  · have h1 := missing_half_mem hd h2 (by decide) (by omega)
    exact mem_insert_of_mem h1
  · intro h
    rcases mem_insert.mp h with h' | h'
    · omega
    · exact hn2 h'
  · intro x hx hx₃
    rcases mem_insert.mp hx with h | h
    · have h' : x-3=m := by dsimp [m]; omega
      exact mem_insert_of_mem (h'.symm ▸ hPtop)
    · by_cases hx : x=m
      · exact mem_insert_of_mem (by simpa [hx] using hmt)
      · exact mem_insert_of_mem (hstep x h hx₃ hx)

end OMA.FL

-- ===== B3_LocalShape.lean =====
namespace OMA.FL
open Finset

theorem three_descend {A : Finset ℕ} (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A)
    {x y : ℕ} (hy : y ∈ A) (hxy : x ≤ y) (hmod : x%3=y%3) : x ∈ A := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : x=y
    · exact h ▸ hy
    · exact ih (y-3) (by omega) (hd y hy (by omega)) (by omega) (by omega)

theorem mem_class_image {h r x : ℕ} (hr : r<3) :
    x ∈ (range h).image (fun i => 3*i+r) ↔ x%3=r ∧ x/3<h := by
  constructor
  · intro hh
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    have hi' : i<h := mem_range.mp hi
    change 3*i+r=x at he
    omega
  · rintro ⟨hm,hx⟩
    exact mem_image.mpr ⟨x/3,mem_range.mpr hx,by omega⟩

theorem three_class_cutoff {A : Finset ℕ} (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A)
    {r : ℕ} (hr : r<3) (hm : r ∈ A) :
    ∃ h, 0<h ∧ (A.filter (·%3=r))=(range h).image (fun i => 3*i+r) := by
  let C := A.filter (·%3=r)
  have hrC : r∈C := mem_filter.mpr ⟨hm,by omega⟩
  have hne : C.Nonempty := ⟨r,hrC⟩
  let m := C.max' hne
  have hmC : m ∈ C := max'_mem _ _
  have hmA : m∈A := (mem_filter.mp hmC).1
  have hmr : m%3=r := (mem_filter.mp hmC).2
  refine ⟨m/3+1,by omega,?_⟩
  ext x
  rw [mem_class_image hr]
  change x∈C ↔ _
  constructor
  · intro hx
    have hle : x ≤ m := le_max' _ _ hx
    exact ⟨(mem_filter.mp hx).2,by omega⟩
  · rintro ⟨hx,hy⟩
    exact mem_filter.mpr ⟨three_descend hd hmA (by omega) (by omega),hx⟩

theorem local_shape_of_closed {A : Finset ℕ} {l : ℕ} (h6 : 6≤A.card)
    (hl : l ∈ A) (hle : ∀ x ∈ A, x≤l) (hlf : l=2*A.card-2)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (h2 : 2 ∉ A)
    (hd : ∀ x ∈ A, 3 ≤ x → x-3 ∈ A) : localEqualityShape A := by
  obtain ⟨m0,hm0,hC0⟩ := three_class_cutoff hd (r := 0) (by decide) h0
  obtain ⟨m1,hm1,hC1⟩ := three_class_cutoff hd (r := 1) (by decide) h1
  have hn2 : ∀ x ∈ A, x%3 ≠ 2 := by
    intro x hx h
    exact h2 (three_descend (x := 2) hd hx (by omega) (by omega))
  have hA : A=(A.filter (·%3=0)) ∪ (A.filter (·%3=1)) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · intro hx
      have hx2 := hn2 x hx
      have hx01 : x%3=0 ∨ x%3=1 := by omega
      exact hx01.imp (fun hm => ⟨hx,hm⟩) (fun hm => ⟨hx,hm⟩)
    · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  have hdis : Disjoint (A.filter (·%3=0)) (A.filter (·%3=1)) := by
    apply disjoint_left.mpr
    intro x hx₀ hx₁
    have h₀ : x%3=0 := (mem_filter.mp hx₀).2
    have h₁ : x%3=1 := (mem_filter.mp hx₁).2
    omega
  have hc : A.card=m0+m1 := by
    conv_lhs =>
      rw [hA,card_union_of_disjoint hdis,hC0,hC1,
        card_image_of_injective _ (show Function.Injective (fun i : ℕ => 3*i+0) from by
          intro x y h; change 3*x+0=3*y+0 at h; omega),
        card_image_of_injective _ (show Function.Injective (fun i : ℕ => 3*i+1) from by
          intro x y h; change 3*x+1=3*y+1 at h; omega),
        card_range,card_range]
  have hfull : ∀ x, x ∈ A ↔ (x%3=0 ∧ x / 3 < m0) ∨ (x%3=1 ∧ x / 3 < m1) := by
    intro x
    conv_lhs => rw [hA,hC0,hC1,mem_union,mem_class_image (by decide),mem_class_image (by decide)]
  have hmax0 := hle (3*(m0-1)) ((hfull _).mpr (Or.inl (by omega)))
  have hmax1 := hle (3*(m1-1)+1) ((hfull _).mpr (Or.inr (by omega)))
  refine ⟨h6,?_⟩
  have hl0 := (hfull l).mp hl
  rcases hl0 with ⟨hmod,hcut⟩ | ⟨hmod,hcut⟩
  · right
    refine ⟨by omega,?_⟩
    ext x
    rw [hfull]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    have hdvd : 3 ∣ x ↔ x%3=0 := Nat.dvd_iff_mod_eq_zero
    rw [hdvd]
    omega
  · left
    refine ⟨by omega,?_⟩
    ext x
    rw [hfull]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    have hdvd : 3 ∣ x ↔ x%3=0 := Nat.dvd_iff_mod_eq_zero
    rw [hdvd]
    omega

theorem local_first_two_equality {P : Finset ℕ} {l r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (h2 : 2 ∉ R P) (hr : r ∉ R P) (h2r : 2 < r) (hrt : r+2 ≤ 2*P.card)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    localEqualityShape (insert l P) := by
  obtain ⟨hform,h0',h1',h2',hd'⟩ := local_two_top_closed hd h0 hn hN hl hmax h2 hr h2r hrt hm he
  apply local_shape_of_closed (l := l) (by rw [card_insert_of_notMem hn]; omega)
    (mem_insert_self _ _) ?_ (by rw [card_insert_of_notMem hn]; omega) h0' h1' h2' hd'
  intro a ha
  rcases mem_insert.mp ha with h | h
  · omega
  · have := hmax a h
    omega

end OMA.FL

-- ===== B3_LocalEqualityCore.lean =====
namespace OMA.FL
open Finset

theorem densePrefix_one {P : Finset ℕ} (hd : DensePrefix P) (hP : 2 ≤ P.card) : 1 ∈ P := by
  by_contra h
  have hcount := hd 1 (by decide) hP
  change 2 ≤ (P.filter (· < 2)).card at hcount
  have hsub : P.filter (· < 2) ⊆ {0} := by
    intro x hx
    obtain ⟨hm,hxl⟩ := mem_filter.mp hx
    have hx1 : x ≠ 1 := fun e => h (e ▸ hm)
    exact mem_singleton.mpr (by omega)
  have hc := card_le_card hsub
  rw [card_singleton] at hc
  omega

theorem high_odd_flip_full {P : Finset ℕ} (hP : 3 ≤ P.card) (h0 : 0 ∈ P) (h1 : 1 ∈ P)
    (hmax : ∀ x ∈ P, x < 2*P.card-2) (hc : 2*P.card-1 ∉ R P) :
    ∀ x, 2 ≤ x → x ≤ 2*P.card-3 → (x ∈ P ↔ 2*P.card-1-x ∉ P) := by
  let c := 2*P.card-1
  let F := P.erase 0 |>.erase 1
  have hF : F.card=P.card-2 := by
    dsimp [F]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
    omega
  have hloc : ∀ y ∈ F, y∈P ∧ 2≤y ∧ y≤c-2 := by
    intro y hy
    change y ∈ (P.erase 0).erase 1 at hy
    obtain ⟨hyn1,hy⟩ := mem_erase.mp hy
    obtain ⟨hyn0,hy⟩ := mem_erase.mp hy
    have hm := hmax y hy
    exact ⟨hy,by omega,by dsimp [c]; omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhi⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have heq : F.image (foldAt c) = Icc 2 (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hl,hhi⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hl (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      dsimp [c]
      omega
  intro x hxl hxh
  have hp : x ∈ P ∨ c-x ∈ P := by
    have hxm : foldAt c x ∈ Icc 2 (c/2) :=
      mem_Icc.mpr ⟨le_min hxl (by dsimp [c]; omega),foldAt_le_half (by dsimp [c]; omega)⟩
    rw [← heq] at hxm
    obtain ⟨y,hy,he⟩ := mem_image.mp hxm
    obtain ⟨hyP,_,hh⟩ := hloc y hy
    rcases foldAt_eq_or_sum (by dsimp [c]; omega) (by omega) he.symm with hi | hi
    · exact Or.inl (hi ▸ hyP)
    · exact Or.inr ((show c-x=y by dsimp [c] at *; omega) ▸ hyP)
  constructor
  · intro hx hy
    exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by dsimp [c]; omega,by dsimp [c]; omega⟩)
  · exact hp.resolve_right

theorem shift_modEq {g y : ℕ} (hgy : g ≤ y) : y-g ≡ y [MOD g] := by
  have hg : 0 ≡ g [MOD g] := by simp [Nat.ModEq]
  have h := (Nat.ModEq.refl (y-g)).add hg
  simpa [Nat.sub_add_cancel hgy] using h

theorem class_descend {P : Finset ℕ} {g : ℕ} (hg : 0 < g)
    (hd : ∀ x ∈ P, g ≤ x → x-g ∈ P) {x y : ℕ} (hy : y ∈ P) (hxy : x≤y)
    (hmod : x ≡ y [MOD g]) : x ∈ P := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : x=y
    · exact h ▸ hy
    · have hp : 0 < y-x := by omega
      have hdiv := (Nat.modEq_iff_dvd' hxy).mp hmod
      have hb := Nat.le_of_dvd hp hdiv
      exact ih (y-g) (by omega) (hd y hy (by omega)) (by omega)
        (hmod.trans (shift_modEq (by omega)).symm)

theorem pick_addend {g b t : ℕ} (hg : 0 < g) (ht : t < g) (hb : g-1 ≤ b) :
    ∃ a x, a < g ∧ a+x=b ∧ x ≡ t [MOD g] := by
  let a := (b+g-t)%g
  have ha : a<g := Nat.mod_lt _ hg
  let x := b-a
  have hax : a+x=b := by dsimp [x]; omega
  have hmod : a ≡ b+g-t [MOD g] := Nat.mod_modEq _ _
  have hsum : a+t ≡ b [MOD g] := by
    have h := hmod.add (Nat.ModEq.refl t)
    rw [Nat.sub_add_cancel (show t ≤ b+g by omega)] at h
    exact h.trans (by simp [Nat.ModEq])
  refine ⟨a,x,ha,hax,?_⟩
  apply Nat.ModEq.add_right_cancel' a
  rw [Nat.add_comm x a,hax,Nat.add_comm t a]
  exact hsum.symm

end OMA.FL

-- ===== B3_LocalEqualityGeneral.lean =====
namespace OMA.FL
open Finset

theorem local_equality_two_holes {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hn : l ∉ P)
    (hN : 5 ≤ P.card) (hl : 2*P.card ≤ l) (hmax : ∀ x ∈ P, x < 2*P.card-2)
    (hb : b ∈ lowMissing P) (hr : r ∈ lowMissing P) (hbr : b < r)
    (hm : (lowMissing P).card ≤ 2)
    (he : (R (insert l P)).card = 3*(insert l P).card-7) :
    localEqualityShape (insert l P) := by
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  have hb_even := missing_even hd hbn hbt
  have hr_even := missing_even hd hrn hrt
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  by_cases hb₂ : b=2
  · subst b
    exact local_first_two_equality hd h0 hn hN hl hmax hbn hrn hbr hrt hm he
  obtain ⟨_,hR⟩ := local_two_eq_imp (by omega) hl hn hm he
  have hnew : ∀ x ∈ R P, 2*P.card-2 < x → ∃ a ∈ P, l+a=x := by
    intro x hx hxlo
    have hxa := R_mono (subset_insert l P) hx
    rw [hR] at hxa
    rcases mem_union.mp hxa with h | h
    · have hh : x≤2*P.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
      omega
    · exact mem_image.mp h
  let c := 2*P.card-1
  have hcn : c ∉ R P := by
    intro h
    obtain ⟨a,_,ha⟩ := hnew c h (by dsimp [c]; omega)
    dsimp [c] at ha
    omega
  have hlform : l=2*P.card := by
    by_contra h
    have hcn' : c+1 ∉ R P := by
      intro hx
      obtain ⟨a,_,ha⟩ := hnew (c+1) hx (by dsimp [c]; omega)
      dsimp [c] at ha
      omega
    obtain ⟨_,hh,_,_⟩ := high_missing_gap_one_shape hd h0 hbn hrn hb₀ hbr hrt
      (c := c) (by dsimp [c]; omega) (by dsimp [c]; omega) hcn hcn'
    dsimp [c] at hh
    omega
  have h1 := densePrefix_one hd (by omega)
  have hflip : ∀ x, 2≤x → x≤c-2 → (x∈P ↔ c-x∉P) := by
    intro x hx hx'
    exact high_odd_flip_full (by omega) h0 h1 hmax hcn x hx (by dsimp [c] at hx'; omega)
  have hbx : b ∉ P := fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
  have hex : ∃ s, s ∉ P := ⟨b,hbx⟩
  let s := Nat.find hex
  have hs : s ∉ P := Nat.find_spec hex
  have hsle : s ≤ b := Nat.find_min' hex hbx
  have hs₀ : ∀ x<s, x∈P := by
    intro x hx
    by_contra h
    have := Nat.find_min' hex h
    change s≤x at this
    omega
  have h2 : 2 ∈ P := by
    by_contra h
    have hn2 : 2 ∉ R P := by
      intro hx
      obtain ⟨x,hx,y,hy,hxy,heq⟩ := mem_R.mp hx
      by_cases hh : x=2
      · exact h (hh ▸ hx)
      · have hh' : y≠2 := fun ey => h (ey ▸ hy)
        omega
    have h2m : 2 ∈ lowMissing P := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,hn2⟩
    have hd3 : ({2,b,r} : Finset ℕ) ⊆ lowMissing P := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({2,b,r} : Finset ℕ).card=3 := by
      rw [card_insert_of_notMem,card_pair (by omega)]
      simp only [mem_insert,mem_singleton,not_or]
      omega
    have hcount := card_le_card hd3
    rw [hc3] at hcount
    omega
  have hslo : 3 ≤ s := by
    by_contra! h
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with h | h | h
    · exact hs (h.symm ▸ h0)
    · exact hs (h.symm ▸ h1)
    · exact hs (h.symm ▸ h2)
  have hbsmall : 2*s-2 ≤ b := by
    by_contra! h
    have hx : b ∈ R P := interval_sums (a := 0) (b := s-1)
      (fun x _ hxs => hs₀ x (by omega)) (by omega) (by omega)
    exact hbn hx
  let m := c-s
  let g := s+1
  have hcform : m+s=c := by dsimp [m,c]; omega
  have hmP : m ∈ P := by
    have hi := hflip m (by dsimp [m,c]; omega) (by dsimp [m,c]; omega)
    have h : c-m=s := by dsimp [m,c]; omega
    exact hi.mpr (h.symm ▸ hs)
  have hmmax : ∀ x∈P, x ≤ m := by
    intro x hx
    by_contra! h
    have hxs := hmax x hx
    have hxs' : c-x<s := by dsimp [c] at *; omega
    exact (hflip x (by dsimp [m,c] at *; omega) (by dsimp [c]; omega)).mp hx (hs₀ _ hxs')
  have hgP : ∀ x∈P, g≤x → x≠m → x-g∈P := by
    intro x hx hxg hxm
    have hsum : m+x ∈ R P := mem_R.mpr ⟨m,hmP,x,hx,Ne.symm hxm,rfl⟩
    obtain ⟨a,ha,hea⟩ := hnew _ hsum (by dsimp [g,c] at *; omega)
    have hh : x-g=a := by dsimp [g,c] at *; omega
    exact hh ▸ ha
  have hmf : m-g∈P := by
    have hn : s+g∉P := by
      intro h
      have hn' := hgP (s+g) h (by omega) (by dsimp [m,g,c] at *; omega)
      exact hs (by simpa using hn')
    have hmx : c-(s+g)=m-g := by dsimp [m]; omega
    have hh := (hflip (m-g) (by dsimp [m,g,c]; omega)
      (by dsimp [m,g,c]; omega)).mpr (by
        have h : c-(m-g)=s+g := by dsimp [m,g,c]; omega
        rwa [h])
    exact hh
  have hdown : ∀ x∈P, g≤x → x-g∈P := by
    intro x hx hxg
    by_cases h : x=m
    · exact h ▸ hmf
    · exact hgP x hx hxg h
  have hg : 0<g := by dsimp [g]; omega
  have hmres : m%g < g := Nat.mod_lt _ hg
  have hmres' : m%g ≡ m [MOD g] := Nat.mod_modEq _ _
  have Hres : m%g≠s := by
    intro h
    have hh : s ≡ m [MOD g] := h ▸ hmres'
    exact hs (class_descend hg hdown hmP (by dsimp [m,c]; omega) hh)
  have emit : ∀ a x, a<s → a+x=b → a≠x → x∈P → False := by
    intro a x ha hx hne hmem
    exact hbn (mem_R.mpr ⟨a,hs₀ _ ha,x,hmem,hne,hx⟩)
  exfalso
  obtain ⟨a,x,ha,hax,hxt⟩ := pick_addend (b := b) hg hmres (by dsimp [g]; omega)
  have hmxP : x∈P := class_descend hg hdown hmP (by dsimp [m,c]; omega) (hxt.trans hmres')
  by_cases has : a=s
  · have hbc : b ≡ c [MOD g] := by
      rw [← hax,has,← hcform,Nat.add_comm m s]
      exact (Nat.ModEq.refl s).add (hxt.trans hmres')
    have ht : ∃ t<g, t≠s ∧ t≠m%g ∧ t≠s-1 := by
      by_contra h
      have hh : ∀ t<g, t=s ∨ t=m%g ∨ t=s-1 := by
        intro t ht
        by_contra! ht'
        exact h ⟨t,ht,ht'.1,ht'.2.1,ht'.2.2⟩
      have e₀ := hh 0 (by dsimp [g]; omega)
      have e₁ := hh 1 (by dsimp [g]; omega)
      have e₂ := hh 2 (by dsimp [g]; omega)
      have e₃ := hh 3 (by dsimp [g]; omega)
      omega
    obtain ⟨t,ht,htn,htm,htp⟩ := ht
    obtain ⟨a,x,ha,hax,hxt⟩ := pick_addend (b := b) hg ht (by dsimp [g]; omega)
    have hsa : a<s := by
      by_contra! h
      have hae : a=s := by dsimp [g] at ha; omega
      have he : x ≡ m [MOD g] := by
        apply Nat.ModEq.add_left_cancel' s
        rwa [← hae,hax,hae,Nat.add_comm s m,hcform]
      exact htm (by
        have hh := hxt.symm.trans he
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht] using hh)
    have hne : a≠x := by
      intro hh
      have hxe : x=s-1 := by omega
      exact htp (by
        have hmod : x%g=t%g := hxt
        rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show x<g by dsimp [g]; omega),hxe] at hmod
        exact hmod.symm)
    have hxnot : x∉P := emit a x hsa hax hne
    let y := c-x
    have hy : y ∈ P := by
      by_contra h
      exact hxnot ((hflip x (by omega) (by dsimp [c]; omega)).mpr h)
    have hyx : x+y=c := by dsimp [y,c]; omega
    have hyb : b≤y := by dsimp [y,c]; omega
    obtain ⟨a',x',ha',hax',hx'⟩ := pick_addend (b := b) hg (Nat.mod_lt y hg)
      (by dsimp [g]; omega)
    have hx'y := hx'.trans (Nat.mod_modEq y g)
    have heq : x'∈P := class_descend hg hdown hy (by omega) hx'y
    have hsa' : a'<s := by
      by_contra! h
      have hae : a'=s := by dsimp [g] at ha'; omega
      have hxs : s ≡ x [MOD g] := by
        apply Nat.ModEq.add_right_cancel hx'y
        rwa [← hae,hax',hyx]
      have hts := hxs.trans hxt
      exact htn (by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (show s<g by dsimp [g]; omega)]
          using hts.symm)
    have hne' : a'≠x' := by
      intro h
      have hae : a'=s-1 := by omega
      have hxx : s-1 ≡ x [MOD g] := by
        apply Nat.ModEq.add_right_cancel hx'y
        rwa [← hae,hax',hyx]
      have hh := hxt.symm.trans hxx.symm
      exact htp (by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt ht,
          Nat.mod_eq_of_lt (show s-1<g by dsimp [g]; omega)] using hh)
    exact emit a' x' hsa' hax' hne' heq
  · have hsa : a<s := by dsimp [g] at ha; omega
    by_cases hne : a=x
    · have hbform : b=2*s-2 := by omega
      have haform : x=s-1 := by omega
      have hmod : m%g=s-1 := by
        have hxx : x%g=m%g := hxt.trans hmres'
        rw [Nat.mod_eq_of_lt (show x<g by dsimp [g]; omega),haform] at hxx
        exact hxx.symm
      by_cases hs₃ : s=3
      · have hg4 : g=4 := by dsimp [g]; omega
        have hmodm : m%4=2 := by simpa [hg4,hs₃] using hmod
        by_cases hrr : r%4=2
        · have hmR : r ≡ m [MOD g] := by simpa [Nat.ModEq,hg4,hmodm] using hrr
          have hrP := class_descend hg hdown hmP (x := r) (by dsimp [m,c] at *; omega) hmR
          exact hrn (mem_R.mpr ⟨0,h0,r,hrP,by omega,by omega⟩)
        · have hrr' : (r-2)%4=2 := by omega
          have hmR : r-2 ≡ m [MOD g] := by simpa [Nat.ModEq,hg4,hmodm] using hrr'
          have hrP := class_descend hg hdown hmP (x := r-2) (by dsimp [m,c] at *; omega) hmR
          exact hrn (mem_R.mpr ⟨2,h2,r-2,hrP,by omega,by omega⟩)
      · have hx' : s+2∉P := emit (s-4) (s+2) (by omega) (by omega) (by omega)
        have hy : c-(s+2)∈P := by
          by_contra hn'
          exact hx' ((hflip (s+2) (by omega) (by dsimp [c]; omega)).mpr hn')
        have hyb : b ≤ c-(s+2) := by dsimp [c]; omega
        have hB : b+2 ≡ s-1 [MOD g] := by
          have hbb : b+2=(s-1)+g := by dsimp [g]; omega
          rw [hbb]
          simpa [Nat.ModEq] using (Nat.ModEq.refl (s-1)).add
            (show g ≡ 0 [MOD g] by simp [Nat.ModEq])
        have hM : s-1 ≡ m [MOD g] := hmod ▸ hmres'
        have hcong : b ≡ c-(s+2) [MOD g] := by
          apply Nat.ModEq.add_right_cancel' 2
          rw [show c-(s+2)+2=m by dsimp [c,m]; omega]
          exact hB.trans hM
        exact hbx (class_descend hg hdown hy hyb hcong)
    · exact emit a x hsa hax hne hmxP

end OMA.FL

-- ===== B3_LocalGrowth.lean =====
namespace OMA.FL
open Finset

theorem lowMissing_pow_bound {A : Finset ℕ} (hd : DensePrefix A) (B : Finset ℕ)
    (hB : B ⊆ lowMissing A) {x : ℕ} (hx : ∀ y ∈ B, y ≤ x) :
    2^(B.card+1) ≤ x+2 := by
  induction B using Finset.strongInductionOn generalizing x
  rename_i B ih
  by_cases hB' : B.Nonempty
  · let z := B.max' hB'
    have hz : z ∈ B := max'_mem _ _
    have hzx := hx z hz
    obtain ⟨hz₀,hzt,hzn⟩ := lowMissing_facts (hB hz)
    have hze := missing_even hd hzn hzt
    let C := B.erase z
    have hCcard : C.card = B.card-1 := card_erase_of_mem hz
    by_cases hc : C.Nonempty
    · let y := C.max' hc
      have hy : y ∈ C := max'_mem _ _
      have hy' : y ∈ B := mem_of_mem_erase hy
      have hyl : y < z := lt_of_le_of_ne (le_max' _ _ hy') (ne_of_mem_erase hy)
      obtain ⟨hy₀,hyt,hyn⟩ := lowMissing_facts (hB hy')
      have hgap := missing_gap hd hyn hzn hy₀ hyl hzt
      have hs : C ⊂ B := erase_ssubset hz
      have hind := ih C hs (fun _ hm => hB (mem_of_mem_erase hm))
        (x := y) (fun _ hm => le_max' _ _ hm)
      have hcount : B.card+1=(C.card+1)+1 := by have := card_pos.mpr hB'; omega
      rw [hcount,pow_succ]
      omega
    · have hC : C = ∅ := not_nonempty_iff_eq_empty.mp hc
      rw [hC,card_empty] at hCcard
      have hcard : B.card=1 := by have := card_pos.mpr hB'; omega
      rw [hcard]
      change 4 ≤ x+2
      omega
  · rw [not_nonempty_iff_eq_empty.mp hB',card_empty]
    norm_num

theorem pow_two_large {m : ℕ} (hm : 5 ≤ m) : 6*m+2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem local_strict_five_holes {P : Finset ℕ} {l : ℕ}
    (hd : DensePrefix P) (h0 : 0 ∈ P) (hl : 2*P.card≤l) (hn : l∉P)
    (hm : 5≤(lowMissing P).card) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  let B := lowMissing P
  have hBn : B.Nonempty := card_pos.mp (by dsimp [B]; omega)
  let r := B.max' hBn
  have hr : r∈B := max'_mem _ _
  let C := B.erase r
  have hc : C.card=B.card-1 := card_erase_of_mem hr
  have hCn : C.Nonempty := card_pos.mp (by dsimp [B] at hc; omega)
  let b := C.max' hCn
  have hbC : b∈C := max'_mem _ _
  have hb : b∈B := mem_of_mem_erase hbC
  have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
  have hpen : ∀ z∈B, b<z → z=r := by
    intro z hz hzb
    by_contra hne
    exact Nat.not_lt_of_ge (le_max' C z (mem_erase.mpr ⟨hne,hz⟩)) hzb
  have hpow := lowMissing_pow_bound hd C (fun _ hx => mem_of_mem_erase hx)
    (x := b) (fun _ hx => le_max' _ _ hx)
  have hexp : C.card+1=B.card := by
    have hmB : 5≤B.card := hm
    omega
  rw [hexp] at hpow
  have hbig : 6*B.card+2 ≤ 2^B.card := pow_two_large hm
  exact local_large_penultimate hd h0 hl hn hb hr hbr hpen (by change 6*B.card ≤ b; omega)

end OMA.FL

-- ===== B3_LocalGapThree.lean =====
namespace OMA.FL
open Finset

theorem high_missing_gap_three_even {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+5 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+3 ∉ R A) : c%2=0 := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hs := missing_succ_mem hd hb hb0 (by omega)
  by_contra hco
  have hcc := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
  have hcc' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
  have ht : c-b+2 ∉ A := by
    intro h
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b+2,h,by omega,by omega⟩)
  have hcut : middle A b (c+3) =
      middle A b c ∪ (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    ext x
    simp only [middle,mem_filter,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hxb,hxc⟩
      have hne : x ≠ c-b+2 := fun e => ht (e ▸ hx)
      by_cases h : x+b<c
      · exact Or.inl ⟨hx,hxb,h⟩
      · exact Or.inr ⟨by omega,hx⟩
    · rintro (⟨hx,hxb,hxc⟩ | ⟨hx | hx, hm⟩)
      · exact ⟨hx,hxb,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
  have hdis : Disjoint (middle A b c) (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,hxc⟩ := mem_filter.mp hx
    simp only [mem_filter,mem_insert,mem_singleton] at hy
    omega
  rw [hcut,card_union_of_disjoint hdis,hcc] at hcc'
  have hcrit : (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)).card = 2 := by
    omega
  have heq : ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) = {c-b,c-b+1} := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_pair (by omega),hcrit]
  have hx : c-b ∈ A := (mem_filter.mp (show c-b ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hy : c-b+1 ∈ A := (mem_filter.mp (show c-b+1 ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hn2 : b+2 ∉ A := by
    intro hz
    exact hc' (mem_R.mpr ⟨b+2,hz,c-b+1,hy,by omega,by omega⟩)
  by_cases he : c=2*b+3
  · have hre : r=2*b+2 := by omega
    have hbn : b ∉ A := fun h => hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hp := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hrb : r-b=b+2 := by omega
    rw [hrb] at hp
    exact hn2 (hp.resolve_left hbn)
  · have hn3 : b+3 ∉ A := by
      intro hz
      exact hc' (mem_R.mpr ⟨b+3,hz,c-b,hx,by omega,by omega⟩)
    have hcount := hd (b/2+2) (by omega) (by omega)
    have hsub : A.filter (· < 2*(b/2+2)) ⊆ insert (b+1) (A.filter (· ≤ b)) := by
      intro x hx
      obtain ⟨hxm,hxl⟩ := mem_filter.mp hx
      have hne₂ : x ≠ b+2 := fun e => hn2 (e ▸ hxm)
      have hne₃ : x ≠ b+3 := fun e => hn3 (e ▸ hxm)
      by_cases h : x = b+1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hxm,by omega⟩)
    have hbcard := missing_card_eq hd hb hb0 (by omega)
    have htotal := (card_le_card hsub).trans (card_insert_le _ _)
    omega

end OMA.FL

-- ===== B3_LocalPackingParity.lean =====
namespace OMA.FL
open Finset

theorem alternating_span (B : Finset ℕ) {b : ℕ}
    (hB : B.Nonempty) (hr : ∀ x ∈ B, 0 < x ∧ x ≤ b)
    (hgap : ∀ x ∈ B, ∀ y ∈ B, x<y → x+3≤y)
    (hpar : ∀ x ∈ B, x+3∈B → x%2=0) :
    7*((B.card-1)/2)+4*((B.card-1)%2)+1≤b := by
  induction B using Finset.strongInductionOn generalizing b
  rename_i B ih
  let z := B.max' hB
  have hz : z∈B := max'_mem _ _
  have hzrange : 0<z ∧ z≤b := hr z hz
  let C := B.erase z
  have hcc : C.card=B.card-1 := card_erase_of_mem hz
  by_cases hC : C.Nonempty
  · let y := C.max' hC
    have hy : y∈C := max'_mem _ _
    have hya : y∈B := mem_of_mem_erase hy
    have hyz : y<z := lt_of_le_of_ne (le_max' _ _ hya) (ne_of_mem_erase hy)
    have hyr := hr y hya
    have hgap₁ := hgap y hya z hz hyz
    let D := C.erase y
    have hdd : D.card=C.card-1 := card_erase_of_mem hy
    by_cases hD : D.Nonempty
    · let x := D.max' hD
      have hx : x∈D := max'_mem _ _
      have hxC := mem_of_mem_erase hx
      have hxB := mem_of_mem_erase hxC
      have hxy : x<y := lt_of_le_of_ne (le_max' _ _ hxC) (ne_of_mem_erase hx)
      have hgap₂ := hgap x hxB y hya hxy
      have hspan : x+7≤z := by
        by_contra! h
        have h₁ : y=x+3 := by omega
        have h₂ : z=y+3 := by omega
        have hp₁ := hpar x hxB (h₁ ▸ hya)
        have hp₂ := hpar y hya (h₂ ▸ hz)
        omega
      have hsub : D ⊂ B := Finset.ssubset_of_subset_of_ssubset (erase_subset y C) (erase_ssubset hz)
      have hm : ∀ a∈D, a∈B := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
      have hi := ih D hsub (b:=x) hD
        (fun a ha => ⟨(hr a (hm a ha)).1,le_max' _ _ ha⟩)
        (fun u hu v hv h => hgap u (hm u hu) v (hm v hv) h)
        (fun u hu hv => hpar u (hm u hu) (hm _ hv))
      have hDpos := card_pos.mpr hD
      omega
    · have he : D=∅ := not_nonempty_iff_eq_empty.mp hD
      rw [he,card_empty] at hdd
      have hp := card_pos.mpr hC
      have hc₂ : B.card=2 := by omega
      have hz₅ : 5≤z := by
        by_contra! h
        have hy₁ : y=1 := by omega
        have hz₄ : z=y+3 := by omega
        have hv := hpar y hya (hz₄ ▸ hz)
        omega
      rw [hc₂]
      omega
  · have he : C=∅ := not_nonempty_iff_eq_empty.mp hC
    rw [he,card_empty] at hcc
    have hp := card_pos.mpr hB
    have hc₁ : B.card=1 := by omega
    rw [hc₁]
    omega

theorem low_missing_offsets_gap {A : Finset ℕ} {b r : ℕ}
    (hd : DensePrefix A) (h0 : 0∈A)
    (hb : b∈lowMissing A) (hr : r∈lowMissing A) (hbr : b<r)
    (hnoc : ∀ x∈missingOffsets A b, x+1∉missingOffsets A b) :
    (∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y) ∧
    (∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0) := by
  obtain ⟨hb₀,_,hbn⟩ := lowMissing_facts hb
  obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
  constructor
  · intro x hx y hy hxy
    by_contra! h
    have he : y=x+1 ∨ y=x+2 := by omega
    rcases he with rfl | rfl
    · exact hnoc x hx hy
    · obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
      obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
      exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrt
        (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
          rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
  · intro x hx hy
    obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
    obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
    have he := high_missing_gap_three_even hd h0 hbn hrn hb₀ hbr hrt
      (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
        rwa [show 2*A.card-2+x+3=2*A.card-2+(x+3) by omega])
    omega

theorem offset_complement_card {A : Finset ℕ} {b : ℕ} :
    (highOffsets A b).card + (missingOffsets A b).card = b := by
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2*A.card-2+d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card+(missingOffsets A b).card=b+1-1 at h
  omega

end OMA.FL

-- ===== B3_LocalMain.lean =====
namespace OMA.FL
open Finset

theorem offsets_at_most_two_at_eight {C : Finset ℕ}
    (hr : ∀ x∈C, 0<x ∧ x≤8)
    (hg : ∀ x∈C, ∀ y∈C, x<y → x+3≤y)
    (hp : ∀ x∈C, x+3∈C → x%2=0) : C.card≤2 := by
  by_contra! h
  have hn : C.Nonempty := card_pos.mp (by omega)
  let z := C.max' hn
  have hz : z∈C := max'_mem _ _
  let D := C.erase z
  have hd : D.card=C.card-1 := card_erase_of_mem hz
  have hDn : D.Nonempty := card_pos.mp (by omega)
  let y := D.max' hDn
  have hy : y∈D := max'_mem _ _
  have hyC := mem_of_mem_erase hy
  let E := D.erase y
  have he : E.card=D.card-1 := card_erase_of_mem hy
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<E.card by omega)
  have hxD := mem_of_mem_erase hx
  have hxC := mem_of_mem_erase hxD
  have hxy : x<y := lt_of_le_of_ne (le_max' _ _ hxD) (ne_of_mem_erase hx)
  have hyz : y<z := lt_of_le_of_ne (le_max' _ _ hyC) (ne_of_mem_erase hy)
  have hgap₁ := hg x hxC y hyC hxy
  have hgap₂ := hg y hyC z hz hyz
  have hx₁ := (hr x hxC).1
  have hz₈ := (hr z hz).2
  by_cases hyform : y=x+3
  · have h0 := hp x hxC (hyform ▸ hyC)
    by_cases hzform : z=y+3
    · have h1 := hp y hyC (hzform ▸ hz)
      omega
    · omega
  · have hzform : z=y+3 := by omega
    have h1 := hp y hyC (hzform ▸ hz)
    omega

theorem highOffsets_for_three_or_four {P : Finset ℕ} {b : ℕ} {m : ℕ}
    (hbe : b%2=0)
    (hm : (m=3 ∧ 8≤b) ∨ (m=4 ∧ 14≤b))
    (hgap : ∀ x∈missingOffsets P b, ∀ y∈missingOffsets P b, x<y → x+3≤y)
    (hpar : ∀ x∈missingOffsets P b, x+3∈missingOffsets P b → x%2=0) :
    b/2+m-1 ≤ (highOffsets P b).card := by
  have H := offset_complement_card (A := P) (b := b)
  have hthree := highOffsets_lower_three hgap
  by_cases he : (missingOffsets P b).Nonempty
  · have hh := alternating_span (missingOffsets P b) he
      (fun _ hx => ⟨(missingOffsets_facts hx).1,(missingOffsets_facts hx).2.1⟩) hgap hpar
    rcases hm with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · by_cases h₈ : b=8
      · subst b
        have hsmall := offsets_at_most_two_at_eight
          (fun _ hx => ⟨(missingOffsets_facts hx).1,(missingOffsets_facts hx).2.1⟩) hgap hpar
        omega
      · omega
    · omega
  · have he0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    omega

def LocalSix : Prop :=
  ∀ (P : Finset ℕ) (r : ℕ), 8≤P.card → DensePrefix P → 0∈P →
    (∀ x∈P, x<2*P.card-2) → 6<r → lowMissing P={2,6,r} →
    5≤(highOffsets P 6).card

theorem dense_prefix_upper {P : Finset ℕ} (hd : DensePrefix P) (hP : 2≤P.card) :
    ∀ x∈P, x<2*P.card-2 := by
  have hc := hd (P.card-1) (by omega) (by omega)
  have he : P.filter (· < 2*(P.card-1))=P :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro x hx
  have hh : x < 2*(P.card-1) := (mem_filter.mp (show x∈P.filter (· < 2*(P.card-1)) by rwa [he])).2
  omega

theorem local_three_or_four (six : LocalSix) {P : Finset ℕ} {l : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hm : (lowMissing P).card=3 ∨ (lowMissing P).card=4) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  let B := lowMissing P
  have hmB : B.card=3 ∨ B.card=4 := hm
  have hBn : B.Nonempty := card_pos.mp (by omega)
  let r := B.max' hBn
  have hr : r∈B := max'_mem _ _
  let C := B.erase r
  have hc : C.card=B.card-1 := card_erase_of_mem hr
  have hCn : C.Nonempty := card_pos.mp (by omega)
  let b := C.max' hCn
  have hbC : b∈C := max'_mem _ _
  have hb : b∈B := mem_of_mem_erase hbC
  have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
  have hpen : ∀ z∈B, b<z → z=r := by
    intro z hz hz'
    by_contra h
    exact Nat.not_lt_of_ge (le_max' C z (mem_erase.mpr ⟨h,hz⟩)) hz'
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  have hbe := missing_even hd hbn hbt
  have hpow := lowMissing_pow_bound hd C (fun _ hx => mem_of_mem_erase hx)
    (x := b) (fun _ hx => le_max' _ _ hx)
  have hexp : C.card+1=B.card := by omega
  rw [hexp] at hpow
  have hb₆ : 6≤b := by
    rcases hmB with hmB | hmB <;> rw [hmB] at hpow <;> norm_num at hpow <;> omega
  have hb₁₄ : B.card=4 → 14≤b := by
    intro h
    rw [h] at hpow
    norm_num at hpow
    omega
  by_cases hcon : ∃ x∈missingOffsets P b, x+1∈missingOffsets P b
  · obtain ⟨x,hx,hx'⟩ := hcon
    exact local_gap_one_strict hd h0 hl hn hb hr hbr hpen hx hx'
  have hcon' : ∀ x∈missingOffsets P b, x+1∉missingOffsets P b :=
    fun x hx hx' => hcon ⟨x,hx,hx'⟩
  obtain ⟨hgap,hpar⟩ := low_missing_offsets_gap hd h0 hb hr hbr hcon'
  have hhit : ∃ e, 2*P.card-2+b<e ∧ e≤2*P.card+b ∧ e∈R P := by
    by_cases h₁ : 2*P.card-1+b∈R P
    · exact ⟨_,by omega,by omega,h₁⟩
    by_cases h₂ : 2*P.card+b∈R P
    · exact ⟨_,by omega,by omega,h₂⟩
    have hh := endpoint_both_strict hd h0 hl hn (dense_prefix_upper hd (by omega)) hb hr
      hbr hpen h₁ h₂
    have hh' : B.card=2 := hh.1
    omega
  obtain ⟨e,he₁,he₂,he⟩ := hhit
  have hD : b/2+B.card-1≤(highOffsets P b).card := by
    by_cases hb6 : b=6
    · have hm3 : B.card=3 := by omega
      let D := C.erase b
      have hDc : D.card=1 := by
        change (C.erase b).card=1
        rw [card_erase_of_mem hbC,hc,hm3]
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<D.card by omega)
      have haC : a∈C := mem_of_mem_erase ha
      have haB : a∈B := mem_of_mem_erase haC
      have hab : a<b := lt_of_le_of_ne (le_max' _ _ haC) (ne_of_mem_erase ha)
      obtain ⟨ha₀,hat,han⟩ := lowMissing_facts haB
      have hpa := missing_even hd han hat
      have hsize := missing_gap hd han hbn ha₀ hab hbt
      have heq : a=2 := by omega
      have hbEq : B={2,6,r} := by
        symm
        apply eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with h | h | h
          · exact h ▸ heq ▸ haB
          · exact h ▸ hb6 ▸ hb
          · exact h ▸ hr
        · rw [hm3,card_insert_of_notMem,card_pair (by omega)]
          simp only [mem_insert,mem_singleton,not_or]
          omega
      have hP : 8≤P.card := by
        obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
        have hgap₀ := missing_gap hd hbn hrn hb₀ hbr hrt
        omega
      have hh := six P r hP hd h0 (dense_prefix_upper hd (by omega)) (by omega) hbEq
      rwa [hb6,hm3]
    · exact highOffsets_for_three_or_four hbe (by
        rcases hmB with h | h
        · exact Or.inl ⟨h,by omega⟩
        · exact Or.inr ⟨h,hb₁₄ h⟩) hgap hpar
  have hcount := local_count_high hd hbn hb₀ hbt hl hn
    (E := {e}) (by simpa using he) (by simpa using he₁) (by simpa using he₂)
  rw [card_singleton] at hcount
  have hpart : (lowSums P).card+B.card=2*P.card-2 := lowSums_card_add_missing P
  rw [card_insert_of_notMem hn]
  omega

end OMA.FL

-- ===== B3_LocalSixCert.lean =====
namespace OMA.FL
open Finset

theorem high_pair_bounds_last {P : Finset ℕ} {b r x y : ℕ}
    (hd : DensePrefix P) (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hx : x∈missingOffsets P b) (hy : y∈missingOffsets P b) (hxy : x<y) :
    r≤2*b+2*(y-x) := by
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  have hre := missing_even hd hrn hrt
  let c := 2*P.card-2+x
  let d := y-x
  let t := r/2
  have ht : r=2*t := by dsimp [t]; omega
  have hc : c=2*P.card-2+x := rfl
  have hd' : x+d=y := by dsimp [d]; omega
  have hcn : c∉R P := hxn
  have hcn' : c+d∉R P := by rwa [hc,Nat.add_assoc,hd']
  by_contra! h
  have htP : t∈P := missing_half_mem hd hrn hr₀ hrt
  have hf : t-d∈P := by
    have hi := missing_middle_step (x := t-d) hd hbn hcn hcn' hb₀ hbt
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have he : t-d+d=t := by omega
    rw [he] at hi
    exact hi.mpr htP
  have hf' : t+d∈P := by
    by_cases hmid : 2*t+d=c
    · have hh := missing_middle_pair_hit (x := t+d) hd hbn hcn' hb₀ hbt
        (by omega) (by omega) (by omega) (by omega)
      have he : c+d-(t+d)=t+d := by omega
      rw [he] at hh
      exact hh.elim id id
    · exact (missing_middle_step (x := t) hd hbn hcn hcn' hb₀ hbt
        (by omega) (by omega) (by omega) (by omega) (by omega) hmid).mp htP
  exact hrn (mem_R.mpr ⟨t-d,hf,t+d,hf',by dsimp [d] at *; omega,by omega⟩)

def sixPrefix (r : ℕ) (W : Finset ℕ) (next : Bool) : Finset ℕ :=
  let D := ({0,1,3,4} : Finset ℕ) ∪ W
  insert (r/2) (D ∪ ((range (r/2)).filter (· ∉ D)).image (r-·)) ∪
    if next then {r+1} else ∅

def sixProfile (r n x y : ℕ) (W : Finset ℕ) : Prop :=
  let S := sixPrefix r W (decide (r<2*n-2))
  let c := 2*n-2+x
  let e := 2*n-2+y
  let d := y-x
  7∈S ∧
  (∀ j∈Icc 1 (r/2), j+1≤(S.filter (· < 2*j)).card) ∧
  (∀ z∈S, z<2*n-2) ∧
  (∀ z∈Ico 1 r, z≠2 → z≠6 → z∈R S) ∧
  c∉R S ∧ e∉R S ∧
  (∀ a∈Icc 7 (r+1), a+d≤r+1 → a+6<c → 2*a≠c → 2*a+d≠c →
    (a∈S ↔ a+d∈S)) ∧
  (∀ t∈Icc 7 (r+1), 7≤c-t → c-t≤r+1 → t+6<c → (t∈S ∨ c-t∈S)) ∧
  (∀ t∈Icc 7 (r+1), 7≤e-t → e-t≤r+1 → t+6<e → (t∈S ∨ e-t∈S))

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 2000000 in
instance (r n x y : ℕ) (W : Finset ℕ) : Decidable (sixProfile r n x y W) := by
  dsimp only [sixProfile]
  infer_instance

def sixTable (x y : ℕ) : Prop :=
  ∀ r∈Icc 14 (12+2*(y-x)), r%2=0 →
    ∀ n∈Icc 8 (r+2), r+2≤2*n →
    ∀ W∈(Icc 7 (r/2-1)).powerset,
      sixProfile r n x y W → (r=18 ∧ n=12 ∧ x=2 ∧ y=5 ∧ W={7})

instance (x y : ℕ) : Decidable (sixTable x y) := by
  unfold sixTable
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable15 : sixTable 1 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable16 : sixTable 1 6 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable25 : sixTable 2 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sixTable26 : sixTable 2 6 := by decide +kernel

end OMA.FL

-- ===== B3_LocalSix.lean =====
namespace OMA.FL
open Finset

theorem sixPrefix_actual {P : Finset ℕ} {r : ℕ} (hd : DensePrefix P) (h0 : 0∈P)
    (hmax : ∀ x∈P, x<2*P.card-2) (hrn : r∉R P) (hrb : 14≤r)
    (hrt : r+2≤2*P.card) (hre : r%2=0)
    (hsmall : ∀ x≤6, x∈P ↔ x∈({0,1,3,4} : Finset ℕ)) :
    let W := P.filter (fun x => 7≤x ∧ x<r/2)
    sixPrefix r W (decide (r<2*P.card-2)) = P.filter (·≤r+1) := by
  dsimp only
  let W := P.filter (fun x => 7≤x ∧ x<r/2)
  let D := ({0,1,3,4} : Finset ℕ) ∪ W
  change insert (r/2) (D ∪ ((range (r/2)).filter (·∉D)).image (r-·)) ∪
    (if decide (r<2*P.card-2) then {r+1} else ∅) = _
  have hD : ∀ x, x∈D ↔ x∈P ∧ x<r/2 := by
    intro x
    dsimp [D,W]
    simp only [mem_union,mem_filter,mem_insert,mem_singleton]
    by_cases hx : x≤6
    · have hsmall' := hsmall x hx
      simp only [mem_insert,mem_singleton] at hsmall'
      constructor
      · rintro (h | ⟨h,hdl,hdh⟩)
        · exact ⟨hsmall'.mpr h,by omega⟩
        · omega
      · rintro ⟨hP,_⟩
        exact Or.inl (hsmall'.mp hP)
    · constructor
      · rintro (h | ⟨hP,_,hx₀⟩)
        · omega
        · exact ⟨hP,hx₀⟩
      · rintro ⟨hP,hx₀⟩
        exact Or.inr ⟨hP,by omega,hx₀⟩
  have hcenter : r/2∈P := missing_half_mem hd hrn (by omega) hrt
  have hhigh : ∀ x, r/2<x → x≤r →
      (x∈((range (r/2)).filter (·∉D)).image (r-·) ↔ x∈P) := by
    intro x hx hxr
    have hf := missing_pair_iff hd hrn (by omega) hrt hxr (by omega)
    constructor
    · intro hh
      obtain ⟨y,hy,he⟩ := mem_image.mp hh
      obtain ⟨hyl,hyn⟩ := mem_filter.mp hy
      have hyl' := mem_range.mp hyl
      change r-y=x at he
      apply hf.mpr
      intro hm
      have he' : r-x=y := by omega
      exact hyn ((hD y).mpr ⟨he' ▸ hm,hyl'⟩)
    · intro hm
      refine mem_image.mpr ⟨r-x,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
      intro hy
      exact hf.mp hm ((hD _).mp hy).1
  have hIm : ∀ x∈((range (r/2)).filter (·∉D)).image (r-·), r/2<x ∧ x≤r := by
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have hy' := mem_range.mp (mem_filter.mp hy).1
    change r-y=x at he
    omega
  have hs : ∀ x, x ∈ (if decide (r<2*P.card-2) then {r+1} else ∅ : Finset ℕ) ↔
      x=r+1 ∧ x∈P := by
    intro x
    by_cases h : r<2*P.card-2
    · have hnext := missing_succ_mem hd hrn (by omega) (by omega)
      simp only [h,decide_true,if_true,mem_singleton]
      exact ⟨fun hx => ⟨hx,hx ▸ hnext⟩,And.left⟩
    · have hn : r+1∉P := fun hh => by have := hmax _ hh; omega
      simp [h]
      intro hx
      exact hx ▸ hn
  ext x
  simp only [mem_union,mem_insert,mem_filter,hs]
  constructor
  · rintro ((h | h | h) | ⟨h,hm⟩)
    · exact ⟨h ▸ hcenter,by omega⟩
    · have hh := (hD x).mp h
      exact ⟨hh.1,by omega⟩
    · have hb := hIm x h
      exact ⟨(hhigh x hb.1 hb.2).mp h,by omega⟩
    · exact ⟨hm,by omega⟩
  · rintro ⟨hx,hxr⟩
    by_cases h' : x=r+1
    · exact Or.inr ⟨h',hx⟩
    by_cases h : x<r/2
    · exact Or.inl (Or.inr (Or.inl ((hD x).mpr ⟨hx,h⟩)))
    by_cases he : x=r/2
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr (Or.inr ((hhigh x (by omega) (by omega)).mpr hx)))

theorem local_six_checked : LocalSix := by
  intro P r hN hd h0 hmax hbr hbshape
  have hb : 6∈lowMissing P := by simp [hbshape]
  have hr : r∈lowMissing P := by simp [hbshape]
  have h₂ : 2∈lowMissing P := by simp [hbshape]
  obtain ⟨_,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  obtain ⟨_,h₂t,h₂n⟩ := lowMissing_facts h₂
  have hr₁ : 14≤r := missing_gap hd hbn hrn (by decide) hbr hrt
  have hre := missing_even hd hrn hrt
  have h1 := missing_half_mem hd h₂n (by decide) h₂t
  have h3 := missing_half_mem hd hbn (by decide) hbt
  have h₂nP : 2∉P := fun h => h₂n (mem_R.mpr ⟨0,h0,2,h,by decide,by decide⟩)
  have h5nP : 5∉P := fun h => hbn (mem_R.mpr ⟨1,h1,5,h,by decide,by decide⟩)
  have h6nP : 6∉P := fun h => hbn (mem_R.mpr ⟨0,h0,6,h,by decide,by decide⟩)
  have h4 : 4∈P := (missing_pair_hit (x := 2) hd hbn (by decide) hbt (by decide)).resolve_left h₂nP
  have hsmall : ∀ z≤6, z∈P ↔ z∈({0,1,3,4} : Finset ℕ) := by
    intro z hz
    interval_cases z <;> simp [h0,h1,h3,h4,h₂nP,h5nP,h6nP]
  have hno : ∀ x∈missingOffsets P 6, x+1∉missingOffsets P 6 := by
    intro x hx hx'
    obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
    obtain ⟨hxl',hxt',hxn'⟩ := missingOffsets_facts hx'
    have hh := high_missing_gap_one_shape hd h0 hbn hrn (by decide) hbr hrt
      (c := 2*P.card-2+x) (by omega) (by omega) hxn (by
        rwa [show 2*P.card-2+x+1=2*P.card-2+(x+1) by omega])
    exact h₂nP ((hh.2.2.1 2 (by decide)).mpr (by decide))
  obtain ⟨hgap,hpar⟩ := low_missing_offsets_gap hd h0 hb hr hbr hno
  by_contra! hD
  have hc := offset_complement_card (A := P) (b := 6)
  have hcnt : 1<(missingOffsets P 6).card := by omega
  obtain ⟨a,ha,b,hb',hab⟩ := one_lt_card.mp hcnt
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x∈missingOffsets P 6, ∃ y∈missingOffsets P 6, x<y := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,ha,b,hb',h⟩
    · exact ⟨b,hb',a,ha,h⟩
  obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
  obtain ⟨hyl,hyt,hyn⟩ := missingOffsets_facts hy
  have hgap' := hgap x hx y hy hxy
  have hpar' : y=x+3 → x%2=0 := fun h => hpar x hx (h ▸ hy)
  have hpairs : (x=1 ∧ y=5) ∨ (x=1 ∧ y=6) ∨ (x=2 ∧ y=5) ∨ (x=2 ∧ y=6) := by omega
  have htable : sixTable x y := by
    rcases hpairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact sixTable15
    · exact sixTable16
    · exact sixTable25
    · exact sixTable26
  have hrhi := high_pair_bounds_last hd hb hr hbr hx hy hxy
  let n := min P.card (r+2)
  let W := P.filter (fun z => 7≤z ∧ z<r/2)
  let S := P.filter (·≤r+1)
  have hnlo : 8≤n := le_min hN (by omega)
  have hnhi : n≤r+2 := min_le_right _ _
  have hnt : r+2≤2*n := by
    dsimp [n]
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] <;> omega
  have hW : W∈(Icc 7 (r/2-1)).powerset := by
    apply mem_powerset.mpr
    intro z hz
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨hlo,by omega⟩
  have hnext : (r<2*n-2) ↔ r<2*P.card-2 := by
    dsimp [n]
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] <;> omega
  have hnext' : decide (r<2*n-2)=decide (r<2*P.card-2) := by simp [hnext]
  have hS : sixPrefix r W (decide (r<2*n-2)) = S := by
    rw [hnext']
    exact sixPrefix_actual hd h0 hmax hrn hr₁ hrt hre hsmall
  have hsub : S⊆P := filter_subset _ _
  have hSwide : ∀ z∈P, z≤r+1 → z∈S := fun _ hz hzr => mem_filter.mpr ⟨hz,hzr⟩
  have hSlim : ∀ z∈S, z≤r+1 := fun _ hz => (mem_filter.mp hz).2
  have hprofile : sixProfile r n x y W := by
    unfold sixProfile
    rw [hS]
    refine ⟨hSwide _ (missing_succ_mem hd hbn (by decide) (by omega)) (by omega),?_,?_,
      ?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hh := hd j hj₁ (by omega)
      have hf : P.filter (·<2*j)=S.filter (·<2*j) := by
        dsimp [S]
        ext z
        simp only [mem_filter]
        constructor
        · rintro ⟨hz₁,hz₂⟩
          exact ⟨⟨hz₁,by omega⟩,hz₂⟩
        · rintro ⟨⟨hz₁,_⟩,hz₂⟩
          exact ⟨hz₁,hz₂⟩
      rwa [← hf]
    · intro z hz
      have hzP := hmax z (hsub hz)
      have hz' := hSlim z hz
      dsimp [n]
      rcases le_total P.card (r+2) with h | h <;>
        simp [min_eq_left,min_eq_right,h] <;> omega
    · intro z hz hne₂ hne₆
      have he : z∈R P := by
        by_contra hn
        have hz' := mem_Ico.mp hz
        have hm : z∈lowMissing P := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz'.1,by omega⟩,hn⟩
        simp [hbshape] at hm
        omega
      obtain ⟨a,ha,b,hb,hne,heq⟩ := mem_R.mp he
      have hz' := (mem_Ico.mp hz).2
      exact mem_R.mpr ⟨a,hSwide _ ha (by omega),b,hSwide _ hb (by omega),hne,heq⟩
    · intro h
      rcases le_total P.card (r+2) with hle | hle
      · exact hxn (R_mono hsub (by simpa [n,min_eq_left hle] using h))
      · obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_R.mp h
        have ha' := hSlim a ha
        have hb' := hSlim b hb
        simp [n,min_eq_right hle] at hs
        omega
    · intro h
      rcases le_total P.card (r+2) with hle | hle
      · exact hyn (R_mono hsub (by simpa [n,min_eq_left hle] using h))
      · obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_R.mp h
        have ha' := hSlim a ha
        have hb' := hSlim b hb
        simp [n,min_eq_right hle] at hs
        omega
    · intro a ha had hac hne hne'
      obtain ⟨hal,hau⟩ := mem_Icc.mp ha
      have hcond : a+6<2*P.card-2+x ∧ 2*a≠2*P.card-2+x ∧
          2*a+(y-x)≠2*P.card-2+x := by
        rcases le_total P.card (r+2) with hle | hle
        · simp [n,min_eq_left hle] at hac hne hne'
          exact ⟨hac,hne,hne'⟩
        · omega
      have hyeq : 2*P.card-2+x+(y-x)=2*P.card-2+y := by omega
      have h' := missing_middle_step (x := a) (d := y-x) hd hbn hxn
        (hyeq.symm ▸ hyn) (by decide) hbt (by omega) (by omega) (by omega)
        hcond.1 hcond.2.1 hcond.2.2
      exact ⟨fun hh => hSwide _ (h'.mp (hsub hh)) had,
        fun hh => hSwide _ (h'.mpr (hsub hh)) hau⟩
    · intro z hz hzlo hzhi hzsum
      obtain ⟨hz₀,hz₁⟩ := mem_Icc.mp hz
      rcases le_total P.card (r+2) with hle | hle
      · simp [n,min_eq_left hle] at hzlo hzhi hzsum ⊢
        have h := missing_middle_pair_hit (x := z) hd hbn hxn (by decide) hbt
          (by omega) (by omega) (by omega) hzsum
        exact h.imp (fun h => hSwide _ h hz₁) (fun h => hSwide _ h (by omega))
      · exfalso
        simp [n,min_eq_right hle] at hzhi
        omega
    · intro z hz hzlo hzhi hzsum
      obtain ⟨hz₀,hz₁⟩ := mem_Icc.mp hz
      rcases le_total P.card (r+2) with hle | hle
      · simp [n,min_eq_left hle] at hzlo hzhi hzsum ⊢
        have h := missing_middle_pair_hit (x := z) hd hbn hyn (by decide) hbt
          (by omega) (by omega) (by omega) hzsum
        exact h.imp (fun h => hSwide _ h hz₁) (fun h => hSwide _ h (by omega))
      · exfalso
        simp [n,min_eq_right hle] at hzhi
        omega
  obtain ⟨hr18,hn12,hx2,hy5,hW7⟩ := htable r (mem_Icc.mpr ⟨hr₁,hrhi⟩) hre
    n (mem_Icc.mpr ⟨hnlo,hnhi⟩) hnt W hW hprofile
  have hNc : P.card=12 := by
    dsimp [n] at hn12
    rcases le_total P.card (r+2) with h | h <;> simp [min_eq_left,min_eq_right,h] at hn12 <;> omega
  have h20 : 20∉P := fun h => hxn (mem_R.mpr ⟨4,h4,20,h,by decide,by omega⟩)
  have h21 : 21∉P := fun h => hxn (mem_R.mpr ⟨3,h3,21,h,by decide,by omega⟩)
  have hPs : P⊆S := by
    intro a ha
    have hM := hmax a ha
    have h₁ : a≠20 := fun h => h20 (h ▸ ha)
    have h₂ : a≠21 := fun h => h21 (h ▸ ha)
    exact hSwide a ha (by omega)
  have hSc : S.card=11 := by
    rw [← hS,hr18,hn12,hW7]
    decide
  have hcard := card_le_card hPs
  omega

end OMA.FL

-- ===== B3_LocalTiny.lean =====
namespace OMA.FL
open Finset

theorem local_tiny_strict {P : Finset ℕ} {l : ℕ} (hP : 2≤P.card) (hP' : P.card≤4)
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P) :
    3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  by_cases hm : (lowMissing P).card≤1
  · exact local_at_most_one_strict hP hl hn hm
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1<(lowMissing P).card by omega)
  obtain ⟨b,hb,r,hr,hbr⟩ : ∃ b∈lowMissing P, ∃ r∈lowMissing P, b<r := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrt,hrn⟩ := lowMissing_facts hr
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrt
  have hbe := missing_even hd hbn hbt
  have hb₂ : b=2 := by omega
  have hr₆ : r=6 := by omega
  have hlow : (lowMissing P).card≤2 := by
    apply (card_le_card (t := ({2,6} : Finset ℕ)) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz₀,hzt,hzn⟩ := lowMissing_facts hz
    have hze := missing_even hd hzn hzt
    by_cases hz4 : z=4
    · have hug := missing_gap hd hzn hrn hz₀ (show z<r by omega) hrt
      omega
    · have hz' : z=2 ∨ z=6 := by omega
      simpa using hz'
  have h₂ : 2∉P := fun h => hbn (mem_R.mpr ⟨0,h0,2,h,by decide,by omega⟩)
  have h₃ : 3∈P := by
    have h := missing_half_mem hd hrn hr₀ hrt
    simpa [hr₆] using h
  have h₄ : 4∈P := by
    have hh := missing_pair_hit (x := 2) hd hrn hr₀ hrt (by omega)
    simpa [hr₆] using hh.resolve_left h₂
  have h₇ : 7∈R P := mem_R.mpr ⟨3,h₃,4,h₄,by decide,by decide⟩
  exact local_two_strict_of_extra hP hl hn hlow h₇ (by omega) (by omega)

end OMA.FL

-- ===== Descent.lean =====
/-!
Freiman–Lev, the factored descent of 2402 v3 §6 (lead). For a normalized `A` (max `l`,
second largest `< 2k − 4`) that is not locally dense, the last bad index `t` (`a_t ≥ 2t`) gives
`a_t = 2t`, `a_{t+1} = 2t + 1`, exactly `t` elements below `2t`, a further element in
`{2t+2, 2t+3}` unless `t = k − 3`, and a locally dense shifted suffix `(A ∩ [2t, ∞)) − 2t` of
size `k − t`. Everything is in counting form `f i = #(A ∩ [0, 2i))`.
-/

namespace OMA.FL
open Finset

end OMA.FL

-- ===== B3_T1Count.lean =====
namespace OMA.FL
open Finset

end OMA.FL

-- ===== B3_T1Split.lean =====
namespace OMA.FL
open Finset

end OMA.FL

-- ===== B3_T1Assembly.lean =====
namespace OMA.FL
open Finset

def DenseBound : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → LocallyDense A → 2 * A.card ≤ l + 2 →
    3 * A.card - 7 ≤ (R A).card

def DenseEquality : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → LocallyDense A → 2 * A.card ≤ l + 2 →
    (R A).card = 3 * A.card - 7 → localEqualityShape A

end OMA.FL

-- ===== B3_T2Engine.lean =====
namespace OMA.FL
open Finset

theorem local_dense_2024_from (six : LocalSix) (A : Finset ℕ) (l : ℕ) (hk : 3≤A.card)
    (h0 : 0∈A) (hl : l∈A) (hlarge : 2*A.card≤l+2) (hd : LocallyDense A) :
    3*A.card-7 ≤ (R A).card ∧ ((R A).card=3*A.card-7 → localEqualityShape A) := by
  let P := A.erase l
  have hp : P.card=A.card-1 := card_erase_of_mem hl
  have hdP : DensePrefix P := densePrefix_erase hl hlarge hd
  have h0P : 0∈P := mem_erase.mpr ⟨by omega,h0⟩
  have hn : l∉P := notMem_erase l A
  have hi : insert l P=A := insert_erase hl
  have hleft : 2*P.card≤l := by omega
  rw [← hi]
  let B := lowMissing P
  have strict (h : 3*(insert l P).card-6 ≤ (R (insert l P)).card) :
      3*(insert l P).card-7 ≤ (R (insert l P)).card ∧
        ((R (insert l P)).card=3*(insert l P).card-7 → localEqualityShape (insert l P)) := by
    have hk' : 3≤(insert l P).card := by rwa [hi]
    exact ⟨by omega,fun he => by omega⟩
  by_cases hsmall : P.card≤4
  · exact strict (local_tiny_strict (by omega) hsmall hdP h0P hleft hn)
  by_cases hlow : B.card≤1
  · exact strict (local_at_most_one_strict (by omega) hleft hn hlow)
  by_cases hm : B.card=2
  · have hBn : B.Nonempty := card_pos.mp (by omega)
    let r := B.max' hBn
    have hr : r∈B := max'_mem _ _
    let C := B.erase r
    have hc : C.card=B.card-1 := card_erase_of_mem hr
    obtain ⟨b,hbC⟩ := card_pos.mp (show 0<C.card by omega)
    have hb : b∈B := mem_of_mem_erase hbC
    have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbC)
    have hm' : (lowMissing P).card≤2 := hm.le
    exact ⟨local_at_most_two (by omega) hleft hn hm',
      local_equality_two_holes hdP h0P hn (by omega) hleft
        (dense_prefix_upper hdP (by omega)) hb hr hbr hm'⟩
  by_cases hmid : B.card=3 ∨ B.card=4
  · exact strict (local_three_or_four six hdP h0P hleft hn hmid)
  · exact strict (local_strict_five_holes hdP h0P hleft hn (show 5≤B.card by omega))

theorem T2_bound_from (six : LocalSix) : DenseBound := by
  intro A l hk h0 hl _ _ hd hl'
  exact (local_dense_2024_from six A l hk h0 hl hl' hd).1

theorem T2_equality_from (six : LocalSix) : DenseEquality := by
  intro A l hk h0 hl _ _ hd hl' he
  exact (local_dense_2024_from six A l hk h0 hl hl' hd).2 he

end OMA.FL

-- ===== B3_T2.lean =====
namespace OMA.FL

theorem T2_bound_proof : DenseBound :=
  T2_bound_from local_six_checked

theorem T2_equality_proof : DenseEquality :=
  T2_equality_from local_six_checked

end OMA.FL

-- ===== S2_F.lean =====
namespace OMA.FL.S2

theorem f : F := by
  intro A l hk hN hD
  obtain ⟨h0,hl,hmax,hg⟩ := hN
  have hloc := local_dense_of_LD (show Normal A l from ⟨h0,hl,hmax,hg⟩) hD
  refine ⟨T2_bound_proof A l hk h0 hl hmax hg hloc hD.2,?_⟩
  intro he
  have hh := (T2_equality_proof A l hk h0 hl hmax hg hloc hD.2 he).2
  simpa only [Nat.dvd_iff_mod_eq_zero] using hh

end OMA.FL.S2

end FBlock

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H2_R1.H1 :=
  ⟨FLTrial.Step.baseLe7, fun A l hk h0 hl hmax hg hd hsz =>
    OMA.FL.S2.f A l hk ⟨h0, hl, hmax, hg⟩ ⟨hd, hsz⟩⟩
