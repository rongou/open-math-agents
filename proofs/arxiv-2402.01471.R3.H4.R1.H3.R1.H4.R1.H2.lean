import OMAReductions.R_arxiv_2402_01471_R3_H4_R1_H3_R1_H4_R1
import Mathlib


namespace FreimanLevFastRup

abbrev q0 := Nat × Bool
abbrev q1 := List q0
abbrev q2 := q1 × List Nat

def q3 (xs : List Int) : q1 :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def q0.flip (l : q0) : q0 := (l.1, !l.2)

def q0.key (l : q0) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem q4 : Function.Injective q0.key := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [q0.key] at h ⊢ <;> omega

def q5 (v : Nat → Bool) (l : q0) : Prop := v l.1 = l.2

def q6 (v : Nat → Bool) (c : q1) : Prop := ∃ l ∈ c, q5 v l

def q7 (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.key = true → ¬ q5 v l

def q8 (b : Nat) (l : q0) : Nat := b ||| (1 <<< l.key)

theorem q9 {v : Nat → Bool} {b : Nat} {l : q0}
    (hb : q7 v b) (hl : ¬ q5 v l) : q7 v (q8 b l) := by
  intro m hm ht
  rw [q8, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.key = l.key := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.key ≤ m.key) = true := by grind
      have hh : Nat.testBit 1 (m.key-l.key) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (q4 he ▸ ht)

theorem q10 {v : Nat → Bool} {a b : Nat} (ha : q7 v a) (hb : q7 v b) : q7 v (a ||| b) := by
  intro m hm ht
  rw [Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact ha m hm ht
  · exact hb m hm ht

def q11 (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

theorem q12 (l : q0) : l.flip.key = q11 l.key := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [q0.flip, q0.key, q11]

def q13 (k : Nat) : q0 := (k / 2, k % 2 == 1)

theorem q14 (k : Nat) : (q13 k).key = k := by
  simp only [q13, q0.key]
  by_cases h : k % 2 = 1
  · simp [h]; omega
  · have h0 : k % 2 = 0 := by omega
    simp [h0]; omega

theorem q15 (l : q0) : q13 l.key = l := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [q13, q0.key]
  omega

def q16 (blocked : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | k :: ks, acc =>
    if blocked.testBit k then q16 blocked ks acc
    else if acc = 0 then q16 blocked ks (k + 2)
    else 1

theorem q17 {v : Nat → Bool} {l : q0} (h : q5 v l) : ¬ q5 v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [q5, q0.flip]

theorem q18 {v : Nat → Bool} {blocked : Nat} (hb : q7 v blocked)
    (ks : List Nat) (acc : Nat) {k : Nat} (hk : k ∈ ks) (ht : q5 v (q13 k)) :
    q16 blocked ks acc ≠ 0 ∧ (∀ u, q16 blocked ks acc = u + 2 → u = k ∨ acc = u + 2) := by
  have hnb : blocked.testBit k = false :=
    Bool.eq_false_iff.mpr fun h => hb (q13 k) (by rwa [q14]) ht
  induction ks generalizing acc with
  | nil => cases hk
  | cons x xs ih =>
    simp only [q16]
    rcases List.mem_cons.mp hk with rfl | hmem
    · rw [hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ha : acc = 0
      · rw [if_pos ha]
        have go : ∀ ys, q16 blocked ys (k + 2) ≠ 0 ∧ ∀ u, q16 blocked ys (k + 2) = u + 2 → u = k := by
          intro ys; induction ys with
          | nil => simp [q16]
          | cons y ys' ihy =>
            simp only [q16]
            split
            · exact ihy
            · simp
        exact ⟨(go xs).1, fun u hu => Or.inl ((go xs).2 u hu)⟩
      · rw [if_neg ha]; simp
    · split
      · exact ih acc hmem
      · by_cases ha : acc = 0
        · rw [if_pos ha]
          have hnone : ∀ ys, k ∈ ys → ∀ a, a ≠ 0 → q16 blocked ys a = 1 := by
            intro ys hky a ha0; induction ys with
            | nil => cases hky
            | cons y ys' ihy =>
              simp only [q16]
              rcases List.mem_cons.mp hky with rfl | hky'
              · rw [hnb]; simp [ha0]
              · split
                · exact ihy hky'
                · simp
          rw [hnone xs hmem (x + 2) (by omega)]
          simp
        · rw [if_neg ha]; simp

abbrev q19 := List Nat

def q20 (v : Nat → Bool) (c : q19) : Prop := ∃ k ∈ c, q5 v (q13 k)

theorem q21 {v : Nat → Bool} {c : q1} (h : q6 v c) :
    q20 v (c.map q0.key) := by
  obtain ⟨l, hl, ht⟩ := h
  exact ⟨l.key, List.mem_map.mpr ⟨l, hl, rfl⟩, by rwa [q15]⟩

def q22 : q19 := [1, 0]

theorem q23 (v : Nat → Bool) : q20 v q22 := by
  cases h : v 0 with
  | false => exact ⟨0, by decide, h⟩
  | true => exact ⟨1, by decide, h⟩

inductive Trie where
  | empty
  | node (c : q19) (t0 t1 t2 t3 : Trie)

def Trie.get : Trie → Nat → q19
  | .empty, _ => q22
  | .node c t0 t1 t2 t3, i =>
    if i = 0 then c
    else
      let j := i - 1
      match j % 4 with
      | 0 => t0.get (j / 4)
      | 1 => t1.get (j / 4)
      | 2 => t2.get (j / 4)
      | _ => t3.get (j / 4)

def Trie.put : Nat → Trie → Nat → q19 → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,t0,t1,t2,t3) := match db with
      | .empty => (q22,.empty,.empty,.empty,.empty)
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
  | .node c t0 t1 t2 t3 => q20 v c ∧ t0.Sound v ∧ t1.Sound v ∧ t2.Sound v ∧ t3.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    q20 v (db.get i) := by
  induction db generalizing i with
  | empty => exact q23 v
  | node c t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    obtain ⟨q155,h0,h1,h2,h3⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact q155
    · split
      · exact ih0 h0 _
      · exact ih1 h1 _
      · exact ih2 h2 _
      · exact ih3 h3 _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : q19) (q155 : q20 v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨q155,trivial,trivial,trivial,trivial⟩
    · split
      · exact ⟨q23 v,ih .empty trivial _,trivial,trivial,trivial⟩
      · exact ⟨q23 v,trivial,ih .empty trivial _,trivial,trivial⟩
      · exact ⟨q23 v,trivial,trivial,ih .empty trivial _,trivial⟩
      · exact ⟨q23 v,trivial,trivial,trivial,ih .empty trivial _⟩
    · exact ⟨q155,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
    · split
      · exact ⟨h.1,ih _ h.2.1 _,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,ih _ h.2.2.1 _,h.2.2.2.1,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,h.2.2.1,ih _ h.2.2.2.1 _,h.2.2.2.2⟩
      · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih _ h.2.2.2.2 _⟩

def q24 (db : Trie) (i : Nat) : List q19 → Trie
  | [] => db
  | c::cs => q24 (db.put 7 i c) (i+1) cs

theorem q25 (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List q19)
    (hd : db.Sound v) (q155 : ∀ c ∈ cs, q20 v c) :
    (q24 db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (q155 c (by simp)))
      (fun d hd => q155 d (by simp [hd]))

def q26 (b k : Nat) : Nat := b ||| (1 <<< k)

theorem q27 {v : Nat → Bool} {b k : Nat} (hb : q7 v b) (hk : ¬ q5 v (q13 k)) :
    q7 v (q26 b k) := by
  have heq : q26 b k = q8 b (q13 k) := by simp [q26, q8, q14]
  rw [heq]; exact q9 hb hk

def q28 (c : q19) : Nat := c.foldl q26 0

theorem q29 (v : Nat → Bool) (c : q19) (b : Nat) (hb : q7 v b)
    (q155 : ∀ k ∈ c, ¬ q5 v (q13 k)) : q7 v (c.foldl q26 b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons k c ih =>
    exact ih _ (q27 hb (q155 k (by simp))) (fun x hx => q155 x (by simp [hx]))

def q30 (db : Trie) (blocked : Nat) : List Nat → Bool
  | [] => false
  | h :: rest =>
    match q16 blocked (db.get h) 0 with
    | 0 => true
    | 1 => false
    | u + 2 => q30 db (q26 blocked (q11 u)) rest

theorem q31 (v : Nat → Bool) (db : Trie) (hd : db.Sound v) (hints : List Nat) (blocked : Nat)
    (hb : q7 v blocked) (h : q30 db blocked hints = true) : False := by
  induction hints generalizing blocked with
  | nil => simp [q30] at h
  | cons idx rest ih =>
    obtain ⟨k, hk, ht⟩ := db.get_sound v hd idx
    obtain ⟨hne, hunit⟩ := q18 hb (db.get idx) 0 hk ht
    simp only [q30] at h
    cases he : q16 blocked (db.get idx) 0 with
    | zero => exact hne he
    | succ n =>
      cases n with
      | zero => rw [he] at h; simp at h
      | succ u =>
        rw [he] at h
        have huk : u = k := (hunit u he).resolve_right (by omega)
        have hfl : ¬ q5 v (q13 (q11 u)) := by
          have : q13 (q11 u) = (q13 u).flip := by
            rw [← q14 u, ← q12, q15, q14]
          rw [this, huk]; exact q17 ht
        exact ih (q26 blocked (q11 u)) (q27 hb hfl) h

def q32 : Nat → Nat → q19 × Nat
  | 0, n => ([], n)
  | q133+1, n =>
    let k := n % 512
    if k == 0 then ([], n / 512)
    else let q132 := q32 q133 (n / 512); (k :: q132.1, q132.2)

def q33 : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | q133+1, n => (n % 2048) :: q33 q133 (n / 2048)

def q34 (n : Nat) : q19 × List Nat :=
  let (c, m) := q32 20 n
  (c, q33 68 m)

def q35 (u : Nat) (db : Trie) (i : Nat) : List Nat → Bool
  | [] => false
  | s :: rest =>
    let (c, hints) := q34 s
    if q30 db (u ||| q28 c) hints then
      if c.isEmpty then true else q35 u (db.put 7 i c) (i+1) rest
    else false

theorem q36 (v : Nat → Bool) (u : Nat) (hu : q7 v u) (db : Trie) (i : Nat)
    (steps : List Nat) (hd : db.Sound v) (h : q35 u db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [q35] at h
  | cons next rest ih =>
    simp only [q35] at h
    rcases hd_eq : q34 next with ⟨c, hints⟩
    rw [hd_eq] at h
    dsimp only at h
    split at h
    next q156 =>
      have q155 : q20 v c := by
        by_contra hn
        exact q31 v db hd hints (u ||| q28 c)
          (q10 hu (q29 v c 0 (fun l hl => by simp at hl) fun k hk ht => hn ⟨k, hk, ht⟩)) q156
      cases c with
      | nil => simp [q20] at q155
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_sound v _ hd _ _ q155) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev q37 (n : ℕ) := Fin n → ℤ

def q38 {n : ℕ} (q132 x : q37 n) : ℤ := ∑ i, q132 i * x i

def q39 {n : ℕ} (q128 : ℕ → q37 n) : List (ℕ × ℤ) → q37 n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * q128 i j + q39 q128 rest j

theorem q40 {n : ℕ} (q128 : ℕ → q37 n) (terms : List (ℕ × ℤ)) (x : q37 n)
    (ht : ∀ t ∈ terms, q38 (q128 t.1) x = 0) : q38 (q39 q128 terms) x = 0 := by
  induction terms with
  | nil => simp [q38, q39]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : q38 (q128 i) x = 0 := ht (i,c) (by simp)
    have htail : q38 (q39 q128 terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [q38,q39,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure Conflict where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def q41 {n : ℕ} (q128 : ℕ → q37 n) (core : List (ℕ × Bool)) (w : Conflict) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ q39 q128 w.terms j) ∧ ∃ j : Fin n, 0 < q39 q128 w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, q39 q128 w.terms j = w.scale * q128 w.target j

instance {n : ℕ} (q128 : ℕ → q37 n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (q41 q128 core w) := by unfold q41; infer_instance

theorem q42 {n : ℕ} (q128 : ℕ → q37 n) (core : List (ℕ × Bool)) (w : Conflict)
    (x : q37 n) (hx : ∀ j, 0 < x j) (h : q41 q128 core w)
    (q155 : ∀ l ∈ core, decide (q38 (q128 l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := q40 q128 w.terms x (fun t ht => by
    simpa using q155 (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < q38 (q39 q128 w.terms) x := by
      unfold q38
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,q154,he⟩ := hcert
    have hrow : q39 q128 w.terms = fun j => w.scale * q128 w.target j := funext he
    rw [hrow] at hz
    simp only [q38,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left q154
    have hn : q38 (q128 w.target) x ≠ 0 := by simpa using q155 (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def q43 {n : ℕ} (q128 : ℕ → q37 n) (limit : ℕ)
    (row : q1 × Conflict) : Prop :=
  q41 q128 row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (q128 : ℕ → q37 n) (limit : ℕ) (row : q1 × Conflict) :
    Decidable (q43 q128 limit row) := by unfold q43; infer_instance

def q44 {n : ℕ} (q128 : ℕ → q37 n) (limit : ℕ) (x : q37 n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (q38 (q128 i) x = 0) else external i

theorem q45 {n : ℕ} (q128 : ℕ → q37 n) (limit : ℕ) (x : q37 n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : q1 × Conflict)
    (hrow : q43 q128 limit row) :
    q6 (q44 q128 limit x external) (row.1.map q0.flip) := by
  classical
  by_contra hn
  refine q42 q128 row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ q5 (q44 q128 limit x external) (q0.flip l) := fun h =>
    hn ⟨q0.flip l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : q44 q128 limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [q5,q0.flip] using nh
  simpa [q44, hrow.2 l hl] using he
end FreimanLevCertified

/-!
Bridge from a normalized finset to explicit index pairs (for the Freiman–Lev base certificate).
Self-contained; the restricted sumset is the site's definition, copied verbatim.
Indices are natural numbers; `a` is strictly increasing on `[0, k)`.
-/

namespace OMA.FLBridge

open Finset

/-- The site's restricted sumset (same as `OMA.S_arxiv_2608_04760.q46`). -/
def q46 (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)

/-- Index pairs `i < j < k`. -/
def q47 (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)

/-- Sums over index pairs. -/
def q48 (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (q47 k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma q49 {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h

/-- (2) All pairs `i < j` cover the restricted sumset of the image. -/
theorem q50 : q46 ((range k).image a) = q48 a k := by
  ext s
  simp only [q46, q48, q47, Finset.product_eq_sprod, mem_image, mem_filter,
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
    exact absurd (q49 ha hi hj h) (ne_of_lt hij)

/-- (3) Equal sums of two different pairs force strict q51. -/
theorem q51 {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra q155
    push Not at q155
    rcases q155.lt_or_eq with q155 | q155
    · have := mono hj hy q155; omega
    · subst q155; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [q49 ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra q155
    push Not at q155
    rcases q155.lt_or_eq with q155 | q155
    · have := mono hy hj q155; omega
    · subst q155; omega

end

/-- The endpoint pairs `(0,j)` for `j = 1..k-1`, then `(i,k-1)` for `i = 1..k-2`. -/
def q52 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))

/-- Their sums, in list order. -/
def q53 (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (q52 k).map (fun p => a p.1 + a p.2)

lemma q54 (k : ℕ) (hk : 2 ≤ k) : (q52 k).length = 2 * k - 3 := by
  simp [q52]; omega

lemma q55 (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (q53 a k).length = 2 * k - 3 := by
  simp [q53, q54 k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- (1) The endpoint sums are strictly increasing along the list. -/
theorem q56 : (q53 a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [q53, q52, List.map_append, List.map_map]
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
  · intro s q154 t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at q154 ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := q154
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
theorem q57 : (q53 a k).Nodup :=
  (q56 ha).imp ne_of_lt

/-- Every endpoint pair is an index pair `i < j < k`. -/
lemma q58 (hk : 2 ≤ k) : ∀ p ∈ q52 k, p ∈ q47 k := by
  intro p hp
  simp only [q52, List.mem_append, List.mem_map, List.mem_range'] at hp
  simp only [q47, mem_filter, Finset.mem_product, mem_range]
  rcases hp with ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> simp <;> omega

/-- Consequence: the restricted sumset has at least `2k-3` elements. -/
theorem q59 (hk : 2 ≤ k) :
    2 * k - 3 ≤ (q46 ((range k).image a)).card := by
  rw [q50 ha]
  have hsub : (q53 a k).toFinset ⊆ q48 a k := by
    intro s q154
    rw [List.mem_toFinset] at q154
    simp only [q53, List.mem_map] at q154
    obtain ⟨p, hp, rfl⟩ := q154
    exact mem_image_of_mem _ (q58 ha hk p hp)
  calc 2 * k - 3 = (q53 a k).toFinset.card := by
        rw [List.toFinset_card_of_nodup (q57 ha), q55 a k hk]
    _ ≤ _ := card_le_card hsub

end

/-! ## Transport from the site's finset -/

/-- The sorted enumeration of a finset, as a function `ℕ → ℕ` (junk value 0 off range). -/
noncomputable def q60 (A : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma q61 (A : Finset ℕ) : StrictMonoOn (q60 A) (Set.Iio A.card) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [q60, hi, hj, dif_pos]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

lemma q62 (A : Finset ℕ) : (range A.card).image (q60 A) = A := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [q60, hi, dif_pos]
    exact A.orderEmbOfFin_mem rfl _
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [q60, hi]⟩

/-- Normalization: `0 ∈ A` makes the first entry `0`. -/
lemma q63 (A : Finset ℕ) (h0 : 0 ∈ A) (hk : 0 < A.card) : q60 A 0 = 0 := by
  simp only [q60, hk, dif_pos]
  have := A.orderEmbOfFin_zero rfl hk
  rw [show (⟨0, hk⟩ : Fin A.card) = ⟨0, hk⟩ from rfl] at *
  rw [this]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le A 0 h0)

/-- Normalization: `l ∈ A` with `A ⊆ [0,l]` makes the last entry `l`. -/
lemma q64 (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l)
    (hk : 0 < A.card) : q60 A (A.card - 1) = l := by
  have hlt : A.card - 1 < A.card := by omega
  simp only [q60, hlt, dif_pos]
  have := A.orderEmbOfFin_last rfl hk
  rw [this]
  exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' A l hl)

/-- The bridge: the site's restricted sumset of `A` is the pair-sum set of its sorted
enumeration, and its size is at least `2|A| - 3`. -/
theorem q65 (A : Finset ℕ) :
    q46 A = q48 (q60 A) A.card := by
  conv_lhs => rw [← q62 A]
  exact q50 (q61 A)

theorem q66 (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (q46 A).card := by
  have := q59 (q61 A) hk
  rwa [q62] at this

/-- gcd transport: the gcd of the sorted entries is the gcd of `A`. -/
lemma q67 (A : Finset ℕ) : ((range A.card).image (q60 A)).gcd id = A.gcd id := by
  rw [q62]

/-- Every sorted entry lies in `A`, hence in `[0, l]` when `A ⊆ [0, l]`. -/
lemma q68 (A : Finset ℕ) {i : ℕ} (hi : i < A.card) : q60 A i ∈ A := by
  simp only [q60, hi, dif_pos]
  exact A.orderEmbOfFin_mem rfl _

lemma q69 (A : Finset ℕ) (l : ℕ) (hle : ∀ x ∈ A, x ≤ l) {i : ℕ} (hi : i < A.card) :
    q60 A i ≤ l :=
  hle _ (q68 A hi)

/-! ## Ordered slots, q78 flags, novelty budget, q106 witnesses -/

/-- Interior pairs `(i,j)` with `1 ≤ i < j ≤ k-2`, in lexicographic order. -/
def q70 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))

/-- All slots: the endpoint pairs, then the interior pairs. -/
def q71 (k : ℕ) : List (ℕ × ℕ) := q52 k ++ q70 k

lemma q72 {k : ℕ} {p : ℕ × ℕ} :
    p ∈ q52 k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [q52, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma q73 {k : ℕ} {p : ℕ × ℕ} :
    p ∈ q70 k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [q70, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩

/-- The slots cover exactly the index pairs `i < j < k` (for `k ≥ 2`). -/
theorem q74 {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ q71 k ↔ p ∈ q47 k := by
  obtain ⟨x, y⟩ := p
  simp only [q71, List.mem_append, q72, q73, q47,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma q75 (k : ℕ) : (q52 k).Nodup := by
  rw [q52, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · intro p hp q hq
    simp only [List.mem_map, List.mem_range'_1] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := hq
    intro h; simp only [Prod.mk.injEq] at h; omega

lemma q76 (k : ℕ) : (q70 k).Nodup := by
  rw [q70, List.nodup_flatMap]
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

/-- The slots are pairwise distinct (so they are an exact enumeration of `q47 k`). -/
theorem q77 (k : ℕ) : (q71 k).Nodup := by
  rw [q71, List.nodup_append]
  refine ⟨q75 k, q76 k, ?_⟩
  intro p hp q hq hpq
  subst hpq
  rw [q72] at hp
  rw [q73] at hq
  omega

/-- Fresh flags: one per element of `rest`, true iff it is not among the earlier values. -/
def q78 (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: q78 (x :: prior) rest

theorem q79 (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (q78 prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [q78]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [q78, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [q78, h, Finset.card_insert_of_notMem hi]
      omega

lemma q80 (prior rest : List ℕ) : (q78 prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [q78, ih]

/-- A false flag at position `t` means the value already occurred earlier. -/
theorem q81 (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (q78 prior rest)[t]'(by rw [q80]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [q78, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [q78] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto

/-- Sums of the interior slots, and their q78 flags relative to all earlier slots. -/
def q82 (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (q70 k).map (fun p => a p.1 + a p.2)

def q83 (a : ℕ → ℕ) (k : ℕ) : List Bool := q78 (q53 a k) (q82 a k)

lemma q84 (a : ℕ → ℕ) (k : ℕ) :
    (q83 a k).length = (q70 k).length := by
  simp [q83, q80, q82]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

/-- Novelty budget: if `|R| < 3k-7` then at most `k-5` interior slots are q78. -/
theorem q85 (hk : 5 ≤ k)
    (hsmall : (q46 ((range k).image a)).card < 3 * k - 7) :
    (q83 a k).count true ≤ k - 5 := by
  have hsub : (q53 a k ++ q82 a k).toFinset ⊆
      q46 ((range k).image a) := by
    rw [q50 ha]
    intro s q154
    rw [List.mem_toFinset, List.mem_append] at q154
    have key : ∀ p ∈ q71 k, a p.1 + a p.2 ∈ q48 a k := fun p hp =>
      mem_image_of_mem _ ((q74 (by omega)).mp hp)
    rcases q154 with q154 | q154
    · simp only [q53, List.mem_map] at q154
      obtain ⟨p, hp, rfl⟩ := q154
      exact key p (List.mem_append_left _ hp)
    · simp only [q82, List.mem_map] at q154
      obtain ⟨p, hp, rfl⟩ := q154
      exact key p (List.mem_append_right _ hp)
  have q155 := card_le_card hsub
  rw [q79, List.toFinset_card_of_nodup (q57 ha),
    q55 a k (by omega)] at q155
  unfold q83
  omega

/-- A false flag exposes an earlier slot with the same sum, strictly q106 with the current one. -/
theorem q86 (t : ℕ) (ht : t < (q70 k).length)
    (hf : (q83 a k)[t]'(by rw [q84]; exact ht) = false) :
    ∃ q ∈ q52 k ++ (q70 k).take t,
      a q.1 + a q.2 = a (q70 k)[t].1 + a (q70 k)[t].2 ∧
      (((q70 k)[t].1 < q.1 ∧ q.2 < (q70 k)[t].2) ∨
       (q.1 < (q70 k)[t].1 ∧ (q70 k)[t].2 < q.2)) := by
  set P := q70 k with hP
  set p := P[t] with hp
  have htl : t < (q82 a k).length := by simpa [q82] using ht
  have hmem := q81 (q53 a k) (q82 a k) t htl hf
  have hval : (q82 a k)[t] = a p.1 + a p.2 := by simp [q82, hp, hP]
  rw [hval] at hmem
  -- locate an earlier slot q with the same sum
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ q52 k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [q53, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [q82, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := q73.mp hpP
  -- q is a genuine index pair distinct from p
  have hqslot : q ∈ q71 k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (q74 (k := k) (by omega)).mp hqslot
  simp only [q47, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := q72.mp h; omega
    · -- p = P[t] cannot occur in P.take t, by nodup
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (q76 k).getElem_inj_iff.mp hiq
      omega
  rcases q51 ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end

/-- Base case `k ≤ 4`: the elementary bound already gives `3k-7`. -/
theorem q87 (A : Finset ℕ) (hk : A.card ≤ 4) :
    3 * A.card - 7 ≤ (q46 A).card := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · omega
  · have := q66 A h; omega

/-! ## Pigeonhole on flags, and q90 coordinates -/

/-- The number of `true` entries equals the number of in-range positions holding `true`. -/
lemma q88 (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]

/-- (1) Pigeonhole: with at most `b` true flags, any `b+1` in-range positions contain a false one. -/
theorem q89 (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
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
  rw [← q88] at this
  omega

/-- (2) Gaps `G j = a (j+1) - a j`, taken in `ℤ`. -/
def q90 (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j

/-- With `a 0 = 0`, each entry is the sum of the gaps below it. -/
theorem q91 (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, q90 a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, q90]; ring

/-- Any linear form in the entries is the corresponding form in the gaps, with tail-sum
coefficients: `Σ_{i<k} c i * a i = Σ_{j<k} (Σ_{j<i<k} c i) * G j`. -/
theorem q92 (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * q90 a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      q91 a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring

/-- Gaps are positive below the top index. -/
lemma q93 {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < q90 a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold q90; omega

/-- A collision `a i + a j = a x + a y` (all indices below `k`) is a vanishing q90 row:
the tail sums of the coefficient vector `e_i + e_j - e_x - e_y` pair to zero with the gaps. -/
theorem q94 (a : ℕ → ℕ) (h0 : a 0 = 0) {k i j x y : ℕ}
    (hi : i < k) (hj : j < k) (hx : x < k) (hy : y < k) (hsum : a i + a j = a x + a y) :
    ∑ m ∈ range k, (∑ n ∈ Ico (m + 1) k,
      ((if n = i then 1 else 0) + (if n = j then 1 else 0) -
        (if n = x then 1 else 0) - (if n = y then 1 else 0) : ℤ)) * q90 a m = 0 := by
  rw [← q92 a h0]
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

abbrev q95 := List (ℕ × ℤ)

def q96 : q95 → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + q96 rest j

def q97 (a : ℕ → ℕ) : q95 → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + q97 a rest

def q98 (k : ℕ) (raw : q95) : q37 (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, q96 raw i

theorem q99 (a : ℕ → ℕ) (k : ℕ) (raw : q95)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, q96 raw i * (a i : ℤ)) = q97 a raw := by
  induction raw with
  | nil => simp [q96,q97]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [q96, q97, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem q100 (k : ℕ) (hk : 0 < k) (raw : q95) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    q38 (q98 k raw) (fun i => q90 a i) = q97 a raw := by
  rw [← q99 a k raw h, q92 a h0 (q96 raw) k]
  unfold q38 q98
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, q96 raw i) * q90 a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, q96 raw i) * q90 a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatch where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def q101 {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) (raw : q95) (m : AtomMatch) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, q98 k raw j = m.scale * q128 m.index j

instance {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) (raw : q95) (m : AtomMatch) :
    Decidable (q101 q128 limit raw m) := by unfold q101; infer_instance

theorem q102 {k : ℕ} (hk : 0 < k) (q128 : ℕ → q37 (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : q95)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatch) (hm : q101 q128 limit raw m) :
    q44 q128 limit (fun j => q90 a j) flags m.index = true ↔ q97 a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← q100 k hk raw a h0 hraw, show q98 k raw = _ by exact funext he]
  simp only [q44, if_pos hi, decide_eq_true_eq, q38, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def q103 (p q : ℕ × ℕ) : q95 := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def q104 (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (q83 a k)[i-(limit+1)]?.getD false

theorem q105 {k : ℕ} (a : ℕ → ℕ) (q128 : ℕ → q37 (k-1)) (limit t : ℕ)
    (ht : t < (q83 a k).length) :
    q44 q128 limit (fun j => q90 a j) (q104 a k limit) (limit+1+t) =
      (q83 a k)[t] := by
  simp [q44, q104, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def q106 (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (q106 p q) := by unfold q106; infer_instance

def q107 (k t : ℕ) : ℕ × ℕ := (q70 k)[t]?.getD (0,0)

def q108 {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) : Prop :=
  t < (q70 k).length ∧
    ∀ q ∈ q52 k ++ (q70 k).take t, q106 (q107 k t) q →
      ∃ m ∈ matchesList, q101 q128 limit (q103 (q107 k t) q) m

instance {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (q108 q128 limit t matchesList) := by unfold q108; infer_instance

def q109 (limit t : ℕ) (matchesList : List AtomMatch) : q1 :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem q110 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (q128 : ℕ → q37 (k-1)) (limit t : ℕ) (ms : List AtomMatch)
    (h : q108 q128 limit t ms) :
    q6 (q44 q128 limit (fun j => q90 a j) (q104 a k limit))
      (q109 limit t ms) := by
  have ht : t < (q83 a k).length := by simpa only [q84] using h.1
  cases hf : (q83 a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [q109], (q105 a q128 limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := q86 ha t h.1 hf
    have hp : q107 k t = (q70 k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [q106,hp] using hn)
    have hpb : (q107 k t).2 < k := by
      rw [hp]
      have hh := q73.mp (List.getElem_mem h.1)
      omega
    have hpa : (q107 k t).1 < k := by
      rw [hp]
      have hh := q73.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ q71 k := by
      unfold q71; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (q74 (by omega)).mp hq'
    simp only [q47,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have q156 : ∀ z ∈ q103 (q107 k t) q, z.1 < k := by
      intro z hz
      simp [q103] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (q102 (by omega) q128 limit a h0 _ _ q156 m hm').mpr
    simp [q97,q103,hp]
    omega

def q111 (limit : ℕ) (ts : List ℕ) : q1 :=
  ts.map fun t => (limit+1+t,false)

theorem q112 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (q83 a k).count true ≤ k-5) (q128 : ℕ → q37 (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (q83 a k).length)
    (q155 : ts.length = k-4) :
    q6 (q44 q128 limit (fun j => q90 a j) (q104 a k limit))
      (q111 limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,q155]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := q89 (q83 a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (q105 a q128 limit t hlt).trans hff⟩


def q113 {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) (pattern : List q95)
    (ms : List AtomMatch) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, q101 q128 limit raw m

instance {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) (pattern : List q95)
    (ms : List AtomMatch) : Decidable (q113 q128 limit pattern ms) := by
  unfold q113
  infer_instance

def q114 (ms : List AtomMatch) : q1 := ms.map fun m => (m.index,false)

theorem q115 {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (q128 : ℕ → q37 (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List q95) (ms : List AtomMatch) (q154 : q113 q128 limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, q97 a raw = 0) :
    q6 (q44 q128 limit (fun j => q90 a j) flags) (q114 ms) := by
  classical
  by_contra h
  apply hNot
  intro raw q156
  obtain ⟨hi,m,hm,hm'⟩ := q154 raw q156
  have hmB : q44 q128 limit (fun j => q90 a j) flags m.index = true := by
    cases he : q44 q128 limit (fun j => q90 a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (q102 hk q128 limit a h0 flags raw hi m hm').mp hmB

def q116 (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def q117 (k : ℕ) (v : List ℕ) : List q95 :=
  (List.range' 2 (k-2)).map fun i => [(i,q116 v 1),(1,-(q116 v i : ℤ))]

theorem q118 {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def q119 (k : ℕ) (v : List ℕ) : Prop :=
  q116 v 0 = 0 ∧ 0 < q116 v 1 ∧ (range k).gcd (q116 v) = 1 ∧
    q116 v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (q119 k v) := by unfold q119; infer_instance

theorem q120 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : q119 k v) :
    ¬ ∀ raw ∈ q117 k v, q97 a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, q116 v 1 * a i = a 1 * q116 v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have q156 : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,q156,rfl⟩)
      simp only [q97,neg_mul,add_zero] at HH
      have hh : (q116 v 1 : ℤ) * a i = (a 1 : ℤ) * q116 v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := q118 (range k) a (q116 v) (q116 v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def q121 : List q95 :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def q122 (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem q123 (a : ℕ → ℕ) (h : ¬ q122 a) :
    ¬ ∀ raw ∈ q121, q97 a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [q97] at h1 h2 h3 h4
  apply h
  unfold q122
  omega


inductive Source where
  | q78 (t : ℕ) (ms : List AtomMatch)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatch)
  | seven (ms : List AtomMatch)
deriving DecidableEq

def Source.clause (limit : ℕ) : Source → q1
  | .q78 t ms => q109 limit t ms
  | .capacity ts => q111 limit ts
  | .ray _ ms => q114 ms
  | .seven ms => q114 ms

def Source.good {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) : Source → Prop
  | .q78 t ms => q108 q128 limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (q70 k).length) ∧ ts.length = k-4
  | .ray v ms => q119 k v ∧ q113 q128 limit (q117 k v) ms
  | .seven ms => k = 7 ∧ q113 q128 limit q121 ms

instance {k : ℕ} (q128 : ℕ → q37 (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good q128 limit) := by cases s <;> unfold Source.good <;> infer_instance

theorem Source.sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (q46 ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ q122 a) (q128 : ℕ → q37 (k-1)) (limit : ℕ)
    (s : Source) (q154 : s.good q128 limit) :
    q6 (q44 q128 limit (fun j => q90 a j) (q104 a k limit)) (s.clause limit) := by
  cases s with
  | q78 t ms => exact q110 hk a ha h0 q128 limit t ms q154
  | capacity ts =>
    obtain ⟨hn,ht,q155⟩ := q154
    exact q112 hk a (q85 ha hk hsmall) q128 limit ts hn
      (by simpa only [q84] using ht) q155
  | ray v ms =>
    exact q115 (by omega) a h0 q128 limit _ _ _ q154.2
      (q120 hk a h0 hg hlarge v q154.1)
  | seven ms =>
    exact q115 (by omega) a h0 q128 limit _ _ _ q154.2
      (q123 a (hseven q154.1))

end FreimanLevBaseClause

namespace FLTrial
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)

structure Vec8 where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ
  v5 : ℤ
  v6 : ℤ
  v7 : ℤ

def Vec8.zero : Vec8 := ⟨0,0,0,0,0,0,0,0⟩

def Vec8.get (v : Vec8) (j : Fin 8) : ℤ :=
  match j.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | _ => v.v7

def Vec8.addMul (c : ℤ) (q132 a : Vec8) : Vec8 :=
  ⟨c * q132.v0 + a.v0, c * q132.v1 + a.v1, c * q132.v2 + a.v2, c * q132.v3 + a.v3,
   c * q132.v4 + a.v4, c * q132.v5 + a.v5, c * q132.v6 + a.v6, c * q132.v7 + a.v7⟩

def q124 (w : ℕ) : Vec8 :=
  ⟨((w % 32 : ℕ) : ℤ) - 5, (((w / 32) % 32 : ℕ) : ℤ) - 5,
   (((w / 1024) % 32 : ℕ) : ℤ) - 5, (((w / 32768) % 32 : ℕ) : ℤ) - 5,
   (((w / 1048576) % 32 : ℕ) : ℤ) - 5, (((w / 33554432) % 32 : ℕ) : ℤ) - 5,
   (((w / 1073741824) % 32 : ℕ) : ℤ) - 5, (((w / 34359738368) % 32 : ℕ) : ℤ) - 5⟩

inductive RTree where
  | empty
  | node (v : Vec8) (l q132 : RTree)

def RTree.get : RTree → ℕ → Vec8
  | .empty, _ => Vec8.zero
  | .node v l q132, i => if i = 0 then v else if i % 2 = 1 then l.get (i / 2) else q132.get ((i - 1) / 2)

def RTree.put : ℕ → RTree → ℕ → Vec8 → RTree
  | 0, t, _, _ => t
  | q133 + 1, t, i, v =>
    let (o, l, q132) := match t with | .empty => (Vec8.zero, .empty, .empty) | .node o l q132 => (o, l, q132)
    if i = 0 then .node v l q132
    else if i % 2 = 1 then .node o (l.put q133 (i / 2) v) q132
    else .node o l (q132.put q133 ((i - 1) / 2) v)

def q125 : RTree → ℕ → List ℕ → RTree
  | t, _, [] => t
  | t, i, w :: ws => q125 (t.put 10 i (q124 w)) (i + 1) ws

noncomputable def q126 : List ℕ := [0x294a5290a6,0x294a5210a6,0x294a4210a6,0x29484210a6,0x29084210a6,0x21084210a6,0x294a5214a6,0x294a4214a6,0x29484214a6,0x29084214a6,0x21084214a6,0x294a4294a6,0x29484294a6,0x29084294a6,0x21084294a6,0x29485294a6,0x29085294a6,0x21085294a6,0x290a5294a6,0x210a5294a6,0x214a5294a6,0x294a5214c6,0x294a4214c6,0x29484214c6,0x29084214c6,0x21084214c6,0x318c631485,0x294a531485,0x294a631485,0x294c631485,0x298c631485,0x294a4294c6,0x29484294c6,0x29084294c6,0x21084294c6,0x318c629485,0x294a629485,0x294c629485,0x298c629485,0x29485294c6,0x29085294c6,0x21085294c6,0x318c529485,0x294c529485,0x298c529485,0x290a5294c6,0x210a5294c6,0x318a529485,0x298a529485,0x214a5294c6,0x314a529485,0x294a4298c6,0x29484298c6,0x29084298c6,0x21084298c6,0x318c629085,0x318c6290a5,0x294a629085,0x294c629085,0x298c629085,0x294a6290a5,0x294c6290a5,0x298c6290a5,0x29485298c6,0x29085298c6,0x21085298c6,0x318c529085,0x318c5290a5,0x294c529085,0x298c529085,0x294c5290a5,0x298c5290a5,0x290a5298c6,0x210a5298c6,0x318a529085,0x318a5290a5,0x298a529085,0x298a5290a5,0x214a5298c6,0x314a529085] ++ [0x314a5290a5,0x29485318c6,0x29085318c6,0x21085318c6,0x318c521085,0x318c5210a5,0x318c5214a5,0x294c521085,0x298c521085,0x294c5210a5,0x298c5210a5,0x294c5214a5,0x298c5214a5,0x290a5318c6,0x210a5318c6,0x318a521085,0x318a5210a5,0x318a5214a5,0x298a521085,0x298a5210a5,0x298a5214a5,0x214a5318c6,0x314a521085,0x314a5210a5,0x314a5214a5,0x290a6318c6,0x210a6318c6,0x318a421085,0x318a4210a5,0x318a4214a5,0x318a4294a5,0x298a421085,0x298a4210a5,0x298a4214a5,0x298a4294a5,0x214a6318c6,0x314a421085,0x314a4210a5,0x314a4214a5,0x314a4294a5,0x214c6318c6,0x3148421085,0x31484210a5,0x31484214a5,0x31484294a5,0x31485294a5,0x294a529486,0x294a529087,0x294a521088,0x294a421089,0x294842108a,0x290842108b,0x210842108c,0x210842108d,0x290842108c,0x294842108b,0x294a42108a,0x294a521089,0x294a529088,0x294a529487,0x294a529466,0x294a529086,0x294a518c68,0x294a421087,0x2946318c6a,0x2908421088,0x18c6318c6c,0x210842108e,0x290842108d,0x294842108c,0x294a42108b,0x294a52108a,0x294a529089,0x294a529488,0x2108421089,0x28c6318c6c,0x2948421088,0x294a318c6a,0x294a521087,0x294a528c68] ++ [0x294a529446,0x294a528847,0x294a521086,0x294a210849,0x294421084a,0x2908421087,0x108421084c,0x210842108f,0x290842108e,0x294842108d,0x294a52908a,0x294a52108b,0x294a42108c,0x294a529489,0x18c6318c6e,0x2908421089,0x2946318c6c,0x294a421088,0x294a518c6a,0x294a529468,0x108421084d,0x288421084c,0x2948421087,0x294a21084a,0x294a510849,0x294a529447,0x294a529426,0x294a528c66,0x294a508428,0x294a421086,0x294210842a,0x28c6318c68,0x84210842c,0x2108421090,0x290842108f,0x294a52948a,0x294a52908b,0x294a52108c,0x294a42108d,0x294842108e,0x210842108a,0x28c6318c6e,0x294a318c6c,0x2948421089,0x294a528c6a,0x2108421088,0x288421084d,0x294421084c,0x294a528849,0x294a51084a,0x2108421087,0x284210842c,0x294a10842a,0x2946318c68,0x294a528428,0x294a529406,0x294a528007,0x294a500008,0x294a000009,0x2948421086,0x280000000b,0xc]
noncomputable def q127 : RTree := q125 .empty 1 q126
noncomputable def q128 (i : ℕ) : q37 8 := (q127.get i).get

noncomputable def q129 : List (ℕ × ℤ) → Vec8
  | [] => Vec8.zero
  | (i, c) :: rest => Vec8.addMul c (q127.get i) (q129 rest)

theorem q130 (ts : List (ℕ × ℤ)) (j : Fin 8) :
    (q129 ts).get j = q39 q128 ts j := by
  induction ts with
  | nil => fin_cases j <;> rfl
  | cons t rest ih =>
    rcases t with ⟨i, c⟩
    fin_cases j <;> simp [q129, Vec8.addMul, Vec8.get, q39, q128] at ih ⊢ <;> rw [ih]

def q131 (z : Int) : AtomMatch :=
  let a := z.natAbs
  let m : ℤ := (a / 256 + 1 : ℕ)
  ⟨a % 256, if 0 < z then m else -m⟩

def q132 (v : List ℕ) (ms : List Int) : Source := .ray v (ms.map q131)
def q133 (t : ℕ) (ms : List Int) : Source := .q78 t (ms.map q131)
def q134 (w : ℕ) : Source := .capacity [w % 32, (w / 32) % 32, (w / 1024) % 32, (w / 32768) % 32, (w / 1048576) % 32]

def q135 (u : ℕ) : ℕ × ℤ :=
  let a := u / 2
  let m : ℤ := (a / 256 + 1 : ℕ)
  (a % 256, if u % 2 = 1 then m else -m)

def q136 : ℕ → ℕ → List (ℕ × ℤ)
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, w => q135 (w % 4096) :: q136 fuel (w / 4096)

def q137 (w : ℕ) : q1 × Conflict :=
  let h := w % 4096
  let tgt := h / 2 - 1
  let sc : ℤ := if tgt = 0 then 0 else if h % 2 = 1 then 1 else 2
  let ts := q136 8 (w / 4096)
  let core := (if tgt = 0 then [] else [(tgt, false)]) ++ ts.map fun p => (p.1, true)
  (core, ⟨tgt, sc, ts⟩)

noncomputable def q138 (w : ℕ) : Bool :=
  let h := w % 4096
  let tgt := h / 2 - 1
  let sc : ℤ := if tgt = 0 then 0 else if h % 2 = 1 then 1 else 2
  let ts := q136 8 (w / 4096)
  let v := q129 ts
  ts.all (fun p => decide (p.1 ≤ 222)) &&
  if tgt = 0 then
    decide (0 ≤ v.v0 ∧ 0 ≤ v.v1 ∧ 0 ≤ v.v2 ∧ 0 ≤ v.v3 ∧ 0 ≤ v.v4 ∧ 0 ≤ v.v5 ∧ 0 ≤ v.v6 ∧ 0 ≤ v.v7) &&
    decide (0 < v.v0 ∨ 0 < v.v1 ∨ 0 < v.v2 ∨ 0 < v.v3 ∨ 0 < v.v4 ∨ 0 < v.v5 ∨ 0 < v.v6 ∨ 0 < v.v7)
  else
    let q132 := q127.get tgt
    decide (tgt ≤ 222) &&
    decide (v.v0 = sc * q132.v0 ∧ v.v1 = sc * q132.v1 ∧ v.v2 = sc * q132.v2 ∧ v.v3 = sc * q132.v3 ∧
            v.v4 = sc * q132.v4 ∧ v.v5 = sc * q132.v5 ∧ v.v6 = sc * q132.v6 ∧ v.v7 = sc * q132.v7)

theorem q139 (w : ℕ) (hw : q138 w = true) :
    q43 q128 222 (q137 w) := by
  simp only [q138, q137, q43, q41, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw ⊢
  obtain ⟨hle, hbody⟩ := hw
  by_cases ht0 : (w % 4096) / 2 - 1 = 0
  · simp only [ht0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
    obtain ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7⟩, hpos⟩ := hbody
    refine ⟨⟨fun t ht => by simp only [List.nil_append, List.mem_map]; exact ⟨t, ht, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro j; rw [← q130]; fin_cases j <;> assumption
    · rcases hpos with hp | hp | hp | hp | hp | hp | hp | hp
      · exact ⟨0, by rw [← q130]; exact hp⟩
      · exact ⟨1, by rw [← q130]; exact hp⟩
      · exact ⟨2, by rw [← q130]; exact hp⟩
      · exact ⟨3, by rw [← q130]; exact hp⟩
      · exact ⟨4, by rw [← q130]; exact hp⟩
      · exact ⟨5, by rw [← q130]; exact hp⟩
      · exact ⟨6, by rw [← q130]; exact hp⟩
      · exact ⟨7, by rw [← q130]; exact hp⟩
    · intro l hl; simp only [List.nil_append, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl; exact hle p hp
  · simp only [ht0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
    obtain ⟨htle, e0,e1,e2,e3,e4,e5,e6,e7⟩ := hbody
    have hsc : (if w % 4096 % 2 = 1 then (1 : ℤ) else 2) ≠ 0 := by split_ifs <;> norm_num
    refine ⟨⟨fun t ht => List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), List.mem_append_left _ (by simp), hsc, ?_⟩, ?_⟩
    · intro j; rw [← q130]; fin_cases j <;> simp only [Vec8.get, q128] <;> assumption
    · intro l hl; rcases List.mem_append.mp hl with hl1 | hl2
      · simp only [List.mem_singleton] at hl1; subst hl1; exact htle
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl2; exact hle p hp

def q140 : q95 → Vec8
  | [] => Vec8.zero
  | (i, c) :: rest =>
    let v := q140 rest
    ⟨(if 0 < i ∧ i < 9 then c else 0) + v.v0,
     (if 1 < i ∧ i < 9 then c else 0) + v.v1,
     (if 2 < i ∧ i < 9 then c else 0) + v.v2,
     (if 3 < i ∧ i < 9 then c else 0) + v.v3,
     (if 4 < i ∧ i < 9 then c else 0) + v.v4,
     (if 5 < i ∧ i < 9 then c else 0) + v.v5,
     (if 6 < i ∧ i < 9 then c else 0) + v.v6,
     (if 7 < i ∧ i < 9 then c else 0) + v.v7⟩

theorem q141 (raw : q95) (j : Fin 8) :
    (q140 raw).get j = q98 9 raw j := by
  induction raw with
  | nil => fin_cases j <;> simp [q140, Vec8.zero, Vec8.get, q98, q96]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩
    have step : ∀ a : ℕ, (if a < i ∧ i < 9 then c else 0) = ∑ x ∈ Finset.Ico (a + 1) 9, if i = x then c else 0 := by
      intro a
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_Ico]
      have hiff : (a + 1 ≤ i ∧ i < 9) ↔ (a < i ∧ i < 9) := by omega
      simp only [hiff]
    fin_cases j <;> simp only [q140, Vec8.get, q98, q96, Finset.sum_add_distrib] at ih ⊢ <;> (rw [ih, step])

noncomputable def q142 (raw : q95) (m : AtomMatch) : Bool :=
  let g := q140 raw
  let q132 := q127.get m.index
  decide (m.index ≤ 222 ∧ m.scale ≠ 0 ∧
    g.v0 = m.scale * q132.v0 ∧ g.v1 = m.scale * q132.v1 ∧ g.v2 = m.scale * q132.v2 ∧ g.v3 = m.scale * q132.v3 ∧
    g.v4 = m.scale * q132.v4 ∧ g.v5 = m.scale * q132.v5 ∧ g.v6 = m.scale * q132.v6 ∧ g.v7 = m.scale * q132.v7)

theorem q143 (raw : q95) (m : AtomMatch) (h : q142 raw m = true) :
    q101 (k := 9) q128 222 raw m := by
  unfold q142 at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, e0,e1,e2,e3,e4,e5,e6,e7⟩ := h
  refine ⟨h1, h2, fun j => ?_⟩
  rw [← q141]; fin_cases j <;> simp only [Vec8.get, q128] <;> assumption

noncomputable def q144 : Source → Bool
  | .q78 t ms =>
    decide (t < 21) &&
    (q52 9 ++ (q70 9).take t).all fun q =>
      !decide (q106 (q107 9 t) q) || ms.any (q142 (q103 (q107 9 t) q))
  | .capacity ts =>
    decide (ts.Nodup ∧ (∀ t ∈ ts, t < 21) ∧ ts.length = 5)
  | .ray v ms =>
    decide (q119 9 v) &&
    (q117 9 v).all fun raw =>
      raw.all (fun z => decide (z.1 < 9)) && ms.any (q142 raw)
  | .seven _ => false

theorem q145 (s : Source) (h : q144 s = true) :
    Source.good (k := 9) q128 222 s := by
  cases s with
  | q78 t ms =>
    simp only [q144, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at h
    refine ⟨h.1, fun q hq hn => ?_⟩
    rcases h.2 q hq with hno | ⟨m, hm, hm'⟩
    · exact (hno hn).elim
    · exact ⟨m, hm, q143 _ m hm'⟩
  | capacity ts =>
    simp only [q144, decide_eq_true_eq] at h
    exact h
  | ray v ms =>
    simp only [q144, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at h
    refine ⟨h.1, fun raw hraw => ?_⟩
    obtain ⟨h1, m, hm, hm'⟩ := h.2 raw hraw
    exact ⟨h1, m, hm, q143 raw m hm'⟩
  | seven ms => simp [q144] at h

def q146 : ℕ → ℕ → q19
  | 0, _ => []
  | _ + 1, 0 => []
  | q133 + 1, w => (2 * ((w % 4096) / 2 % 256)) :: q146 q133 (w / 4096)

theorem q147 (q133 w : ℕ) :
    q146 q133 w = (q136 q133 w).map fun p => 2 * p.1 := by
  induction q133 generalizing w with
  | zero => rfl
  | succ q133 ih =>
    cases w with
    | zero => rfl
    | succ w' => simp only [q146, q136, q135, List.map_cons, ih]

def q148 (w : ℕ) : q19 :=
  let h := w % 4096
  let tgt := h / 2 - 1
  (if tgt = 0 then [] else [2 * tgt + 1]) ++ q146 8 (w / 4096)

theorem q149 (w : ℕ) :
    q148 w = ((q137 w).1.map q0.flip).map q0.key := by
  simp only [q148, q137, q147, List.map_append, List.map_map]
  congr 1
  split_ifs <;> simp [q0.flip, q0.key]

noncomputable def q150 : List Source := [q132 [0,2,3,5,6,7,8,9,10] [-141,-160,-415,-158,-413,-156,-411],q132 [0,2,3,5,6,7,8,9,11] [-141,-160,-415,-158,-413,-156,-175],q132 [0,2,3,5,6,7,9,10,11] [-141,-160,-415,-158,-177,-432,-175],q132 [0,2,3,5,7,8,9,10,11] [-141,-160,-179,-434,-177,-432,-175],q132 [0,2,4,6,7,8,9,10,11] [-383,-384,-179,-434,-177,-432,-175],q132 [0,2,3,5,6,7,8,9,12] [-141,-160,-415,-158,-413,-156,-457],q132 [0,2,3,5,6,7,8,11,12] [-141,-160,-415,-158,-413,-202,-457],q132 [0,2,3,5,6,7,9,10,12] [-141,-160,-415,-158,-177,-432,-457],q132 [0,2,3,5,7,8,9,10,12] [-141,-160,-179,-434,-177,-432,-457],q132 [0,2,5,7,8,9,10,11,12] [-180,-205,-385,-203,-460,-202,-457],q132 [0,3,4,7,8,9,10,11,12] [-161,-209,-210,-656,-208,-207,-718],q133 1 [7,8,9,10,11],q133 2 [12,13,14,15],q133 3 [16,17,18],q133 4 [19,20],q133 5 [21],q133 6 [22,23,24,25,26,-27,-28,-29,-30,-31],q133 7 [32,33,34,35,-36,-37,-38,-39],q133 8 [40,41,42,-43,-44,-45],q133 9 [46,47,-48,-49],q133 10 [50,-51],q133 11 [52,53,54,55,-56,-57,-58,-59,-60,-61,-62,-63],q133 12 [64,65,66,-67,-68,-69,-70,-71,-72],q133 13 [73,74,-75,-76,-77,-78],q133 14 [79,-80,-81],q133 15 [82,83,84,-85,-86,-87,-88,-89,-90,-91,-92,-93],q133 16 [94,95,-96,-97,-98,-99,-100,-101],q133 17 [102,-103,-104,-105],q133 18 [106,107,-108,-109,-110,-111,-112,-113,-114,-115],q133 19 [116,-117,-118,-119,-120],q133 20 [121,-122,-123,-124,-125,-126]] ++ ([0x520c41,0x920c41,0xa20c41,0x1420c41,0xe28c41,0x829041,0x929041,0xd29041,0xe29041,0x1429041,0xa31041,0xa39041,0x941041,0xa41041,0xa49041,0xd49041,0xe49041,0xb51041,0xd51041,0xe51041,0x1051041,0x1151041,0x1351041,0x1451041,0x1499041,0xe31441,0xe39441,0xe49441,0xd51441,0xe51441,0x1171441,0x1271441,0x1471441,0x149b841,0x829061,0x929061,0xa29061,0xc29061,0xd29061,0xe29061,0x1429061,0xa31061,0xa39061,0x941061,0xa41061,0xa49061,0xd49061,0x1449061,0xc51061,0xd51061,0x1051061,0x1151061,0x1451061,0xe41461,0xa49461,0xe49461,0xd51461,0xe51461,0x1471461,0x1499461,0xd31481,0xe31481,0xe39481,0xe41481,0xa49481,0xd49481,0xe49481,0xd51481,0xe51481,0x1351481,0x1451481,0xe59481,0xe61481,0xe69481,0xf69481,0x1069481,0x1169481,0x1369481,0x1469481,0x1171481] ++ [0x1471481,0xd49881,0xf51881,0x1051881,0x1151881,0x1451881,0xa4a081,0xe4a081,0xe52081,0xd52481,0xe52481,0x1452481,0x116a481,0x117a881,0x1382881,0x148a881,0x149a881,0xe498a1,0xe518a1,0xf718a1,0x11718a1,0x13718a1,0xe49ca1,0xe51ca1,0x1371ca1,0xd520a1,0xe520a1,0xd524a1,0xe524a1,0x10724a1,0x10728a1,0x11728a1,0x14728a1,0x11838a1,0x138b8a1,0x629062,0x729062,0x829062,0x929062,0xa29062,0xb29062,0xd29062,0xe29062,0x1129062,0x1329062,0x1429062,0xa31062,0x939062,0xa39062,0x941062,0xa41062,0xa49062,0xd49062,0x1149062,0x1349062,0xb51062,0xc51062,0xd51062,0x1151062,0x1451062,0x1499062,0xe31462,0xe39462,0xe41462,0xe49462,0xd51462,0xe51462,0x1471462,0xe31482,0xd39482,0xe39482,0x1439482,0xa41482,0xd41482,0xe41482,0x1341482,0x1441482,0xa49482,0xd49482,0xe49482] ++ [0x1349482,0x1449482,0xd51482,0xe51482,0x1451482,0xe59482,0xe69482,0x1369482,0x1471482,0xa39882,0xa41882,0xa49882,0xb51882,0xa41c82,0xa49c82,0xd49c82,0xb51c82,0xd51c82,0xe51c82,0x1151c82,0x1499c82,0xa4a082,0xb52082,0xd52082,0xe52082,0x1152082,0x1352082,0xd52482,0xe52482,0x1152482,0x106a482,0x116a482,0x149a482,0x149c482,0xe398a2,0xd518a2,0xe518a2,0x13718a2,0x14718a2,0xe51ca2,0xe59ca2,0x1471ca2,0x1499ca2,0xe4a0a2,0xd520a2,0xe520a2,0xd524a2,0xe524a2,0x14724a2,0xe5a8a2,0xe6a8a2,0x116a8a2,0x146a8a2,0x10728a2,0x14728a2,0x148b8a2,0x149b922,0x939483,0xe39483,0x941483,0xa41483,0xd41483,0xe41483,0x1341483,0x1441483,0xa49483,0xc49483,0xd49483,0xe49483,0x1349483,0x1449483,0xc51483,0xd51483,0xe51483,0x1151483,0x1351483,0x1451483,0xe59483,0xd61483,0xe61483] ++ [0x1361483,0xe69483,0x1369483,0x1469483,0x1371483,0xa41883,0xa49883,0xa41c83,0xa49c83,0xc51c83,0xd51c83,0xa4a083,0xd4a083,0x114a083,0x144a083,0xc52083,0xd52083,0x1152083,0x1452083,0x149a083,0xc52483,0xd52483,0x1152483,0x1452483,0x116a483,0x146a483,0x149a483,0x1162883,0x1362883,0x1462883,0x136a883,0x146a883,0xe418a3,0xe49ca3,0x1471ca3,0xe4a0a3,0xd520a3,0xe520a3,0xe620a3,0x14720a3,0xd524a3,0xe524a3,0xe624a3,0x10728a3,0x149b923,0xe498a4,0xe49ca4,0xe51ca4,0xe69ca4,0xd4a0a4,0xe4a0a4,0xe520a4,0xe6a0a4,0x14720a4,0xd524a4,0xe524a4,0xe6a4a4,0x116a4a4,0x146a4a4,0x14724a4,0xe6a8a4,0x116a8a4,0x136a8a4,0x10728a4,0x13728a4,0x14728a4,0x148a8a4,0x13734a4,0x14520c4,0xd524e4,0x146a904,0x116a924,0x1183524,0x1483524,0x149b524,0x149b924,0xd524e5,0xe524e5,0x13724e5,0xd52505] ++ [0xe52505,0x1472905,0x1072925,0x1472925,0x1383945,0x149b945]).map q134
noncomputable def q151 : List ℕ := [0x6305d002,0x4003002,0x6003002,0x2b016002,0x2b01e002,0x2b024002,0x2b028002,0x2101a002,0x51020002,0x42003079,0x4400307b,0x4502b002071,0x4b020003079,0x4a03b002,0x4a030021002,0x5e003099,0xf004102a002,0x40003077,0x20003091,0x10102000205b,0x10104a00201b,0x5f057002,0x1b012002,0xff05801a002,0x2f010002,0x4301a002,0x2d010002,0x48037002,0x47037002,0x4f033010002,0x4603302b010002,0x45032002,0x47034002,0x4c03d002,0x4703f02a002,0x4103b002,0x21012002,0x5101a002,0x2101c002,0x96003061,0x5c00309d,0x5e02b02000308f,0x53022002,0x51022002,0x2301c002,0x23014002,0x5f03202a01b002,0x6502a002,0x6705802b022002,0x2301e002,0xff066028002,0x65028002,0x29016002,0x4f031010002,0x6203201b002,0x5d032002,0x4703d028002,0x6203b02201b002,0x5d022002,0xa2024003002] ++ [0x66054021002,0x66061002,0x6505e002,0x65061002,0x5200308f,0x5f021002087,0x9f05e002,0x60021057,0x2a0210ff,0x9f067002,0xa0067002,0x96087002,0x95067022002,0x95024002,0x65024002,0xa0084021002,0x9f064002,0xa2099002,0x8e07f002,0x9007f002,0x88073002,0x86071002,0x8e07d002,0x9507d06402201b002,0x4e037002,0x45037002,0x5a04f002,0x45034002,0x81059002,0x4503b022002,0x6903b002,0x7403b002,0x6d03b022002,0x8707806603b002,0x8607f067002,0x6604601b002,0x5901b01003b,0x6e0110ad,0x11b04502201003b,0x6e01b099,0x11b04502201a05b,0x4401b065,0x11b06604501a02b,0x6e06602307d,0x6904b002,0x6d032002,0x69032002,0xa2073002,0x1b014002,0x41010002,0x4c03f002,0x56049002,0x5304f002,0x4c037002,0x7f023002002,0x6603401b002,0x11b29727826541a002,0x78032003002,0x99065002002,0x1d014002] ++ [0x2501e002,0x21014002,0x2d012002,0x2f012002,0x41012002,0x5b033012002,0x8a059002,0x32013065,0x77013149,0x31012002,0x4501c002,0x5804d002,0x9a07f002,0x9a079002,0x1d016002,0x62032011002,0x4301c002,0xa3096032011002,0xa2087058002,0x5803901c011002,0xcd0a3010002,0x8105b002,0x96071002,0x96057002,0xa309605b002,0x2101e002,0x5904b039013145,0x6702501c04d,0x98024003002,0xff05801c002,0x10109341c002,0x5101c002,0x5804f002,0x4a03d002,0x43037002,0x43032002,0x33014002,0x5803d002,0x2f014002,0x67047014002,0x4a03f002,0x5f024002,0x6205b002,0xa0024003002,0x1c003081,0x6305904b01d4134031a3,0x59013003123,0x6225924b21d4134031a1,0x6225924b01c4134031a7,0x6305904b01d4031a5,0x5902501300319f,0x51024002,0x60057002,0x62057002,0x9f224003002,0x29024002,0x8c01c003002,0x89029002002,0x2901e002,0x7c012003002] ++ [0x146003002,0x5504f02a002,0x5303f002,0x55049002,0x55046002,0x4103d002,0x5a04602b002,0x5f054002,0x5f04f02a002,0x5f046002,0x51042002,0x53049002,0x53044002,0x6205402b002,0x6204602b002,0x93063002,0x41030002,0x4102e002,0x9106d04b002,0x9a063002,0xca06302d002,0xd202d02a002,0xd204402f028023002,0x4402304d,0x7705502807d,0x5504d028002,0xde054041002,0x4a023047,0x6305404a038029023013,0x6304a02301d,0x5f028002,0xe4063038002,0xdc041028002,0xc402d028002,0x58046029002,0x6204323b022002,0x62059028021002,0x6606224d028021002,0xf8028021002,0xfa06704a002,0xd206702d002,0x4a021045,0xa209705d002,0x5d049002,0x62044021002,0x62046021002,0x4202104d,0xa206e053002,0xa307603002b002,0xa3052021099,0x6305904b01d145,0x4101c002,0x5301c002,0x5d01c002,0x6705802b01a002,0x4b03802201b0cd,0x3801b033,0x5903801b013,0x3001b03b,0xd20bb067058002] ++ [0xd20af002,0xd20c5002,0xab0660b9,0x2ad26645904b62341b13b,0x6203f002,0x63029023011003139,0x6302301100313d,0x67022003089,0x6302301a011003141,0x6706302921120313f,0x6706302922321120313b,0x1a00307f,0x6201b047,0xbd063002,0x6705f022002,0x8101a002,0x6604f02a023002,0x4c02301a011035,0x4d02201b05d,0x4d01b101,0xb6022003002,0xbd04d02201a003002,0xff0c6222003002,0xc8022003002,0xc502b010002,0xcd02a002,0xd302b010002,0xd30c2022003002,0x6604f02801b002,0x4101a002,0x55037002,0xff03a013,0x3202303d,0xce067002,0xff003103,0x2ff0cb02301a011203169,0xff023011003163,0xff011003167,0x2ff0cb02301b011203165,0x1032fe0ee067002002,0xe9067002,0xea067002,0x1034fe2ec267002,0x33f0ca02301b01113b,0x79023011141,0x3b011101,0xff01a04f,0xd306603d002,0xff0bf0a302201a002,0x9906603d011002002,0xd206702f01a002,0xce05404b02f002,0x51b27d24a23821b13f,0x11a09807d04b21b057,0x11b07d03821b13d,0x86073002,0x14106602f02802301a202011,0x58037002,0x91074023010002,0x9106d010002] ++ [0x22003093,0x9104b02301b01113d,0x11a04b02901b057,0x14111a2c8222002,0x1414b2422002,0x1414b424a41a002,0x14111a2a922821a002,0xc40af002,0x1414c0428002,0x14013931a24b22221b032,0x1412b922321b13b,0x6703802901b010025,0x9a091002,0x26e65f44b03961b411161,0x5f01b002071,0x4a037002,0x53032002,0x5d052002,0x5d05b002,0x66037002,0x8905f002002,0x8305c01a003002,0x8405d02b002002,0x8d05d002002,0x66057002,0x5804602b002,0x58049002,0x11a26102b002,0x5704701a002,0x8902b002002,0x9305b002,0x93054002,0x93052002,0x8406505d002002,0x11a08906505d002002,0x5d04901a002,0x89065002002,0xaf06502c002,0xc006406302f01a003002,0xd006402f01a003002,0x11a0bf06406302f01a003002,0xca06302f01a002,0xa0061002,0x9f061002,0x9a022003002,0xa0054003002,0x5704e02b01a002,0xc605e02b002,0xd30aa091002,0xcd0ab091002002,0xca0af09102b002002,0xb0059002,0xa5059002,0xa909102a002,0xc50ac091002,0xca0ad02b002002,0xcd09105e002,0xe929105e02f002002,0xea09105e02f002,0xec09102f02a002] ++ [0xaa09102d02a002,0xba09102d002002,0xac09102d02a002,0xaf05f02c002,0xa005e003002,0x23016002,0x1642ff0c305f002,0xc005e003002,0x11b203143,0x16711b25f21b194,0xbf05e002,0x5e05902b02321120313f,0x5e05942b423211203161,0x5e02b01a00307b,0xee02f02a002,0xf102b01a002,0xcd03d02a01a003002,0xce02a003002,0xa0057022003002,0x6105501a002,0x6101a003073,0xc0061002,0xbf061002,0x11a0fd095022003002,0xf3094002,0xf4094011002,0x11a2f6294023211002,0xf9095022010003002,0x11b055011003139,0xd30a0039002,0xf10a0010003002,0xe90a1010002,0xea0a1002,0x11a2ec2a1011002,0xef0a0010003002,0xd109f039002,0x11b065023011003195,0xa0099002,0xa1095022002,0xc5029010002,0xc2028003002,0xcb24662902341b011203161,0x4702802301a011035,0xc8028003002,0xbd24602f01a003002,0x5010cb03a02301b002165,0x13f02901b139,0xff0a0028002,0xff0c402f02801a002,0xff0ca02f02201a002,0x6003401b002,0x9307101a002,0x54193e0d309f002,0xcd09e002,0x14133e0cf09f002,0x1650fe0e9061422002,0x1652fe0ec06101a002,0x3650ff0f006002301b161,0x3650fe0f006102301b165,0x6001b049] ++ [0x3650fe0f006102301a169,0xfe0ee061011002,0x1010bf428002,0x10102801a073,0xfe02901b049,0x7102902301b011163,0xcb27122902301b011169,0xfe0710110af,0x161022010103,0xe9028002,0x90073002,0x8507f05e002,0xa006e01b002,0x85046002,0xfa01b02d,0xf3028002,0x101011167,0x49033010002,0x8e06e05f002,0x8c073002,0x5d024002,0x4602901b101,0x6e06601b09f,0x8507f064002,0x3802901b010057,0x9807103801b010002,0x9f099002,0x4503d028002,0x1412ff255211161,0x5a011035,0x7905a011007,0x6605904503b028002,0x9f028002,0x95028002,0x5d028002,0x6105a02901c002,0x61058029022002,0x8c07d063002,0x8307d063002,0xf3067021210002,0x66023057,0xd00ad002,0x4c034029002,0xbf02d428003002,0x8e022003002,0x13922213f,0x31a0d7041028003002,0x11a0d8041028003002,0xda028003002,0x11b03801004d,0xe7054038029023013,0x14122321113b,0x5b038023012002,0x58049002,0x6b04d002,0x6203d022011002,0x6203f002,0x4f02902301b011003195,0x4f02301b01100319b,0x4f023011003105] ++ [0x5704f02902301b211203199,0x5704f02942301b211203197,0x5704f02902301b20319d,0x56011037,0x5704f02902301b16b,0xff04c01d,0xff0ad02901000204f,0xff07d00204f,0x11a07c054029023003047,0x3001105b,0x55034002,0x6b03d002,0x5a0460110d5,0x58034029002,0x11a23f023002,0x6b030002,0x69010002,0x41034002,0x43012002,0x5b04c023012002,0x11b055028022065,0x5104f002,0x8104f002,0x8a04f002,0x6204f002,0x4a034029002,0x6103a029012002,0x8a03b012003002,0x81012002,0x8a07f002,0x8506701c002,0x63045012002,0x8307f002,0x8a04d002,0x8c071002,0x45014002,0x6203901c011002,0x63053023,0x58029057,0xfa051028002,0x5402905b,0x11b062055028025,0xee028011002,0xff033010025,0x2f014002,0x6705802901c002,0x6603d028011002,0x8a05b002,0xa0028003002,0x101066028002002,0x9a028003002,0x93228003002,0xff0c402d228002,0x1010ff0bd02d828002,0x1010c802d428002,0xff0ca02d228002,0xa2028003002,0x3801d035,0x53046002,0x51012002] ++ [0x13d91a2f4251228002,0x13d91a2f6251228002,0x13dd1a2f3251228002,0xf8067051010002,0x2fa067062028021002,0xd5041428003002,0xe0041228003002,0xe2028003002,0xf4228021003002,0xf6228021003002,0xf3428021003002,0x13d221165,0x13d229221161,0x6605b028021002,0x16108d01113f,0x1012c6228002,0xfc028021002,0xd0028003002,0xff0f3628021003002,0xf8028021002,0xf6228021003002,0xff0f4428021003002,0xff2fa045228002,0x11a0b9039021002,0xfc053028002,0xf8053028002,0x11a0f6053028003002,0xfa053028002,0x5303d028002,0x53037002,0xcd228003002,0xf4053028010003002,0x31014002,0x1654ea05a446002,0xc505b047010002,0x86046003002,0x65057002,0x65054002,0x5d057002,0x5d054002,0x1b016002,0x9105d002002,0xa3065002002,0x54003089,0x86003057,0x90066003057,0x51b25d23821b203197,0x31b06605d03801b003195,0x6603d02a01b002,0x49004403001b41180313b,0xcd02a01a003002,0xd002a003002,0xbf06e002,0xc006e01b002,0xc6079002,0xa3085044002,0x95084002,0xc0054003002,0xa0023087,0xab04a0230100a5] ++ [0x11b07805801a003025,0xff0c505f210002,0x8e07905f02a002,0x8306c002,0x1402ff09b05d002,0x93222003002,0xc6032003002,0x85057002,0x7a00301b,0x2a0030a5,0x8e003023,0x2ff0d3066003105,0xcd02a002,0xbb02a0030af,0xc302b0020cd,0x5b02a003089,0x76003045,0x74003043,0x9602a021003055,0x11a06b012003002,0x59021003103,0x6b032002,0x9c003029,0xb802d020002,0xd302b0200bb,0x6c06202107d,0x6702b003103,0x9a00305f,0x6302000308f,0x6606302a00309f,0xff02a069,0xcd02d02a002,0xca05202103b,0xf00c80b905204a02a221002,0xea2c825204a02a403002,0xec0c80b905204a02a221002,0xe92c825204a02a221002,0x4a034021002,0xc504a02e02b002,0xcd0c805202a003002,0x93057002,0x11b05302b011003195,0x11b053011003163,0x11b038003141,0x6904d002,0xcd02a002,0x101038002011,0x62032021002,0x6203f002,0xff02005b,0x5404502b010002,0x5803f002,0x58037002,0x5803402b002,0x5404302b010002,0x62021055,0x6705802b012002,0x9707802b012002,0x6705f01c002,0x6705a02b01c002] ++ [0x95061002,0x60049002,0x62049002,0x62037002,0x6203402b002,0x9906f045,0x4c03402b002,0x1412a7822002,0x9708504a030002,0x9702b002065,0x4a03402b002,0x41032002,0x10105804200204d,0x5d044002,0x51014002,0x11a0d305904302e02b002,0x43014002,0x6f03b02a022003002,0x9502a00305f,0x8a01c003002,0x8502a01c003002,0xd302b012002,0x7302b002002,0x66b06245944b038014002,0x7c014003002,0x78063014003002,0x6f02a014003002,0x12006f06305902a203002,0x6d214003002,0x7e014003002,0x14207105d02b002002,0x6e05d02b002002,0xa200302d,0xfc067051002,0xff06602d,0x95054002,0x13911b265194,0x11a0f8067043002,0xc006406302d002,0xbf06406302d002,0x43034002,0x6705f04c032002,0x5f016002,0xd106503b002002,0xd306503b002,0x11a0fc067021002,0xa80650b9,0x101002101,0xcd0a1002,0xce0a1002,0x163d1a2f6267002,0x58011033,0x5803901101d,0x11b04a01003b,0x8d06d01b,0x5f049002,0x8907e06504b002,0x2d014002,0x6501e002,0x8121c003002] ++ [0x5d014002,0x5d01e002,0x5f01e002,0x8501e002,0x4101e002,0x96089002,0x9506701c002,0x5d04f002,0x6203901301f,0x21016002,0x1010fe0a0067,0xc207d05e02f002,0x77058011007,0xd202d02a002,0xba02d022002,0xd305803902b022002,0x66049002,0xa0049002,0x53014002,0x51044002,0x3302b012061,0x6105501c002,0x4701e002,0x5501e002,0x65046002,0x65049002,0x66015037,0x5301e002,0x4501e002,0x53e33b24d038002,0x14191a2f4267221002,0x11a095064063003002,0x99065002002,0x11a06705f052021002,0x5d046002,0x12006d05c059203002,0x6e06505d002002,0x12007106505d002,0x14207306505d002002,0x6705501c002,0x69012002,0x8505e022003002,0x4301e002,0xaa06402d022003002,0x41030002,0x62034021002,0xa109508d021002101,0x9521e003002,0xa109501c002,0x93024002,0x61047012002,0x5a037002,0x8f013009,0x5d034002,0x31016002,0x8906505d010002002,0x8406505d002002,0x6505d016002,0x41014002,0x5101e002] ++ [0x6b01e002,0x7001e003002,0x8321e003002,0x7e01e003002,0x6d21e003002,0x7c01e003002,0x7801e003002,0x8c07f002,0x8e079062002,0x98089002,0x8301c002,0x3d013101,0x9f094002]
noncomputable def q152 : List ℕ := [0x1812d6004f9a49e,0x1822d6004f99c9e,0x3265ac00af840a8fe,0x19416700040b478,0x19ead6004e42022,0x1e12d600171fc9a,0x1ebbc600080c46c,0x1edbd4000a8c466,0x10056b00044a6,0x22116700040b076,0x22a2d600081e866,0x11a8b4000248e,0x38c918c000978a1c,0xa5e4b896d2fc83018038e917c2da0364599a42a8616b00050663170787c5,0x52f2604b896d2f80c2f8034c99923348616b0005066317078622,0x9b6b3165b504000ae622a9679e1a,0x9a4e3fa036472080007cae62e1954b3cf,0x8a54000b435cb1a8dc7a2f198fc7639,0x14b6a05f4a8a4a6a3128c903948c4df80e4b46714428554a765312612da20c06c8c9168550c019358ca9bf2425ac00e40a0cc626977387c5,0x3e9006045c738d69ea0d2f97e7d0e7dcf00c8c6fb9f6bf53be629b600e6de6690a9985ac0014198c42de0f179623,0x250bce43e90029812e25b4be74e2335e43c8ccb7a32664b59e30005066317344410,0x1246ed94f117c01924cb7a3246687999193924394598411d466a23019358ca9bf35e78c00f37939028331885bc2,0x91edb1b793791b2310c2aa0326b19537e0079b90283318b87c1,0x49010a8da49b324626fc0725a338a2142aa53b2988b680d9162202dc959289090aa180326b19537e0079bc9c814198c4d2,0x4951243dc0e496726e813b819358ca9bf003cde4e40a0cc62,0x923501c9c8e59c54e69a4bf96d01b22caf13c1f00524b81988c6b0d199842a8611c32a658df801e6f27205066,0xdd80c96502b261bf32a33200f37939028,0x617a2f3786f5001d94ba6c44a0,0xc47e648f5001d94ba6d269e,0x8180620d1b303326e4d3c37b2f5001d9eda5cba22,0x1a7dcb680e91600e1f144625,0x19428824d0803b624,0x33069691a88066364e1a093b2788295b2b403e4c803cde4e470cc7d0,0xa2bd3500031f44ba9e,0x5d40a40355a0031f44ba2a,0x51692bc03306a50ca03400031f47b622,0x5d4f2b456679009bc854e994c596d01aaa5522a349e639d7014868e9dd31a53480548810b1fe00f27238dc33398fa3c4,0xb281593c6c001e6f2720ce24,0xa1a5348054b2ca234127651c9f01f26652003cde4e470cce63,0x666ebc92f4834b8030368183b515a2aa2945a64d6997c2e09896b3d40079391c6310883464,0x14f80266ea80e425e906970c680c938194a716502b29918a622f80356999732664807c992cd2956b003cde4e470cce22,0x60c6c568aa6900a91221727653a2d4532965200f932f5001e6f27238667,0x31a061039fa35f274a991403306a4322d4526acd63d40079391c6e19984662,0x1140332760d20780663401e4e471b869f5088cc696,0x20d0197b045214c9d908c78c70142eb2aa4fca901f264d19ab3592a001e6f27238623,0x2927d311cc01a990d01973252acd1ca893200f379391c3,0x154c8690c6c9c34000e9f6fb222,0x622aa29028f64d298d348f5001d1ec991325d,0x7a50a409c84548a8cc74ae5e6065d63a774c6c8b70039fd1edf644064,0x8346a80cc273586ac0acaf01d2b64f0ac18e320620c11792b007c990079bc9c8,0x63a42000b8fe,0x4b19430a6433d8000aba266,0x4de916e01cea5d42a45466800025e2f3e025c,0x1f20389c0061df3145a56fbb578e00157878220,0x2de04a441d33d200e693c8e492c1149610,0x93583c40325aa353267a40017e6f049e4724888b045,0x389c0f900c6cb2d809993322dac074b47f88a113b5e42682250cb3852369ee0159642b01c0e11c0350b496b32ab7dda80f2d8f1c084b00079bc9c2,0x18d392b68b880246afa59da8c66e71a4180c100054cb16932a03cb61932f8984069922d4042584b75ac00f37904458,0x49c2b656a01ca14c472a5c00d340648b500f2d8042584b70079bc822,0x13752ea1522a3942988c580055cfe89648a1a] ++ [0x247a274265a8002ae1f3cb262,0x4ba01b01d27ca19765a8002ae1f3fa259,0x29e02ea9c06aa855293cc716a55e001570fae8145a1d1e5c,0x1762a6d63e2164140044f5d028b43a3cbc1c,0x5b6ef806cbe31a06114ca1818f665ebc83e0f48f21be9790a49712c7b80565912a2472765ccb736603de3aaf32a5b0b596a0212c1ea003cde4,0x4ecd4f98d02eee4b8818660cbd31229514fa59da8c943031ecc2d38d2f40612f25a49c2a015790941309d22f85b4b499555e6ccdf1e43e0f1d6b3d40079b8c2a2c713861a,0x81c05c968157b10a4dabc83f71f10b20a318655579be3c87c1e3803cdc615163881c,0xd9805aa60803cdc61516389c3,0x9c00e00c14afae283f6964054118ab9845a4caadf76afcc01e6e30a8b1c4,0x84e6a8073322d600151578a66,0x387c93800c6cb00e5b01819c3746d9695beed4d9bc73fcaad5619357cf0e061a07a800e30a8b1d21170b83d0,0x16501c1a72d8e43e9004b696cc834b89c0b4adf76a7f955aac943314d018d524b5801c615163a422e17052c10,0x22740e00007a3f1b8d45a2f188e79668,0x44e79c202d31c648d096d055e7bf787cd95e8a1941879cf31e23c2780064c63e85a4ff203556ab1f8bf27e664cec1d178f286629a078c86801c6151603bd21170b8296,0x3928dcb8a3196c3440c4c89433141b9693667f955aac916054caabe787030d000e7a50a5ee4c475a7c1e3cc32d6f5001e6e30a8b1c2,0x9412da5b320d2e2d6000a8b022311e0bc10,0x3cb3165adc00794549078979da2e,0x1c886f756fbb5000abc22c,0x4cb59a046662540ea1fd2980c994634e49712e06713119f97e5a501bf17e4fcc0a995326a48073d2852f72623ad3e0f1cbe2dd01b324b548b9865ac01e6e30a8b062,0x15596c0603d9cb8072866680d993031e1abe340039e94297b80566248b986eb4f82ac5567f8b496a2d6654d9bc77a800f37185458,0x26f03855d6fbb594206201a6257d030d01b378ef0d383d40071854220d11421d2,0x36f30002aefb258ac163afd7acb,0x227c4f334135c814f4a114326c776c6a14b327b005667a6e4da655e3ad60071854220d117be10,0x453b28845e9d52a01c852fb1f5bb254a765ec0150e21f03d80c9a25640c403942988e517c2d26556fbb5366f1e6719357cd51e1c0c340f5001e6e30a8441a,0x24d60f100c4e0d2c0e17143d0a5f597a39acc9333d888c054678df05e36cb49955beed4c980d2d4649e30038c2a1106fa1d8,0x1aa05409a644427d8fa98d03134cca9b378e640c8abe787030d000d2d4649ea0038c2a2c88837d0,0x1139e709aa00044371af2c5a2f188f4726c,0x8a7681605a6acc779efde1f47d7a2864f39e63c4784f01923b0d50e8bc77faff8fa3c64340015088c4ffeaf2d2c12,0x22a0d9d9ed69ed04c017e0193580c1541ac5580983746eff9fea27426821ee0159432ca6a00d9a5031e1b5457c680c9992322640b496a32a6cde3cce7a800f37185422,0x2509ed33a00157442032,0x2475cdd9ba30460401cd2092c8636,0x148b08a111aad000aba246,0x1285fe245000aba248,0x1487ad79112ad000aba24e,0x250c0748c0015083a244,0x7c80e27001877cc50d906e03a4e9222d25ad6fbb578f35c01e6e30aba5ce,0x166d0c75248cc8f4f6a42bf50232866c3c73686e0bc17e300d59e79d3676f39241873a875da040078c00e30aba5c210040ba311d92c99d1,0x4d58ab00307bd5101119636e6fb4980075cea187366f1cb717e300d3d41bef7b30319dbd4007185459e973f842008174964c,0x24c6cc21833a600150409643269179a32,0x26e010f000b3cf2896cae46,0x268950e800b3cf2896cae48,0x13436758094e39c400151679e512092c864d22f34b657,0x61f31f59c8c9e708ce1b66cde396e3a6921ea0038c2a2cf4b9fc2100413695259348bd0,0x35102c045b431d4923246847a7dcf6a42bf57fcff4094a19b13726dcda9caf1cda1b82f05f8c035669ea0df7bd9818f3ce9b3b79c922703c6007185459e973f8420081749645,0x26d26413f044c6f4b80005459e79442044,0x1c6808720f9df41a6026c9df4b497e880617be348739a73cb30185e4ef98a2dc0381b8ab2d25ae674d79bcb5801e6e30aba5c2,0x49e5e49d9d1378b5cce9ae00f371855d2,0xe27014a03006c0870262c099fc562ac95801823c13c94c0c7b203a58c032f30a5f5cb290cf61550159d335e671b378eed56f9952d65a8b4bd40079b8c2a,0x69c0a1b15780665000147d1ed880ba63,0x17601e5e0bbd772ed0326c801e551f6c2064,0x64d61ab0028fb666,0x27600c87e77cc5003caa3edf04c820,0x410050099a0322640074ee74ee98d29a402b3b64f02919027460cbf02106a75003cdc6e9f3cb3c2,0xa54ad94404275003cdc6e998fb622,0x62c0980d548a8d27ba674f0d001cf2cf0cc85c,0x256c9d296528830149e323e1a3a774c6c0d29a40213aa77803cdc6e9f3cb264,0x540c8006bf87a800e19983e5e,0x18b026035522a349e052799a355400e79678666e898caa1f,0xa43886e0030f44c61e,0xea40a4f49e73d4d18039e59e199ba263] ++ [0x2623980033188521a,0x8ba03647aaa0073cb3c333188361f,0x138e314626cf89ef255044f62961c276aaa02b3ca778108353a801e6e374f9e59,0x1763a6d80b4788e71d23ac768ef0e4e70127fef3c8790d2640623943a9db11889bce75eeb8c681579003a32c608a5136264388687dcef19702106a751be3c87a4ff22945af19ea003cdc6e9960c41e,0x8f605c87c8b3f46f8f22168f8d90da9c441400e3720b066ed23c3898,0xb41c83505a1041893107800b0620e0909412,0x217b6a0193f0fcc9d2260627dc3c3d8774c900d9eef224abd231a1c214cf39db0700841a9d48a516bd40079b8c58e19883e66,0x194525c5e497a419c8462031312612f803569993917274371130213a8d82d60079b8dc33107cc9d8,0x189fc6362b4553480567ecfa45a8a5ea003cdc6e99638662,0x27849d296418084ea0079b8dd3e198c4bd0,0x1e5d8bc177aee5da064878177571ba3680c790a9dd517c2da12006c9d86caa5279a097e0420d4ea37c790d81b2868eb9d3803cdc62c70cc85c,0x29406801b034a6927f803cdc6e99638664,0xea29d8be9760a30e300c024ea939a612fe5f09900d9671621b40763c93c0a4f39ea52c384299db072231a302b40a7f8108353a8f49fe9f2b5801e6e374f9fc3,0x214cb396200e7f144a5c,0x199baf24bd20d49a370188c5b2cb65a6a48c99fe89d13d6b000b1cde0990c422,0x4b52f4031233d287e77cc500ea0a0528244f89c694d20159db278148c816e27460d033fd3e40841a9d400f371ba7cf,0x13fa784ad32e0564eced93c5145e100a0c0420d4ea0079b8dd3,0x65691a80028fb65e,0x38bc6403038fe00f0cf8709e,0x1e5d8bc177aee5da066849c84bc98a5114a9386368400c2f8035699a032e64e4ec8b93c310331522a243283c1a0213aa5f803cdc6,0x6f0098122be572512625289a53997f3940358bb6c1e8ef1702bf88ebf64e019430ca99637e0205b0c6a3801f428c819132400f374845db,0x118530860e079833a34f6c4e7131f61ecb984ae24252fcc8b7001f4296b003cc22e78682060,0x52da5c4bc05286337906030be00d2c6584480f6a1664cc919a4308e1960102d803e852d60079ba422,0x24736c6de84c002811f3c3462,0x193b719c4c7db63095c28480a50e018748c597c3348e1960005023e0f3fa21a,0x1b6013896cb5091fd49c001473c3860,0xdb009b6f4268200a51049c7f406d0f2c6584480f64308e1960102d803e8550d0079ba5da,0x36c026938feb6f42682006814a1e4d02c13893a3d00c2f357806688d0d42a8619532b658de1bcb7e0205b0c6a3801f429ea003cdd2,0x25b2311d21011b80d6dedcdb623c3348600816c88d3b40ad12332df807d0a6bc00f306cc458,0x12101c9243987b840166e4dd00102d89de76815a24665bf00fa1400f318847c2,0x9bcf893b4519936ea268550c0102d93b40ad12332df807d0a007983662,0x3e605c0993a266d8ce21b5790d922eb739171f1272164147f4c600d1e00528aa1542e8611c32c0205b0d1aaa9da056891996fc03e85003cc1b,0x1320252754a33242b118bfa7363e9a60e27239745878014346cb11c0102d93b40ad12332df807d0a00798c655,0x53a7180605793ad69b75171e0050cd215470cb00816c3473b40ad12332df807d0a2f874a8b003cc63,0xd2554ad24562ac652d21d2c26a52ea602d4959dadf80816c5389640ad1233203e8523177c5c131518a2cb5801e62c70e72d2,0xda3b45ccd4088911080728ca9b4a8a697b3937409de76b7e3b2a953199c4b4c95dc32951ca5518bbe2e098a8b49502b448ccd180205b007d0a5ac00f31638639,0xbf000bb351494df4a8c4a403e852615248c5df1704c54628b2d600798b038,0x800328d42fa368c5df19a0205b276815a24665bf00fa145f0e91704c54628b003cc58,0x4de4ed1491c729b751c4c54628b4ed554056890106fc854cc96c01f42801e6,0x1564ed0e42a000d70f806211f23b428,0x74f23c0a85f0c873007d1e8a4729099cb00068b3c3e011391da,0x1d3c8f02a108221cc01f149099cb93b27a8f9ca00068b3c3e01139029,0x65bb37e6554828f800b3c3e006889c8,0x1300a80f93b21a5d9952d85ac0852139472c001a2cf0f8044,0x49d9441303b0782d603cb600387c0318ab9dd2,0x4905108bc0e0710f92b53b1d493a9d54204b0ef0a5f5bb254a766593d802b48c0617c3a4ea8b59955beed40796c0006b8611318e455ce,0x4905108bc0e0710f80613b3c35beed40796c366f1cecaa5764fadecc0c962751424297b0f50001ae00e45497e81987622,0x4d58ab25600602749da4b031eca759630a5ec2aa3165ae0180f2d86cde3cbaa4898a9100c2f8749d53d400068b3c3088e45466,0x24e50493a1e43d04d02b49a5d52401f00cca96c2d698a9100c2f8749d50003459e1844722a,0x2568600c418401c0e471845d0,0x1434a6900a8649454a0d00038063e419f8c22,0x3201593c6c001c0e419f8c24,0x149e2694d201508810e4ed2aa52002cf0f8063e473ccfc6,0x15e0190281642b01083400e018c565f4f977a5c4,0x6d7d2f95febf94d2f67229e18fad6000685022efafc8c2e,0x6dbeb7b6f4df24852d4ece453aa7863e67a6cb09600b904108e10e0525117f4e6030be1d27548e14d2f6658d516b000344b0898c73c81474845d1,0x24e08b1194ba4ed2c31a0559632a470854cc80fa5698a9100c2f8749d5010a4e000d167864b088e79e67,0x9c8078120c421934cf638b3b60e446a5e5fd39a62a44030be1d27540420d52700068b3c32584473cf,0xcca4e8156dc854cc80f0aa2282f800b3c3e07239dda,0x61798890326340ab796f0cad952383333b5ea00381c851f3bb628] ++ [0x12769484201f4ca76c9ea634c20d010a4e98a9100c2f8749d50003459e192c2239,0x127421529a56002cf0f8063e40978c67,0x106a76bd800407b666,0x8b03005179b090326340ab1f6fcde5bc32c656ca91c19901f4d29ac9e4c54893c3d400068b3c3e040791db,0x282318481563ecb11c19901f4ad31522a62000d16787c07ff23b467,0x9c80900f10c18a7b1c588d4de98d362fe9cd315220185f0e93aa8a6fa5462614f0fb2998003459e192c23c8,0x12724ed040f21e826cbaa4605407bd8806654b616b0214e1f65334c54880617c3a4ea8001a2cf0c9611,0x5600c4d15632766216b01e6cde3cb2807219ecc0c9630a4e616c0389c16fbb57d6f61ea00055c33306821c5,0x26ac5592b00304a08ed3a0389c29c98b5beed40796c366f1d554b22f4fae01c867b303258c297b0f50002ae1998b21a,0x470098188bafe4fe24e3fb27406cd4a765a8b580f2d86cde3aaa96500e433d98192c614bd87a8001570ccc59,0x34fd97da790a5ec16a000ab8666,0x42f3e2002c0709410,0x40e02e4915780f2d86f8f21f078e85a3e48b2d66d50500055d22c23c39d0,0x1e501c25605e07c0e55eb7dda80f2d86f8f21f078e85a3e48b2d66d50500055d22c23c3812,0xc681897c4688caaf01e5b0d9bc79165adecc0c49ef50002ae920516874787127cc,0x32a053e02550514ca1a7e93d269ee3d0774b49be3c87a4ff2ab5587c1e380055c1e91611e1c,0x18d994725df1712e0988002a2c0682062,0x4bd9424ac9349d99e72ea181c7689c0061d22f8036a13c87a47c0f21be2d25a8b5adf76af1c0796c02a65614bdca7a00157078658,0x46e50ce356a7540796c3160015748b21a31f10b648,0x8d8139b8b00eb00f2d862dd6bcd000aba4590d7110e4e,0x4ba23045c0796c000aba4590d11789cc,0x11b9c536957012a8d515e680f2d85fcc5a73a8e72c002ae9164344d2598f8887,0x10d812a8aeb9d2b27a91386a3c9d99e72cb580f2d8054ca97f4e69a5ee53d85e949a780055c32c8682063,0x2de0220708a92193a72a5da5a338989ff3fda9294941a7069e600bf00c3a45f0b496b5beed40796c7b80569e995a880015707861a,0x40d97c6340c3ae23e4821aa279768a55780f2d86cde3815a7a6564596b790631ecc0c49ef50002ae19643862,0xdfc089e53ce784f000c69301150a063fe5ccb49dd22c04d58a4e236ac00c12594203cb648b2d60569e99581900ea5d44366f1deca4f3fa036a516a7a80015707864a,0x176bad70008946a0d1e91eba1d0a4e,0xc6c4d240bc006ce5a5579dd42d1f1e418c36a828923ae78a04d58a4e236ac00c12594203cb648b2d60569e99581900ea5d44366f1deca4f3fa036a516a7a80015707864c,0x8b616fe05e3e9e56c479cf09e0018d24c418602553aa6cd9a98f14ea81375cac55801824a4908c11623728601d4b818f64dabc89171f127a4e49a859051fd3dc7a0ee98c01b52aa20157b94f4b496a2d66555780f2d86cde3bd4000ab83c3,0x7cc0606d8155546540796c366f1e6d18d446f66064587a800157088c56,0x38b749c02636c6a8a31b85ac0796c43c88155b808b1368c6a23aa000157088dd2,0xc7029c00981c142295f5cc440a056a8d509b4e0155a2043c5a4caadf76a03cb654f000ab8246,0x935b4480023914924be69049a50,0x1280c7f809d53696b74bb01e4fca013fa7d562ac9583c9030070520a614227c52adf76a03cb61b378f53ea94469645e9f5c0390cf66064b1852f61ea00055c12295ccdc4,0xc9a25f06f4d43e11400c00e75ad41589a2989552063d996300e14cb290cf60b496b01e5b0d9bc7a9ef50002ae0914ae66,0x1831aac5109b378ef50002aeca6d2a54,0x4cb72b201c0624e1b378ef35d7556818f668216b7a8001515f8bdbe7f64b297,0x4d401c98a5a403aae5ac6e0dd1aa36c0796c02b554cad4f000ab82452bf17a059,0x74c57a5560b580f2d953c0a995852f72aa80055c12295f8bd0,0x93834868cc896c680073d25585a40796ca9f5480a995852f724596b000ab824533f149e58,0x45a0b3b3daa0da79802fc0326b49c1ae3286b0d802689dff3fd4112851ab5434064cc89902d203cb654f7b8054cad5a9b9566aa80055c12295f8a22,0x243366fce64910bdf480871ae41f3be831ef412218d78e03cb654faa53726d9d369e030c51df2d2b58002ae0917a5d12c8807696,0x1f203836659ca17ea92eae2834e0030ef98a01d56ead4dcab25a4b5adf76af1c0796ca9e054cac297b9554002ae0914afc5,0x3e40713800c3be628b4adf76af1c5555d02b554ca80f2d953c002ae0914ae20,0xf901c4e0031c081386cea5522a32d2b7ddabc7000ab8257e7f84b25c,0x3e40713800c810e0409b6b41155a50c0c7b357eaf1695beed5e38a31522885555d02b554ca80f2d953c002ae0914ae59,0x217cb585c00239179a4f2c1243610,0x230cdb93a240400e58f47e371a8ec7214,0x2ec563cb6636a0044f5d028b43a3cbc7e,0x823588063d1406fc4b98002fc1e59606e3531044946a,0x320b43e0005f821d31044d838,0x89e13c0032b156580405de09cf2d2abcdf1e4406fc5f93f33e0f1cb980055c1ebf2cb08f0e9892c1125235226c,0x55a9640ac500ce01e5b0ff0005458e911785cc,0x12861b564018f44b4bf27e60015160224ae8f07966a,0x18acc8a650bd9774aa00bc307828b1579b337c790f83c77a800151603a112523fa3d9e0f5f966c,0x2d042b4d6813c2a0110a9146039e423539c5c8091772d603cb61e9ac359c06a0a2d4ab0ff2612e0aacb7bc6000a8b1d2ea9fcf26f3e9c4ee75,0x1c88af2808ccc01cf4a14bdc9640d41102e054032384054568a8f13cf3825a4b5adf76a03cb62037e2fc9f98005458e97082274,0x7222bca5beed4002a2c7844438,0x69e5ac558c0015163bab759a9d6aa957ae556ad,0xb280e4090235b11eccc524038c6bd20310a514bdc943031eccb2a080d41102e05a0a81900c814805e724a3cc5a4b5adf76a03cb61b378e80df8bf27e6f510d0005458e97082276] ++ [0x18810f097e0005f822e,0x173022049d1369404002693c7a47248fc6e35178e45bcde59048614,0x3e95aab197582b128f29db55e6f8f21f078e8310c8005458e923fafd53a9dc2432,0x128603b650245cc08d713ce032b816f2ef5bab59e93fc80d55aac7e2fc9f9d4fade5a4002a2c74b823916a3fa3d7e6f2faa11,0xf280e0aa5beed40796ca9e9c0002ae0843a5c4,0x3930ba641c801cf4a149717b95766248bae65ac0796c75a7c1e3d4f692fcc002a2c70421d2,0x38295f5cc4964056ba27032ab7dda80f2d8eb4f83c7a9e00151638210,0xc8a0fd8b4bf3aea00151638266,0x3e95a80c41782704a0a22994229c548a3818f64074363265ac0796c366f1de94297b95aeb7015aec656a7d757a800151638214,0x56a833060fc1eb0247aa0398e9430fab90a713c280540a301e5b0f49fe556ab0bbd6b2df5baa7d42790f4a14bdc02b5d8ca9e0432032bbd752d2001516383c4,0x250cc580ed940755aaf0032bbbd2852055ee576aeb53cb496b32a03cb61fe000a8b1c1,0xaee683e40229526629546267d29bb877cb6cca26201b2f96c2d531a06131a29818f6650cbd0921482805109a14cb52af01e5b0d99be3c880df8bf27e67c1e3d79790f4a14bdca7ab59ea000545808f4b87c4,0xfc06c0f3e4882aed66acc596b700796caf2a4930add4c6ee0b83b676ea551898d3925c5312d6000a8b1d211068c42e,0x7d03533168ad059eb380796c58ab1abca6a52d21d63a925ac0015163a4225a979722c,0x38b0d612df76a0015243c2aa,0x4d0592b20002a482f58ebf60b27beac,0x4d0588a66b6d7eafa1d0398720235f163a9c31aa6d4aa9776eed8e4bb84a88c4b89704a75eccf99c4c550d3180f2d880df8bf27e75e53529252d21d6b0005458e90883462,0x3c81894300ebfc0c786af8d000d93b22cb516b01e5b0d9bc7af2f50002a2c74b87c5,0xf400dac350e50cbdaf41402684ab00f21e94297b94f4b500f2d86f8f21fe556ab0f83c7af20015163a5c3,0x122de5deb756bac28c51bd7f01cf4a14bdc9432ca8202b0440b816d812d603cb61e93fcaad56579000a8b1d2,0x10cc4a7b2c80ad82af2eb4f819578e03cb60005458,0x55705e0b0108308074f65948655403cb6583000ab8066,0x4cc8b6b01c5aec1a0842689c002ae7f14c421,0x8bd5732f580e3ca8c48ad0f9895beed4002ae5f846e35100cc7e40,0x2492001cd2393c9220209149a4b,0x1e7c4f85f03df7ac071f281b582f916e2df76ab556c3cc000abbfe5f0af4bc2029129962e,0x1c7acf75eaadf76a0015784402c,0x162008bdeb125ccba1ff000abbfcbf2f857a371a9784052198fc9439,0x1c7acf29ccadf76a00157844038,0x2cfa9a01b43705e1e3003aa71101b4f26f399d4ee4c,0x5879bb631e7248b1562de7d8663ac71e03ee7daf6a42bf52f1614fa18daaeff1ff3fd4c684e50cdca09544158350440d81882e05a0a81a0330645ac0796cb06056c2195000ab81c2,0x14893100da965aac1d8d000ab8062,0x12728249d09a1e43d4bca4700ec758d02b610b599501e5b2c180055c0,0x3e603155c6d8dc943031ecd042d603cb61b378f60ea7d8f806f50002a31f4b8bcf,0x2b040775160ec7800545c,0xaae36c6a8a31b803cb6583a9f63e01ca1b22001518cafd2,0xac009818aac2845200e2f2f600ad929a872e24a26ac05acca80f2d86cde3d83a9f63decc0c807286c8bd4000a8c657,0x2c80d5146055555939426540796ca9f63ec88005463,0xa496180e0382886c9c74e004c062462e3125b4b6544c056b022790c84d04594a9f63ec180f76ab7cca96c2d65a4002a,0x2165401c9,0x83565400a2,0xc880e026fd5042130018b9fc512964aa53,0xd89a76d76600ca2135127acb800c5cfedf14b25e,0x2320187b4fbd7980e0332724d98db3259914a2d93cf52cb800c5cfedf678a59,0x2b58013c9d4fa6d38,0x6b5801629e4fac15e,0x8b58015eb058ac966,0xcb5801929e4fa7538,0xeb5801929e4fa7594,0x12b580192b058ac966,0x1678c00369a7aa77359bcf275389fcfa73,0x61ea00126974df653295,0xcd970076d3ea1,0x7e8e801fafb7bbe5eaf3,0x20b2c00e171b81c4,0x24b2c00e1703b5c4,0x25b2c00e171b81ce,0x26b2c00e171b81d0,0x27b2c00e171b81d8,0x28b2c00e171b81da] ++ [0x39b2c00ed70b81ca,0x3ab2c00e1703b5cc,0x3bb2c00e1703a1da,0x3cb2c00e174b81d8,0x3db2c00e174b81da,0x3eb2c00ed70b81e0,0x3fb2c00ed70b81e2,0x42b2c00e071b89ce,0x43b2c00e071ba1c4,0x44b2c00e074b8dc4,0x45b2c00e071b89d6,0x46b2c00e370389d8,0x47b2c00e071b89da,0x57b2c00e8703b5c4,0x5cb2c00e3703b1ca,0x5db2c00e071bb5ca,0x5eb2c00e071b99da,0x5fb2c00e071bb5ce,0x62b2c00e071ba1da,0x63b2c00e074b8dd8,0x64b2c00e074b8dda,0x67b2c00e071bb5d4,0x68b2c00e071bb5d6,0x69b2c00e071bb5d8,0x6ab2c00e3703b1dc,0x6bb2c00e3703b1de,0x6cb2c00e3703b1e0,0x6fb2c00e071bb5e0,0x81b2c00e8703b5ca,0x82b2c00e970395da,0x83b2c00e076b95dc,0x84b2c00e076b95e0,0x8cb2c00e9703a1da,0x8db2c00e076ba1de,0x8eb2c00e9703b5de,0x8fb2c00e9703c1da,0x91b2c00e076bc1de,0x93b2c00e171b89ca,0x94b2c00e171b89cc,0x95b2c00e171b89ce,0x96b2c00e171ba1c4,0x97b2c00e174b8dc4,0x98b2c00e370b89d4,0x99b2c00e171b89d8,0x9ab2c00e171bb5c4,0x9bb2c00e171b89e0,0x9cb2c00e370b89e4,0xadb2c00e270bb5ca,0xaeb2c00e270bb5cc,0xafb2c00e770b89da,0xb0b2c00e870b89da,0xb1b2c00e970b89d8,0xb2b2c00e970b89da,0xb4b2c00e171bb5ca,0xb5b2c00e171bb1cc,0xb6b2c00e171bb5cc,0xb8b2c00e970b8dce,0xb9b2c00e171b9dd8,0xbab2c00e370b9dda,0xbbb2c00e171b9de4] ++ [0xbdb2c00e171ba5d0,0xbeb2c00e171ba1d8,0xbfb2c00e171ba1da,0xc0b2c00e370ba1e4,0xc2b2c00e174b8dd8,0xc3b2c00e174b8dda,0xc5b2c00e171bb5d4,0xc6b2c00e171bb5d8,0xc7b2c00e171bc9d8,0xe2b2c00ed70b99ca,0xe3b2c00e970b95d8,0xe4b2c00e970bb5ca,0xe7b2c00e970b99da,0xe8b2c00ed70b99d4,0xebb2c00e870b9dda,0xecb2c00e970b9dd8,0xedb2c00e970b9dda,0xeeb2c00e870ba5d8,0xefb2c00e970ba1da,0xf1b2c00e174bb5d4,0xf2b2c00e174bb5d8,0xf3b2c00e970bb1e0,0xf5b2c00e174bb5de,0xf9b2c00e871b89cc,0xfab2c00e271bb5cc,0xfbb2c00e771ba1c4,0xfcb2c00e971b89ce,0xfdb2c00e37139dd8,0xfeb2c00e373bb5c4,0x101b2c00e3743a5c4,0x102b2c00e374389d6,0x103b2c00e871b89d8,0x104b2c00e871b89da,0x105b2c00e374389e4,0x107b2c00e971b89d6,0x108b2c00e374b89d8,0x109b2c00e971b89da,0x10ab2c00e971b89e0,0x10db2c00e271bb5d4,0x10eb2c00e271bb1d6,0x10fb2c00e271bb5d6,0x111b2c00e271bb5d8,0x130b2c00e273bb5ca,0x131b2c00e274399da,0x133b2c00ed713a1ce,0x134b2c00e274b9dd8,0x135b2c00e274bb5ce,0x136b2c00e7713adda,0x138b2c00e874b89d8,0x139b2c00e874bb5c4,0x13ab2c00e2743b5d6,0x13bb2c00e274bb5de,0x13db2c00e871bb5ca,0x13eb2c00e871b99da,0x13fb2c00e971b99da,0x140b2c00ed71bb1cc,0x141b2c00e871b9dd8,0x142b2c00e871b9dda,0x143b2c00e971b9dda,0x144b2c00e771bb5d8] ++ [0x146b2c00e874b8dd8,0x147b2c00e971ba1da,0x148b2c00e871bb5d8,0x149b2c00e871bb1e0,0x14cb2c00e971bb1da,0x14db2c00e971bb1e0,0x14eb2c00e971bb1e4,0x14fb2c00e374bb5de,0x150b2c00e971bb5e4,0x15cb2c00e874b99d8,0x15db2c00e974399da,0x15fb2c00e874b9dd8,0x160b2c00e874b9dda,0x162b2c00e9743b5de,0x164b2c00ed74bc9de,0xe6bc6001b8cc22,0x7990d0002476,0x1193c6000a0a876,0x51cb58001a330a0442e,0xa556b00044c8,0xa596b00044b2,0x14bad60006894b4,0x14c2d60006850a8,0xa696b00050c0,0x536b58001a110c49538,0x29c5ac00110697139,0xc62ca80034fa,0x1903d400198346e,0x3bdb2e002504044aa,0x1072ca800ccfe,0x251d96007138dc33398fa3e4,0x9d765c01d131977b620,0x13b6cb803b666,0x9dd65c01e5e0f6cc820,0x27dd9600718cc1ced161308f,0x1422cb803b65e,0x28f5960006b87c01198851da,0xa5365801c0e319cc622,0x29659500700c65f4f977a5c4,0x29a5960016787c61298f8067,0x110214bd201d68e4e49b2cc8a516c9e0018bb7d9e2960ca97,0x1918c6803b696,0x8ad2bb25e4cb35752f5decbc65980062e8f0ba5c6,0x15fb6c000a14058,0x45cf39f506d3cc017e01918cc536b890a890e5986dd9397581cbf97daef5f1b5d6897ec2b5e68a51699a42acadc9ba031a8e00062e174850a0,0xb48e758cb9c742e6c0618a734dae245986dc6690a800c428e0f179e59,0xb36a2a41aea4bc71949a610188ddb2a3196ca48c980e6d8cfd1e23eca17cefbddfb5f68f27b2a42a66807e4d6bc003174785d2,0x166d2fa5c906ba80643e7d2669b9c506a6dbdb6000c428331638238,0x505686cddf469cd554825f4b920e49aea390a4616b56c686dd469c475aa4b1936f6d8003170bb428331607210,0x2270cedda198f354dba8d3898c800661e8fc6e3543088ee2f1c8b4627d359d7abcb,0xbe1952fa4b679ed95e8a193ce788f000cca794ab7b5e33511901bf1478a3e2835375adbf1a36c0018b85da14198b1c1,0x2318a02a2b312001e8fc6e35e58b47240,0x248d4004f249348e2221f348245,0x46f241182316526172be566bd118f4a037e28f147b536de5bf1a36c48400310a0cc58e5f35a439,0xeb89710e1d1d239674ce59c2340248c59e236cb124c0e5acb576c2d8e552df8d1b7b6c4787a5af3937409de23000c5c2ed0a0cc58,0x2d238b480e31c542770c00310a0cc20,0xcb403ad3215664dbb2c800c5c2ed0a0cdc0,0x450018d5cf11d3334001419b8240,0x17700980e6d6e04c5208426003170bb4252c9544612,0x26ca0002376aed80385da208e46a2f168c47e331d92c7bc4] ++ [0x587be08fd23a4692403b2f37485ea0cf6b4269e600bf00c8a0d78cd446c819732de5d664dbb2ca150018b85da141987235,0x2ed80e02518dafb348446f4c335e42a003170bb4282488c8234,0x2d236d708e09c2b8383697c0062141982050,0x2ce38e71afa1b5800c428084fa7852,0x1770070137eb98b30a5f7d20332fc50cc19772e65b664dbb2cc4602a854cd19941084c0062e174fb428,0x108d9802682109800c5cfe2954b253,0x10b2d238d83ee4120a4366322613be86d669b3233b85c003173f8a660d8e0aa10,0x636d12073f46bd14a2d0018bb224,0x19d80c46eb4cc9800c5c10d8e02622,0xcca030d143f3be03b33c3e916003173f8bc1129983638,0x187b0e04617a833a6600bf39f69e03231bee7dafd523a467a50fcef98a6bd11a14e400018b97cde09987220,0x8b4f682a0cf69802fcd500062e5bfc72221b8d4b210,0x1951e7c7d7a2864f3e333c4784f000ccd52d918b504e88791ba5d664d516999301d9a7344f7c81119af000c429e7f2f9bc5eaf044a66,0x115a57015cd799ad55eebdb75ef15e0bca03f31966ca2003174785da,0xa0b6600736b74e0031094c9cfe6f178221,0x644cdb6a6f7dd6bc37925700f8ac6640ae4393d9b3289660018ba3c2,0x3cbb1782ef5dcbb6d1d09c538a00ac1eb3ca292f25c90671b21a613948c53149c31b918b3000c5c6ed8883410,0x1a8c31115bc90666ae71bb5490e670cf9bb37a80d62ac63958e21426ac798ed2a2314c400310883439eef2cc8d0,0x370861022e4c6003131d93df3230d8a2c,0x6d5daba57004738a574e20733842b85568cd90154a9716e25b9b7d70d2980ccdf2731b203770634e51bd3765c32319f338988be00d6a8b4ccb993917274b326393d90c0062e1f1bb7c5,0x115a57015b6d6d0b3643ce59b80062e8f1bb7c0,0x2574562cc0031747b264,0x3becde5c006262754748be000c5c6edf04b01a,0x5a231b1961c22945a0031765321e,0x119ad1da29368a516800c5dbeca643897,0x25f43b35a6373bbc83180373a9e437d9d80062e1f1bb7c1ecf5d3258,0xb446360ea2191f9e33b2134528b40062e1f1bb7c1ecf5f9e99,0xb46c9179803b698,0xcf380704815ce990f3966ece79e80062e8f1bb7d9,0xbb2136af223e21641463006e7556c790df48f75d0d1d3815c1d80b0567bce79cb21a13cdc00317478ddb,0x3362f1277369b00018b87c5e7f079a64,0x34fb98c0070c3620,0x327e53e3f322cf61dd01b3e27bc8c0018b87c5e7f04cc1f,0x49d3bc65f3f80387c5e798b8266,0x340015cfb89f0f5c2c458400062e1f1bb5d8,0x2ec74db5a18e91e239c758ed1de1c9ce0247a4f21be79e04dffbce75eeb9e46768e50ea38c608a514626c4c3ee82109b5e88c0031764cdcfeaf5f9a1e,0x48da1f3df37000c5d1337079e1a,0x6453693e2d143c4140374198d9e7a0affe0fc1ba0114a2dd039f337000c5d1e319b83cf,0x27b80d32f23245c9dc07a1333681cf99b80062e8f18cdc1,0x6584a607249ba072672a7ba6201ba0a45c9db7971adddbab6f706e06854ef99b40e7ccdc00317478c66,0x1691742e95ceb9972da231aa2d502ea38f66d4563f4bc972419c646272806262c7a984be00d5a665cc9c8b93b82edf815d0d9d333681cf88a516e6e0018ba3c6,0xb36a292da5e4b920ce42314c29880062140682022,0x615a1d277445a36ec030e917ccdc6690ab2a01fa1c0062e8f4b821a,0x19ead1615c2923db636f91664909a2945b9b90aa186566351c00fd0e0031747a41c,0xda2e66b241182574c78e97b19c4b46ecdeb2577067f1b253d10ef8b826200188501a2c77f96d2,0x368ed173354c78e97b000c42863f7d922c,0x920a274601cd1694f1b5c8b9d7374423133f68ddf36c770c95bb52237a6ecb86894b46713100dd159b90c32a726e8007e870018ba3d2,0xb9e07346242726e813be4391b9b80ae8d33203f43800c5d163889922c,0x1a4aa9580e5cab9324347259c798ed2a253c738db1c2c658a9631ae88462728cfc8d90f8dd3566e726e813be433b2a940ae8d3326712d32501fa1ddc1704c400317443422,0x2482833005f991611018dbe8764793ba3d92a5a338989529d93a45f33719a42b90321815d1a66407e870018ba21a,0x30b01791ed8ce21b586ad922eb739171f10b20a7900373f690c8605746a1842e854cc80fd0f9b909800c5d1,0x123f09c5d6e722c06a13d228550c000c41b14768cdc3,0x331df9d2200310a3b5c2,0x61802b22f4900dd27a44cca15430003106c51da,0x9160370be4fb44056d1e7ac87a50c6b2b6548e10c2153328a516e91001883628,0x19e700606c0b6cf39691cf4003171bb7c3,0xb459322a815bd179f4b67ac868a516e910018b8ddb,0x2ba033ee20c39892f4dbdc0fa5f48800c5c6,0x490c6ba300adccb9771c06253c6da20e519fd22664cd17c3a46712d1bb37ac95dc170b46dd93169565403f4c000c422,0x184e8749dd33a4ed1b76d2aca90a80fd31a440062] ++ [0x494a2694e4714e597f88d9034d00051cd33104aa1a,0x7cc0b8136c6d923e24e42c828febc801b9fb4dbaf75cdb90ba18554001470f9fd7e69988259,0x53a7180617c01b141ad3736a6db34e65c02b84b0ce13c316e0cc99a431a680028ed74387c4,0x59d5ee9f18801b4d6c358627a4f6a1187278506f113b63a5ecbd53680050220d043be32,0x14d29a434768cd15a2343cae75409af864e99f4f62fc5b8c29c81552872d3997f664db006b5a32264245c9dd3a6650aa18d34001476ba1c3,0x73b691ce39b6632240980c71f09cef98a2dc0399936e3348555500051c5e7f04cc59,0x39ad3d26d9a81bb815b5b7d6eedf9d3e6650ae9a000a3b5d0,0x1691cb394724e5dcab98ac30a4063d23be62ad7df361203a4ea3c65c7f8cd2157f6054d1814d428e196199d34001476b8a58,0x311b42d31a6b4b7fef3b4f3d340320993a91520d58ec314524001408bbfd54c169fc10,0x195dacc686b0788066a34630a4bd19a7f664cde000506011737bfd5e0a60b500,0x1bdcae045acc6867cd80f1c7d6b079cf11e13c0fedaa1bc8d2001418045cbe6969fe12,0x27664ea0c066a54f1a9009da2bef7eed7dfabfb7cef919a656de1bc98d424054d1999320644c980e352dbb51014d428e196215d34001476b8bc2,0x158530860e079d1a68c62c194269e626c493db7063ebe187d39612b894a00dd4c038d4b6ed4522d0aa1802a68c0a6a1470cb0cce9a000a3b5c5,0x34f2f8018c26879d22f803688615c35926efea702a68c0a6a13326690c238654cb34d00051da,0x37995c09a693969ccbfb176d8035de2e06b4644c848b93b8bb16617bf00517ec475796880ada3cf590f5418d6f2de19632b6548e10c215333a680028,0x1faa401c7,0x18d93991b11ca23412764f6aad3400edf17a5c3,0x117c0a3bc57803ad1e42941412f1de7d5727b4d6aa0076f8bd2,0x5e80292b4d01a434a05721eaad3400edf4f8422,0x5d807977aee5dabc0065eab5168cd9015c86628efc3f01dab75649ed5400edf1785d0,0xbb00f2ef5dcbb57800cbcd69e82014d5d0fcef98a01dab64f1a434b68cd9015d5990f5569a0076f8bc2,0x72134254ecc9c099c66768d40661fc4c72cbe4ad944b4cc99913200372449dd5f0ae155a3868e9dd31b202bab245c9ec87aab4d003b7c5,0x1c84d09401e1323359e3a,0x17601e5debb976af0007954010,0x191b1d11e7007042230,0x34ee9d20070c3e14,0x8640480b9fe3d279009ab0b44f65909b58cd1f127a4e42c828f400d914e05b13583c45f1d343489d13cc69a475ce9c0099e1f37afd9e79914012,0x6baa3d80335aeb4d6568e1a1b202b80302606c0b7fb045b3c879eb586aa0076f87d0,0x35d51ec0070c3e16,0x26dd4f24bec038240a9ad54c884d217b2ea0515e5a394093d2700d914e05b117cc87ac35b6aad3400edf0c3e12,0x2ea7959ab454e03554a4f31ceb9e44ae74f2bc0a9e437d6cadb5b5b6992a4f643cf5ac35b6aad3400edf0c3fc0,0x2ec03cbbd772ed5e168cd9641d6d90f586aad3400edf0c2064,0x26ea5d42a45460028f3cb25c,0x15001462caf2d1ca0d3400edf44345d,0x2d1eb2a12fa4e36bbd7980706015d7462f20eb6c87ac0066b9d6fae35a6aad3400edf0c3e1a,0x17601e5debb976af0b472812780dd7a0335ceb8d6fad320eb6c87ac35569a0076f861f,0x5a35792827ac37d7dadb4d003b7c3,0x2a102204a359e56b0788f000cadf742e8c4e89f01e1b43d95d75b3d5d3d630ae155a3364056ea643bb07a501bf1d676975feb0d35aa801db2c0447217,0x8df2b80add4c8775b3d5d3d7fac355003b616,0x5a18b9164fc1eb8b7168093cf8bc7a9063d16b0867199e2d8003360d613d3696eadd189d13cc740786d0f657015ba990eeb67aba7aff586aa0076c3658,0x2ec03cbbd772ed5e003360b81b4b7661b4aebad9eae9da3364056ea643d7fac355003b650,0x17601e5debb976af00185f360ec2d77b0e1b5a395c6c80add2bad766d2dd3ba9aff5867ac87aa801db,0xbab3568055d8d9f760a29463e953c7180900c56aa9d39a612fe5f35b80dbaf7ff07db7c16039e43d23d2790df18e34093d54b1e80f0da1bc3d8b0eb9d4c29963aab62000b858,0x1412ebde563daab62000b9c2,0x1aecc5e0301b277636c586ec79279a0d89aa8005c,0x7b3b1c009a,0xa1a5349a6b63803a264,0x52799a302bb2703e0bd35b1f556c40070c3fc4,0x22a1ccdb3bb449db2ba3535cf0daa17f4e672e231d954a7153497e300a0f206c8d34000d1992fcbecf342022,0xb4519cfd1af01db2c0661cc4b86ede81431b3ccd196d2f8749d56cad91aab6269ad8e000d70c3e66,0x2b074f2bec0f01b746c158326b4f49ed85a844f0a0de22764e2e9193b520269b4e349d6467ead1380602c25712e17f4b9171a12028634c5e2ac4989f15e210196fcbe3aa3a5b234d6c7d89aa8001ae1f17a45f,0x16bda04f2bec0dad44f49eddfa784d69a5e2276caec9cde01338cced1aa6d32127618ad85aa88d10a072f7b3406621c3b6ff1517c2fe62ce927375472f556c4d34000d70f8bd2,0xee5a2372f0f12c9d31bb24d81a402bb3b666ca4c3b23556c40006b861f,0x9eb81d84c9d898778cbecfd89aab4d00035c3,0xa800a63e34605764de9bd9b434d6c7d89aa8001a,0xb0e90e11a012e0c9e411bc3a604c064577a477cc516e01c9921222344281e14814c81119551a302bb26d55e2bcb7a6f669ad8faab620038bc2,0xd32f22e4eed10070f8a25,0x68c0a814c4f896d118d8ce81cfd1b035fa6b63ec4d55b200024,0x6d3da5b5001c5,0x305ec4d55b5401d2] ++ [0x303ec4d55b5401d0,0x2ebec4d55b5401c2,0x6cadb1b54001f,0xd93b5c0064,0x27aed7d35b640061,0x15dadb680067,0xd1edbdb800]
def q153 : List q0 := [(1,true),(7,false),(12,false),(19,false),(141,true)]

theorem q154 : q150.all q144 = true := by decide +kernel
theorem q155 : q151.all q138 = true := by decide +kernel
theorem q156 :
    let csK := (q150.map fun s => (Source.clause 222 s).map q0.key) ++ q151.map q148
    q35 (q28 ((q153.map q0.flip).map q0.key)) (q24 .empty 1 csK) (csK.length + 1) q152 = true := by
  decide +kernel

theorem q157 (idx : ℕ) (raw : q95) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hraw : ∀ t ∈ raw, t.1 < 9 := by decide)
    (hm : q142 raw ⟨idx, 1⟩ = true := by decide +kernel) :
    q44 q128 222 (fun j => q90 a j) (q104 a 9 222) idx = true ↔ q97 a raw = 0 :=
  q102 (k := 9) (by decide) q128 222 a h0 (q104 a 9 222) raw hraw ⟨idx, 1⟩ (q143 raw ⟨idx, 1⟩ hm)

theorem q158 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ 3 * a 1 = 2 * a 2)) →
    20 ≤ (q46 ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl ⟨c0, c1, c2, c3, c4⟩
  by_contra! hsmall
  let x : q37 8 := fun j => q90 a j
  have hx : ∀ j, 0 < x j := fun j => q93 ha (by have := j.isLt; omega)
  let v := q44 q128 222 x (q104 a 9 222)
  have hu : ∀ l ∈ q153, q5 v l := by
    have b1 : v 1 = true ↔ a 1 + a 2 = a 3 := by
      have hv := q157 1 [(1,1),(2,1),(3,-1)] a h0; norm_num [q97] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    have b7 : v 7 = true ↔ a 1 + a 3 = a 4 := by
      have hv := q157 7 [(1,1),(3,1),(4,-1)] a h0; norm_num [q97] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    have b12 : v 12 = true ↔ a 1 + a 4 = a 5 := by
      have hv := q157 12 [(1,1),(4,1),(5,-1)] a h0; norm_num [q97] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    have b19 : v 19 = true ↔ a 1 + a 6 = a 7 := by
      have hv := q157 19 [(1,1),(6,1),(7,-1)] a h0; norm_num [q97] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    have b141 : v 141 = true ↔ 3 * a 1 = 2 * a 2 := by
      have hv := q157 141 [(1,3),(2,-2)] a h0; norm_num [q97] at hv; exact ⟨fun h => by have := hv.1 h; omega, fun h => hv.2 (by omega)⟩
    intro lit hmem
    simp only [q153, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact b1.2 c0
    · exact Bool.eq_false_iff.2 fun h => c1 (b7.1 h)
    · exact Bool.eq_false_iff.2 fun h => c2 (b12.1 h)
    · exact Bool.eq_false_iff.2 fun h => c3 (b19.1 h)
    · exact b141.2 c4
  refine q36 v _ ?_ _ _ q152 (q25 v .empty 1 _ trivial ?_) q156
  · apply q29 v _ 0 (fun l hl => by simp at hl)
    intro k hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hl
    rw [q15]
    exact q17 (hu u hu')
  · intro kc hkc
    rcases List.mem_append.mp hkc with hs' | hcf
    · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hs'
      exact q21 (Source.sat (by decide) a ha h0 hg hl hsmall (by omega) q128 222 s
        (q145 s (List.all_eq_true.mp q154 s hsm)))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hcf
      rw [q149]
      exact q21 (q45 q128 222 x hx (q104 a 9 222) (q137 w)
        (q139 w (List.all_eq_true.mp q155 w hw)))

end FLTrial

theorem OMA.solution : OMA.R_arxiv_2402_01471_R3_H4_R1_H3_R1_H4_R1.H2 := FLTrial.q158
