import OMAStatements.S_oeis_a000105
import Mathlib

/-!
# Almost all free polyominoes are holey (OEIS A000105 / A000104)

-- Credit: @carterleffen

We prove that the fraction of hole-free (simply connected) free polyominoes among all free
polyominoes of size `n` tends to `0` as `n → ∞`, proving John Mason's conjecture directly via
Madras's (1999) pattern theorem for lattice animals specialized to a 1-cell hole.

## Proof outline
1. **Canonical fixed representatives and `D_4` reduction:** Represent translation classes of
   polyominoes canonically by fixing their lexicographically smallest cell at `(0, 0)`, bound
   hole-free free polyominoes by canonical fixed polyominoes avoiding 1-cell holes, and bound all
   canonical fixed polyominoes by `8` times the free polyomino count.
2. **Supermultiplicativity and exponential bound:** Lexicographic concatenation yields
   `a (n + m) ≥ a n * a m`, and max-distance leaf deletion constructs a 4-neighbor walk of length
   `2n - 1` covering any `n`-cell polyomino, yielding `a n ≤ 16 ^ n`.
3. **Growth rate via Fekete's lemma:** Applying `Subadditive.tendsto_lim` to `-Real.log (a n)`
   yields a growth rate `1 ≤ lam ≤ 16` with `a m ≤ lam ^ m` for all `m ≥ 1` and
   `a n ≥ (lam * Real.exp (-ε)) ^ n` eventually for every `ε > 0`.
4. **Greedy L-infinity packing and local 1-cell hole surgery:** Every `n`-cell polyomino contains
   `n / 81` cells pairwise outside `[-4, 4]^2` of each other. Replacing the `[-2, 2]^2` box around
   `k` chosen cells by the punctured ring `[-2, 2]^2 \ {(0, 0)}` preserves 4-connectivity, shifts
   cardinality into `[n - k, n + 23 * k]`, and creates at most `49 * k` 1-cell holes when starting
   from a polyomino avoiding 1-cell holes.
5. **Double counting and asymptotic finish:** Each canonical surgery image has fiber cardinality at
   most `2 ^ (74 * k)`. Choosing `M = 2 ^ 167`, `R = 81 * M`, and `k = n / R`, the elementary
   inequality `M * k ≤ r → M ^ k ≤ r.choose k` provides exponential decay `2 ^ (-k)`, overcoming
   the subexponential deficit from Fekete's lemma.
-/

namespace OMA.Proof_oeis_a000105

open OMA.S_oeis_a000105
open scoped Classical

noncomputable section

-- ### Section 1: Basic grid adjacency, paths, translations, and lexicographic order

def shift (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.image (fun p => p + d)

def Step (S : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p ∈ S ∧ q ∈ S ∧ gridAdj p q

def Path (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (Step S) a b

def Conn (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Path S a b

def q109 (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ c : ℤ × ℤ, c ∉ S → ∃ q : ℤ × ℤ, q ∉ S ∧ gridAdj c q

lemma q60 {p q : ℤ × ℤ} (h : gridAdj p q) : gridAdj q p := by
  unfold gridAdj at h ⊢
  omega

lemma q63 (p q d : ℤ × ℤ) : gridAdj (p + d) (q + d) ↔ gridAdj p q := by
  unfold gridAdj
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma q25 {p q : ℤ × ℤ} (h : gridAdj p q) :
    q.1 - p.1 ≤ 1 ∧ p.1 - q.1 ≤ 1 ∧ q.2 - p.2 ≤ 1 ∧ p.2 - q.2 ≤ 1 := by
  unfold gridAdj at h
  omega

lemma q26 (d : ℤ × ℤ) : Function.Injective (fun p : ℤ × ℤ => p + d) := by
  intro a b hab
  exact add_right_cancel hab

lemma q78 (S : Finset (ℤ × ℤ)) : shift 0 S = S := by
  simp [shift]

lemma q67 (d e : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    shift e (shift d S) = shift (d + e) S := by
  simp only [shift, Finset.image_image]
  congr 1
  funext p
  simp [add_assoc]

lemma mem_shift {d : ℤ × ℤ} {S : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ shift d S ↔ q - d ∈ S := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨q - d, h, sub_add_cancel q d⟩

lemma add_mem_shift {d : ℤ × ℤ} {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p + d ∈ shift d S ↔ p ∈ S := by
  rw [mem_shift, add_sub_cancel_right]

lemma q74 (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) : (shift d S).card = S.card :=
  Finset.card_image_of_injective S (q26 d)

lemma q61 (d : ℤ × ℤ) (A B : Finset (ℤ × ℤ)) :
    shift d (A ∪ B) = shift d A ∪ shift d B :=
  Finset.image_union A B

lemma q64 (d : ℤ × ℤ) (A B : Finset (ℤ × ℤ)) :
    shift d (A \ B) = shift d A \ shift d B :=
  Finset.image_sdiff _ _ (q26 d)

lemma q62 (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    shift d (S.erase p) = (shift d S).erase (p + d) :=
  Finset.image_erase (q26 d) S p

lemma q89 {S : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Path S a b) : Path S b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, q60 hbc.2.2⟩ ih

lemma q81 {S T : Finset (ℤ × ℤ)} (hsub : S ⊆ T) {a b : ℤ × ℤ} (h : Path S a b) :
    Path T a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hsub hbc.1, hsub hbc.2.1, hbc.2.2⟩

lemma q71 (d : ℤ × ℤ) {S : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} (h : Path S a b) :
    Path (shift d S) (a + d) (b + d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    exact ⟨add_mem_shift.2 hbc.1, add_mem_shift.2 hbc.2.1, (q63 _ _ d).2 hbc.2.2⟩

lemma q70 (d : ℤ × ℤ) {S : Finset (ℤ × ℤ)} (h : Conn S) : Conn (shift d S) := by
  intro a ha b hb
  rw [mem_shift] at ha hb
  have hp := q71 d (h (a - d) ha (b - d) hb)
  simpa [sub_add_cancel] using hp

lemma q32 (d : ℤ × ℤ) {n : ℕ} {S : Finset (ℤ × ℤ)} (h : IsPolyomino n S) :
    IsPolyomino n (shift d S) :=
  ⟨by rw [q74, h.1], q70 d h.2⟩

lemma q55 (d : ℤ × ℤ) {S : Finset (ℤ × ℤ)} (h : q109 S) : q109 (shift d S) := by
  intro c hc
  have hc' : c - d ∉ S := fun hm => hc (mem_shift.2 hm)
  obtain ⟨q, hqS, hadj⟩ := h (c - d) hc'
  refine ⟨q + d, fun hm => hqS (add_mem_shift.1 hm), ?_⟩
  have h1 := (q63 (c - d) q d).2 hadj
  simpa [sub_add_cancel] using h1

lemma q33 (p q : ℤ × ℤ) :
    toLex p ≤ toLex q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
  rw [Prod.Lex.le_iff]
  rfl

lemma q35 (p q d : ℤ × ℤ) :
    toLex (p + d) ≤ toLex (q + d) ↔ toLex p ≤ toLex q := by
  simp only [q33, Prod.fst_add, Prod.snd_add]
  omega

noncomputable def q110 (S : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : S.Nonempty then ofLex ((S.image toLex).min' (h.image toLex)) else 0

noncomputable def q107 (S : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : S.Nonempty then ofLex ((S.image toLex).max' (h.image toLex)) else 0

noncomputable def canon (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  shift (-q110 S) S

lemma q75 {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : q110 S ∈ S := by
  simp only [q110, dif_pos hS]
  have hm := Finset.min'_mem (S.image toLex) (hS.image toLex)
  rcases Finset.mem_image.1 hm with ⟨p, hp, hpeq⟩
  simpa [← hpeq] using hp

lemma q94 {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ S) :
    toLex (q110 S) ≤ toLex p := by
  have hS : S.Nonempty := ⟨p, hp⟩
  simp only [q110, dif_pos hS]
  have h1 := Finset.min'_le (S.image toLex) (toLex p) (Finset.mem_image_of_mem toLex hp)
  simpa using h1

lemma q87 {S : Finset (ℤ × ℤ)} {m : ℤ × ℤ} (hm : m ∈ S)
    (hle : ∀ p ∈ S, toLex m ≤ toLex p) : q110 S = m := by
  have hS : S.Nonempty := ⟨m, hm⟩
  have h1 : toLex (q110 S) ≤ toLex m := q94 hm
  have h2 : toLex m ≤ toLex (q110 S) := hle (q110 S) (q75 hS)
  exact toLex.injective (le_antisymm h1 h2)

lemma q57 {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (d : ℤ × ℤ) :
    q110 (shift d S) = q110 S + d := by
  apply q87 (add_mem_shift.2 (q75 hS))
  intro q hq
  rw [mem_shift] at hq
  have hle := q94 hq
  have hle' := (q35 (q110 S) (q - d) d).2 hle
  simpa [sub_add_cancel] using hle'

lemma q59 {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : q110 (canon S) = 0 := by
  simp only [canon, q57 hS, add_neg_cancel]

lemma q69 {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : q107 S ∈ S := by
  simp only [q107, dif_pos hS]
  have hm := Finset.max'_mem (S.image toLex) (hS.image toLex)
  rcases Finset.mem_image.1 hm with ⟨p, hp, hpeq⟩
  simpa [← hpeq] using hp

lemma q80 {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ S) :
    toLex p ≤ toLex (q107 S) := by
  have hS : S.Nonempty := ⟨p, hp⟩
  simp only [q107, dif_pos hS]
  have h1 := Finset.le_max' (S.image toLex) (toLex p) (Finset.mem_image_of_mem toLex hp)
  simpa using h1

lemma q50 {S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ S) :
    p.1 ≤ (q107 S).1 := by
  have h := (q33 p (q107 S)).1 (q80 hp)
  omega

lemma q7 {S : Finset (ℤ × ℤ)} (hmin : q110 S = 0)
    {p : ℤ × ℤ} (hp : p ∈ S) : 0 ≤ p.1 := by
  have h := q94 hp
  rw [hmin, q33] at h
  change (0 : ℤ) < p.1 ∨ (0 : ℤ) = p.1 ∧ (0 : ℤ) ≤ p.2 at h
  omega

-- ### Section 2: Bounding box, canonical fixed finsets, and `D_4` symmetry reduction

lemma q9 {S : Finset (ℤ × ℤ)} (h : IsHoleFree S) : q109 S := by
  intro c hc
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert c S)
  rw [Finset.mem_insert, not_or] at hb
  rcases (h c hc b hb.2).cases_head with heq | ⟨q, hq, _⟩
  · exact (hb.1 heq.symm).elim
  · exact ⟨q, hq.2⟩

lemma q96 (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ)
    (hf : ∀ p q, gridAdj p q → f q - f p ≤ 1 ∧ f p - f q ≤ 1)
    {a b : ℤ × ℤ} (ha : a ∈ S) (h : Path S a b) :
    ∀ k : ℤ, f a ≤ k → k ≤ f b → ∃ c ∈ S, f c = k := by
  induction h with
  | refl =>
    intro k h1 h2
    exact ⟨a, ha, by omega⟩
  | @tail b c _ hbc ih =>
    intro k h1 h2
    have hdiff := hf b c hbc.2.2
    by_cases hkc : f c = k
    · exact ⟨c, hbc.2.1, hkc⟩
    · exact ih k h1 (by omega)

lemma q19 {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsPolyomino n S)
    (f : ℤ × ℤ → ℤ) (hf : ∀ p q, gridAdj p q → f q - f p ≤ 1 ∧ f p - f q ≤ 1)
    {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) : f b - f a < (n : ℤ) := by
  by_cases hle : f b ≤ f a
  · have hpos : 0 < S.card := Finset.card_pos.2 ⟨a, ha⟩
    rw [hS.1] at hpos
    omega
  · have hsub : Finset.Icc (f a) (f b) ⊆ S.image f := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨c, hc, rfl⟩ := q96 S f hf ha (hS.2 a ha b hb) k hk.1 hk.2
      exact Finset.mem_image_of_mem f hc
    have h1 := Finset.card_le_card hsub
    have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
    rw [Int.card_Icc] at h1
    rw [hS.1] at h2
    omega

def boxN (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)

lemma q17 {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : IsPolyomino n S)
    (h0 : (0 : ℤ × ℤ) ∈ S) : S ⊆ boxN n := by
  intro p hp
  have h1 := q19 hS Prod.fst (fun _ _ h => ⟨(q25 h).1, (q25 h).2.1⟩) h0 hp
  have h2 := q19 hS Prod.fst (fun _ _ h => ⟨(q25 h).1, (q25 h).2.1⟩) hp h0
  have h3 := q19 hS Prod.snd (fun _ _ h => ⟨(q25 h).2.2.1, (q25 h).2.2.2⟩) h0 hp
  have h4 := q19 hS Prod.snd (fun _ _ h => ⟨(q25 h).2.2.1, (q25 h).2.2.2⟩) hp h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3 h4
  simp only [boxN, Finset.mem_product, Finset.mem_Icc]
  omega

noncomputable def q66 (n : ℕ) (P : Finset (ℤ × ℤ) → Prop) : Finset (Finset (ℤ × ℤ)) :=
  (boxN n).powerset.filter (fun S => IsPolyomino n S ∧ P S ∧ q110 S = 0)

noncomputable def q100 (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  q66 n (fun _ => True)

noncomputable def q77 (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  q66 n q109

noncomputable def q68 (n : ℕ) : ℕ :=
  (q100 n).card

lemma q38 {n : ℕ} (hn : 1 ≤ n) {P : Finset (ℤ × ℤ) → Prop} {S : Finset (ℤ × ℤ)} :
    S ∈ q66 n P ↔ IsPolyomino n S ∧ P S ∧ q110 S = 0 := by
  simp only [q66, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨hS, _, hmin⟩
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; omega)
  have h0 : (0 : ℤ × ℤ) ∈ S := hmin ▸ q75 hne
  exact q17 hS h0

def q103 (b : Bool) : ℤ := if b then -1 else 1

def actD4 (g : Bool × Bool × Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if g.1 then (q103 g.2.1 * p.2, q103 g.2.2 * p.1)
  else (q103 g.2.1 * p.1, q103 g.2.2 * p.2)

def q106 (g2 g1 : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor g1.1 g2.1, xor g2.2.1 (if g2.1 then g1.2.2 else g1.2.1),
    xor g2.2.2 (if g2.1 then g1.2.1 else g1.2.2))

def invD4 (g : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (g.1, if g.1 then g.2.2 else g.2.1, if g.1 then g.2.1 else g.2.2)

lemma q88 (g : Bool × Bool × Bool) (p q : ℤ × ℤ) :
    actD4 g (p + q) = actD4 g p + actD4 g q := by
  obtain ⟨w, a, b⟩ := g
  cases w <;> simp [actD4, mul_add]

lemma q76 (g2 g1 : Bool × Bool × Bool) (p : ℤ × ℤ) :
    actD4 g2 (actD4 g1 p) = actD4 (q106 g2 g1) p := by
  obtain ⟨w1, a1, b1⟩ := g1
  obtain ⟨w2, a2, b2⟩ := g2
  cases w1 <;> cases w2 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [actD4, q106, q103]

lemma q85 (g : Bool × Bool × Bool) (p : ℤ × ℤ) :
    actD4 (invD4 g) (actD4 g p) = p := by
  obtain ⟨w, a, b⟩ := g
  cases w <;> cases a <;> cases b <;> simp [actD4, invD4, q103]

lemma q49 (S T : Finset (ℤ × ℤ)) :
    GridSymEq S T ↔ ∃ g : Bool × Bool × Bool, ∃ d : ℤ × ℤ,
      T = shift d (S.image (actD4 g)) := by
  constructor
  · rintro ⟨dx, dy, sx, sy, sw, hsx, hsy, hT⟩
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
    · refine ⟨(sw, false, false), (dx, dy), ?_⟩
      rw [hT, shift, Finset.image_image]
      congr 1; funext p; cases sw <;> simp [actD4, q103, Prod.ext_iff, add_comm]
    · refine ⟨(sw, false, true), (dx, dy), ?_⟩
      rw [hT, shift, Finset.image_image]
      congr 1; funext p; cases sw <;> simp [actD4, q103, add_comm]
    · refine ⟨(sw, true, false), (dx, dy), ?_⟩
      rw [hT, shift, Finset.image_image]
      congr 1; funext p; cases sw <;> simp [actD4, q103, add_comm]
    · refine ⟨(sw, true, true), (dx, dy), ?_⟩
      rw [hT, shift, Finset.image_image]
      congr 1; funext p; cases sw <;> simp [actD4, q103, add_comm]
  · rintro ⟨⟨w, a, b⟩, ⟨dx, dy⟩, hT⟩
    refine ⟨dx, dy, q103 a, q103 b, w, ?_, ?_, ?_⟩
    · cases a <;> simp [q103]
    · cases b <;> simp [q103]
    · rw [hT, shift, Finset.image_image]
      congr 1; funext p; cases w <;> simp [actD4, add_comm]

lemma q30 (d : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    GridSymEq S (shift d S) := by
  rw [q49]
  refine ⟨(false, false, false), d, ?_⟩
  have h1 : S.image (actD4 (false, false, false)) = S := by
    have : actD4 (false, false, false) = id := by funext p; simp [actD4, q103]
    rw [this, Finset.image_id]
  rw [h1]

lemma gridSymEq_equiv : Equivalence GridSymEq := by
  refine ⟨fun S => ?_, fun {S T} h => ?_, fun {S T U} h1 h2 => ?_⟩
  · simpa [q78] using q30 0 S
  · rw [q49] at h ⊢
    obtain ⟨g, d, rfl⟩ := h
    refine ⟨invD4 g, -actD4 (invD4 g) d, ?_⟩
    simp only [shift, Finset.image_image]
    have : ((fun p => p + -actD4 (invD4 g) d) ∘ actD4 (invD4 g) ∘ (fun p => p + d) ∘ actD4 g) = id := by
      funext p; simp [q88, q85]
    rw [this, Finset.image_id]
  · rw [q49] at h1 h2 ⊢
    obtain ⟨g1, d1, rfl⟩ := h1
    obtain ⟨g2, d2, rfl⟩ := h2
    refine ⟨q106 g2 g1, actD4 g2 d1 + d2, ?_⟩
    simp only [shift, Finset.image_image]
    congr 1
    funext p
    simp [q88, q76, add_assoc]

lemma q5 {n : ℕ} (hn : 1 ≤ n) :
    holeFreePolyominoCount n ≤ (q77 n).card := by
  let Q := Quot (fun (S T : {S : Finset (ℤ × ℤ) // IsPolyomino n S ∧ IsHoleFree S}) =>
    GridSymEq S.1 T.1)
  let φ : Q → q77 n := fun x =>
    ⟨canon x.out.1, by
      rw [q77, q38 hn]
      have hne : x.out.1.Nonempty := Finset.card_pos.1 (by have := x.out.2.1.1; omega)
      refine ⟨q32 _ x.out.2.1, q55 _ (q9 x.out.2.2),
        q59 hne⟩⟩
  have hφ : Function.Injective φ := by
    intro x y hxy
    have hcanon : canon x.out.1 = canon y.out.1 := congrArg Subtype.val hxy
    have hsh : y.out.1 = shift (q110 y.out.1 - q110 x.out.1) x.out.1 := by
      calc y.out.1 = shift (q110 y.out.1) (canon y.out.1) := by
            simp [canon, q67, q78]
        _ = shift (q110 y.out.1) (canon x.out.1) := by rw [hcanon]
        _ = shift (q110 y.out.1 - q110 x.out.1) x.out.1 := by
            simp [canon, q67, sub_eq_add_neg, add_comm]
    rw [← Quot.out_eq x, ← Quot.out_eq y]
    apply Quot.sound
    show GridSymEq x.out.1 y.out.1
    rw [hsh]
    exact q30 _ _
  have hle := Nat.card_le_card_of_injective φ hφ
  simpa [holeFreePolyominoCount, Nat.card_eq_fintype_card] using hle

lemma q3 {n : ℕ} (hn : 1 ≤ n) :
    q68 n ≤ 8 * freePolyominoCount n := by
  let Pol := {S : Finset (ℤ × ℤ) // IsPolyomino n S}
  let Q := Quot (fun (S T : Pol) => GridSymEq S.1 T.1)
  have hEq : Equivalence (fun (S T : Pol) => GridSymEq S.1 T.1) :=
    ⟨fun a => gridSymEq_equiv.refl a.1,
     fun h => gridSymEq_equiv.symm h,
     fun h1 h2 => gridSymEq_equiv.trans h1 h2⟩
  let q : q100 n → Q := fun S =>
    Quot.mk _ ⟨S.1, ((q38 hn).1 S.2).1⟩
  have hq_surj : Function.Surjective q := by
    intro x
    have hne : x.out.1.Nonempty := Finset.card_pos.1 (by have := x.out.2.1; omega)
    let cS : q100 n := ⟨canon x.out.1, (q38 hn).2
      ⟨q32 _ x.out.2, trivial, q59 hne⟩⟩
    refine ⟨cS, ?_⟩
    rw [← Quot.out_eq x]
    apply Quot.sound
    show GridSymEq (canon x.out.1) x.out.1
    have hinv : x.out.1 = shift (q110 x.out.1) (canon x.out.1) := by
      simp [canon, q67, q78]
    conv_rhs => rw [hinv]
    exact q30 _ _
  have hFinQ : Finite Q := Finite.of_surjective q hq_surj
  have hkey : ∀ S : q100 n,
      ∃ g : Bool × Bool × Bool, ∃ d : ℤ × ℤ,
        S.1 = shift d ((q S).out.1.image (actD4 g)) := by
    intro S
    have h1 : Quot.mk (fun A B : Pol => GridSymEq A.1 B.1) (q S).out = q S := Quot.out_eq (q S)
    have h2 : GridSymEq (q S).out.1 S.1 :=
      (Equivalence.eqvGen_iff hEq).1 (Quot.eqvGen_exact h1)
    exact (q49 _ _).1 h2
  let F : q100 n → Q × (Bool × Bool × Bool) := fun S =>
    (q S, Classical.choose (hkey S))
  have hF_inj : Function.Injective F := by
    intro S T hST
    obtain ⟨hqeq, hgeq⟩ := Prod.ext_iff.1 hST
    obtain ⟨dS, hdS⟩ := Classical.choose_spec (hkey S)
    obtain ⟨dT, hdT⟩ := Classical.choose_spec (hkey T)
    change q S = q T at hqeq
    change Classical.choose (hkey S) = Classical.choose (hkey T) at hgeq
    rw [hgeq] at hdS
    rw [hqeq] at hdS
    have hsh : T.1 = shift (dT - dS) S.1 := by
      rw [hdT, hdS, q67]
      congr 1
      abel
    have hneS : S.1.Nonempty := Finset.card_pos.1 (by have := ((q38 hn).1 S.2).1.1; omega)
    have hminS : q110 S.1 = 0 := ((q38 hn).1 S.2).2.2
    have hminT : q110 T.1 = 0 := ((q38 hn).1 T.2).2.2
    have hd : dT - dS = 0 := by
      have hm := q57 hneS (dT - dS)
      rw [← hsh, hminT, hminS, zero_add] at hm
      exact hm.symm
    apply Subtype.ext
    rw [hsh, hd, q78]
  have hcard := Nat.card_le_card_of_injective F hF_inj
  have h8 : Nat.card (Bool × Bool × Bool) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [Nat.card_prod, h8] at hcard
  have hLHS : Nat.card (q100 n) = q68 n := by
    simp [q68, Nat.card_eq_fintype_card]
  rw [hLHS] at hcard
  change q68 n ≤ freePolyominoCount n * 8 at hcard
  omega

-- ### Section 3: Positivity and supermultiplicativity of `q68`

def q72 (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun k : ℕ => ((k : ℤ), 0))

lemma q47 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ q68 n := by
  have hmem : q72 n ∈ q100 n := by
    rw [q100, q38 hn]
    have hcard : (q72 n).card = n := by
      rw [q72, Finset.card_image_of_injective]
      · exact Finset.card_range n
      · intro a b hab
        have h1 : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
        exact Int.ofNat.inj h1
    have h0 : (0 : ℤ × ℤ) ∈ q72 n := by
      rw [q72, Finset.mem_image]
      exact ⟨0, Finset.mem_range.2 (by omega), rfl⟩
    have hpath0 : ∀ k < n, Path (q72 n) 0 ((k : ℤ), 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        have hp := ih (by omega)
        refine Relation.ReflTransGen.tail hp ⟨?_, ?_, ?_⟩
        · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩
        · exact Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hk, rfl⟩
        · unfold gridAdj; right; refine ⟨rfl, ?_⟩; omega
    have hconn : Conn (q72 n) := by
      intro a ha b hb
      rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨j, hj, rfl⟩
      exact Relation.ReflTransGen.trans (q89 (hpath0 i (Finset.mem_range.1 hi)))
        (hpath0 j (Finset.mem_range.1 hj))
    refine ⟨⟨hcard, hconn⟩, trivial, ?_⟩
    apply q87 h0
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨k, _, rfl⟩
    rw [q33]
    change (0 : ℤ) < (k : ℤ) ∨ (0 : ℤ) = (k : ℤ) ∧ (0 : ℤ) ≤ 0
    omega
  exact Finset.card_pos.2 ⟨q72 n, hmem⟩

noncomputable def q79 (S T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ shift (q107 S + (1, 0)) T

lemma q39 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {S T : Finset (ℤ × ℤ)}
    (hS : S ∈ q100 n) (hT : T ∈ q100 m) :
    q79 S T ∈ q100 (n + m) := by
  rw [q100, q38 hn] at hS
  rw [q100, q38 hm] at hT
  rw [q100, q38 (by omega : 1 ≤ n + m)]
  have hneS : S.Nonempty := Finset.card_pos.1 (by rw [hS.1.1]; omega)
  have hneT : T.Nonempty := Finset.card_pos.1 (by rw [hT.1.1]; omega)
  let d := q107 S + (1, 0)
  have hsep : ∀ p ∈ S, ∀ q ∈ shift d T, p.1 < q.1 := by
    intro p hp q hq
    rw [mem_shift] at hq
    have hp1 := q50 hp
    have hq1 := q7 hT.2.2 hq
    change p.1 < q.1
    have : (q - d).1 = q.1 - ((q107 S).1 + 1) := rfl
    omega
  have hdisj : Disjoint S (shift d T) := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    exact lt_irrefl p.1 (hsep p hpS p hpT)
  have hcard : (q79 S T).card = n + m := by
    rw [q79, Finset.card_union_of_disjoint hdisj, q74, hS.1.1, hT.1.1]
  have hconn : Conn (q79 S T) := by
    have hmaxS : q107 S ∈ S := q69 hneS
    have h0T : (0 : ℤ × ℤ) ∈ T := hT.2.2 ▸ q75 hneT
    have hdT : d ∈ shift d T := by simpa using add_mem_shift.2 h0T
    have hbridge : Path (q79 S T) (q107 S) d := by
      refine Relation.ReflTransGen.single ⟨Finset.mem_union_left _ hmaxS,
        Finset.mem_union_right _ hdT, ?_⟩
      unfold gridAdj
      right
      refine ⟨by simp [d], ?_⟩
      simp [d]
    have hto : ∀ x ∈ q79 S T, Path (q79 S T) x (q107 S) := by
      intro x hx
      rcases Finset.mem_union.1 hx with hxS | hxT
      · exact q81 Finset.subset_union_left (hS.1.2 x hxS (q107 S) hmaxS)
      · have hp1 : Path (q79 S T) x d :=
          q81 Finset.subset_union_right ((q70 d hT.1.2) x hxT d hdT)
        exact Relation.ReflTransGen.trans hp1 (q89 hbridge)
    intro a ha b hb
    exact Relation.ReflTransGen.trans (hto a ha) (q89 (hto b hb))
  have h0S : (0 : ℤ × ℤ) ∈ S := hS.2.2 ▸ q75 hneS
  have hmin : q110 (q79 S T) = 0 := by
    apply q87 (Finset.mem_union_left _ h0S)
    intro p hp
    rcases Finset.mem_union.1 hp with hpS | hpT
    · simpa [hS.2.2] using q94 hpS
    · have hlt := hsep 0 h0S p hpT
      rw [q33]
      exact Or.inl hlt
  exact ⟨⟨hcard, hconn⟩, trivial, hmin⟩

lemma q23 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    q68 n * q68 m ≤ q68 (n + m) := by
  have hinj : Set.InjOn (fun p : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) => q79 p.1 p.2)
      ((q100 n ×ˢ q100 m : Finset _) : Set _) := by
    rintro ⟨S₁, T₁⟩ h1 ⟨S₂, T₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hS1 := (q38 hn).1 h1.1
    have hT1 := (q38 hm).1 h1.2
    have hS2 := (q38 hn).1 h2.1
    have hT2 := (q38 hm).1 h2.2
    have hfilt : ∀ (S T : Finset (ℤ × ℤ)), q110 T = 0 →
        (q79 S T).filter (fun p => p.1 ≤ (q107 S).1) = S := by
      intro S T hminT
      ext p
      simp only [Finset.mem_filter, q79, Finset.mem_union]
      constructor
      · rintro ⟨hpS | hpT, hle⟩
        · exact hpS
        · rw [mem_shift] at hpT
          have hq := q7 hminT hpT
          have : (p - (q107 S + (1, 0))).1 = p.1 - ((q107 S).1 + 1) := rfl
          omega
      · intro hpS
        exact ⟨Or.inl hpS, q50 hpS⟩
    have hSeq : S₁ = S₂ := by
      by_cases hx : (q107 S₁).1 ≤ (q107 S₂).1
      · have hsub : S₁ ⊆ S₂ := by
          rw [← hfilt S₁ T₁ hT1.2.2, ← hfilt S₂ T₂ hT2.2.2, heq]
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, le_trans hp.2 hx⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hS1.1.1, hS2.1.1])
      · have hsub : S₂ ⊆ S₁ := by
          rw [← hfilt S₁ T₁ hT1.2.2, ← hfilt S₂ T₂ hT2.2.2, heq]
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, by omega⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS1.1.1, hS2.1.1])).symm
    subst hSeq
    have hdisj : ∀ T, q110 T = 0 → Disjoint S₁ (shift (q107 S₁ + (1, 0)) T) := by
      intro T hminT
      rw [Finset.disjoint_left]
      intro p hpS hpT
      rw [mem_shift] at hpT
      have h1' := q50 hpS
      have h2' := q7 hminT hpT
      have : (p - (q107 S₁ + (1, 0))).1 = p.1 - ((q107 S₁).1 + 1) := rfl
      omega
    have hsh : shift (q107 S₁ + (1, 0)) T₁ = shift (q107 S₁ + (1, 0)) T₂ := by
      have h1' := Finset.union_sdiff_cancel_left (hdisj T₁ hT1.2.2)
      have h2' := Finset.union_sdiff_cancel_left (hdisj T₂ hT2.2.2)
      rw [← h1', ← h2']
      exact congrArg (· \ S₁) heq
    have hTeq : T₁ = T₂ := by
      have h3 := congrArg (shift (-(q107 S₁ + (1, 0)))) hsh
      rw [q67, q67, add_neg_cancel, q78, q78] at h3
      exact h3
    exact Prod.ext rfl hTeq
  have hmaps : Set.MapsTo (fun p : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) => q79 p.1 p.2)
      ((q100 n ×ˢ q100 m : Finset _) : Set _) ((q100 (n + m) : Finset _) : Set _) := by
    rintro ⟨S, T⟩ h
    simp only [Finset.mem_coe, Finset.mem_product] at h ⊢
    exact q39 hn hm h.1 h.2
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa [q68, Finset.card_product] using hle

-- ### Section 4: Exponential upper bound `q68 n ≤ 16 ^ n` via leaf deletion and walks

def Reach (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, a, b => a ∈ S ∧ a = b
  | k + 1, a, b => ∃ c, Reach S k a c ∧ b ∈ S ∧ gridAdj c b

lemma q36 {S : Finset (ℤ × ℤ)} {k : ℕ} {a b : ℤ × ℤ} (h : Reach S k a b) :
    b ∈ S := by
  cases k with
  | zero => exact h.2 ▸ h.1
  | succ k => exact h.choose_spec.2.1

lemma q22 {S : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} (ha : a ∈ S) (h : Path S a b) :
    ∃ k, Reach S k a b := by
  induction h with
  | refl => exact ⟨0, ha, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, hk, hbc.2.1, hbc.2.2⟩

lemma q10 {S : Finset (ℤ × ℤ)} (hconn : Conn S) {v : ℤ × ℤ} (hv : v ∈ S)
    (hcard : 2 ≤ S.card) :
    ∃ u ∈ S, u ≠ v ∧ Conn (S.erase u) ∧ ∃ p ∈ S.erase u, gridAdj p u := by
  have hex : ∀ x ∈ S, ∃ k, Reach S k v x := fun x hx =>
    q22 hv (hconn v hv x hx)
  let dist : ℤ × ℤ → ℕ := fun x => if h : ∃ k, Reach S k v x then Nat.find h else 0
  have hreach_dist : ∀ x ∈ S, Reach S (dist x) v x := by
    intro x hx
    simp only [dist, dif_pos (hex x hx)]
    exact Nat.find_spec (hex x hx)
  have hdist_le : ∀ {x k}, Reach S k v x → dist x ≤ k := by
    intro x k hk
    have h : ∃ m, Reach S m v x := ⟨k, hk⟩
    simp only [dist, dif_pos h]
    exact Nat.find_min' h hk
  have hdist_v : dist v = 0 := Nat.eq_zero_of_le_zero (hdist_le (k := 0) ⟨hv, rfl⟩)
  have hdist_pos : ∀ x ∈ S, x ≠ v → 1 ≤ dist x := by
    intro x hx hne
    by_contra h0
    have hd0 : dist x = 0 := by omega
    have hr := hreach_dist x hx
    rw [hd0] at hr
    exact hne hr.2.symm
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S dist ⟨v, hv⟩
  obtain ⟨y, hyS, hyv⟩ := Finset.exists_mem_ne hcard v
  have hdu_pos : 1 ≤ dist u := le_trans (hdist_pos y hyS hyv) (humax y hyS)
  have huv : u ≠ v := by
    intro heq
    rw [heq, hdist_v] at hdu_pos
    omega
  have hpath_lt : ∀ k, ∀ x, Reach S k v x → k < dist u → Path (S.erase u) v x := by
    intro k
    induction k with
    | zero =>
      intro x hr _
      rcases hr with ⟨_, rfl⟩
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro x hr hlt
      rcases hr with ⟨c, hrc, hxS, hadj⟩
      have hcS : c ∈ S := q36 hrc
      have hcu : c ≠ u := by
        intro heq
        have := hdist_le hrc
        rw [heq] at this
        omega
      have hxu : x ≠ u := by
        intro heq
        have := hdist_le (k := k + 1) ⟨c, hrc, hxS, hadj⟩
        rw [heq] at this
        omega
      exact Relation.ReflTransGen.tail (ih c hrc (by omega))
        ⟨Finset.mem_erase.2 ⟨hcu, hcS⟩, Finset.mem_erase.2 ⟨hxu, hxS⟩, hadj⟩
  have hto_v : ∀ x ∈ S.erase u, Path (S.erase u) v x := by
    intro x hx
    rcases Finset.mem_erase.1 hx with ⟨hxu, hxS⟩
    by_cases hxv : x = v
    · subst hxv; exact Relation.ReflTransGen.refl
    · have hdx_pos := hdist_pos x hxS hxv
      have hdx_le := humax x hxS
      obtain ⟨m, hm⟩ : ∃ m, dist x = m + 1 := ⟨dist x - 1, by omega⟩
      have hr := hreach_dist x hxS
      rw [hm] at hr
      rcases hr with ⟨c, hrc, _, hadj⟩
      have hcS : c ∈ S := q36 hrc
      have hcu : c ≠ u := by
        intro heq
        have := hdist_le hrc
        rw [heq] at this
        omega
      exact Relation.ReflTransGen.tail (hpath_lt m c hrc (by omega))
        ⟨Finset.mem_erase.2 ⟨hcu, hcS⟩, hx, hadj⟩
  have hconn' : Conn (S.erase u) := by
    intro a ha b hb
    exact Relation.ReflTransGen.trans (q89 (hto_v a ha)) (hto_v b hb)
  obtain ⟨m, hm⟩ : ∃ m, dist u = m + 1 := ⟨dist u - 1, by omega⟩
  have hru := hreach_dist u huS
  rw [hm] at hru
  rcases hru with ⟨p, hrp, _, hadj⟩
  have hpS : p ∈ S := q36 hrp
  have hpu : p ≠ u := by
    intro heq
    have := hdist_le hrp
    rw [heq] at this
    omega
  exact ⟨u, huS, huv, hconn', p, Finset.mem_erase.2 ⟨hpu, hpS⟩, hadj⟩

def q101 : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => gridAdj a b ∧ q101 (b :: t)

lemma q43 (pre suf : List (ℤ × ℤ)) (p u : ℤ × ℤ)
    (h : q101 (pre ++ p :: suf)) (hadj : gridAdj p u) :
    q101 (pre ++ p :: u :: p :: suf) := by
  induction pre with
  | nil =>
    exact ⟨hadj, q60 hadj, h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨h.1, hadj, q60 hadj, h.2⟩
    | cons b rest' =>
      exact ⟨h.1, ih h.2⟩

lemma q18 :
    ∀ n : ℕ, 1 ≤ n → ∀ S : Finset (ℤ × ℤ), IsPolyomino n S → ∀ v ∈ S,
      ∃ w : List (ℤ × ℤ), w.length = 2 * n - 1 ∧ w.head? = some v ∧
        q101 w ∧ ∀ x, x ∈ w ↔ x ∈ S := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ S hS v hv
    cases n with
    | zero =>
      rcases Finset.card_eq_one.1 hS.1 with ⟨a, rfl⟩
      have hva : v = a := Finset.mem_singleton.1 hv
      subst hva
      refine ⟨[v], rfl, rfl, trivial, fun x => by simp⟩
    | succ k =>
      have hcard2 : 2 ≤ S.card := by rw [hS.1]; omega
      obtain ⟨u, huS, huv, hconn', p, hp, hadj⟩ := q10 hS.2 hv hcard2
      have hS' : IsPolyomino (k + 1) (S.erase u) :=
        ⟨by rw [Finset.card_erase_of_mem huS, hS.1]; omega, hconn'⟩
      have hv' : v ∈ S.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
      obtain ⟨w, hlen, hhead, hadjw, hmemw⟩ := ih (by omega) (S.erase u) hS' v hv'
      have hpw : p ∈ w := (hmemw p).2 hp
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hpw
      refine ⟨pre ++ p :: u :: p :: suf, ?_, ?_, q43 pre suf p u hadjw hadj, ?_⟩
      · simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      · cases pre <;> simpa using hhead
      · intro x
        have hx : x ∈ pre ++ p :: u :: p :: suf ↔ x = u ∨ x ∈ pre ++ p :: suf := by
          simp only [List.mem_append, List.mem_cons]
          tauto
        rw [hx, hmemw x, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu; simp [huS]
        · simp [hxu]

def q102 (d : Fin 4) : ℤ × ℤ :=
  match d.1 with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

lemma q42 {p q : ℤ × ℤ} (h : gridAdj p q) :
    ∃ d : Fin 4, q = p + q102 d := by
  unfold gridAdj at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hcases : q.2 = p.2 + 1 ∨ q.2 = p.2 - 1 := by omega
    rcases hcases with hq | hq
    · refine ⟨⟨2, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp [q102, h1, hq]
    · refine ⟨⟨3, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp [q102, h1, hq, sub_eq_add_neg]
  · have hcases : q.1 = p.1 + 1 ∨ q.1 = p.1 - 1 := by omega
    rcases hcases with hq | hq
    · refine ⟨⟨0, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp [q102, h1, hq]
    · refine ⟨⟨1, by omega⟩, Prod.ext ?_ ?_⟩ <;> simp [q102, h1, hq, sub_eq_add_neg]

def q98 (v : ℤ × ℤ) : List (Fin 4) → List (ℤ × ℤ)
  | [] => [v]
  | d :: ds => v :: q98 (v + q102 d) ds

lemma q13 :
    ∀ w : List (ℤ × ℤ), ∀ v : ℤ × ℤ, w.head? = some v → q101 w →
      ∃ ds : List (Fin 4), ds.length = w.length - 1 ∧ q98 v ds = w := by
  intro w
  induction w with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro v hhead hadj
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b t' =>
      obtain ⟨d, hbd⟩ := q42 hadj.1
      obtain ⟨ds, hlen, hwalk⟩ := ih b rfl hadj.2
      refine ⟨d :: ds, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
      · simp only [q98, ← hbd, hwalk]

lemma q8 {n : ℕ} (hn : 1 ≤ n) : q68 n ≤ 16 ^ n := by
  let φ : (Fin (2 * n - 2) → Fin 4) → Finset (ℤ × ℤ) := fun f =>
    (q98 0 (List.ofFn f)).toFinset
  have hsub : q100 n ⊆ Finset.univ.image φ := by
    intro S hS
    rw [q100, q38 hn] at hS
    have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1.1]; omega)
    have h0 : (0 : ℤ × ℤ) ∈ S := hS.2.2 ▸ q75 hne
    obtain ⟨w, hlen, hhead, hadj, hmem⟩ := q18 n hn S hS.1 0 h0
    obtain ⟨ds, hdslen, hwalk⟩ := q13 w 0 hhead hadj
    have hdslen' : ds.length = 2 * n - 2 := by omega
    let f : Fin (2 * n - 2) → Fin 4 := fun i => ds.get (i.cast hdslen'.symm)
    have hofFn : List.ofFn f = ds := by
      apply List.ext_getElem
      · simp [hdslen']
      · intro i h1 h2
        simp [f]
    refine Finset.mem_image.2 ⟨f, Finset.mem_univ f, ?_⟩
    ext x
    simp only [φ, hofFn, hwalk, List.mem_toFinset]
    exact hmem x
  calc q68 n
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * n - 2) → Fin 4)).card := Finset.card_image_le
    _ = 4 ^ (2 * n - 2) := by simp
    _ ≤ 4 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 16 ^ n := by rw [pow_mul]; norm_num

-- ### Section 5: Growth constant via Fekete's lemma

lemma q28 :
    ∃ lam : ℝ, 1 ≤ lam ∧ lam ≤ 16 ∧
      (∀ m : ℕ, 1 ≤ m → (q68 m : ℝ) ≤ lam ^ m) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        (lam * Real.exp (-ε)) ^ n ≤ (q68 n : ℝ)) := by
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else -Real.log (q68 n : ℝ)
  have hu : Subadditive u := by
    intro m n
    by_cases hm : m = 0
    · simp [u, hm]
    by_cases hn : n = 0
    · simp [u, hn]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hmn0 : m + n ≠ 0 := by omega
    simp only [u, hm, hn, hmn0, ↓reduceIte]
    have hpos_m : (0 : ℝ) < q68 m := by exact_mod_cast q47 hm1
    have hpos_n : (0 : ℝ) < q68 n := by exact_mod_cast q47 hn1
    have hmul : (q68 m : ℝ) * (q68 n : ℝ) ≤ (q68 (m + n) : ℝ) := by
      exact_mod_cast q23 hm1 hn1
    have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) hmul
    rw [Real.log_mul hpos_m.ne' hpos_n.ne'] at hlog
    linarith
  have hlower : ∀ n : ℕ, -Real.log 16 ≤ u n / (n : ℝ) := by
    intro n
    by_cases hn : n = 0
    · simp only [u, hn, ↓reduceIte, Nat.cast_zero, div_zero, Left.neg_nonpos_iff]
      exact Real.log_nonneg (by norm_num)
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
      simp only [u, hn, ↓reduceIte]
      have hpos : (0 : ℝ) < q68 n := by exact_mod_cast q47 hn1
      have hle : (q68 n : ℝ) ≤ (16 : ℝ) ^ n := by
        exact_mod_cast q8 hn1
      have hlog : Real.log (q68 n : ℝ) ≤ (n : ℝ) * Real.log 16 := by
        calc Real.log (q68 n : ℝ)
            ≤ Real.log ((16 : ℝ) ^ n) := Real.log_le_log hpos hle
          _ = (n : ℝ) * Real.log 16 := Real.log_pow 16 n
      rw [le_div_iff₀ hnR]
      linarith
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) :=
    ⟨-Real.log 16, by rintro _ ⟨n, rfl⟩; exact hlower n⟩
  let L := hu.lim
  let lam := Real.exp (-L)
  have hL_le0 : L ≤ 0 := by
    have h1 := hu.lim_le_div hbdd (n := 1) one_ne_zero
    simp only [u, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one] at h1
    have hpos1 : (1 : ℝ) ≤ q68 1 := by exact_mod_cast q47 le_rfl
    have hlog1 : 0 ≤ Real.log (q68 1 : ℝ) := Real.log_nonneg hpos1
    linarith
  have hL_ge : -Real.log 16 ≤ L :=
    ge_of_tendsto (hu.tendsto_lim hbdd) (Filter.Eventually.of_forall hlower)
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · exact Real.one_le_exp (by linarith)
  · calc lam = Real.exp (-L) := rfl
      _ ≤ Real.exp (Real.log 16) := Real.exp_le_exp.2 (by linarith)
      _ = 16 := Real.exp_log (by norm_num)
  · intro m hm
    have h1 := hu.lim_le_div hbdd (Nat.pos_iff_ne_zero.1 hm)
    simp only [u, Nat.pos_iff_ne_zero.1 hm, ↓reduceIte] at h1
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < q68 m := by exact_mod_cast q47 hm
    rw [le_div_iff₀ hmR] at h1
    calc (q68 m : ℝ)
        = Real.exp (Real.log (q68 m : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((m : ℝ) * (-L)) := Real.exp_le_exp.2 (by linarith)
      _ = lam ^ m := by rw [← Real.exp_nat_mul]
  · intro ε hε
    have htend := hu.tendsto_lim hbdd
    have hev1 : ∀ᶠ n : ℕ in Filter.atTop, u n / (n : ℝ) < L + ε :=
      htend.eventually (Iio_mem_nhds (by linarith))
    have hev2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    filter_upwards [hev1, hev2] with n hnlt hn1
    have hn0 : n ≠ 0 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpos : (0 : ℝ) < q68 n := by exact_mod_cast q47 hn1
    simp only [u, hn0, ↓reduceIte] at hnlt
    rw [div_lt_iff₀ hnR] at hnlt
    calc (lam * Real.exp (-ε)) ^ n
        = (Real.exp (-L + -ε)) ^ n := by rw [Real.exp_add]
      _ = Real.exp ((n : ℝ) * (-L + -ε)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log (q68 n : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ = (q68 n : ℝ) := Real.exp_log hpos

-- ### Section 6: Greedy L-infinity packing

def q91 (r : ℕ) (y : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (y.1 - (r : ℤ)) (y.1 + (r : ℤ))) ×ˢ
    (Finset.Icc (y.2 - (r : ℤ)) (y.2 + (r : ℤ)))

lemma q52 {r : ℕ} {y p : ℤ × ℤ} :
    p ∈ q91 r y ↔
      y.1 - (r : ℤ) ≤ p.1 ∧ p.1 ≤ y.1 + (r : ℤ) ∧
      y.2 - (r : ℤ) ≤ p.2 ∧ p.2 ≤ y.2 + (r : ℤ) := by
  simp only [q91, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma q45 (r : ℕ) (y : ℤ × ℤ) : (q91 r y).card = (2 * r + 1) ^ 2 := by
  simp only [q91, Finset.card_product, Int.card_Icc]
  have h1 : (y.1 + (r : ℤ) + 1 - (y.1 - (r : ℤ))).toNat = 2 * r + 1 := by omega
  have h2 : (y.2 + (r : ℤ) + 1 - (y.2 - (r : ℤ))).toNat = 2 * r + 1 := by omega
  rw [h1, h2, sq]

lemma q37 (r : ℕ) (d y : ℤ × ℤ) :
    shift d (q91 r y) = q91 r (y + d) := by
  ext p
  simp only [mem_shift, q52, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  omega

def box (y : ℤ × ℤ) : Finset (ℤ × ℤ) := q91 2 y
def ring (y : ℤ × ℤ) : Finset (ℤ × ℤ) := (box y).erase y
def halo (y : ℤ × ℤ) : Finset (ℤ × ℤ) := q91 3 y
def q105 (y : ℤ × ℤ) : Finset (ℤ × ℤ) := q91 4 y

lemma q58 (y : ℤ × ℤ) : y ∈ box y := by
  rw [box, q52]; omega

lemma q99 (y : ℤ × ℤ) : (box y).card = 25 := by
  simpa [box] using q45 2 y

lemma q84 (y : ℤ × ℤ) : (ring y).card = 24 := by
  rw [ring, Finset.card_erase_of_mem (q58 y), q99]

lemma q86 (y : ℤ × ℤ) : (halo y).card = 49 := by
  simpa [halo] using q45 3 y

lemma q56 (y : ℤ × ℤ) : (q105 y).card = 81 := by
  simpa [q105] using q45 4 y

lemma q92 (d y : ℤ × ℤ) : shift d (box y) = box (y + d) :=
  q37 2 d y

lemma q73 (d y : ℤ × ℤ) : shift d (ring y) = ring (y + d) := by
  rw [ring, q62, q92, ring]

def q104 (Y : Finset (ℤ × ℤ)) : Prop :=
  ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → y₂ ∉ q105 y₁

lemma q41 {Y₁ Y₂ : Finset (ℤ × ℤ)} (hsub : Y₁ ⊆ Y₂) (h : q104 Y₂) :
    q104 Y₁ :=
  fun _ h1 _ h2 hne => h _ (hsub h1) _ (hsub h2) hne

lemma q4 {y₁ y₂ : ℤ × ℤ} (h : y₂ ∉ q105 y₁) :
    Disjoint (box y₁) (box y₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [box, q52] at hp1 hp2
  apply h
  rw [q105, q52]
  omega

lemma q21 {y₁ y₂ : ℤ × ℤ} (h : y₂ ∉ q105 y₁) : y₁ ∉ q105 y₂ := by
  intro h2
  apply h
  rw [q105, q52] at h2 ⊢
  omega

lemma q16 :
    ∀ k : ℕ, ∀ S : Finset (ℤ × ℤ), S.card = k →
      ∃ Y ⊆ S, q104 Y ∧ S.card ≤ 81 * Y.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    · let S' := S \ q105 y
      have hy_pack : y ∈ q105 y := by rw [q105, q52]; omega
      have hlt : S'.card < k := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have : y ∈ S' := heq ▸ hy
        exact (Finset.mem_sdiff.1 this).2 hy_pack
      obtain ⟨Y', hY'sub, hY'sep, hY'card⟩ := ih S'.card hlt S' rfl
      refine ⟨insert y Y', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hy (Finset.Subset.trans hY'sub Finset.sdiff_subset)
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha' <;>
        rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact (hab rfl).elim
        · exact (Finset.mem_sdiff.1 (hY'sub hb')).2
        · exact q21 (Finset.mem_sdiff.1 (hY'sub ha')).2
        · exact hY'sep a ha' b hb' hab
      · have hy_not : y ∉ Y' := fun h => (Finset.mem_sdiff.1 (hY'sub h)).2 hy_pack
        have hScov : S ⊆ S' ∪ q105 y := by
          intro p hp
          by_cases hpb : p ∈ q105 y
          · exact Finset.mem_union_right _ hpb
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hp, hpb⟩)
        have h1 := Finset.card_le_card hScov
        have h2 := Finset.card_union_le S' (q105 y)
        rw [q56] at h2
        rw [Finset.card_insert_of_notMem hy_not]
        omega

lemma q20 {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : S.card = n) :
    ∃ Y ⊆ S, q104 Y ∧ Y.card = n / 81 := by
  obtain ⟨Y, hYsub, hYsep, hYcard⟩ := q16 n S hS
  have hle : n / 81 ≤ Y.card := by omega
  obtain ⟨Y₀, hY₀sub, hY₀card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨Y₀, Finset.Subset.trans hY₀sub hYsub, q41 hY₀sub hYsep, hY₀card⟩

noncomputable def q53 (n : ℕ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  if h : S.card = n then Classical.choose (q20 h) else ∅

lemma q29 {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : S.card = n) :
    q53 n S ⊆ S ∧ q104 (q53 n S) ∧ (q53 n S).card = n / 81 := by
  simp only [q53, dif_pos hS]
  exact Classical.choose_spec (q20 hS)

-- ### Section 7: Local 1-cell hole surgery and powerset fiber bound

lemma q44 : Conn (ring 0) := by
  have hmem : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 → (x, y) ≠ (0, 0) →
      (x, y) ∈ ring 0 := by
    intro x y hx1 hx2 hy1 hy2 hne
    rw [ring, Finset.mem_erase, box, q52]
    simp only [Prod.fst_zero, Prod.snd_zero]
    exact ⟨hne, by omega⟩
  have h20 : ((2 : ℤ), 0) ∈ ring 0 := hmem 2 0 (by omega) (by omega) (by omega) (by omega) (by decide)
  have hvert : ∀ y : ℤ, -2 ≤ y → y ≤ 2 → Path (ring 0) (2, y) (2, 0) := by
    intro y hy1 hy2
    have hcases : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 := by omega
    have hstep : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a - b).natAbs = 1 →
        Path (ring 0) (2, a) (2, b) := by
      intro a b ha1 ha2 hb1 hb2 hd
      refine Relation.ReflTransGen.single ⟨hmem 2 a (by omega) (by omega) ha1 ha2 (by simp),
        hmem 2 b (by omega) (by omega) hb1 hb2 (by simp), ?_⟩
      unfold gridAdj; left; exact ⟨rfl, hd⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.trans (hstep (-2) (-1) (by omega) (by omega) (by omega) (by omega) rfl)
        (hstep (-1) 0 (by omega) (by omega) (by omega) (by omega) rfl)
    · exact hstep (-1) 0 (by omega) (by omega) (by omega) (by omega) rfl
    · exact Relation.ReflTransGen.refl
    · exact hstep 1 0 (by omega) (by omega) (by omega) (by omega) rfl
    · exact Relation.ReflTransGen.trans (hstep 2 1 (by omega) (by omega) (by omega) (by omega) rfl)
        (hstep 1 0 (by omega) (by omega) (by omega) (by omega) rfl)
  have hhoriz : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -2 ≤ y → y ≤ 2 → y ≠ 0 →
      Path (ring 0) (x, y) (2, y) := by
    intro x y hx1 hx2 hy1 hy2 hy0
    have hcases : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hstep : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → (a - b).natAbs = 1 →
        Path (ring 0) (a, y) (b, y) := by
      intro a b ha1 ha2 hb1 hb2 hd
      refine Relation.ReflTransGen.single ⟨hmem a y ha1 ha2 hy1 hy2 (by intro h; exact hy0 (congrArg Prod.snd h)),
        hmem b y hb1 hb2 hy1 hy2 (by intro h; exact hy0 (congrArg Prod.snd h)), ?_⟩
      unfold gridAdj; right; exact ⟨rfl, hd⟩
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (hstep (-2) (-1) (by omega) (by omega) (by omega) (by omega) rfl).trans <|
        (hstep (-1) 0 (by omega) (by omega) (by omega) (by omega) rfl).trans <|
        (hstep 0 1 (by omega) (by omega) (by omega) (by omega) rfl).trans
        (hstep 1 2 (by omega) (by omega) (by omega) (by omega) rfl)
    · exact (hstep (-1) 0 (by omega) (by omega) (by omega) (by omega) rfl).trans <|
        (hstep 0 1 (by omega) (by omega) (by omega) (by omega) rfl).trans
        (hstep 1 2 (by omega) (by omega) (by omega) (by omega) rfl)
    · exact (hstep 0 1 (by omega) (by omega) (by omega) (by omega) rfl).trans
        (hstep 1 2 (by omega) (by omega) (by omega) (by omega) rfl)
    · exact hstep 1 2 (by omega) (by omega) (by omega) (by omega) rfl
    · exact Relation.ReflTransGen.refl
  have hto20 : ∀ p ∈ ring 0, Path (ring 0) p (2, 0) := by
    intro ⟨x, y⟩ hp
    rw [ring, Finset.mem_erase, box, q52] at hp
    rcases hp with ⟨hne, hx1, hx2, hy1, hy2⟩
    change (0 : ℤ) - 2 ≤ x at hx1
    change x ≤ (0 : ℤ) + 2 at hx2
    change (0 : ℤ) - 2 ≤ y at hy1
    change y ≤ (0 : ℤ) + 2 at hy2
    by_cases hy0 : y = 0
    · subst hy0
      have hx0 : x ≠ 0 := fun h => hne (by subst h; rfl)
      have hcases : x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have hup : Path (ring 0) (-2, 0) (-2, 1) :=
          Relation.ReflTransGen.single ⟨hmem (-2) 0 (by omega) (by omega) (by omega) (by omega) (by decide),
            hmem (-2) 1 (by omega) (by omega) (by omega) (by omega) (by decide),
            Or.inl ⟨rfl, rfl⟩⟩
        exact hup.trans ((hhoriz (-2) 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          (hvert 1 (by omega) (by omega)))
      · have hup : Path (ring 0) (-1, 0) (-1, 1) :=
          Relation.ReflTransGen.single ⟨hmem (-1) 0 (by omega) (by omega) (by omega) (by omega) (by decide),
            hmem (-1) 1 (by omega) (by omega) (by omega) (by omega) (by decide),
            Or.inl ⟨rfl, rfl⟩⟩
        exact hup.trans ((hhoriz (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          (hvert 1 (by omega) (by omega)))
      · exact Relation.ReflTransGen.single ⟨hmem 1 0 (by omega) (by omega) (by omega) (by omega) (by decide),
          h20, Or.inr ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.refl
    · exact (hhoriz x y (by omega) (by omega) (by omega) (by omega) hy0).trans
        (hvert y (by omega) (by omega))
  intro a ha b hb
  exact (hto20 a ha).trans (q89 (hto20 b hb))

lemma q83 (y : ℤ × ℤ) : Conn (ring y) := by
  have h := q70 y q44
  simpa [q73] using h

def q97 (S : Finset (ℤ × ℤ)) (y : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (S \ box y) ∪ ring y

def q95 (S W : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S \ W.biUnion box) ∪ W.biUnion ring

lemma q54 {S : Finset (ℤ × ℤ)} (hconn : Conn S) {y : ℤ × ℤ} (hy : y ∈ S) :
    Conn (q97 S y) := by
  let T := q97 S y
  have hhit : ∀ {a b : ℤ × ℤ}, Path S a b → a ∉ box y → b ∈ box y →
      ∃ z ∈ ring y, Path T a z := by
    intro a b h
    refine Relation.ReflTransGen.head_induction_on h ?_ ?_
    · intro ha hb; exact (ha hb).elim
    · intro a c hac _ ih ha hb
      have haT : a ∈ T := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hac.1, ha⟩)
      by_cases hc : c ∈ box y
      · have hcy : c ≠ y := by
          intro heq
          subst heq
          have hd := q25 hac.2.2
          apply ha
          rw [box, q52]
          omega
        have hc_ring : c ∈ ring y := Finset.mem_erase.2 ⟨hcy, hc⟩
        exact ⟨c, hc_ring, Relation.ReflTransGen.single
          ⟨haT, Finset.mem_union_right _ hc_ring, hac.2.2⟩⟩
      · obtain ⟨z, hz, hp⟩ := ih hc hb
        have hcT : c ∈ T := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hac.2.1, hc⟩)
        exact ⟨z, hz, Relation.ReflTransGen.head ⟨haT, hcT, hac.2.2⟩ hp⟩
  let r0 : ℤ × ℤ := y + (2, 0)
  have hr0 : r0 ∈ ring y := by
    rw [ring, Finset.mem_erase, box, q52]
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      simp [r0] at this
    · simp only [r0, Prod.fst_add, Prod.snd_add]; omega
  have hto : ∀ u ∈ T, Path T u r0 := by
    intro u hu
    rcases Finset.mem_union.1 hu with huS | huR
    · rcases Finset.mem_sdiff.1 huS with ⟨hu1, hu2⟩
      obtain ⟨z, hz, hp1⟩ := hhit (hconn u hu1 y hy) hu2 (q58 y)
      exact hp1.trans (q81 Finset.subset_union_right (q83 y z hz r0 hr0))
    · exact q81 Finset.subset_union_right (q83 y u huR r0 hr0)
  intro a ha b hb
  exact (hto a ha).trans (q89 (hto b hb))

lemma q34 {S W : Finset (ℤ × ℤ)} {y : ℤ × ℤ} (hy : y ∉ W)
    (hsep : q104 (insert y W)) :
    q95 S (insert y W) = q97 (q95 S W) y := by
  ext x
  simp only [q95, q97, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_insert, not_exists, not_and]
  have hdisj : ∀ w ∈ W, x ∈ ring w → x ∉ box y := by
    intro w hw hxw hxy
    have hnw : w ≠ y := fun h => hy (h ▸ hw)
    have hd := q4
      (hsep y (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw) hnw.symm)
    exact Finset.disjoint_left.1 hd hxy (Finset.mem_of_mem_erase hxw)
  constructor
  · rintro (⟨hxS, hno⟩ | ⟨w, rfl | hw, hxw⟩)
    · exact Or.inl ⟨Or.inl ⟨hxS, fun w hw => hno w (Or.inr hw)⟩, hno y (Or.inl rfl)⟩
    · exact Or.inr hxw
    · exact Or.inl ⟨Or.inr ⟨w, hw, hxw⟩, hdisj w hw hxw⟩
  · rintro (⟨⟨hxS, hno⟩ | ⟨w, hw, hxw⟩, hny⟩ | hxy)
    · refine Or.inl ⟨hxS, ?_⟩
      rintro w (rfl | hw)
      · exact hny
      · exact hno w hw
    · exact Or.inr ⟨w, Or.inr hw, hxw⟩
    · exact Or.inr ⟨y, Or.inl rfl, hxy⟩

lemma q46 {S W : Finset (ℤ × ℤ)} (hconn : Conn S) (hW : W ⊆ S) (hsep : q104 W) :
    Conn (q95 S W) := by
  induction W using Finset.induction_on with
  | empty =>
    simpa [q95] using hconn
  | @insert y W hy ih =>
    have hWsub : W ⊆ S := Finset.Subset.trans (Finset.subset_insert y W) hW
    have hWsep : q104 W := q41 (Finset.subset_insert y W) hsep
    have hconnW := ih hWsub hWsep
    rw [q34 hy hsep]
    apply q54 hconnW
    refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hW (Finset.mem_insert_self _ _), ?_⟩)
    simp only [Finset.mem_biUnion, not_exists, not_and]
    intro w hw hyb
    have hne : w ≠ y := fun h => hy (h ▸ hw)
    have hd := q4
      (hsep w (Finset.mem_insert_of_mem hw) y (Finset.mem_insert_self _ _) hne)
    exact Finset.disjoint_left.1 hd hyb (q58 y)

lemma q15 {n : ℕ} {S W : Finset (ℤ × ℤ)} (hcard : S.card = n)
    (hW : W ⊆ S) (hsep : q104 W) :
    n - W.card ≤ (q95 S W).card ∧ (q95 S W).card ≤ n + 23 * W.card := by
  have hdisj_sr : Disjoint (S \ W.biUnion box) (W.biUnion ring) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.1 hx2 with ⟨w, hw, hxw⟩
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_of_mem_erase hxw⟩)
  have hpw_box : (W : Set (ℤ × ℤ)).PairwiseDisjoint box := fun a ha b hb hab =>
    q4 (hsep a ha b hb hab)
  have hpw_ring : (W : Set (ℤ × ℤ)).PairwiseDisjoint ring := fun a ha b hb hab =>
    (hpw_box ha hb hab).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hring_card : (W.biUnion ring).card = 24 * W.card := by
    rw [Finset.card_biUnion hpw_ring]
    simp [q84, mul_comm]
  have hbox_card : (W.biUnion box).card = 25 * W.card := by
    rw [Finset.card_biUnion hpw_box]
    simp [q99, mul_comm]
  have hm : (q95 S W).card = (S \ W.biUnion box).card + 24 * W.card := by
    rw [q95, Finset.card_union_of_disjoint hdisj_sr, hring_card]
  have hpart := Finset.card_sdiff_add_card_inter S (W.biUnion box)
  rw [hcard] at hpart
  have hinter_le : (S ∩ W.biUnion box).card ≤ 25 * W.card := by
    calc (S ∩ W.biUnion box).card ≤ (W.biUnion box).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = 25 * W.card := hbox_card
  have hinter_ge : W.card ≤ (S ∩ W.biUnion box).card := by
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_inter.2 ⟨hW hw, Finset.mem_biUnion.2 ⟨w, hw, q58 w⟩⟩
  omega

lemma q31 (d : ℤ × ℤ) (W : Finset (ℤ × ℤ)) :
    shift d (W.biUnion box) = (shift d W).biUnion box := by
  ext x
  simp only [mem_shift, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hxw⟩
    refine ⟨w + d, by simpa using hw, ?_⟩
    rw [← q92]
    exact mem_shift.2 hxw
  · rintro ⟨w', hw', hxw'⟩
    refine ⟨w' - d, hw', ?_⟩
    have h : x ∈ shift d (box (w' - d)) := by rwa [q92, sub_add_cancel]
    exact mem_shift.1 h

lemma q27 (d : ℤ × ℤ) (W : Finset (ℤ × ℤ)) :
    shift d (W.biUnion ring) = (shift d W).biUnion ring := by
  ext x
  simp only [mem_shift, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hw, hxw⟩
    refine ⟨w + d, by simpa using hw, ?_⟩
    rw [← q73]
    exact mem_shift.2 hxw
  · rintro ⟨w', hw', hxw'⟩
    refine ⟨w' - d, hw', ?_⟩
    have h : x ∈ shift d (ring (w' - d)) := by rwa [q73, sub_add_cancel]
    exact mem_shift.1 h

def q108 (U : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : Prop :=
  c ∉ U ∧ ∀ q, gridAdj c q → q ∈ U

noncomputable def holes (U : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (U.image (fun p => p + (-1, 0))).filter (fun c => q108 U c)

lemma q93 {U : Finset (ℤ × ℤ)} {c : ℤ × ℤ} :
    c ∈ holes U ↔ q108 U c := by
  simp only [holes, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  intro hc
  refine ⟨c + (1, 0), hc.2 (c + (1, 0)) ?_, ?_⟩
  · unfold gridAdj; right; refine ⟨by simp, ?_⟩; simp
  · ext <;> simp

lemma q65 (d : ℤ × ℤ) (U : Finset (ℤ × ℤ)) :
    shift d (holes U) = holes (shift d U) := by
  ext c
  simp only [mem_shift, q93, q108]
  constructor
  · rintro ⟨hnot, hnbr⟩
    refine ⟨hnot, fun q hq => ?_⟩
    have hadj : gridAdj (c - d) (q - d) := by
      have h1 := (q63 (c - d) (q - d) d).1
      rw [sub_add_cancel, sub_add_cancel] at h1
      exact h1 hq
    exact hnbr (q - d) hadj
  · rintro ⟨hnot, hnbr⟩
    refine ⟨hnot, fun q hq => ?_⟩
    have hadj : gridAdj c (q + d) := by
      have h1 := (q63 (c - d) q d).2 hq
      rwa [sub_add_cancel] at h1
    simpa [add_sub_cancel_right] using hnbr (q + d) hadj

lemma q14 {S W : Finset (ℤ × ℤ)} (hsep : q104 W) :
    W ⊆ holes (q95 S W) := by
  intro w hw
  rw [q93]
  constructor
  · intro hm
    rcases Finset.mem_union.1 hm with hmS | hmR
    · exact (Finset.mem_sdiff.1 hmS).2 (Finset.mem_biUnion.2 ⟨w, hw, q58 w⟩)
    · rcases Finset.mem_biUnion.1 hmR with ⟨w', hw', hww'⟩
      by_cases heq : w' = w
      · subst heq
        exact (Finset.mem_erase.1 hww').1 rfl
      · have hd := q4 (hsep w hw w' hw' (Ne.symm heq))
        exact Finset.disjoint_left.1 hd (q58 w) (Finset.mem_of_mem_erase hww')
  · intro q hadj
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hw, ?_⟩)
    rw [ring, Finset.mem_erase, box, q52]
    have hd := q25 hadj
    refine ⟨?_, by omega⟩
    intro heq
    subst heq
    unfold gridAdj at hadj
    omega

lemma q6 {S W : Finset (ℤ × ℤ)} (hav : q109 S) :
    holes (q95 S W) ⊆ W.biUnion halo := by
  intro c hc
  rw [q93] at hc
  by_cases hcb : c ∈ W.biUnion box
  · rcases Finset.mem_biUnion.1 hcb with ⟨w, hw, hcw⟩
    refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
    rw [box, q52] at hcw
    rw [halo, q52]
    omega
  · have hcS : c ∉ S := fun hm =>
      hc.1 (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hm, hcb⟩))
    obtain ⟨q, hqS, hadj⟩ := hav c hcS
    have hqU := hc.2 q hadj
    rcases Finset.mem_union.1 hqU with hq1 | hq2
    · exact (hqS (Finset.mem_sdiff.1 hq1).1).elim
    · rcases Finset.mem_biUnion.1 hq2 with ⟨w, hw, hqw⟩
      have hqb := Finset.mem_of_mem_erase hqw
      rw [box, q52] at hqb
      have hd := q25 hadj
      refine Finset.mem_biUnion.2 ⟨w, hw, ?_⟩
      rw [halo, q52]
      omega

lemma q12 {S W : Finset (ℤ × ℤ)} (hav : q109 S) :
    (holes (q95 S W)).card ≤ 49 * W.card := by
  calc (holes (q95 S W)).card
      ≤ (W.biUnion halo).card := Finset.card_le_card (q6 hav)
    _ ≤ ∑ w ∈ W, (halo w).card := Finset.card_biUnion_le
    _ = 49 * W.card := by simp [q86, mul_comm]

noncomputable def q90 (n k : ℕ) : Finset (Finset (ℤ × ℤ) × Finset (ℤ × ℤ)) :=
  (q77 n).biUnion (fun S => ((q53 n S).powersetCard k).image (fun W => (S, W)))

lemma q40 {n k : ℕ} (hn : 1 ≤ n) :
    (q90 n k).card = (q77 n).card * (n / 81).choose k := by
  rw [q90, Finset.card_biUnion]
  · calc ∑ S ∈ q77 n, (((q53 n S).powersetCard k).image (fun W => (S, W))).card
        = ∑ S ∈ q77 n, ((q53 n S).powersetCard k).card := by
          refine Finset.sum_congr rfl fun S _ => Finset.card_image_of_injective _ ?_
          intro W₁ W₂ h
          exact congrArg Prod.snd h
      _ = ∑ S ∈ q77 n, (n / 81).choose k := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hcard := ((q38 hn).1 hS).1.1
          rw [Finset.card_powersetCard, (q29 hcard).2.2]
      _ = (q77 n).card * (n / 81).choose k := by simp
  · intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm

lemma mem_surgPairs {n k : ℕ} {S W : Finset (ℤ × ℤ)} :
    (S, W) ∈ q90 n k ↔ S ∈ q77 n ∧ W ⊆ q53 n S ∧ W.card = k := by
  simp only [q90, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard,
    Prod.mk.injEq]
  constructor
  · rintro ⟨S', hS', W', ⟨hsub, hcard⟩, rfl, rfl⟩
    exact ⟨hS', hsub, hcard⟩
  · rintro ⟨hS, hsub, hcard⟩
    exact ⟨S, hS, W, ⟨hsub, hcard⟩, rfl, rfl⟩

noncomputable def q82 (p : Finset (ℤ × ℤ) × Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  canon (q95 p.1 p.2)

lemma q51 {n k : ℕ} (hn : 1 ≤ n) (Hstar : Finset (ℤ × ℤ)) :
    ((q90 n k).filter (fun p => q82 p = Hstar)).card ≤ 2 ^ (74 * k) := by
  let Fib := (q90 n k).filter (fun p => q82 p = Hstar)
  rcases Fib.eq_empty_or_nonempty with hemp | ⟨⟨S₀, W₀⟩, h0⟩
  · simp [Fib, hemp]
  have hholes_le : (holes Hstar).card ≤ 49 * k := by
    rcases Finset.mem_filter.1 h0 with ⟨h0p, h0eq⟩
    rcases mem_surgPairs.1 h0p with ⟨hS₀_mem, _, hW₀_card⟩
    have hS₀ := (q38 hn).1 hS₀_mem
    have hc : (holes Hstar).card = (holes (q95 S₀ W₀)).card := by
      rw [← h0eq, q82, canon, ← q65, q74]
    rw [hc, ← hW₀_card]
    exact q12 hS₀.2.1
  let enc : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) → Finset (ℤ × ℤ) × Finset (ℤ × ℤ) :=
    fun p =>
      let d := q110 (q95 p.1 p.2)
      let W' := shift (-d) p.2
      (W', shift (-d) p.1 ∩ W'.biUnion box)
  let Code : Finset (Finset (ℤ × ℤ) × Finset (ℤ × ℤ)) :=
    ((holes Hstar).powersetCard k).biUnion
      (fun W' => (W'.biUnion box).powerset.image (fun I => (W', I)))
  have henc_maps : Set.MapsTo enc (Fib : Set _) (Code : Set _) := by
    rintro ⟨S, W⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpp, hpeq⟩
    rcases mem_surgPairs.1 hpp with ⟨hS_mem, hWsub, hWcard⟩
    have hS := (q38 hn).1 hS_mem
    have hpack := q29 hS.1.1
    have hWsep : q104 W := q41 hWsub hpack.2.1
    let d := q110 (q95 S W)
    let W' := shift (-d) W
    have hW'sub : W' ⊆ holes Hstar := by
      rw [← hpeq, q82, canon, ← q65]
      intro x hx
      rw [mem_shift] at hx ⊢
      exact q14 hWsep hx
    have hW'card : W'.card = k := by rw [q74, hWcard]
    refine Finset.mem_biUnion.2 ⟨W', Finset.mem_powersetCard.2 ⟨hW'sub, hW'card⟩, ?_⟩
    exact Finset.mem_image.2 ⟨shift (-d) S ∩ W'.biUnion box,
      Finset.mem_powerset.2 Finset.inter_subset_right, rfl⟩
  have hreconstruct : ∀ p ∈ Fib,
      shift (-q110 (q95 p.1 p.2)) p.1 =
        (Hstar \ (enc p).1.biUnion box) ∪ (enc p).2 := by
    rintro ⟨S, W⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨_, hpeq⟩
    let d := q110 (q95 S W)
    let W' := shift (-d) W
    have hHstar : Hstar = (shift (-d) S \ W'.biUnion box) ∪ W'.biUnion ring := by
      rw [← hpeq, q82, canon, q95, q61, q64,
        q31, q27]
      rfl
    have hsdiff : Hstar \ W'.biUnion box = shift (-d) S \ W'.biUnion box := by
      rw [hHstar]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hxS, hxno⟩ | ⟨w, hw, hxw⟩, hno⟩
        · exact ⟨hxS, hxno⟩
        · exact (hno ⟨w, hw, Finset.mem_of_mem_erase hxw⟩).elim
      · rintro ⟨hxS, hno⟩
        exact ⟨Or.inl ⟨hxS, hno⟩, hno⟩
    change shift (-d) S = (Hstar \ W'.biUnion box) ∪ (shift (-d) S ∩ W'.biUnion box)
    rw [hsdiff, Finset.sdiff_union_inter]
  have henc_inj : Set.InjOn enc (Fib : Set _) := by
    rintro ⟨S₁, W₁⟩ h1 ⟨S₂, W₂⟩ h2 heq
    have hr1 := hreconstruct (S₁, W₁) h1
    have hr2 := hreconstruct (S₂, W₂) h2
    rw [heq] at hr1
    have hshS : shift (-q110 (q95 S₁ W₁)) S₁ =
        shift (-q110 (q95 S₂ W₂)) S₂ := hr1.trans hr2.symm
    have hS1 := (q38 hn).1 (mem_surgPairs.1 (Finset.mem_filter.1 h1).1).1
    have hS2 := (q38 hn).1 (mem_surgPairs.1 (Finset.mem_filter.1 h2).1).1
    have hne1 : S₁.Nonempty := Finset.card_pos.1 (by rw [hS1.1.1]; omega)
    have hne2 : S₂.Nonempty := Finset.card_pos.1 (by rw [hS2.1.1]; omega)
    have hd_eq : q110 (q95 S₁ W₁) = q110 (q95 S₂ W₂) := by
      have hm := congrArg q110 hshS
      rw [q57 hne1, q57 hne2, hS1.2.2, hS2.2.2, zero_add, zero_add] at hm
      exact neg_inj.1 hm
    have hSeq : S₁ = S₂ := by
      rw [hd_eq] at hshS
      have h3 := congrArg (shift (q110 (q95 S₂ W₂))) hshS
      rw [q67, q67, neg_add_cancel, q78, q78] at h3
      exact h3
    have hW'eq : shift (-q110 (q95 S₁ W₁)) W₁ =
        shift (-q110 (q95 S₂ W₂)) W₂ := congrArg Prod.fst heq
    have hWeq : W₁ = W₂ := by
      rw [hd_eq] at hW'eq
      have h3 := congrArg (shift (q110 (q95 S₂ W₂))) hW'eq
      rw [q67, q67, neg_add_cancel, q78, q78] at h3
      exact h3
    exact Prod.ext hSeq hWeq
  have hCode_card : Code.card ≤ 2 ^ (74 * k) := by
    calc Code.card
        ≤ ∑ W' ∈ (holes Hstar).powersetCard k,
            ((W'.biUnion box).powerset.image (fun I => (W', I))).card := Finset.card_biUnion_le
      _ ≤ ∑ W' ∈ (holes Hstar).powersetCard k, ((W'.biUnion box).powerset).card := by
          gcongr with W' _
          exact Finset.card_image_le
      _ ≤ ∑ _W' ∈ (holes Hstar).powersetCard k, 2 ^ (25 * k) := by
          refine Finset.sum_le_sum fun W' hW' => ?_
          rw [Finset.card_powerset]
          apply Nat.pow_le_pow_right (by omega)
          have hW'card := (Finset.mem_powersetCard.1 hW').2
          calc (W'.biUnion box).card
              ≤ ∑ w ∈ W', (box w).card := Finset.card_biUnion_le
            _ = 25 * k := by simp [q99, hW'card, mul_comm]
      _ = ((holes Hstar).powersetCard k).card * 2 ^ (25 * k) := by simp
      _ ≤ ((holes Hstar).powerset).card * 2 ^ (25 * k) := by
          gcongr
          exact fun W' h => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 h).1
      _ = 2 ^ (holes Hstar).card * 2 ^ (25 * k) := by rw [Finset.card_powerset]
      _ ≤ 2 ^ (49 * k) * 2 ^ (25 * k) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hholes_le)
      _ = 2 ^ (74 * k) := by rw [← pow_add]; congr 1; omega
  exact le_trans (Finset.card_le_card_of_injOn enc henc_maps henc_inj) hCode_card

lemma q11 {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (q77 n).card * (n / 81).choose k ≤
      2 ^ (74 * k) * ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), q68 m := by
  let Target : Finset (Finset (ℤ × ℤ)) :=
    (Finset.Icc (n - k) (n + 23 * k)).biUnion q100
  have hmaps : ∀ p ∈ q90 n k, q82 p ∈ Target := by
    rintro ⟨S, W⟩ hp
    rcases mem_surgPairs.1 hp with ⟨hS_mem, hWsub, hWcard⟩
    have hS := (q38 hn).1 hS_mem
    have hpack := q29 hS.1.1
    have hWS : W ⊆ S := Finset.Subset.trans hWsub hpack.1
    have hWsep : q104 W := q41 hWsub hpack.2.1
    have hbounds := q15 hS.1.1 hWS hWsep
    rw [hWcard] at hbounds
    let m := (q95 S W).card
    have hm1 : 1 ≤ m := by omega
    have hne : (q95 S W).Nonempty := Finset.card_pos.1 (by omega : 0 < m)
    refine Finset.mem_biUnion.2 ⟨m, Finset.mem_Icc.2 hbounds, ?_⟩
    rw [q100, q38 hm1]
    refine ⟨q32 _ ⟨rfl, q46 hS.1.2 hWS hWsep⟩, trivial,
      q59 hne⟩
  calc (q77 n).card * (n / 81).choose k
      = (q90 n k).card := (q40 hn).symm
    _ = ∑ Hstar ∈ Target, ((q90 n k).filter (fun p => q82 p = Hstar)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _Hstar ∈ Target, 2 ^ (74 * k) := Finset.sum_le_sum fun Hstar _ => q51 hn Hstar
    _ = Target.card * 2 ^ (74 * k) := by simp
    _ = 2 ^ (74 * k) * Target.card := mul_comm _ _
    _ ≤ 2 ^ (74 * k) * ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), q68 m := by
        gcongr
        exact Finset.card_biUnion_le

-- ### Section 8: Elementary binomial lower bound and asymptotic finish

lemma q48 (M : ℕ) (hM : 1 ≤ M) :
    ∀ k r : ℕ, M * k ≤ r → M ^ k ≤ r.choose k := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro r hr
    have hr1 : 1 ≤ r := by
      have : 1 * (k + 1) ≤ M * (k + 1) := Nat.mul_le_mul_right _ hM
      omega
    have hr' : M * k ≤ r - 1 := by
      have : M * k + M = M * (k + 1) := by ring
      omega
    have hih := ih (r - 1) hr'
    have hchoose : r * (r - 1).choose k = r.choose (k + 1) * (k + 1) := by
      have h := Nat.add_one_mul_choose_eq (r - 1) k
      have hr_eq : r - 1 + 1 = r := by omega
      rw [hr_eq] at h
      exact h
    have hmul : (k + 1) * M ^ (k + 1) ≤ (k + 1) * r.choose (k + 1) := by
      calc (k + 1) * M ^ (k + 1)
          = (M * (k + 1)) * M ^ k := by ring
        _ ≤ r * (r - 1).choose k := Nat.mul_le_mul hr hih
        _ = (k + 1) * r.choose (k + 1) := by rw [hchoose, mul_comm]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

lemma q24 :
    Filter.Tendsto (fun n : ℕ => ((q77 n).card : ℝ) / (q68 n : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨lam, hlam1, hlam16, hlam_up, hlam_low⟩ := q28
  let M : ℕ := 2 ^ 167
  let R : ℕ := 81 * M
  have hM1 : 1 ≤ M := Nat.one_le_pow 167 2 (by omega)
  have hR_pos : 0 < R := by positivity
  have hR_posR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  let a : ℝ := Real.log 2 / (2 * (R : ℝ))
  have ha_pos : 0 < a := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hlow := hlam_low a ha_pos
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ((q77 n).card : ℝ) / (q68 n : ℝ) ≤
        2 * (24 * (n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) := by
    filter_upwards [hlow, Filter.eventually_ge_atTop R] with n hlow_n hnR
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ R) hnR
    let r : ℕ := n / 81
    let k : ℕ := n / R
    have hk_div : k = r / M := by
      simp only [k, r, R]
      exact (Nat.div_div_eq_div_mul n 81 M).symm
    have hMk_le : M * k ≤ r := by
      rw [hk_div]
      exact Nat.mul_div_le r M
    have hk_lt : k < n := by
      have : 2 ≤ R := by
        have : 1 ≤ 2 ^ 167 := hM1
        omega
      exact Nat.div_lt_self (by omega) this
    have hchoose : 2 ^ (167 * k) ≤ r.choose k := by
      calc 2 ^ (167 * k) = M ^ k := by simp [M, pow_mul]
        _ ≤ r.choose k := q48 M hM1 k r hMk_le
    have hdc : ((q77 n).card : ℝ) * (r.choose k : ℝ) ≤
        (2 : ℝ) ^ (74 * k) * ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), (q68 m : ℝ) := by
      exact_mod_cast q11 hn1 hk_lt
    have hsum_le : ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), (q68 m : ℝ) ≤
        (24 * (n : ℝ) + 1) * (lam ^ n * (2 : ℝ) ^ (92 * k)) := by
      have hterm : ∀ m ∈ Finset.Icc (n - k) (n + 23 * k),
          (q68 m : ℝ) ≤ lam ^ n * (2 : ℝ) ^ (92 * k) := by
        intro m hm
        rcases Finset.mem_Icc.1 hm with ⟨hm1, hm2⟩
        have hm_pos : 1 ≤ m := by omega
        calc (q68 m : ℝ)
            ≤ lam ^ m := hlam_up m hm_pos
          _ ≤ lam ^ (n + 23 * k) := pow_le_pow_right₀ hlam1 hm2
          _ = lam ^ n * lam ^ (23 * k) := pow_add lam n (23 * k)
          _ ≤ lam ^ n * (16 : ℝ) ^ (23 * k) := by
              gcongr
          _ = lam ^ n * (2 : ℝ) ^ (92 * k) := by
              have h16 : (16 : ℝ) ^ (23 * k) = (2 : ℝ) ^ (92 * k) := by
                have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
                rw [this, ← pow_mul]
                congr 1; omega
              rw [h16]
      have hcard_Icc : ((Finset.Icc (n - k) (n + 23 * k)).card : ℝ) ≤ 24 * (n : ℝ) + 1 := by
        rw [Nat.card_Icc]
        have hnat : n + 23 * k + 1 - (n - k) ≤ 24 * n + 1 := by omega
        exact_mod_cast hnat
      calc ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), (q68 m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc (n - k) (n + 23 * k), (lam ^ n * (2 : ℝ) ^ (92 * k)) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (n - k) (n + 23 * k)).card : ℝ) * (lam ^ n * (2 : ℝ) ^ (92 * k)) := by
            simp
        _ ≤ (24 * (n : ℝ) + 1) * (lam ^ n * (2 : ℝ) ^ (92 * k)) := by
            gcongr
    have hB_mul : ((q77 n).card : ℝ) * (2 : ℝ) ^ k ≤ (24 * (n : ℝ) + 1) * lam ^ n := by
      have h1 : ((q77 n).card : ℝ) * (2 : ℝ) ^ (167 * k) ≤
          (24 * (n : ℝ) + 1) * lam ^ n * (2 : ℝ) ^ (166 * k) := by
        calc ((q77 n).card : ℝ) * (2 : ℝ) ^ (167 * k)
            ≤ ((q77 n).card : ℝ) * (r.choose k : ℝ) := by
              gcongr; exact_mod_cast hchoose
          _ ≤ (2 : ℝ) ^ (74 * k) * ∑ m ∈ Finset.Icc (n - k) (n + 23 * k), (q68 m : ℝ) := hdc
          _ ≤ (2 : ℝ) ^ (74 * k) * ((24 * (n : ℝ) + 1) * (lam ^ n * (2 : ℝ) ^ (92 * k))) := by
              gcongr
          _ = (24 * (n : ℝ) + 1) * lam ^ n * ((2 : ℝ) ^ (74 * k) * (2 : ℝ) ^ (92 * k)) := by ring
          _ = (24 * (n : ℝ) + 1) * lam ^ n * (2 : ℝ) ^ (166 * k) := by
              rw [← pow_add]; congr 2; omega
      have hpow_eq : (2 : ℝ) ^ (167 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (166 * k) := by
        rw [← pow_add]; congr 1; omega
      have hpos166 : (0 : ℝ) < (2 : ℝ) ^ (166 * k) := by positivity
      rw [hpow_eq, ← mul_assoc] at h1
      exact le_of_mul_le_mul_right h1 hpos166
    have h2k_ge : Real.exp (2 * a * (n : ℝ)) ≤ 2 * (2 : ℝ) ^ k := by
      have hn_lt : n < R * (k + 1) := by
        simpa [k, mul_comm] using Nat.lt_mul_div_succ n hR_pos
      have hn_leR : (n : ℝ) ≤ (R : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast le_of_lt hn_lt
      have hexp_le : 2 * a * (n : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
        have h2a : 2 * a = Real.log 2 / (R : ℝ) := by
          simp only [a]
          field_simp [hR_posR.ne']
        rw [h2a, div_mul_eq_mul_div, div_le_iff₀ hR_posR]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      calc Real.exp (2 * a * (n : ℝ))
          ≤ Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_le_exp.2 hexp_le
        _ = Real.exp ((k : ℝ) * Real.log 2 + Real.log 2) := by ring_nf
        _ = Real.exp ((k : ℝ) * Real.log 2) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = (2 : ℝ) ^ k * 2 := by
            rw [Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ = 2 * (2 : ℝ) ^ k := by ring
    have hB_exp : ((q77 n).card : ℝ) * Real.exp (2 * a * (n : ℝ)) ≤
        2 * (24 * (n : ℝ) + 1) * lam ^ n := by
      calc ((q77 n).card : ℝ) * Real.exp (2 * a * (n : ℝ))
          ≤ ((q77 n).card : ℝ) * (2 * (2 : ℝ) ^ k) := by gcongr
        _ = 2 * (((q77 n).card : ℝ) * (2 : ℝ) ^ k) := by ring
        _ ≤ 2 * ((24 * (n : ℝ) + 1) * lam ^ n) := by gcongr
        _ = 2 * (24 * (n : ℝ) + 1) * lam ^ n := by ring
    have hlow_eq : lam ^ n * Real.exp (-a * (n : ℝ)) ≤ (q68 n : ℝ) := by
      calc lam ^ n * Real.exp (-a * (n : ℝ))
          = lam ^ n * (Real.exp (-a)) ^ n := by
            rw [← Real.exp_nat_mul]
            congr 2; ring
        _ = (lam * Real.exp (-a)) ^ n := (mul_pow _ _ _).symm
        _ ≤ (q68 n : ℝ) := hlow_n
    have hfix_pos : (0 : ℝ) < (q68 n : ℝ) := by exact_mod_cast q47 hn1
    rw [div_le_iff₀ hfix_pos]
    have hexp_pos : (0 : ℝ) < Real.exp (2 * a * (n : ℝ)) := Real.exp_pos _
    have hlam_pos : (0 : ℝ) < lam ^ n := pow_pos (by linarith) n
    have hmul_id : Real.exp (2 * a * (n : ℝ)) * Real.exp (-a * (n : ℝ)) * Real.exp (-a * (n : ℝ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : 2 * a * (n : ℝ) + -a * (n : ℝ) + -a * (n : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    have h1 : ((q77 n).card : ℝ) * Real.exp (2 * a * (n : ℝ)) ≤
        2 * (24 * (n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) * (q68 n : ℝ) *
          Real.exp (2 * a * (n : ℝ)) := by
      calc ((q77 n).card : ℝ) * Real.exp (2 * a * (n : ℝ))
          ≤ 2 * (24 * (n : ℝ) + 1) * lam ^ n := hB_exp
        _ = 2 * (24 * (n : ℝ) + 1) * lam ^ n *
              (Real.exp (2 * a * (n : ℝ)) * Real.exp (-a * (n : ℝ)) * Real.exp (-a * (n : ℝ))) := by
            rw [hmul_id, mul_one]
        _ = 2 * (24 * (n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) *
              (lam ^ n * Real.exp (-a * (n : ℝ))) * Real.exp (2 * a * (n : ℝ)) := by ring
        _ ≤ 2 * (24 * (n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) * (q68 n : ℝ) *
              Real.exp (2 * a * (n : ℝ)) := by gcongr
    exact le_of_mul_le_mul_right h1 hexp_pos
  have htend_rhs : Filter.Tendsto (fun n : ℕ => 2 * (24 * (n : ℝ) + 1) * Real.exp (-a * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hscale : Filter.Tendsto (fun n : ℕ => a * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha_pos tendsto_natCast_atTop_atTop
    have ht1 : Filter.Tendsto (fun n : ℕ => (a * (n : ℝ)) ^ 1 * Real.exp (-(a * (n : ℝ))))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
    have ht2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-a * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := a⁻¹)).mul ht1
      simp only [mul_zero] at h
      refine h.congr fun n => ?_
      simp only [pow_one, neg_mul]
      field_simp [ha_pos.ne']
    have ht3 : Filter.Tendsto (fun n : ℕ => Real.exp (-a * (n : ℝ))) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
      refine h.congr fun n => ?_
      simp [neg_mul]
    have hcomb := ((tendsto_const_nhds (x := (48 : ℝ))).mul ht2).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ht3)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun n => ?_
    ring
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) hbound htend_rhs

theorem main_proof :
    Filter.Tendsto
      (fun n : ℕ => (holeFreePolyominoCount n : ℝ) / (freePolyominoCount n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun n : ℕ => (8 : ℝ) * (((q77 n).card : ℝ) / (q68 n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul q24
  have hle : ∀ᶠ n : ℕ in Filter.atTop,
      (holeFreePolyominoCount n : ℝ) / (freePolyominoCount n : ℝ) ≤
        (8 : ℝ) * (((q77 n).card : ℝ) / (q68 n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h1 : (holeFreePolyominoCount n : ℝ) ≤ ((q77 n).card : ℝ) := by
      exact_mod_cast q5 hn
    have h2 : (q68 n : ℝ) ≤ 8 * (freePolyominoCount n : ℝ) := by
      exact_mod_cast q3 hn
    have hfix_pos : (0 : ℝ) < (q68 n : ℝ) := by exact_mod_cast q47 hn
    have hfree_pos : (0 : ℝ) < (freePolyominoCount n : ℝ) := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hfree_pos hfix_pos]
    calc (holeFreePolyominoCount n : ℝ) * (q68 n : ℝ)
        ≤ ((q77 n).card : ℝ) * (8 * (freePolyominoCount n : ℝ)) := by gcongr
      _ = 8 * ((q77 n).card : ℝ) * (freePolyominoCount n : ℝ) := by ring
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) hle hlim

end

end OMA.Proof_oeis_a000105

theorem OMA.solution : type_of% @OMA.S_oeis_a000105.main :=
  OMA.Proof_oeis_a000105.main_proof
