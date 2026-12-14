import OMAReductions.R_opg_domination_in_cubic_graphs_R1_H2_R1
import Mathlib

-- Credit: @mrcoven94

/-!
Domination in cubic graphs of girth at least six.
Based on Kun Cheng, Changlong Shen and Leilei Zhang,
“A one-third bound for domination in cubic graphs of girth at least six”,
https://arxiv.org/abs/2611.30512, Proposition 2.1 and Theorem 1.5.

The induction keeps the ambient graph fixed. The active vertices are U,
and the marks are the vertices of M in U. A witness for Bound must dominate
the unmarked vertices of U and may use any ambient vertex. This lets
components share witnesses. At the end U is the full vertex set.

Bad packages a connected counterexample and the estimate for every smaller
connected instance. The last reduction deletes a closed neighborhood
(Bad.not_cubic). The intervening lemmas force every vertex to be cubic.
-/
namespace CubicGirthSix

open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- No cycles of lengths three, four or five. -/
structure NoShortCycles (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c}, G.Adj a b → G.Adj b c → G.Adj c a → False
  quad : ∀ {a b c d}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    a ≠ c → b ≠ d → False
  pent : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e a → False

theorem noShortCycles_of_no_short_fin
    (h : ¬ ∃ (k : ℕ) (c : Fin (k + 3) → V), k ≤ 2 ∧ Function.Injective c ∧
      ∀ i : Fin (k + 3), G.Adj (c i) (c ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    NoShortCycles G := by
  have ht : ∀ {a b c}, G.Adj a b → G.Adj b c → G.Adj c a → False := by
    intro a b c ab bc ca
    refine h ⟨0, ![a, b, c], by omega, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact (ab.ne hij).elim
      · exact (ca.ne.symm hij).elim
      · exact (ab.ne.symm hij).elim
      · exact (bc.ne hij).elim
      · exact (ca.ne hij).elim
      · exact (bc.ne.symm hij).elim
    · intro i
      fin_cases i
      · simpa using ab
      · simpa using bc
      · simpa using ca
  refine ⟨ht, ?_, ?_⟩
  · intro a b c d ab bc cd da ac bd
    refine h ⟨1, ![a, b, c, d], by omega, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact (ab.ne hij).elim
      · exact (ac hij).elim
      · exact (da.ne.symm hij).elim
      · exact (ab.ne.symm hij).elim
      · exact (bc.ne hij).elim
      · exact (bd hij).elim
      · exact (ac.symm hij).elim
      · exact (bc.ne.symm hij).elim
      · exact (cd.ne hij).elim
      · exact (da.ne hij).elim
      · exact (bd.symm hij).elim
      · exact (cd.ne.symm hij).elim
    · intro i
      fin_cases i
      · simpa using ab
      · simpa using bc
      · simpa using cd
      · simpa using da
  · intro a b c d e ab bc cd de ea
    have ac : a ≠ c := by rintro rfl; exact ht cd de ea
    have bd : b ≠ d := by rintro rfl; exact ht de ea ab
    have ce : c ≠ e := by rintro rfl; exact ht ea ab bc
    have da : d ≠ a := by rintro rfl; exact ht ab bc cd
    have eb : e ≠ b := by rintro rfl; exact ht bc cd de
    refine h ⟨2, ![a, b, c, d, e], by omega, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact (ab.ne hij).elim
      · exact (ac hij).elim
      · exact (da.symm hij).elim
      · exact (ea.ne.symm hij).elim
      · exact (ab.ne.symm hij).elim
      · exact (bc.ne hij).elim
      · exact (bd hij).elim
      · exact (eb.symm hij).elim
      · exact (ac.symm hij).elim
      · exact (bc.ne.symm hij).elim
      · exact (cd.ne hij).elim
      · exact (ce hij).elim
      · exact (da hij).elim
      · exact (bd.symm hij).elim
      · exact (cd.ne.symm hij).elim
      · exact (de.ne hij).elim
      · exact (ea.ne hij).elim
      · exact (eb hij).elim
      · exact (ce.symm hij).elim
      · exact (de.ne.symm hij).elim
    · intro i
      fin_cases i
      · simpa using ab
      · simpa using bc
      · simpa using cd
      · simpa using de
      · simpa using ea

variable [DecidableEq V] [DecidableRel G.Adj]

def N (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :=
  U.filter (G.Adj v)

def wt (M : Finset V) (v : V) (d : ℕ) : ℤ :=
  if v ∈ M then 4 else if d = 0 then 12 else if d = 1 then 8 else if d = 2 then 5 else 4

def W (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) : ℤ :=
  ∑ v ∈ U, wt M v (N G U v).card

def Hit (G : SimpleGraph V) (D : Finset V) (x : V) :=
  x ∈ D ∨ ∃ y ∈ D, G.Adj x y

def Bound (G : SimpleGraph V) (U M : Finset V) (k : ℤ) :=
  ∃ D : Finset V, (∀ x ∈ U, x ∉ M → Hit G D x) ∧ 12 * (D.card : ℤ) ≤ k

def Closed (G : SimpleGraph V) (U C : Finset V) :=
  C ⊆ U ∧ ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C

def Conn (G : SimpleGraph V) (U : Finset V) :=
  U.Nonempty ∧ ∀ C, Closed G U C → C.Nonempty → C = U

variable {U M C D R S T : Finset V} {x y : V} {k l : ℤ}

omit [DecidableEq V] in
@[simp] theorem memN : y ∈ N G U x ↔ y ∈ U ∧ G.Adj x y := mem_filter

omit [DecidableEq V] in
theorem Closed.nb (h : Closed G U C) (hx : x ∈ C) : N G C x = N G U x := by
  ext y
  exact memN.trans <| Iff.trans
    ⟨fun p => ⟨h.1 p.1,p.2⟩,fun p => ⟨h.2 x hx y p.1 p.2,p.2⟩⟩ memN.symm

omit [DecidableRel G.Adj] in
theorem Closed.diff (h : Closed G U C) : Closed G U (U \ C) := by
  refine ⟨sdiff_subset,fun a ha b hb hab => mem_sdiff.mpr ⟨hb,?_⟩⟩
  exact fun hc => (mem_sdiff.mp ha).2 (h.2 b hc a (mem_sdiff.mp ha).1 hab.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Closed.trans (h : Closed G U C) (g : Closed G C D) : Closed G U D :=
  ⟨g.1.trans h.1, fun a ha b hb ab => g.2 a ha b (h.2 a (g.1 ha) b hb ab) ab⟩

theorem Closed.weight (h : Closed G U C) (M : Finset V) :
    W G C M = ∑ v ∈ C, wt M v (N G U v).card :=
  sum_congr rfl fun _ hv => by rw [h.nb hv]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Hit.mono (h : Hit G D x) (s : D ⊆ T) : Hit G T x :=
  h.imp (fun a => s a) (fun ⟨y,hy,a⟩ => ⟨y,s hy,a⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Bound.weaken (h : Bound G U M k) (e : k ≤ l) : Bound G U M l :=
  let ⟨D,hd,hk⟩ := h
  ⟨D,hd,hk.trans e⟩

omit [DecidableRel G.Adj] in
theorem Bound.join (h : Bound G C M k) (g : Bound G (U \ C) M l) :
    Bound G U M (k+l) := by
  obtain ⟨A,hA,cA⟩ := h
  obtain ⟨B,hB,cB⟩ := g
  refine ⟨A ∪ B,?_,by have := card_union_le A B; omega⟩
  intro v hv hm
  by_cases hc : v ∈ C
  · exact (hA v hc hm).mono subset_union_left
  · exact (hB v (mem_sdiff.mpr ⟨hv,hc⟩) hm).mono subset_union_right

omit [DecidableRel G.Adj] in
theorem by_components (f : V → ℤ)
    (h : ∀ C, Closed G U C → Conn G C → Bound G C M (∑ v ∈ C, f v)) :
    Bound G U M (∑ v ∈ U, f v) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by simp,by simp⟩
    by_cases c : Conn G U
    · exact h U ⟨Subset.rfl,fun _ _ _ hy _ => hy⟩ c
    unfold Conn at c
    push Not at c
    obtain ⟨A,ha,hn,ne⟩ := c hne
    have s : A ⊂ U := ⟨ha.1,fun hh => ne (Subset.antisymm ha.1 hh)⟩
    have t : U \ A ⊂ U := sdiff_ssubset ha.1 hn
    rw [← sum_sdiff ha.1,add_comm]
    exact (ih A s fun B hb => h B (ha.trans hb)).join
      (ih _ t fun B hb => h B (ha.diff.trans hb))

end CubicGirthSix

namespace CubicGirthSix
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V} [DecidableEq V]
  {U M C D R S T : Finset V} {x y : V} {k l : ℤ}

/-- Reinsert the selected vertices after solving the smaller marked instance. -/
theorem liftBound (S : Finset V)
    (hR : ∀ x ∈ R, x ∉ M → Hit G S x)
    (hT : ∀ x ∈ U \ R, x ∈ T → x ∉ M → Hit G S x)
    (h : Bound G (U \ R) T k) : Bound G U M (k + 12 * S.card) := by
  obtain ⟨D,hD,hk⟩ := h
  refine ⟨D ∪ S,?_,by have := card_union_le D S; omega⟩
  intro v hv hm
  by_cases hr : v ∈ R
  · exact (hR v hr hm).mono subset_union_right
  have hu := mem_sdiff.mpr ⟨hv,hr⟩
  by_cases ht : v ∈ T
  · exact (hT v hu ht hm).mono subset_union_right
  exact (hD v hu ht).mono subset_union_left

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem N_mono (G : SimpleGraph V) [DecidableRel G.Adj] (h : C ⊆ U) (x : V) :
    N G C x ⊆ N G U x := filter_subset_filter _ h

theorem degree_delete (G : SimpleGraph V) [DecidableRel G.Adj] (h : R ⊆ U) (x : V) :
    (N G (U \ R) x).card + (N G R x).card = (N G U x).card := by
  rw [show N G (U \ R) x = N G U x \ N G R x by
    ext v; simp only [memN,mem_sdiff]; tauto]
  exact card_sdiff_add_card_eq_card (N_mono G h x)

theorem weight_delete (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : R ⊆ U) (M T : Finset V) :
    W G U M - W G (U \ R) T =
    (∑ x ∈ R, wt M x (N G U x).card) -
    ∑ x ∈ U \ R, (wt T x (N G (U \ R) x).card - wt M x (N G U x).card) := by
  unfold W
  rw [sum_sub_distrib, ← sum_sdiff h]
  omega

def Star (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :=
  insert v (N G U v)

theorem star_subset (G : SimpleGraph V) [DecidableRel G.Adj] (hx : x ∈ U) :
    Star G U x ⊆ U := insert_subset hx (filter_subset ..)

theorem star_card (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :
    (Star G U x).card = (N G U x).card + 1 :=
  card_insert_of_notMem (by simp)

theorem star_hit (h : y ∈ Star G U x) : Hit G {x} y := by
  rcases mem_insert.mp h with rfl|h
  · exact Or.inl (mem_singleton_self _)
  · exact Or.inr ⟨x,mem_singleton_self _,(memN.mp h).2.symm⟩

theorem star_loss (g : NoShortCycles G) (hy : y ∈ U \ Star G U x) :
    (N G (Star G U x) y).card ≤ 1 := by
  have h : ∀ z ∈ N G (Star G U x) y, G.Adj x z := by
    intro z hz
    obtain ⟨hz,a⟩ := memN.mp hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ((mem_sdiff.mp hy).2 (mem_insert_of_mem
        (memN.mpr ⟨(mem_sdiff.mp hy).1,a.symm⟩))).elim
    exact (memN.mp hz).2
  apply card_le_one.mpr
  intro z hz w hw
  by_contra hne
  exact g.quad (h z hz) (memN.mp hz).2.symm (memN.mp hw).2 (h w hw).symm
    (fun he => (mem_sdiff.mp hy).2 (mem_insert.mpr (.inl he.symm))) hne

omit [DecidableEq V] in
theorem cut_count (G : SimpleGraph V) [DecidableRel G.Adj] (R U : Finset V) :
    ∑ y ∈ U, (N G R y).card = ∑ z ∈ R, (N G U z).card := by
  have eq (a : V) (B : Finset V) : (N G B a).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    simp [N]
  simp only [eq]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split_ifs with h t t <;> first | rfl | exact (t h.symm).elim | exact (h t.symm).elim

theorem star_cut (g : NoShortCycles G) (hx : x ∈ U)
    (reg : ∀ v ∈ U, (N G U v).card = 3) :
    ∑ y ∈ U \ Star G U x, (N G (Star G U x) y).card = 6 := by
  have h0 : N G (U \ Star G U x) x = ∅ := by
    ext y
    simp only [memN,mem_sdiff,Star,mem_insert,notMem_empty,iff_false]
    tauto
  have he : ∀ z ∈ N G U x, (N G (U \ Star G U x) z).card = 2 := by
    intro z hz
    obtain ⟨hu,a⟩ := memN.mp hz
    have heq : N G (Star G U x) z = {x} := by
      ext v
      rw [memN,mem_singleton]
      constructor
      · rintro ⟨hv,b⟩
        rcases mem_insert.mp hv with rfl|hv
        · rfl
        exact (g.tri a b (memN.mp hv).2.symm).elim
      · rintro rfl
        exact ⟨mem_insert_self ..,a.symm⟩
    have e := degree_delete G (star_subset G hx) z
    rw [heq,card_singleton,reg z hu] at e
    omega
  rw [cut_count, show Star G U x = insert x (N G U x) from rfl, sum_insert (by simp)]
  change (N G (U \ Star G U x) x).card +
    ∑ z ∈ N G U x, (N G (U \ Star G U x) z).card = 6
  rw [h0,card_empty,zero_add,sum_congr rfl he,sum_const,reg x hx]
  decide

theorem star_weight (g : NoShortCycles G) (hx : x ∈ U)
    (reg : ∀ v ∈ U, (N G U v).card = 3) :
    W G (U \ Star G U x) ∅ = 4 * (U.card : ℤ) - 10 := by
  let R := Star G U x
  have sub : R ⊆ U := star_subset G hx
  have cr : R.card = 4 := (star_card G U x).trans (by rw [reg x hx])
  have eq : W G (U \ R) ∅ = ∑ y ∈ U \ R, (4 + ((N G R y).card : ℤ)) := by
    refine sum_congr rfl fun y hy => ?_
    have hd := degree_delete G sub y
    rw [reg y (mem_sdiff.mp hy).1] at hd
    have hl : (N G R y).card ≤ 1 := star_loss g hy
    simp only [wt,notMem_empty,if_false]
    split_ifs <;> omega
  have hc : ∑ y ∈ U \ R, (N G R y).card = 6 := star_cut g hx reg
  change W G (U \ R) ∅ = _
  rw [eq,sum_add_distrib,sum_const,← Nat.cast_sum,hc,nsmul_eq_mul]
  have := card_sdiff_add_card_eq_card sub
  omega

theorem cubic_finish (g : NoShortCycles G) (hx : x ∈ U)
    (reg : ∀ v ∈ U, (N G U v).card = 3)
    (ih : Bound G (U \ Star G U x) ∅ (W G (U \ Star G U x) ∅)) :
    Bound G U ∅ (4 * U.card) := by
  obtain ⟨D,hd,hk⟩ := liftBound {x} (M := ∅) (fun _ h _ => star_hit h)
    (fun _ _ h => (notMem_empty _ h).elim) ih
  rw [star_weight g hx reg,card_singleton] at hk
  exact ⟨D,hd,by omega⟩

end CubicGirthSix

namespace CubicGirthSix
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U M C D R S T : Finset V} {x y : V} {k l : ℤ}

/-! ## The marked estimate and the induction hypothesis -/

structure Valid (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) : Prop where
  sub : ∀ x ∈ U, (N G U x).card ≤ 3
  mark : ∀ x ∈ U, x ∈ M → (N G U x).card ≤ 2

def Seven (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) :=
  U.card = 7 ∧ ∀ x ∈ U, x ∉ M ∧ (N G U x).card = 2

def Eight (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) :=
  U.card = 8 ∧ (U ∩ M).card = 3 ∧
  (∀ x ∈ U, (N G U x).card = 2 ∧ Hit G (U ∩ M) x) ∧
  ∀ a ∈ U ∩ M, ∀ b ∈ U ∩ M, a ≠ b →
    (∃ c ∈ U, G.Adj a c ∧ G.Adj c b) ∨
    (∃ c ∈ U, ∃ d ∈ U, G.Adj a c ∧ G.Adj c d ∧ G.Adj d b)

def Special (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) :=
  (∀ x ∈ U, 2 ≤ (N G U x).card) ∧ ∃ x ∈ U, x ∈ M

open scoped Classical in
noncomputable def bonus (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) : ℤ :=
  if Seven G U M then -1 else if Special G U M then (if Eight G U M then 1 else 2) else 0

def Estimate (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) :=
  Bound G U M (W G U M - bonus G U M)

def Smaller (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∀ ⦃C⦄, C ⊂ U → ∀ T, Conn G C → Valid G C T → Estimate G C T

structure Bad (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) : Prop where
  girth : NoShortCycles G
  conn : Conn G U
  valid : Valid G U M
  ih : Smaller G U
  fail : ¬ Estimate G U M

omit [DecidableEq V] in
theorem Valid.closed (v : Valid G U M) (c : Closed G U C) : Valid G C M := by
  constructor
  · intro x hx
    rw [c.nb hx]
    exact v.sub x (c.1 hx)
  · intro x hx hm
    rw [c.nb hx]
    exact v.mark x (c.1 hx) hm

omit [DecidableEq V] in
theorem Valid.restrict (v : Valid G U M) (h : C ⊆ U) : Valid G C M :=
  ⟨fun x hx => (card_le_card (N_mono G h x)).trans (v.sub x (h hx)),
    fun x hx hm => (card_le_card (N_mono G h x)).trans (v.mark x (h hx) hm)⟩

theorem bonus_le : bonus G U M ≤ 2 := by unfold bonus; split_ifs <;> decide
theorem bonus_nonneg (h : ¬ Seven G U M) : 0 ≤ bonus G U M := by
  unfold bonus
  rw [if_neg h]
  split_ifs <;> decide

theorem Smaller.combine (ih : Smaller G U) (s : C ⊂ U) (v : Valid G C T)
    (f : V → ℤ)
    (hf : ∀ B, Closed G C B → Conn G B → ∑ x ∈ B, f x ≤ bonus G B T) :
    Bound G C T (W G C T - ∑ x ∈ C, f x) := by
  unfold W
  rw [← sum_sub_distrib]
  apply by_components
  intro B hb cb
  rw [sum_sub_distrib,← hb.weight T]
  exact (ih (lt_of_le_of_lt hb.1 s) T cb (v.closed hb)).weaken
    (sub_le_sub_left (hf B hb cb) _)

theorem Smaller.plain (ih : Smaller G U) (s : C ⊂ U) (v : Valid G C T)
    (hf : ∀ B, Closed G C B → Conn G B → ¬ Seven G B T) :
    Bound G C T (W G C T) := by
  simpa using ih.combine s v (fun _ => 0) (fun B hb cb => by
    simpa using bonus_nonneg (hf B hb cb))

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Conn.boundary (c : Conn G U) (s : C ⊂ U) (h : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ U, y ∉ C ∧ G.Adj x y := by
  by_contra! hn
  exact s.2 (c.2 C ⟨s.1, fun x hx y hy a =>
    by_contra fun m => hn x hx y hy m a⟩ h ▸ Subset.rfl)

omit [DecidableRel G.Adj] in
theorem Conn.attach (c : Conn G U) (hr : R ⊆ U) (hn : R.Nonempty)
    (hb : Closed G (U \ R) C) (hc : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ R, G.Adj x y := by
  obtain ⟨x,hx,y,hy,hm,a⟩ := c.boundary
    (lt_of_le_of_lt hb.1 (sdiff_ssubset hr hn)) hc
  exact ⟨x,hx,y,by_contra fun h => hm (hb.2 x hx y (mem_sdiff.mpr ⟨hy,h⟩) a),a⟩

theorem Bad.not_cubic (b : Bad G U M) (reg : ∀ v ∈ U, (N G U v).card = 3) : False := by
  obtain ⟨x,hx⟩ := b.conn.1
  let R := Star G U x
  have hs : R ⊆ U := star_subset G hx
  have hn : R.Nonempty := ⟨x,mem_insert_self ..⟩
  have v : Valid G (U \ R) ∅ :=
    ⟨(b.valid.restrict (sdiff_subset (s := U) (t := R))).sub, by simp⟩
  have ih : Bound G (U \ R) ∅ (W G (U \ R) ∅) := by
    apply b.ih.plain (sdiff_ssubset hs hn) v
    intro B hb _ h7
    have he : ∀ y ∈ B, (N G R y).card = 1 := by
      intro y hy
      have e := degree_delete G hs y
      rw [reg y (mem_sdiff.mp (hb.1 hy)).1, ← hb.nb hy,(h7.2 y hy).2] at e
      omega
    have hle : ∑ y ∈ B, (N G R y).card ≤ 6 :=
      (sum_le_sum_of_subset hb.1).trans_eq (star_cut b.girth hx reg)
    rw [sum_congr rfl he,sum_const,h7.1] at hle
    exact absurd hle (by decide)
  obtain ⟨D,hD,cD⟩ := cubic_finish b.girth hx reg ih
  have hw : W G U M = 4 * U.card := by
    have h : ∀ y ∈ U, wt M y (N G U y).card = 4 := by
      intro y hy
      rw [reg y hy]
      simp [wt]
    unfold W
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
  have hm : ¬ Special G U M := by
    rintro ⟨_,y,hy,h⟩
    have := b.valid.mark y hy h
    rw [reg y hy] at this
    omega
  have hb : bonus G U M ≤ 0 := by unfold bonus; rw [if_neg hm]; split <;> decide
  exact b.fail ⟨D,fun y hy _ => hD y hy (notMem_empty _),by omega⟩

end CubicGirthSix

namespace CubicGirthSix
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U M C D R S T : Finset V} {x y z : V} {k l : ℤ}

variable {F : Finset V}

theorem min_weight (M : Finset V) (x : V) (d : ℕ) : 4 ≤ wt M x d := by
  unfold wt
  split_ifs <;> decide

theorem Smaller.cover (ih : Smaller G U) (c : Conn G U) (v : Valid G U M)
    (hr : R ⊆ U) (hn : R.Nonempty) (S : Finset V)
    (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (ha : ∀ x ∈ U \ R, ∀ y ∈ R, G.Adj x y → Hit G S x) :
    Bound G U M (W G U M - (∑ x ∈ R, wt M x (N G U x).card) + 12 * S.card) := by
  let T := M ∪ (U \ R).filter (fun x => (N G R x).Nonempty)
  have ht : ∀ x ∈ U \ R, x ∈ T ↔ x ∈ M ∨ (N G R x).Nonempty := by
    intro x hx
    simp [T,hx]
  have val : Valid G (U \ R) T := by
    refine ⟨(v.restrict (show U \ R ⊆ U from sdiff_subset)).sub,?_⟩
    intro x hx hm
    rcases (ht x hx).mp hm with hm|hp
    · exact (v.restrict sdiff_subset).mark x hx hm
    have := v.sub x (mem_sdiff.mp hx).1
    have := card_pos.mpr hp
    have := degree_delete G hr x
    omega
  have ih' := ih.plain (sdiff_ssubset hr hn) val (by
    intro B hb cb h7
    obtain ⟨x,hx,y,hy,a⟩ := c.attach hr hn hb cb.1
    exact (h7.2 x hx).1 ((ht x (hb.1 hx)).mpr (.inr ⟨y,memN.mpr ⟨hy,a⟩⟩)))
  have hw : W G (U \ R) T ≤ ∑ x ∈ U \ R, wt M x (N G U x).card := by
    apply sum_le_sum
    intro x hx
    by_cases h : x ∈ T
    · simpa only [wt,if_pos h] using min_weight M x (N G U x).card
    have e := not_or.mp (mt (ht x hx).mpr h)
    have d := degree_delete G hr x
    rw [not_nonempty_iff_eq_empty.mp e.2,card_empty,add_zero] at d
    simp only [wt,if_neg h,if_neg e.1,d,le_refl]
  apply (liftBound S hd ?_ ih').weaken
  · unfold W at hw ⊢
    rw [← sum_sdiff hr]
    omega
  · intro x hx hm h
    obtain ⟨y,hy⟩ := ((ht x hx).mp hm).resolve_left h
    exact ha x hx y (memN.mp hy).1 (memN.mp hy).2

/-! ## Minimum degree and separation of marks -/

theorem Bad.no_isolate (b : Bad G U M) (hx : x ∈ U) (hz : (N G U x).card = 0) : False := by
  have hc : Closed G U {x} := by
    refine ⟨singleton_subset_iff.mpr hx,?_⟩
    intro y hy z hz' a
    rw [mem_singleton.mp hy] at a
    have hp := card_pos.mpr (show (N G U x).Nonempty from ⟨z,memN.mpr ⟨hz',a⟩⟩)
    omega
  have hu := b.conn.2 _ hc (singleton_nonempty _)
  have h : ¬ Special G U M := fun s => by have := s.1 _ hx; omega
  have hb : bonus G U M ≤ 0 := by unfold bonus; rw [if_neg h]; split <;> decide
  have hw : W G U M = wt M x 0 := by
    unfold W
    rw [← hu,sum_singleton,hu,hz]
  apply b.fail
  by_cases hm : x ∈ M
  · refine ⟨∅,?_,by rw [hw,card_empty]; have := min_weight M x 0; omega⟩
    intro y hy hn
    rw [← hu,mem_singleton] at hy
    exact (hn (hy.symm ▸ hm)).elim
  · refine ⟨{x},?_,?_⟩
    · intro y hy _
      exact Or.inl (hu.symm ▸ hy)
    rw [hw,card_singleton,wt,if_neg hm,if_pos rfl]
    omega

theorem Bad.no_bare_leaf (b : Bad G U M) (hx : x ∈ U)
    (d : (N G U x).card = 1) (hm : x ∉ M) : False := by
  obtain ⟨y,e⟩ := card_eq_one.mp d
  have hy := memN.mp (show y ∈ N G U x by rw [e]; simp)
  let R : Finset V := {x,y}
  have sub : R ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy.1)
  have h := b.ih.cover b.conn b.valid sub ⟨x,mem_insert_self ..⟩ {y} (by
    intro a ha _
    rcases mem_insert.mp ha with rfl|ha
    · exact .inr ⟨y,mem_singleton_self _,hy.2⟩
    exact .inl ha) (by
    intro a ha z hz az
    rcases mem_insert.mp hz with rfl|hz
    · have := memN.mpr ⟨(mem_sdiff.mp ha).1,az.symm⟩
      rw [e] at this
      exact .inl this
    exact .inr ⟨z,hz,az⟩)
  have sp : ¬ Special G U M := fun s => by have := s.1 _ hx; omega
  have hb : bonus G U M ≤ 0 := by unfold bonus; rw [if_neg sp]; split <;> decide
  apply b.fail
  apply h.weaken
  dsimp only [R]
  rw [sum_insert (by simpa using hy.2.ne),sum_singleton,d,card_singleton]
  have := min_weight M y (N G U y).card
  have ew : wt M x 1 = 8 := by simp [wt,hm]
  omega

/-- Charge a possible new seven-cycle to any cubic attachment. -/
theorem Smaller.prune (ih : Smaller G U) (c : Conn G U) (v : Valid G U M)
    (hr : R ⊆ U) (hn : R.Nonempty)
    (g : V → ℤ)
    (h : ∀ x ∈ U \ R, wt M x (N G (U \ R) x).card +
      (if (N G R x).Nonempty ∧ (N G (U \ R) x).card = 2 then 1 else 0) ≤
      wt M x (N G U x).card + g x) :
    Bound G (U \ R) M (W G U M - (∑ x ∈ R, wt M x (N G U x).card) +
      ∑ x ∈ U \ R, g x) := by
  let f : V → ℤ := fun x =>
    if (N G R x).Nonempty ∧ (N G (U \ R) x).card = 2 then 1 else 0
  have hp : ∀ x, 0 ≤ f x := by intro x; unfold f; split <;> decide
  have aux := ih.combine (sdiff_ssubset hr hn) (v.restrict sdiff_subset) (fun x => -f x)
    (by
      intro B hb cb
      rw [sum_neg_distrib]
      by_cases h7 : Seven G B M
      · obtain ⟨x,hx,y,hy,a⟩ := c.attach hr hn hb cb.1
        have he : f x = 1 := if_pos ⟨⟨y,memN.mpr ⟨hy,a⟩⟩,hb.nb hx ▸ (h7.2 x hx).2⟩
        have hl := single_le_sum (f := f) (fun x _ => hp x) hx
        unfold bonus
        rw [if_pos h7]
        omega
      have := bonus_nonneg h7
      have := sum_nonneg (s := B) (f := f) (fun x _ => hp x)
      omega)
  apply aux.weaken
  have hsum := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hsum
  unfold W
  unfold f
  rw [sum_neg_distrib, ← sum_sdiff hr]
  omega

theorem Smaller.trim (ih : Smaller G U) (c : Conn G U) (v : Valid G U M)
    (hr : R ⊆ U) (hn : R.Nonempty) (S : Finset V)
    (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (hl : ∀ x ∈ U \ R, (N G R x).card ≤ 1)
    (hv : ∀ x ∈ U \ R, (N G R x).Nonempty → x ∉ M → 2 ≤ (N G U x).card) :
    Bound G U M (W G U M - (∑ x ∈ R, wt M x (N G U x).card) +
      3 * (∑ y ∈ R, ((N G (U \ R) y).card : ℤ)) + 12 * S.card) := by
  have h := ih.prune c v hr hn (fun x => 3 * ((N G R x).card : ℤ)) (by
    intro x hx
    have e := degree_delete G hr x
    have l := hl x hx
    have m := hv x hx
    have t := v.sub x (mem_sdiff.mp hx).1
    rw [← card_pos] at m
    simp only [← card_pos,wt]
    by_cases hm : x ∈ M
    · simp only [if_pos hm]
      split <;> omega
    have m' : 0 < (N G R x).card → 2 ≤ (N G U x).card := fun h => m h hm
    simp only [if_neg hm]
    split_ifs <;> omega)
  rw [← mul_sum, ← Nat.cast_sum, cut_count,Nat.cast_sum] at h
  exact liftBound S hd (fun _ _ hm hn => (hn hm).elim) h

theorem Bad.no_leaf (b : Bad G U M) (hx : x ∈ U) (d : (N G U x).card = 1) : False := by
  by_cases hm : x ∈ M
  swap
  · exact b.no_bare_leaf hx d hm
  have sub : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr hx
  have h := b.ih.trim b.conn b.valid sub (singleton_nonempty x) ∅
    (by simp [hm]) (fun y _ => (card_le_card (filter_subset _ _)).trans_eq (card_singleton x))
    (by
      intro y hy _ ny
      have hu := (mem_sdiff.mp hy).1
      by_contra! ht
      have hz : (N G U y).card ≠ 0 := b.no_isolate hu
      exact b.no_bare_leaf hu (by omega) ny)
  have sp : ¬ Special G U M := fun s => by have := s.1 _ hx; omega
  have hb : bonus G U M ≤ 0 := by unfold bonus; rw [if_neg sp]; split <;> decide
  apply b.fail
  apply h.weaken
  rw [sum_singleton,sum_singleton,card_empty,wt,if_pos hm]
  have := card_le_card (N_mono G (show U \ {x} ⊆ U from sdiff_subset) x)
  omega

theorem Bad.low (b : Bad G U M) (hx : x ∈ U) : 2 ≤ (N G U x).card := by
  have hz : (N G U x).card ≠ 0 := b.no_isolate hx
  have ho : (N G U x).card ≠ 1 := b.no_leaf hx
  omega

theorem Bad.mark_two (b : Bad G U M) (hx : x ∈ U) (hm : x ∈ M) :
    (N G U x).card = 2 := (b.valid.mark x hx hm).antisymm (b.low hx)

theorem Bad.independent (b : Bad G U M) (hx : x ∈ U) (hy : y ∈ U)
    (mx : x ∈ M) (my : y ∈ M) (a : G.Adj x y) : False := by
  let R : Finset V := {x,y}
  have sub : R ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
  have h := b.ih.trim b.conn b.valid sub ⟨x,mem_insert_self ..⟩ ∅
    (by simp [R,mx,my]) (by
      intro z _
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨hu,au⟩ := memN.mp hu
      obtain ⟨hv,av⟩ := memN.mp hv
      simp only [R,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · rfl
      · exact (b.girth.tri au a av.symm).elim
      · exact (b.girth.tri av a au.symm).elim
      · rfl) (fun _ h _ _ => b.low (mem_sdiff.mp h).1)
  have ex := degree_delete G sub x
  have ey := degree_delete G sub y
  have px := card_pos.mpr (show (N G R x).Nonempty from ⟨y,memN.mpr ⟨by simp [R],a⟩⟩)
  have py := card_pos.mpr (show (N G R y).Nonempty from ⟨x,memN.mpr ⟨by simp [R],a.symm⟩⟩)
  rw [b.mark_two hx mx] at ex
  rw [b.mark_two hy my] at ey
  have ht : ∀ f : V → ℤ, R.sum f = f x + f y := by
    intro f
    simp [R,a.ne]
  apply b.fail
  apply h.weaken
  rw [ht,ht,card_empty]
  simp only [wt,if_pos mx,if_pos my]
  have := bonus_le (G := G) (U := U) (M := M)
  omega

abbrev deg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :=
  (N G U x).card

def Gain (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) (x : V) :=
  wt M x (deg G U x)

def Boundary (G : SimpleGraph V) [DecidableRel G.Adj] (U R : Finset V) :=
  (U \ R).filter (fun x => (N G R x).Nonempty)

theorem boundary_iff : x ∈ Boundary G U R ↔ x ∈ U \ R ∧ ∃ y ∈ R, G.Adj x y := by
  simp [Boundary,Finset.Nonempty]

theorem offBoundary (hx : x ∈ U \ R) (hb : x ∉ Boundary G U R) :
    N G (U \ R) x = N G U x := by
  rw [boundary_iff] at hb
  ext y
  simp only [memN,mem_sdiff]
  grind

theorem Valid.add_marks (v : Valid G U M) (hr : R ⊆ U)
    (ht : T ⊆ Boundary G U R) : Valid G (U \ R) (M ∪ T) := by
  have h := v.restrict (show U \ R ⊆ U from sdiff_subset)
  refine ⟨h.sub,?_⟩
  intro x hx hm
  rcases mem_union.mp hm with hm|hm
  · exact h.mark x hx hm
  have hp := card_pos.mpr (mem_filter.mp (ht hm)).2
  have := v.sub x (mem_sdiff.mp hx).1
  have := degree_delete G hr x
  omega

theorem Bad.dist_two (b : Bad G U M) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (a : G.Adj x y) (d : G.Adj x z) (ne : y ≠ z) (h : deg G U x = 2) :
    N G U x = {y,z} := by
  have sub : ({y,z} : Finset V) ⊆ N G U x :=
    insert_subset (memN.mpr ⟨hy,a⟩) (singleton_subset_iff.mpr (memN.mpr ⟨hz,d⟩))
  exact (eq_of_subset_of_card_le sub (by
    have := b.low hx
    simp only [deg] at h
    simp [h,ne])).symm

theorem Bad.next (b : Bad G U M) (hx : x ∈ U) (y : V) :
    ∃ z ∈ U, G.Adj x z ∧ z ≠ y := by
  obtain ⟨z,hz,n⟩ := exists_mem_ne (b.low hx) y
  exact ⟨z,(memN.mp hz).1,(memN.mp hz).2,n⟩

theorem Bad.fork (b : Bad G U M) (hx : x ∈ U) (hy : y ∈ U) (a : G.Adj x y)
    (d : deg G U x = 3) : ∃ z ∈ U, ∃ t ∈ U, z ≠ y ∧ t ≠ y ∧ z ≠ t ∧
    G.Adj x z ∧ G.Adj x t ∧ N G U x = {y,z,t} := by
  have m := memN.mpr ⟨hy,a⟩
  have h : ((N G U x).erase y).card = 2 := by
    unfold deg at d
    rw [card_erase_of_mem m,d]
  obtain ⟨z,t,n,e⟩ := card_eq_two.mp h
  have hz := mem_erase.mp (show z ∈ (N G U x).erase y by simp [e])
  have ht := mem_erase.mp (show t ∈ (N G U x).erase y by simp [e])
  have := b.low hx
  exact ⟨z,(memN.mp hz.2).1,t,(memN.mp ht.2).1,hz.1,ht.1,n,(memN.mp hz.2).2,
    (memN.mp ht.2).2,by rw [← e,insert_erase m]⟩

/-! ## Enumerating the two exceptional cycles -/

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem next_ne {v w : V} (c : ∀ t ∈ U, G.Adj x t → t = y ∨ t = z)
    (m : v ∈ U) (a : G.Adj v w) (l : y ≠ v) (r : z ≠ v) : x ≠ w :=
  fun e => (c v m (e.symm ▸ a.symm)).elim l.symm r.symm

theorem ring7 (h : Conn G U) (d : ∀ x ∈ U, deg G U x = 2)
    (size : U.card = 7) (p0 : V) (m0 : p0 ∈ U) :
    ∃ p1 p2 p3 p4 p5 p6, U = {p0,p1,p2,p3,p4,p5,p6} ∧
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p0 ≠ p5 ∧ p0 ≠ p6 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧ p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧ p4 ≠ p5 ∧ p4 ≠ p6 ∧ p5 ≠ p6 ∧
    G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 p4 ∧ G.Adj p4 p5 ∧ G.Adj p5 p6 ∧ G.Adj p6 p0 := by
  have next (x : V) (hx : x ∈ U) (y : V) : ∃ z ∈ U, G.Adj x z ∧ z ≠ y := by
    obtain ⟨z,hz,ne⟩ := exists_mem_ne (show 1 < (N G U x).card by
      have := d x hx; unfold deg at this; omega) y
    exact ⟨z,(memN.mp hz).1,(memN.mp hz).2,ne⟩
  have two {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (ab : G.Adj a b) (ac : G.Adj a c) (ne : b ≠ c) :
      ∀ y ∈ U, G.Adj a y → y = b ∨ y = c := by
    have hs : ({b,c} : Finset V) ⊆ N G U a :=
      insert_subset (memN.mpr ⟨hb,ab⟩) (singleton_subset_iff.mpr (memN.mpr ⟨hc,ac⟩))
    have he := eq_of_subset_of_card_le hs (by
      have := d a ha; unfold deg at this; simp [this,ne])
    intro y hy ay
    have hy' := memN.mpr ⟨hy,ay⟩
    simpa [← he] using hy'
  obtain ⟨p1,m1,a0,n01⟩ := next p0 m0 p0
  have e01 := n01.symm
  obtain ⟨p2,m2,a1,n2⟩ := next p1 m1 p0
  have e12 := a1.ne
  have e02 := n2.symm
  have t1 := two m1 m0 m2 a0.symm a1 e02
  obtain ⟨p3,m3,a2,n3⟩ := next p2 m2 p1
  have e23 := a2.ne
  have e13 := n3.symm
  have t2 := two m2 m1 m3 a1.symm a2 e13
  have e03 : p0 ≠ p3 := by
    intro he
    have t0 := two m0 m1 m2 a0 (show G.Adj p0 p2 from he.symm ▸ a2.symm) e12
    have hsub : ({p0,p1,p2} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2]
    have hc : Closed G U {p0,p1,p2} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e12] at size
  obtain ⟨p4,m4,a3,n4⟩ := next p3 m3 p2
  have e34 := a3.ne
  have e24 := n4.symm
  have t3 := two m3 m2 m4 a2.symm a3 e24
  have e14 := next_ne t1 m3 a3 e03 e23
  have e04 : p0 ≠ p4 := by
    intro he
    have t0 := two m0 m1 m3 a0 (show G.Adj p0 p3 from he.symm ▸ a3.symm) e13
    have hsub : ({p0,p1,p2,p3} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3]
    have hc : Closed G U {p0,p1,p2,p3} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e12,e13,e23] at size
  obtain ⟨p5,m5,a4,n5⟩ := next p4 m4 p3
  have e45 := a4.ne
  have e35 := n5.symm
  have t4 := two m4 m3 m5 a3.symm a4 e35
  have e15 := next_ne t1 m4 a4 e04 e24
  have e25 := next_ne t2 m4 a4 e14 e34
  have e05 : p0 ≠ p5 := by
    intro he
    have t0 := two m0 m1 m4 a0 (show G.Adj p0 p4 from he.symm ▸ a4.symm) e14
    have hsub : ({p0,p1,p2,p3,p4} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4]
    have hc : Closed G U {p0,p1,p2,p3,p4} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
      · have := t4 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] at size
  obtain ⟨p6,m6,a5,n6⟩ := next p5 m5 p4
  have e56 := a5.ne
  have e46 := n6.symm
  have t5 := two m5 m4 m6 a4.symm a5 e46
  have e16 := next_ne t1 m5 a5 e05 e25
  have e26 := next_ne t2 m5 a5 e15 e35
  have e36 := next_ne t3 m5 a5 e25 e45
  have e06 : p0 ≠ p6 := by
    intro he
    have t0 := two m0 m1 m5 a0 (show G.Adj p0 p5 from he.symm ▸ a5.symm) e15
    have hsub : ({p0,p1,p2,p3,p4,p5} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4,m5]
    have hc : Closed G U {p0,p1,p2,p3,p4,p5} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
      · have := t4 y hy ay; grind only
      · have := t5 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45] at size
  obtain ⟨p7,m7,a6,n7⟩ := next p6 m6 p5
  have e67 := a6.ne
  have e57 := n7.symm
  have t6 := two m6 m5 m7 a5.symm a6 e57
  have e17 := next_ne t1 m6 a6 e06 e26
  have e27 := next_ne t2 m6 a6 e16 e36
  have e37 := next_ne t3 m6 a6 e26 e46
  have e47 := next_ne t4 m6 a6 e36 e56
  have hsub : ({p0,p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4,m5,m6]
  have heq := eq_of_subset_of_card_le hsub (by simp [size,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56])
  have hlast : p7 = p0 := by
    rw [← heq] at m7
    simp only [mem_insert,mem_singleton] at m7
    grind only
  rw [hlast] at a6
  exact ⟨p1,p2,p3,p4,p5,p6,heq.symm,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩

theorem ring8 (h : Conn G U) (d : ∀ x ∈ U, deg G U x = 2)
    (size : U.card = 8) (p0 : V) (m0 : p0 ∈ U) :
    ∃ p1 p2 p3 p4 p5 p6 p7, U = {p0,p1,p2,p3,p4,p5,p6,p7} ∧
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p0 ≠ p5 ∧ p0 ≠ p6 ∧ p0 ≠ p7 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧ p1 ≠ p7 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧ p2 ≠ p7 ∧ p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧ p3 ≠ p7 ∧ p4 ≠ p5 ∧ p4 ≠ p6 ∧ p4 ≠ p7 ∧ p5 ≠ p6 ∧ p5 ≠ p7 ∧ p6 ≠ p7 ∧
    G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 p4 ∧ G.Adj p4 p5 ∧ G.Adj p5 p6 ∧ G.Adj p6 p7 ∧ G.Adj p7 p0 := by
  have next (x : V) (hx : x ∈ U) (y : V) : ∃ z ∈ U, G.Adj x z ∧ z ≠ y := by
    obtain ⟨z,hz,ne⟩ := exists_mem_ne (show 1 < (N G U x).card by
      have := d x hx; unfold deg at this; omega) y
    exact ⟨z,(memN.mp hz).1,(memN.mp hz).2,ne⟩
  have two {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (ab : G.Adj a b) (ac : G.Adj a c) (ne : b ≠ c) :
      ∀ y ∈ U, G.Adj a y → y = b ∨ y = c := by
    have hs : ({b,c} : Finset V) ⊆ N G U a :=
      insert_subset (memN.mpr ⟨hb,ab⟩) (singleton_subset_iff.mpr (memN.mpr ⟨hc,ac⟩))
    have he := eq_of_subset_of_card_le hs (by
      have := d a ha; unfold deg at this; simp [this,ne])
    intro y hy ay
    have hy' := memN.mpr ⟨hy,ay⟩
    simpa [← he] using hy'
  obtain ⟨p1,m1,a0,n01⟩ := next p0 m0 p0
  have e01 := n01.symm
  obtain ⟨p2,m2,a1,n2⟩ := next p1 m1 p0
  have e12 := a1.ne
  have e02 := n2.symm
  have t1 := two m1 m0 m2 a0.symm a1 e02
  obtain ⟨p3,m3,a2,n3⟩ := next p2 m2 p1
  have e23 := a2.ne
  have e13 := n3.symm
  have t2 := two m2 m1 m3 a1.symm a2 e13
  have e03 : p0 ≠ p3 := by
    intro he
    have t0 := two m0 m1 m2 a0 (show G.Adj p0 p2 from he.symm ▸ a2.symm) e12
    have hsub : ({p0,p1,p2} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2]
    have hc : Closed G U {p0,p1,p2} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e12] at size
  obtain ⟨p4,m4,a3,n4⟩ := next p3 m3 p2
  have e34 := a3.ne
  have e24 := n4.symm
  have t3 := two m3 m2 m4 a2.symm a3 e24
  have e14 := next_ne t1 m3 a3 e03 e23
  have e04 : p0 ≠ p4 := by
    intro he
    have t0 := two m0 m1 m3 a0 (show G.Adj p0 p3 from he.symm ▸ a3.symm) e13
    have hsub : ({p0,p1,p2,p3} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3]
    have hc : Closed G U {p0,p1,p2,p3} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e12,e13,e23] at size
  obtain ⟨p5,m5,a4,n5⟩ := next p4 m4 p3
  have e45 := a4.ne
  have e35 := n5.symm
  have t4 := two m4 m3 m5 a3.symm a4 e35
  have e15 := next_ne t1 m4 a4 e04 e24
  have e25 := next_ne t2 m4 a4 e14 e34
  have e05 : p0 ≠ p5 := by
    intro he
    have t0 := two m0 m1 m4 a0 (show G.Adj p0 p4 from he.symm ▸ a4.symm) e14
    have hsub : ({p0,p1,p2,p3,p4} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4]
    have hc : Closed G U {p0,p1,p2,p3,p4} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
      · have := t4 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] at size
  obtain ⟨p6,m6,a5,n6⟩ := next p5 m5 p4
  have e56 := a5.ne
  have e46 := n6.symm
  have t5 := two m5 m4 m6 a4.symm a5 e46
  have e16 := next_ne t1 m5 a5 e05 e25
  have e26 := next_ne t2 m5 a5 e15 e35
  have e36 := next_ne t3 m5 a5 e25 e45
  have e06 : p0 ≠ p6 := by
    intro he
    have t0 := two m0 m1 m5 a0 (show G.Adj p0 p5 from he.symm ▸ a5.symm) e15
    have hsub : ({p0,p1,p2,p3,p4,p5} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4,m5]
    have hc : Closed G U {p0,p1,p2,p3,p4,p5} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
      · have := t4 y hy ay; grind only
      · have := t5 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45] at size
  obtain ⟨p7,m7,a6,n7⟩ := next p6 m6 p5
  have e67 := a6.ne
  have e57 := n7.symm
  have t6 := two m6 m5 m7 a5.symm a6 e57
  have e17 := next_ne t1 m6 a6 e06 e26
  have e27 := next_ne t2 m6 a6 e16 e36
  have e37 := next_ne t3 m6 a6 e26 e46
  have e47 := next_ne t4 m6 a6 e36 e56
  have e07 : p0 ≠ p7 := by
    intro he
    have t0 := two m0 m1 m6 a0 (show G.Adj p0 p6 from he.symm ▸ a6.symm) e16
    have hsub : ({p0,p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4,m5,m6]
    have hc : Closed G U {p0,p1,p2,p3,p4,p5,p6} := by
      refine ⟨hsub,?_⟩
      intro a ha y hy ay
      simp only [mem_insert,mem_singleton] at ha ⊢
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have := t0 y hy ay; grind only
      · have := t1 y hy ay; grind only
      · have := t2 y hy ay; grind only
      · have := t3 y hy ay; grind only
      · have := t4 y hy ay; grind only
      · have := t5 y hy ay; grind only
      · have := t6 y hy ay; grind only
    have heq := h.2 _ hc ⟨p0,mem_insert_self ..⟩
    rw [← heq] at size
    simp [e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56] at size
  obtain ⟨p8,m8,a7,n8⟩ := next p7 m7 p6
  have e78 := a7.ne
  have e68 := n8.symm
  have t7 := two m7 m6 m8 a6.symm a7 e68
  have e18 := next_ne t1 m7 a7 e07 e27
  have e28 := next_ne t2 m7 a7 e17 e37
  have e38 := next_ne t3 m7 a7 e27 e47
  have e48 := next_ne t4 m7 a7 e37 e57
  have e58 := next_ne t5 m7 a7 e47 e67
  have hsub : ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) ⊆ U := by simp [Finset.insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7]
  have heq := eq_of_subset_of_card_le hsub (by simp [size,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67])
  have hlast : p8 = p0 := by
    rw [← heq] at m8
    simp only [mem_insert,mem_singleton] at m8
    grind only
  rw [hlast] at a7
  exact ⟨p1,p2,p3,p4,p5,p6,p7,heq.symm,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67,a0,a1,a2,a3,a4,a5,a6,a7⟩

theorem Bad.not_seven (b : Bad G U M) (hs : Seven G U M) : False := by
  obtain ⟨p0,m0⟩ := b.conn.1
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 b.conn (fun x hx => (hs.2 x hx).2) hs.1 p0 m0
  have hw : W G U M = 35 := by
    have hh : ∀ x ∈ U, wt M x (N G U x).card = 5 := by
      intro x hx
      simp [wt,(hs.2 x hx).1,(hs.2 x hx).2]
    unfold W
    rw [sum_congr rfl hh,sum_const,hs.1]
    decide
  apply b.fail
  refine ⟨{p0,p3,p5},?_,?_⟩
  · intro x hx _
    rw [eq] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p0,by simp,a0.symm⟩
    · exact Or.inr ⟨p3,by simp,a2⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p3,by simp,a3.symm⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p0,by simp,a6⟩
  · rw [hw,bonus,if_pos hs]
    simp [e03,e05,e35]

theorem Bad.not_eight (b : Bad G U M) (hs : Eight G U M) : False := by
  have hw : W G U M = 37 := by
    have hh : ∀ x ∈ U, wt M x (N G U x).card = 5 - (if x ∈ M then 1 else 0) := by
      intro x hx
      rw [(hs.2.2.1 x hx).1]
      by_cases h : x ∈ M <;> simp [wt,h]
    unfold W
    rw [sum_congr rfl hh,sum_sub_distrib,sum_const,sum_boole,filter_mem_eq_inter,
      hs.1,hs.2.1]
    decide
  apply b.fail
  refine ⟨U ∩ M,fun x hx _ => (hs.2.2.1 x hx).2,?_⟩
  rw [hw,hs.2.1]
  unfold bonus
  rw [if_pos hs]
  split_ifs <;> decide

theorem Bad.full_bonus (b : Bad G U M) (hx : x ∈ U) (mx : x ∈ M) :
    bonus G U M = 2 := by
  have h : Special G U M := ⟨fun _ h => b.low h,x,hx,mx⟩
  unfold bonus
  rw [if_neg b.not_seven,if_pos h,if_neg b.not_eight]

theorem Bad.no_marks_bonus (b : Bad G U M) (h : ∀ x ∈ U, x ∉ M) :
    bonus G U M = 0 := by
  have ns : ¬ Special G U M := fun ⟨_,x,hx,mx⟩ => h x hx mx
  unfold bonus
  rw [if_neg b.not_seven,if_neg ns]

/-- A port is cubic before the deletion. -/
def Ports (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) :=
  C.filter (fun x => deg G U x = 3)

theorem Bad.port_iff (b : Bad G U M) (hr : R ⊆ U) (hb : Closed G (U \ R) C)
    (hs : Seven G C T) (hx : x ∈ C) :
    x ∈ Ports G U C ↔ (N G R x).Nonempty := by
  have d := degree_delete G hr x
  rw [← hb.nb hx,(hs.2 x hx).2] at d
  have := b.valid.sub x (mem_sdiff.mp (hb.1 hx)).1
  simp only [Ports,mem_filter,hx,true_and,deg,← card_pos]
  omega

theorem Bad.two_ports (b : Bad G U M) (hc : C ⊆ U) (cc : Conn G C)
    (hs : Seven G C M) (p0 : V) (m0 : p0 ∈ C) (d0 : deg G U p0 = 3)
    (one : ∀ y ∈ C, y ≠ p0 → deg G U y ≠ 3) : False := by
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 cc (fun x hx => (hs.2 x hx).2) hs.1 p0 m0
  have two : ∀ y ∈ C, y ≠ p0 → N G C y = N G U y := by
    intro y hy ne
    apply eq_of_subset_of_card_le (N_mono G hc _)
    have := one y hy ne
    unfold deg at this
    have := b.valid.sub y (hc hy)
    rw [(hs.2 y hy).2]
    omega
  have m1 : p1 ∈ C := by simp [eq]
  have m2 : p2 ∈ C := by simp [eq]
  have m3 : p3 ∈ C := by simp [eq]
  have m4 : p4 ∈ C := by simp [eq]
  have m5 : p5 ∈ C := by simp [eq]
  have m6 : p6 ∈ C := by simp [eq]
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ N G U p0, u ∉ C := by
    by_contra! hn
    have sub : N G U p0 ⊆ N G C p0 := fun y hy => memN.mpr ⟨hn y hy,(memN.mp hy).2⟩
    have e := card_le_card sub
    rw [(hs.2 p0 m0).2] at e
    unfold deg at d0
    omega
  obtain ⟨mu,au⟩ := memN.mp hu
  have closed : ∀ y ∈ C, ∀ x ∈ U, G.Adj x y → x ∉ C → y = p0 := by
    intro y hy x hx a h
    by_contra ne
    have hn := memN.mpr ⟨hx,a.symm⟩
    rw [← two y hy ne] at hn
    exact h (memN.mp hn).1
  have hw : (∑ y ∈ C, wt M y (N G U y).card) = 34 := by
    have hg : ∀ y ∈ C, wt M y (N G U y).card = 5 - (if y = p0 then 1 else 0) := by
      intro y hy
      by_cases he : y = p0
      · subst y
        unfold deg at d0
        simp [wt,d0]
      rw [← two y hy he,(hs.2 y hy).2]
      simp [wt,he,(hs.2 y hy).1]
    rw [sum_congr rfl hg,sum_sub_distrib,sum_const,hs.1,sum_ite_eq',if_pos m0]
    decide
  have e := b.ih.cover b.conn b.valid (insert_subset mu hc) ⟨u,mem_insert_self ..⟩
    {u,p2,p5} (by
      intro x hx _
      rcases mem_insert.mp hx with rfl|hx
      · exact .inl (mem_insert_self ..)
      rw [eq] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inr ⟨u,by simp,au⟩
      · exact Or.inr ⟨p2,by simp,a1⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p2,by simp,a2.symm⟩
      · exact Or.inr ⟨p5,by simp,a4⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p5,by simp,a5.symm⟩
    ) (by
      intro x hx y hy a
      have h := mem_sdiff.mp hx
      rcases mem_insert.mp hy with hye|hy
      · exact .inr ⟨y,by simp [hye],a⟩
      have he := closed y hy x h.1 a (fun h' => h.2 (mem_insert_of_mem h'))
      subst y
      have sub : N G C p0 ⊆ N G U p0 := N_mono G hc _
      have heq : insert u (N G C p0) = N G U p0 := by
        apply eq_of_subset_of_card_le (insert_subset hu sub)
        rw [card_insert_of_notMem (fun hu => nu (memN.mp hu).1),(hs.2 p0 m0).2]
        exact le_of_eq d0
      have he' := memN.mpr ⟨h.1,a.symm⟩
      rw [← heq] at he'
      exact (h.2 (mem_insert.mpr ((mem_insert.mp he').imp_right (fun h => (memN.mp h).1)))).elim)
  apply b.fail
  apply e.weaken
  rw [sum_insert nu,hw]
  have := min_weight M u (N G U u).card
  have := bonus_le (G := G) (U := U) (M := M)
  have hsize : (insert u ({p2,p5} : Finset V)).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  omega

theorem Bad.ports_pair (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (hb : Closed G (U \ R) C) (cc : Conn G C) (hs : Seven G C (M ∪ T)) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ x ∉ T ∧ y ∉ T ∧
      (N G R x).Nonempty ∧ (N G R y).Nonempty := by
  obtain ⟨x,hx,z,hz,a⟩ := b.conn.attach hr hn hb cc.1
  have nx : (N G R x).Nonempty := ⟨z,memN.mpr ⟨hz,a⟩⟩
  have dx := (mem_filter.mp ((b.port_iff hr hb hs hx).mpr nx)).2
  have hs' : Seven G C M :=
    ⟨hs.1,fun v hv => ⟨fun h => (hs.2 v hv).1 (mem_union_left _ h),(hs.2 v hv).2⟩⟩
  have ex : ∃ y ∈ C, y ≠ x ∧ deg G U y = 3 := by
    by_contra! h
    exact b.two_ports (hb.1.trans sdiff_subset) cc hs' x hx dx h
  obtain ⟨y,hy,ne,dy⟩ := ex
  exact ⟨x,hx,y,hy,ne.symm,fun h => (hs.2 x hx).1 (mem_union_right _ h),
    fun h => (hs.2 y hy).1 (mem_union_right _ h),nx,
    (b.port_iff hr hb hs hy).mp (mem_filter.mpr ⟨hy,dy⟩)⟩

theorem Seven.separate (h : Seven G C M) (cc : Conn G C) (g : NoShortCycles G)
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∉ C) (a : G.Adj z x) (d : G.Adj z y) :
    x = y := by
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,
    e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ :=
    ring7 cc (fun v hv => (h.2 v hv).2) h.1 x hx
  rw [eq] at hy hz
  simp only [mem_insert,mem_singleton] at hy hz
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (g.tri a a0 d.symm).elim
  · exact (g.quad a a0 a1 d.symm (by grind only) e02).elim
  · exact (g.pent a a0 a1 a2 d.symm).elim
  · exact (g.pent d a4 a5 a6 a.symm).elim
  · exact (g.quad d a5 a6 a.symm (by grind only) e05.symm).elim
  · exact (g.tri d a6 a.symm).elim

theorem Bad.single_side (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (z : V) (h : ∀ x ∈ U \ R, x ∉ T → ∀ y ∈ R, G.Adj x y → y = z)
    (hb : Closed G (U \ R) C) (cc : Conn G C) : ¬ Seven G C (M ∪ T) := by
  intro hs
  obtain ⟨x,hx,y,hy,ne,mx,my,⟨p,hp⟩,⟨q,hq⟩⟩ := b.ports_pair hr hn hb cc hs
  obtain ⟨pr,pa⟩ := memN.mp hp
  obtain ⟨qr,qa⟩ := memN.mp hq
  obtain rfl := h x (hb.1 hx) mx p pr pa
  have he := h y (hb.1 hy) my q qr qa
  subst q
  exact ne (hs.separate cc b.girth hx hy (fun h => (mem_sdiff.mp (hb.1 h)).2 pr)
    pa.symm qa.symm)

theorem Bad.between_roots (b : Bad G U M) (mx : x ∈ M) (hx : x ∈ U)
    (hy : y ∈ U) (hz : z ∈ U) (a : G.Adj x y) (d : G.Adj x z) (ne : y ≠ z)
    (dy : deg G U y = 3) (dz : deg G U z = 3) : False := by
  have he := b.dist_two hx hy hz a d ne (b.mark_two hx mx)
  have hr := singleton_subset_iff.mpr hx
  have hn := singleton_nonempty x
  have ih := b.ih.plain (sdiff_ssubset hr hn) (b.valid.restrict sdiff_subset)
    (by
      intro B hb cb
      simpa using b.single_side (T := ∅) hr hn x
        (fun _ _ _ _ h _ => mem_singleton.mp h) hb cb)
  have h : ∀ v ∈ U \ {x}, wt M v (N G (U \ {x}) v).card - wt M v (N G U v).card ≤
      ((N G {x} v).card : ℤ) := by
    intro v hv
    have hh := degree_delete G hr v
    rcases (N G {x} v).eq_empty_or_nonempty with h|⟨w,hw⟩
    · rw [h,card_empty,add_zero] at hh
      simp [hh]
    obtain ⟨hw,av⟩ := memN.mp hw
    rw [mem_singleton.mp hw] at av
    have hv' := memN.mpr ⟨(mem_sdiff.mp hv).1,av.symm⟩
    rw [he,mem_insert,mem_singleton] at hv'
    have dv : deg G U v = 3 := hv'.elim (fun e => e.symm ▸ dy) (fun e => e.symm ▸ dz)
    have eq : N G {x} v = {x} := by ext t; simp; grind only
    unfold deg at dv
    rw [eq,card_singleton,dv] at hh
    rw [eq,card_singleton,dv,show (N G (U \ {x}) v).card = 2 by omega]
    by_cases hm : v ∈ M <;> simp [wt,hm]
  have le := sum_le_sum h
  rw [← Nat.cast_sum,cut_count,sum_singleton] at le
  have lim := card_le_card (N_mono G (show U \ {x} ⊆ U from sdiff_subset) x)
  rw [b.mark_two hx mx] at lim
  have hw := weight_delete G hr M M
  rw [sum_singleton,wt,if_pos mx] at hw
  apply b.fail
  apply (liftBound ∅ (R := {x}) (M := M) (by simp [mx])
    (fun _ _ h nh => (nh h).elim) ih).weaken
  rw [card_empty,b.full_bonus hx mx]
  omega

/-! ## Weight changes on the boundary of a deletion -/

def delta (G : SimpleGraph V) [DecidableRel G.Adj] (U M R T : Finset V) (x : V) :=
  Gain G (U \ R) (M ∪ T) x - Gain G U M x

/-- An assignment of the component credits suffices to certify a reduction. -/
theorem Bad.pay (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x)
    (f : V → ℤ)
    (hc : ∀ B, Closed G (U \ R) B → Conn G B →
      ∑ x ∈ B, f x ≤ bonus G B (M ∪ T))
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ x ∈ Boundary G U R, delta G U M R T x ≤
      (∑ x ∈ R, Gain G U M x) + ∑ x ∈ U \ R, f x) : False := by
  have ih := b.ih.combine (sdiff_ssubset hr hn) (b.valid.add_marks hr ht) f hc
  have hw' := weight_delete G hr M (M ∪ T)
  have he : ∑ x ∈ Boundary G U R, delta G U M R T x =
      ∑ x ∈ U \ R, delta G U M R T x := by
    apply sum_subset (filter_subset ..)
    intro x hx h
    have m : x ∉ T := fun ht' => h (ht ht')
    simp [delta,Gain,deg,offBoundary hx h,wt,m]
  rw [he] at hw
  unfold delta Gain deg at hw
  apply b.fail
  apply (liftBound S (fun x hx => hd x (mem_union_left _ hx))
    (fun x _ h hm => hd x (mem_union_right _ ((mem_union.mp h).resolve_left hm)) hm) ih).weaken
  omega

theorem Bad.free (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x)
    (hc : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ T))
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ x ∈ Boundary G U R, delta G U M R T x ≤
      ∑ x ∈ R, Gain G U M x) : False :=
  b.pay hr hn S T ht hd (fun _ => 0)
    (fun B h c => by simpa using bonus_nonneg (hc B h c)) (by simpa using hw)

theorem Bad.save (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x)
    (hc : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ T))
    (x : V) (hx : x ∈ U \ R) (mx : x ∈ M ∪ T)
    (hmin : ∀ y ∈ Boundary G U R, 2 ≤ deg G (U \ R) y)
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ v ∈ Boundary G U R, delta G U M R T v ≤
      (∑ v ∈ R, Gain G U M v) + k)
    (hk : k ≤ 2) (he : ∀ B, Closed G (U \ R) B → Conn G B → x ∈ B →
      Eight G B (M ∪ T) → k ≤ 1) : False := by
  apply b.pay hr hn S T ht hd (fun y => if y = x then k else 0) _ (by simpa [hx] using hw)
  intro B hb cb
  rw [sum_ite_eq']
  by_cases m : x ∈ B
  · have hs : Special G B (M ∪ T) := by
      refine ⟨?_,x,m,mx⟩
      intro y hy
      rw [hb.nb hy]
      by_cases h : y ∈ Boundary G U R
      · exact hmin y h
      rw [offBoundary (hb.1 hy) h]
      exact b.low (mem_sdiff.mp (hb.1 hy)).1
    rw [if_pos m,bonus,if_neg (hc B hb cb),if_pos hs]
    split
    · exact he _ hb cb m ‹_›
    exact hk
  rw [if_neg m]
  exact bonus_nonneg (hc B hb cb)

theorem Eight.separate (h : Eight G C M) (g : NoShortCycles G)
    (hx : x ∈ C ∩ M) (hy : y ∈ C ∩ M) (hz : z ∉ C)
    (a : G.Adj z x) (d : G.Adj z y) : x = y := by
  by_contra ne
  rcases h.2.2.2 x hx y hy ne with ⟨p,hp,ap,pd⟩|⟨p,_,q,_,ap,pq,qd⟩
  · exact g.quad a ap pd d.symm (fun e => hz (e.symm ▸ hp)) ne
  exact g.pent a ap pq qd d.symm

theorem Bad.pair_save (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x)
    (hc : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ T))
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ R)
    (ax : G.Adj z x) (ay : G.Adj z y) (ne : x ≠ y)
    (hmin : ∀ v ∈ Boundary G U R, 2 ≤ deg G (U \ R) v)
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ v ∈ Boundary G U R, delta G U M R T v ≤
      (∑ v ∈ R, Gain G U M v) + 2) : False := by
  have mx : x ∈ M ∪ T := mem_union_right _ hx
  have my : y ∈ M ∪ T := mem_union_right _ hy
  apply b.pay hr hn S T ht hd
    (fun v => (if v = x then 1 else 0) + (if v = y then 1 else 0))
  · intro B hb cb
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
    have ns := hc B hb cb
    by_cases m : x ∈ B ∨ y ∈ B
    · have hs : Special G B (M ∪ T) := by
        constructor
        · intro v hv
          rw [hb.nb hv]
          by_cases h : v ∈ Boundary G U R
          · exact hmin _ h
          rw [offBoundary (hb.1 hv) h]
          exact b.low (mem_sdiff.mp (hb.1 hv)).1
        exact m.elim (fun h => ⟨x,h,mx⟩) (fun h => ⟨y,h,my⟩)
      have no : Eight G B (M ∪ T) → x ∈ B → y ∈ B → False :=
        fun e a d => ne (e.separate b.girth (mem_inter.mpr ⟨a,mx⟩) (mem_inter.mpr ⟨d,my⟩)
          (fun h => (mem_sdiff.mp (hb.1 h)).2 hz) ax ay)
      rw [bonus,if_neg ns,if_pos hs]
      split_ifs <;> first | decide | exact (no ‹_› ‹_› ‹_›).elim
    rw [if_neg (not_or.mp m).1,if_neg (not_or.mp m).2,add_zero]
    exact bonus_nonneg ns
  · rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',
        if_pos (mem_filter.mp (ht hx)).1,if_pos (mem_filter.mp (ht hy)).1]
    exact hw

omit [DecidableEq V] in
theorem nb_cases {v : V} {s : Finset V} (h : N G U v = s) :
    ∀ x ∈ U, G.Adj x v → x ∈ s := by
  intro x hx a
  rw [← h]
  exact memN.mpr ⟨hx,a.symm⟩

theorem nb3 {v : V} (h : N G U v = {x,y,z}) :
    ∀ t ∈ U, G.Adj t v → t = x ∨ t = y ∨ t = z := by
  simpa only [mem_insert,mem_singleton] using nb_cases h

theorem Bad.limit (_b : Bad G U M) : bonus G U M ≤ 2 := bonus_le

theorem Bad.dt (b : Bad G U M) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (a : G.Adj x y) (d : G.Adj x z) (ne : y ≠ z) (h : deg G U x = 2) :
    ∀ w ∈ U, G.Adj w x → w = y ∨ w = z := by
  simpa only [mem_insert,mem_singleton] using nb_cases (b.dist_two hx hy hz a d ne h)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem nn {v w : V} (c : ∀ t ∈ U, G.Adj t x → t = y ∨ t = z)
    (m : v ∈ U) (a : G.Adj v w) (l : y ≠ v) (r : z ≠ v) : x ≠ w :=
  fun e => (c v m (e.symm ▸ a)).elim l.symm r.symm

theorem Bad.ind (b : Bad G U M) (hx : x ∈ U) (hy : y ∈ U) (a : G.Adj x y) :
    x ∈ M → y ∉ M := fun h k => b.independent hx hy h k a

theorem Bad.kind (b : Bad G U M) (hx : x ∈ U) :
    deg G U x = 3 ∧ x ∉ M ∧ Gain G U M x = 4 ∨
    deg G U x = 2 ∧ ((x ∈ M ∧ Gain G U M x = 4) ∨ (x ∉ M ∧ Gain G U M x = 5)) := by
  have l : 2 ≤ deg G U x := b.low hx
  have r : deg G U x ≤ 3 := b.valid.sub x hx
  by_cases hm : x ∈ M
  · exact .inr ⟨b.mark_two hx hm,.inl ⟨hm,by simp [Gain,wt,hm]⟩⟩
  rcases show deg G U x = 2 ∨ deg G U x = 3 by omega with h|h
  · exact .inr ⟨h,.inr ⟨hm,by simp [Gain,h,wt,hm]⟩⟩
  exact .inl ⟨h,hm,by simp [Gain,h,wt,hm]⟩

theorem Bad.change (b : Bad G U M) (hr : R ⊆ U) (T : Finset V)
    (hx : x ∈ U \ R) (y : V) (hn : N G R x = {y}) :
    deg G (U \ R) x + 1 = deg G U x ∧
    (x ∈ T → delta G U M R T x = 4 - Gain G U M x) ∧
    (x ∉ T → (deg G U x = 3 → delta G U M R T x = 1) ∧
      delta G U M R T x ≤ 3) := by
  have h := degree_delete G hr x
  rw [hn,card_singleton] at h
  refine ⟨h,fun m => by simp [delta,Gain,wt,m],?_⟩
  have t := b.kind (mem_sdiff.mp hx).1
  change deg G (U \ R) x + 1 = deg G U x at h
  intro m
  unfold delta
  have u : Gain G (U \ R) (M ∪ T) x =
      if x ∈ M then 4 else if deg G U x = 3 then 5 else 8 := by
    have d := b.low (mem_sdiff.mp hx).1
    have e := b.valid.sub x (mem_sdiff.mp hx).1
    change 2 ≤ deg G U x at d
    change deg G U x ≤ 3 at e
    simp only [Gain,wt,mem_union,m,or_false]
    split_ifs <;> omega
  rw [u]
  split_ifs <;> grind only

theorem Bad.clear (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (h : ∀ x ∈ Boundary G U R, x ∉ T → ∀ y ∈ Boundary G U R, y ∉ T → x = y)
    (B : Finset V) (hb : Closed G (U \ R) B) (cb : Conn G B) :
    ¬ Seven G B (M ∪ T) := by
  intro hs
  obtain ⟨x,hx,y,hy,n,mx,my,dx,dy⟩ := b.ports_pair hr hn hb cb hs
  exact n (h x (mem_filter.mpr ⟨hb.1 hx,dx⟩) mx y (mem_filter.mpr ⟨hb.1 hy,dy⟩) my)

theorem Bad.overpay (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x)
    (p : V) (hp : p ∈ U \ R)
    (hf : ∀ B, Closed G (U \ R) B → Conn G B → Seven G B (M ∪ T) → p ∈ B)
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ x ∈ Boundary G U R, delta G U M R T x + 1 ≤
      ∑ x ∈ R, Gain G U M x) : False := by
  apply b.pay hr hn S T ht hd (fun x => if x = p then -1 else 0)
  · intro B hb cb
    rw [sum_ite_eq']
    by_cases hs : Seven G B (M ∪ T)
    · rw [if_pos (hf B hb cb hs),bonus,if_pos hs]
    have := bonus_nonneg hs
    split <;> omega
  rw [sum_ite_eq',if_pos hp]
  omega

set_option maxHeartbeats 2000000 in
theorem Bad.fork_after_mark (bad : Bad G U M) {v u w x y z : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U) (mz : z ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y) (axz : G.Adj x z)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 3) (dy : deg G U y = 3) (dz : deg G U z = 3)
    (hu : u ∈ M) (hw : w ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
    : False := by
  obtain ⟨evu,evw,evx,evy,evz,euw,eux,euy,euz,ewx,ewy,ewz,exy,exz,eyz⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have kz := bad.kind mz
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have nx : N G U x = {w,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      exact ⟨⟨mw,awx.symm⟩,⟨my,axy⟩,⟨mz,axz⟩⟩
    · have hl := bad.valid.sub _ mx; simpa [ewy,ewz,eyz] using hl
  have cx := nb3 nx
  have sub : ({u,w,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx]
  have bd : Boundary G U {u,w,x} = {v,y,z} := by
    ext w'
    simp only [boundary_iff,mem_sdiff,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have ht : {y,z} ⊆ Boundary G U {u,w,x} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton]
    grind only
  have hd : ∀ q' ∈ ({u,w,x} : Finset V) ∪ {y,z}, q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x} by simp [bd])).1
  have lv : N G {u,w,x} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub {y,z} uv _ lv
  simp only [mem_insert,mem_singleton] at chgv
  have uy := (mem_filter.mp (show y ∈ Boundary G U {u,w,x} by simp [bd])).1
  have ly : N G {u,w,x} y = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgy := bad.change sub {y,z} uy _ ly
  simp only [mem_insert,mem_singleton] at chgy
  have uz := (mem_filter.mp (show z ∈ Boundary G U {u,w,x} by simp [bd])).1
  have lz : N G {u,w,x} z = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgz := bad.change sub {y,z} uz _ lz
  simp only [mem_insert,mem_singleton] at chgz
  have lim := bad.limit
  have clear' := bad.clear (T := {y,z}) sub (by simp) (by
    rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only)
  apply bad.pair_save sub (by simp) {x} {y,z} ht hd clear'
    (x := y) (y := z) (z := x) (by simp) (by simp) (by simp) axy axz eyz
  · rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only
  · rw [bd]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton,sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    grind only

set_option maxHeartbeats 2000000 in
theorem Bad.chain_after_mark (bad : Bad G U M) {v u w x y : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 2) (dy : deg G U y = 3)
    (hu : u ∈ M) (hw : w ∉ M) (hx : x ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y)
    : False := by
  obtain ⟨evu,evw,evx,evy,euw,eux,euy,ewx,ewy,exy⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have cx := bad.dt mx mw my awx.symm axy ewy dx
  have sub : ({u,w,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx]
  have bd : Boundary G U {u,w,x} = {v,y} := by
    ext w'
    simp only [boundary_iff,mem_sdiff,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have ht : {y} ⊆ Boundary G U {u,w,x} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton]
    grind only
  have hd : ∀ q' ∈ ({u,w,x} : Finset V) ∪ {y}, q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x} by simp [bd])).1
  have lv : N G {u,w,x} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub {y} uv _ lv
  simp only [mem_singleton] at chgv
  have uy := (mem_filter.mp (show y ∈ Boundary G U {u,w,x} by simp [bd])).1
  have ly : N G {u,w,x} y = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgy := bad.change sub {y} uy _ ly
  simp only [mem_singleton] at chgy
  have lim := bad.limit
  have clear' := bad.clear (T := {y}) sub (by simp) (by
    rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only)
  apply bad.save sub (by simp) {x} {y} ht hd clear' y uy (by simp) (k := 1)
  · rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only
  · rw [bd]
    rw [sum_insert (by simp [evy])]
    rw [sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    grind only
  · decide
  · intros; decide

set_option maxHeartbeats 3000000 in
theorem Eight.shape (h : Eight G C M) (cc : Conn G C) (p0 : V) (hm : p0 ∈ C ∩ M) :
    ∃ p1 p2 p3 p4 p5 p6 p7, C = {p0,p1,p2,p3,p4,p5,p6,p7} ∧
    p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p0 ≠ p5 ∧ p0 ≠ p6 ∧ p0 ≠ p7 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p1 ≠ p6 ∧ p1 ≠ p7 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p2 ≠ p6 ∧ p2 ≠ p7 ∧ p3 ≠ p4 ∧ p3 ≠ p5 ∧ p3 ≠ p6 ∧ p3 ≠ p7 ∧ p4 ≠ p5 ∧ p4 ≠ p6 ∧ p4 ≠ p7 ∧ p5 ≠ p6 ∧ p5 ≠ p7 ∧ p6 ≠ p7 ∧
    G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 p4 ∧ G.Adj p4 p5 ∧ G.Adj p5 p6 ∧ G.Adj p6 p7 ∧ G.Adj p7 p0 ∧
    ((p2 ∈ M ∧ p5 ∈ M) ∨ (p3 ∈ M ∧ p5 ∈ M) ∨ (p3 ∈ M ∧ p6 ∈ M)) := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,eq,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67,a0,a1,a2,a3,a4,a5,a6,a7⟩ := ring8 cc (fun x hx => (h.2.2.1 x hx).1) h.1 p0 (mem_inter.mp hm).1
  refine ⟨p1,p2,p3,p4,p5,p6,p7,eq,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67,a0,a1,a2,a3,a4,a5,a6,a7,?_⟩
  have hit {x y z : V} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
      (a : G.Adj y x) (d : G.Adj y z) (ne : x ≠ z) : x ∈ M ∨ y ∈ M ∨ z ∈ M := by
    have sub : ({x,z} : Finset V) ⊆ N G C y :=
      insert_subset (memN.mpr ⟨hx,a⟩) (singleton_subset_iff.mpr (memN.mpr ⟨hz,d⟩))
    have he := eq_of_subset_of_card_le sub (by rw [(h.2.2.1 y hy).1]; simp [ne])
    rcases (h.2.2.1 y hy).2 with m|⟨w,hw,aw⟩
    · exact .inr (.inl (mem_inter.mp m).2)
    have mw := memN.mpr ⟨(mem_inter.mp hw).1,aw⟩
    rw [← he,mem_insert,mem_singleton] at mw
    have := (mem_inter.mp hw).2
    grind only
  have m0 : p0 ∈ C := by simp [eq]
  have m1 : p1 ∈ C := by simp [eq]
  have m2 : p2 ∈ C := by simp [eq]
  have m3 : p3 ∈ C := by simp [eq]
  have m4 : p4 ∈ C := by simp [eq]
  have m5 : p5 ∈ C := by simp [eq]
  have m6 : p6 ∈ C := by simp [eq]
  have m7 : p7 ∈ C := by simp [eq]
  have h2 := hit m1 m2 m3 a1.symm a2 e13
  have h3 := hit m2 m3 m4 a2.symm a3 e24
  have h4 := hit m3 m4 m5 a3.symm a4 e35
  have h5 := hit m4 m5 m6 a4.symm a5 e46
  have h6 := hit m5 m6 m7 a5.symm a6 e57
  have cnt := h.2.1
  rw [eq, ← filter_mem_eq_inter,show ∀ A : Finset V, (A.filter (· ∈ M)).card = ∑ i ∈ A, if i ∈ M then 1 else 0 from fun A => by simp [filter_mem_eq_inter]] at cnt
  have m := (mem_inter.mp hm).2
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06,e07])] at cnt
  rw [sum_insert (by simp [e12,e13,e14,e15,e16,e17])] at cnt
  rw [sum_insert (by simp [e23,e24,e25,e26,e27])] at cnt
  rw [sum_insert (by simp [e34,e35,e36,e37])] at cnt
  rw [sum_insert (by simp [e45,e46,e47])] at cnt
  rw [sum_insert (by simp [e56,e57])] at cnt
  rw [sum_insert (by simp [e67])] at cnt
  rw [sum_singleton] at cnt
  grind only

theorem Bad.absorb (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (hC : Closed G (U \ R) C) (S : Finset V)
    (hd : ∀ x ∈ R ∪ C, x ∉ M → Hit G S x)
    (ha : ∀ x ∈ U \ (R ∪ C), ∀ y ∈ R, G.Adj x y → Hit G S x)
    (hw : 12 * (S.card : ℤ) + 2 ≤ (∑ x ∈ R, Gain G U M x) + ∑ x ∈ C, Gain G U M x) :
    False := by
  have sub : R ∪ C ⊆ U := union_subset hr (hC.1.trans sdiff_subset)
  have dis : Disjoint R C := disjoint_left.mpr fun _ h m => (mem_sdiff.mp (hC.1 m)).2 h
  have h := b.ih.cover b.conn b.valid sub (hn.mono subset_union_left) S hd (by
    intro x hx y hy a
    rcases mem_union.mp hy with hy|hy
    · exact ha x hx y hy a
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact (n (mem_union_right _ (hC.2 y hy x
      (mem_sdiff.mpr ⟨m,fun h => n (mem_union_left _ h)⟩) a.symm))).elim)
  apply b.fail
  apply h.weaken
  rw [sum_union dis]
  unfold Gain deg at hw
  have := bonus_le (G := G) (U := U) (M := M)
  omega

set_option maxHeartbeats 6000000 in
theorem Bad.double_exception (bad : Bad G U M) {v u w x y : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y)
    (hu : u ∈ M) (hw : w ∉ M) (hx : x ∈ M) (dw : deg G U w = 2)
    (n : N G U u = {v,w}) (o : N G U w = {u,x}) (p : N G U x = {w,y})
    (evy : v ≠ y) (eux : u ≠ x)
    (hb : Closed G (U \ {u,w,x}) C) (cc : Conn G C) (my : y ∈ C)
    (he : Eight G C (M ∪ {y})) : False := by
  have sub : ({u,w,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx]
  have hwr : (∑ t ∈ ({u,w,x} : Finset V), Gain G U M t) = 13 := by
    rw [sum_insert (by simp [auw.ne,eux]),sum_insert (by simp [awx.ne]),sum_singleton]
    unfold Gain
    rw [dw]
    simp [wt,hu,hw,hx]
  have hbr : ∀ t ∈ U \ ({u,w,x} ∪ C), ∀ q ∈ ({u,w,x} : Finset V), G.Adj t q → t = v := by
    have a := nb_cases n
    have b := nb_cases o
    have c := nb_cases p
    simp only [mem_insert,mem_singleton,mem_sdiff,mem_union] at a b c ⊢
    grind only
  have hmin : 32 ≤ ∑ z ∈ C, Gain G U M z := by
    have h := sum_le_sum (s := C) (fun i _ => min_weight M i (deg G U i))
    rw [sum_const,he.1] at h
    exact h
  by_cases vc : v ∈ C
  swap
  · have hg : ∀ t ∈ C, Gain G U M t = 5 - (if t ∈ M ∪ {y} then 1 else 0) := by
      intro t ht
      by_cases e : t = y
      · subst t
        have d := degree_delete G sub y
        rw [← hb.nb my,(he.2.2.1 y my).1] at d
        have hp := card_pos.mpr (show (N G {u,w,x} y).Nonempty from
          ⟨x,memN.mpr ⟨by simp,axy.symm⟩⟩)
        have := bad.valid.sub _ (mem_sdiff.mp (hb.1 my)).1
        have dy : deg G U y = 3 := by unfold deg; omega
        simp [Gain,dy,wt]
      have ed : N G U t = N G C t := by
        apply Subset.antisymm _ (N_mono G (hb.1.trans sdiff_subset) _)
        intro q hq
        obtain ⟨m,a⟩ := memN.mp hq
        apply memN.mpr
        refine ⟨hb.2 _ ht _ (mem_sdiff.mpr ⟨m,?_⟩) a,a⟩
        have t' := hb.1 ht
        have h := nb_cases n t (mem_sdiff.mp t').1
        have i := nb_cases o t (mem_sdiff.mp t').1
        have j := nb_cases p t (mem_sdiff.mp t').1
        simp only [mem_insert,mem_singleton,mem_sdiff] at h i j t' ⊢
        grind only
      by_cases m : t ∈ M <;> simp [Gain,deg,ed,(he.2.2.1 t ht).1,wt,e,m]
    have tot : (∑ t ∈ C, Gain G U M t) = 37 := by
      rw [sum_congr rfl hg,sum_sub_distrib,sum_const,sum_boole,filter_mem_eq_inter,he.1,he.2.1]
      decide
    apply bad.absorb sub (by simp) hb (insert u (C ∩ (M ∪ {y})))
    · intro t ht hm
      rcases mem_union.mp ht with a|a
      · simp only [mem_insert,mem_singleton] at a
        have eh : t = w := by grind only
        subst t
        exact .inr ⟨u,mem_insert_self ..,auw.symm⟩
      exact (he.2.2.1 t a).2.mono (subset_insert ..)
    · intro t ht q hq a
      rw [hbr t ht q hq a]
      exact .inr ⟨u,mem_insert_self ..,avu⟩
    rw [hwr,tot]
    have := card_insert_le u (C ∩ (M ∪ {y}))
    rw [he.2.1] at this
    omega
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,eq,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67,a0,a1,a2,a3,a4,a5,a6,a7,sh⟩ := he.shape cc y (mem_inter.mpr ⟨my,by simp⟩)
  have vn : v ≠ p1 := by
    rintro rfl
    exact bad.girth.pent avu auw awx axy a0
  have vn' : v ≠ p7 := by
    rintro rfl
    exact bad.girth.pent avu auw awx axy a7.symm
  rw [eq] at vc
  simp only [mem_insert,mem_singleton] at vc
  simp only [mem_union,mem_singleton] at sh
  have aux (s t : V) (dom : ∀ q ∈ C, q ∉ M → Hit G {s,t,u} q) : False := by
    apply bad.absorb sub (by simp) hb {s,t,u}
    · intro q hq hm
      rcases mem_union.mp hq with a|a
      · simp only [mem_insert,mem_singleton] at a
        have eq' : q = w := by grind only
        subst q
        exact .inr ⟨u,by simp,auw.symm⟩
      exact dom q a hm
    · intro q hq t' ht a
      rw [hbr q hq t' ht a]
      exact .inr ⟨u,by simp,avu⟩
    rw [hwr]
    have lim : (#({s,t,u} : Finset V)) ≤ 3 :=
      (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
    omega
  have ha : v ∉ M := by
    intro mm
    exact bad.independent mv mu mm hu avu
  have config :
      (p2 ∈ M ∧ p5 ∈ M ∧ v = p3) ∨
      (p2 ∈ M ∧ p5 ∈ M ∧ v = p4) ∨
      (p2 ∈ M ∧ p5 ∈ M ∧ v = p6) ∨
      (p3 ∈ M ∧ p5 ∈ M ∧ v = p2) ∨
      (p3 ∈ M ∧ p5 ∈ M ∧ v = p4) ∨
      (p3 ∈ M ∧ p5 ∈ M ∧ v = p6) ∨
      (p3 ∈ M ∧ p6 ∈ M ∧ v = p2) ∨
      (p3 ∈ M ∧ p6 ∈ M ∧ v = p4) ∨
      (p3 ∈ M ∧ p6 ∈ M ∧ v = p5) := by grind only
  rcases config with ⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩|⟨mi,mj,vk⟩
  · apply aux y p5
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact (hn mi).elim
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact .inr ⟨p5,by simp,a4⟩
    · exact (hn mj).elim
    · exact .inr ⟨p5,by simp,a5.symm⟩
    · exact .inr ⟨y,by simp,a7⟩
  · apply aux p2 p7
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨p7,by simp,a7.symm⟩
    · exact .inr ⟨p2,by simp,a1⟩
    · exact (hn mi).elim
    · exact .inr ⟨p2,by simp,a2.symm⟩
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact (hn mj).elim
    · exact .inr ⟨p7,by simp,a6⟩
    · exact .inl (by simp)
  · apply aux y p3
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact (hn mi).elim
    · exact .inl (by simp)
    · exact .inr ⟨p3,by simp,a3.symm⟩
    · exact (hn mj).elim
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact .inr ⟨y,by simp,a7⟩
  · apply aux y p5
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact (hn mi).elim
    · exact .inr ⟨p5,by simp,a4⟩
    · exact (hn mj).elim
    · exact .inr ⟨p5,by simp,a5.symm⟩
    · exact .inr ⟨y,by simp,a7⟩
  · apply aux p1 p6
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨p1,by simp,a0⟩
    · exact .inl (by simp)
    · exact .inr ⟨p1,by simp,a1.symm⟩
    · exact (hn mi).elim
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact (hn mj).elim
    · exact .inl (by simp)
    · exact .inr ⟨p6,by simp,a6.symm⟩
  · apply aux y p3
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact .inr ⟨p3,by simp,a2⟩
    · exact (hn mi).elim
    · exact .inr ⟨p3,by simp,a3.symm⟩
    · exact (hn mj).elim
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact .inr ⟨y,by simp,a7⟩
  · apply aux y p4
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact (hn mi).elim
    · exact .inl (by simp)
    · exact .inr ⟨p4,by simp,a4.symm⟩
    · exact (hn mj).elim
    · exact .inr ⟨y,by simp,a7⟩
  · apply aux p1 p6
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨p1,by simp,a0⟩
    · exact .inl (by simp)
    · exact .inr ⟨p1,by simp,a1.symm⟩
    · exact (hn mi).elim
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact .inr ⟨p6,by simp,a5⟩
    · exact (hn mj).elim
    · exact .inr ⟨p6,by simp,a6.symm⟩
  · apply aux y p3
    intro q hq hn
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨y,by simp,a0.symm⟩
    · exact .inr ⟨p3,by simp,a2⟩
    · exact (hn mi).elim
    · exact .inr ⟨p3,by simp,a3.symm⟩
    · exact .inr ⟨u,by simp,vk ▸ avu⟩
    · exact (hn mj).elim
    · exact .inr ⟨y,by simp,a7⟩

set_option maxHeartbeats 2000000 in
theorem Bad.double_mark (bad : Bad G U M) {v u w x y : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 2) (dy : deg G U y = 3)
    (hu : u ∈ M) (hx : x ∈ M) (hw : w ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y)
    : False := by
  obtain ⟨evu,evw,evx,evy,euw,eux,euy,ewx,ewy,exy⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have nu := bad.dist_two mu mv mw avu.symm auw evw du
  have cu := nb_cases nu
  simp only [mem_insert,mem_singleton] at cu
  have nw := bad.dist_two mw mu mx auw.symm awx eux dw
  have cw := nb_cases nw
  simp only [mem_insert,mem_singleton] at cw
  have nx := bad.dist_two mx mw my awx.symm axy ewy dx
  have cx := nb_cases nx
  simp only [mem_insert,mem_singleton] at cx
  have sub : ({u,w,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx]
  have bd : Boundary G U {u,w,x} = {v,y} := by
    ext w'
    simp only [boundary_iff,mem_sdiff,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have ht : {y} ⊆ Boundary G U {u,w,x} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton]
    grind only
  have hd : ∀ q' ∈ ({u,w,x} : Finset V) ∪ {y}, q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x} by simp [bd])).1
  have lv : N G {u,w,x} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub {y} uv _ lv
  simp only [mem_singleton] at chgv
  have uy := (mem_filter.mp (show y ∈ Boundary G U {u,w,x} by simp [bd])).1
  have ly : N G {u,w,x} y = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgy := bad.change sub {y} uy _ ly
  simp only [mem_singleton] at chgy
  have lim := bad.limit
  have clear' := bad.clear (T := {y}) sub (by simp) (by
    rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only)
  apply bad.save sub (by simp) {x} {y} ht hd clear' y uy (by simp) (k := 2)
  · rw [bd]
    simp only [mem_insert,mem_singleton]
    grind only
  · rw [bd]
    rw [sum_insert (by simp [evy])]
    rw [sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    grind only
  · decide
  · intro B hb cb my' he; exact (bad.double_exception mv mu mw mx avu auw awx axy hu hw hx dw nu nw nx evy eux hb cb my' he).elim

theorem Bad.toll (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R ∪ T, x ∉ M → Hit G S x) (p : V)
    (hw : 12 * (S.card : ℤ) + bonus G U M +
      ∑ x ∈ Boundary G U R, (delta G U M R T x +
        (if x ≠ p ∧ x ∉ T ∧ deg G U x = 3 then 1 else 0)) ≤
      ∑ x ∈ R, Gain G U M x) : False := by
  let f := fun x => if x ≠ p ∧ x ∉ T ∧ deg G U x = 3 then (1 : ℤ) else 0
  let F := fun x => if x ∈ Boundary G U R then f x else 0
  apply b.pay hr hn S T ht hd (fun x => -F x)
  · intro B hb cb
    rw [sum_neg_distrib]
    have nn : ∀ x ∈ B, 0 ≤ F x := by intro x _; unfold F f; split_ifs <;> decide
    by_cases hs : Seven G B (M ∪ T)
    · obtain ⟨x,hx,y,hy,n,mx,my,ax,ay⟩ := b.ports_pair hr hn hb cb hs
      have aux : ∀ z ∈ B, z ∉ T → (N G R z).Nonempty → z ≠ p → F z = 1 := by
        intro z hz mz az ne
        have dz := (mem_filter.mp ((b.port_iff hr hb hs hz).mpr az)).2
        exact (if_pos (mem_filter.mpr ⟨hb.1 hz,az⟩)).trans (if_pos ⟨ne,mz,dz⟩)
      have hp : 1 ≤ ∑ z ∈ B, F z := by
        by_cases e : x = p
        · exact (aux y hy my ay (by grind only)).symm.trans_le (single_le_sum nn hy)
        exact (aux x hx mx ax e).symm.trans_le (single_le_sum nn hx)
      rw [bonus,if_pos hs]
      omega
    have := sum_nonneg nn
    have := bonus_nonneg hs
    omega
  have hf : ∑ x ∈ U \ R, F x = ∑ x ∈ Boundary G U R, f x := by
    unfold F
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show Boundary G U R ⊆ U \ R from filter_subset ..)]
  rw [sum_neg_distrib,hf]
  rw [sum_add_distrib] at hw
  unfold f
  omega

set_option maxHeartbeats 2000000 in
theorem Bad.two_tail (bad : Bad G U M) {v u w x y t : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U) (mt : t ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y) (ayt : G.Adj y t)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 2) (dy : deg G U y = 2)
    (hu : u ∈ M) (hw : w ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ t ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ t ∧ w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t)
    : False := by
  obtain ⟨evu,evw,evx,evy,evt,euw,eux,euy,eut,ewx,ewy,ewt,exy,ext,eyt⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have kt := bad.kind mt
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have cx := bad.dt mx mw my awx.symm axy ewy dx
  have cy := bad.dt my mx mt axy.symm ayt ext dy
  have sub : ({u,w,x,y} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx,my]
  have bd : Boundary G U {u,w,x,y} = {v,t} := by
    ext w'
    rw [boundary_iff]
    constructor
    · rintro ⟨h',q',hq',aq'⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at h' hq' ⊢
      grind only
    · intro h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨mv,by simp [evu,evw,evx,evy]⟩,u,by simp,avu⟩
      · exact ⟨mem_sdiff.mpr ⟨mt,by simp [eut.symm,ewt.symm,ext.symm,eyt.symm]⟩,y,by simp,ayt.symm⟩
  have ht : (∅ : Finset V) ⊆ Boundary G U {u,w,x,y} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton,notMem_empty]
    grind only
  have hd : ∀ q' ∈ ({u,w,x,y} : Finset V) ∪ (∅ : Finset V), q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,notMem_empty,or_false] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lv : N G {u,w,x,y} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub (∅ : Finset V) uv _ lv
  simp at chgv
  have ut := (mem_filter.mp (show t ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lt : N G {u,w,x,y} t = {y} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgt := bad.change sub (∅ : Finset V) ut _ lt
  simp at chgt
  have lim := bad.limit
  have ineq := bad.independent mx my (a := axy)
  apply bad.toll sub (by simp) {x} (∅ : Finset V) ht hd v
  · rw [bd]
    rw [sum_insert (by simp [evt])]
    rw [sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    simp only [notMem_empty,not_false_eq_true,true_and]
    grind only

set_option maxHeartbeats 2000000 in
theorem Bad.two_arms (bad : Bad G U M) {v u w x y t z h : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U) (mt : t ∈ U) (mz : z ∈ U) (mh : h ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y) (ayt : G.Adj y t) (axz : G.Adj x z) (azh : G.Adj z h)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 3) (dy : deg G U y = 2) (dz : deg G U z = 2)
    (hu : u ∈ M) (hw : w ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ t ∧ v ≠ z ∧ v ≠ h ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ t ∧ u ≠ z ∧ u ≠ h ∧ w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ w ≠ z ∧ w ≠ h ∧ x ≠ y ∧ x ≠ t ∧ x ≠ z ∧ x ≠ h ∧ y ≠ t ∧ y ≠ z ∧ y ≠ h ∧ t ≠ z ∧ t ≠ h ∧ z ≠ h)
    : False := by
  obtain ⟨evu,evw,evx,evy,evt,evz,evh,euw,eux,euy,eut,euz,euh,ewx,ewy,ewt,ewz,ewh,exy,ext,exz,exh,eyt,eyz,eyh,etz,eth,ezh⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have kt := bad.kind mt
  have kz := bad.kind mz
  have kh := bad.kind mh
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have nx : N G U x = {w,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      exact ⟨⟨mw,awx.symm⟩,⟨my,axy⟩,⟨mz,axz⟩⟩
    · have hl := bad.valid.sub _ mx; simpa [ewy,ewz,eyz] using hl
  have cx := nb3 nx
  have cy := bad.dt my mx mt axy.symm ayt ext dy
  have cz := bad.dt mz mx mh axz.symm azh exh dz
  have sub : ({u,w,x,y,z} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx,my,mz]
  have bd : Boundary G U {u,w,x,y,z} = {v,t,h} := by
    ext w'
    rw [boundary_iff]
    constructor
    · rintro ⟨h',q',hq',aq'⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at h' hq' ⊢
      grind only
    · intro h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨mv,by simp [evu,evw,evx,evy,evz]⟩,u,by simp,avu⟩
      · exact ⟨mem_sdiff.mpr ⟨mt,by simp [eut.symm,ewt.symm,ext.symm,eyt.symm,etz]⟩,y,by simp,ayt.symm⟩
      · exact ⟨mem_sdiff.mpr ⟨mh,by simp [euh.symm,ewh.symm,exh.symm,eyh.symm,ezh.symm]⟩,z,by simp,azh.symm⟩
  have ht : (∅ : Finset V) ⊆ Boundary G U {u,w,x,y,z} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton,notMem_empty]
    grind only
  have hd : ∀ q' ∈ ({u,w,x,y,z} : Finset V) ∪ (∅ : Finset V), q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,notMem_empty,or_false] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x,y,z} by simp [bd])).1
  have lv : N G {u,w,x,y,z} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub (∅ : Finset V) uv _ lv
  simp at chgv
  have ut := (mem_filter.mp (show t ∈ Boundary G U {u,w,x,y,z} by simp [bd])).1
  have lt : N G {u,w,x,y,z} t = {y} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgt := bad.change sub (∅ : Finset V) ut _ lt
  simp at chgt
  have uh := (mem_filter.mp (show h ∈ Boundary G U {u,w,x,y,z} by simp [bd])).1
  have lh : N G {u,w,x,y,z} h = {z} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgh := bad.change sub (∅ : Finset V) uh _ lh
  simp at chgh
  have lim := bad.limit
  apply bad.toll sub (by simp) {x} (∅ : Finset V) ht hd v
  · rw [bd]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton,sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    simp only [notMem_empty,not_false_eq_true,true_and]
    grind only

set_option maxHeartbeats 2000000 in
theorem Bad.one_arm (bad : Bad G U M) {v u w x y t z : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U) (mt : t ∈ U) (mz : z ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y) (ayt : G.Adj y t) (axz : G.Adj x z)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 3) (dy : deg G U y = 2) (dz : deg G U z = 3)
    (hu : u ∈ M) (hw : w ∉ M) (hy : y ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ t ∧ v ≠ z ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ t ∧ u ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ w ≠ z ∧ x ≠ y ∧ x ≠ t ∧ x ≠ z ∧ y ≠ t ∧ y ≠ z ∧ t ≠ z)
    : False := by
  obtain ⟨evu,evw,evx,evy,evt,evz,euw,eux,euy,eut,euz,ewx,ewy,ewt,ewz,exy,ext,exz,eyt,eyz,etz⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have kt := bad.kind mt
  have kz := bad.kind mz
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have nx : N G U x = {w,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      exact ⟨⟨mw,awx.symm⟩,⟨my,axy⟩,⟨mz,axz⟩⟩
    · have hl := bad.valid.sub _ mx; simpa [ewy,ewz,eyz] using hl
  have cx := nb3 nx
  have cy := bad.dt my mx mt axy.symm ayt ext dy
  have sub : ({u,w,x,y} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx,my]
  have bd : Boundary G U {u,w,x,y} = {v,t,z} := by
    ext w'
    rw [boundary_iff]
    constructor
    · rintro ⟨h',q',hq',aq'⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at h' hq' ⊢
      grind only
    · intro h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨mv,by simp [evu,evw,evx,evy]⟩,u,by simp,avu⟩
      · exact ⟨mem_sdiff.mpr ⟨mt,by simp [eut.symm,ewt.symm,ext.symm,eyt.symm]⟩,y,by simp,ayt.symm⟩
      · exact ⟨mem_sdiff.mpr ⟨mz,by simp [euz.symm,ewz.symm,exz.symm,eyz.symm]⟩,x,by simp,axz.symm⟩
  have ht : {z} ⊆ Boundary G U {u,w,x,y} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton]
    grind only
  have hd : ∀ q' ∈ ({u,w,x,y} : Finset V) ∪ {z}, q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lv : N G {u,w,x,y} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub {z} uv _ lv
  simp only [mem_singleton] at chgv
  have ut := (mem_filter.mp (show t ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lt : N G {u,w,x,y} t = {y} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgt := bad.change sub {z} ut _ lt
  simp only [mem_singleton] at chgt
  have uz := (mem_filter.mp (show z ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lz : N G {u,w,x,y} z = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgz := bad.change sub {z} uz _ lz
  simp only [mem_singleton] at chgz
  have lim := bad.limit
  apply bad.toll sub (by simp) {x} {z} ht hd v
  · rw [bd]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton,sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    simp only [mem_singleton]
    grind only

set_option maxHeartbeats 2000000 in
theorem Bad.one_arm_cubic (bad : Bad G U M) {v u w x y t z : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U) (mt : t ∈ U) (mz : z ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y) (ayt : G.Adj y t) (axz : G.Adj x z)
    (dv : deg G U v = 3) (du : deg G U u = 2) (dw : deg G U w = 2) (dx : deg G U x = 3) (dy : deg G U y = 2) (dt : deg G U t = 3) (dz : deg G U z = 3)
    (hu : u ∈ M) (hy : y ∈ M) (hw : w ∉ M)
    (nd : v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ v ≠ t ∧ v ≠ z ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ t ∧ u ≠ z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ w ≠ z ∧ x ≠ y ∧ x ≠ t ∧ x ≠ z ∧ y ≠ t ∧ y ≠ z ∧ t ≠ z)
    : False := by
  obtain ⟨evu,evw,evx,evy,evt,evz,euw,eux,euy,eut,euz,ewx,ewy,ewt,ewz,exy,ext,exz,eyt,eyz,etz⟩ := nd
  have kv := bad.kind mv
  have ku := bad.kind mu
  have kw := bad.kind mw
  have kx := bad.kind mx
  have ky := bad.kind my
  have kt := bad.kind mt
  have kz := bad.kind mz
  have cu := bad.dt mu mv mw avu.symm auw evw du
  have cw := bad.dt mw mu mx auw.symm awx eux dw
  have nx : N G U x = {w,y,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      exact ⟨⟨mw,awx.symm⟩,⟨my,axy⟩,⟨mz,axz⟩⟩
    · have hl := bad.valid.sub _ mx; simpa [ewy,ewz,eyz] using hl
  have cx := nb3 nx
  have cy := bad.dt my mx mt axy.symm ayt ext dy
  have sub : ({u,w,x,y} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mw,mx,my]
  have bd : Boundary G U {u,w,x,y} = {v,t,z} := by
    ext w'
    rw [boundary_iff]
    constructor
    · rintro ⟨h',q',hq',aq'⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at h' hq' ⊢
      grind only
    · intro h'
      simp only [mem_insert,mem_singleton] at h'
      rcases h' with rfl|rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨mv,by simp [evu,evw,evx,evy]⟩,u,by simp,avu⟩
      · exact ⟨mem_sdiff.mpr ⟨mt,by simp [eut.symm,ewt.symm,ext.symm,eyt.symm]⟩,y,by simp,ayt.symm⟩
      · exact ⟨mem_sdiff.mpr ⟨mz,by simp [euz.symm,ewz.symm,exz.symm,eyz.symm]⟩,x,by simp,axz.symm⟩
  have ht : {z} ⊆ Boundary G U {u,w,x,y} := by
    rw [bd]
    simp only [Finset.subset_iff,mem_insert,mem_singleton]
    grind only
  have hd : ∀ q' ∈ ({u,w,x,y} : Finset V) ∪ {z}, q' ∉ M → Hit G {x} q' := by
    intro q' hq' hh'
    simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hq'
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lv : N G {u,w,x,y} v = {u} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgv := bad.change sub {z} uv _ lv
  simp only [mem_singleton] at chgv
  have ut := (mem_filter.mp (show t ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lt : N G {u,w,x,y} t = {y} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgt := bad.change sub {z} ut _ lt
  simp only [mem_singleton] at chgt
  have uz := (mem_filter.mp (show z ∈ Boundary G U {u,w,x,y} by simp [bd])).1
  have lz : N G {u,w,x,y} z = {x} := by
    ext w'
    simp only [memN,mem_insert,mem_singleton]
    have sym := @SimpleGraph.Adj.symm V G
    grind only
  have chgz := bad.change sub {z} uz _ lz
  simp only [mem_singleton] at chgz
  have lim := bad.limit
  apply bad.toll sub (by simp) {x} {z} ht hd v
  · rw [bd]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton,sum_singleton]
    have cs' : ({x} : Finset V).card = 1 := by simp
    rw [cs']
    simp only [mem_singleton]
    grind only

/-- All boundary vertices except possibly v and k are covered. The cubic
vertex v pays one unit and k pays three, even when they coincide. -/
theorem Bad.two_ends (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (v k u s : V) (dv : deg G U v = 3 ∨ v ∈ M)
    (ha : ∀ x ∈ U \ R, ¬ Hit G S x → ∀ y ∈ R, G.Adj x y →
      x = v ∧ y = u ∨ x = k ∧ y = s)
    (hw : 12 * (S.card : ℤ) + 6 ≤ ∑ x ∈ R, Gain G U M x) : False := by
  classical
  let B := Boundary G U R
  let T := B.filter (Hit G S)
  have ht : T ⊆ B := filter_subset ..
  apply b.toll hr hn S T ht (by
    intro x hx hm
    exact (mem_union.mp hx).elim (fun h => hd x h hm) fun h => (mem_filter.mp h).2) v
  have cost : ∀ x ∈ B, delta G U M R T x +
      (if x ≠ v ∧ x ∉ T ∧ deg G U x = 3 then (1 : ℤ) else 0) ≤
      (if x = v then 1 else 0) + (if x = k then 3 else 0) := by
    intro x hx
    have hu := (mem_filter.mp hx).1
    have g := b.kind (mem_sdiff.mp hu).1
    by_cases tm : x ∈ T
    · have e : delta G U M R T x = 4 - Gain G U M x := by simp [delta,Gain,wt,tm]
      split_ifs <;> grind only
    by_cases hm : x ∈ M
    · have e : delta G U M R T x = 0 := by simp [delta,Gain,wt,hm]
      split_ifs <;> grind only
    have nh : ¬ Hit G S x := fun h => tm (mem_filter.mpr ⟨hx,h⟩)
    have a : ∀ q ∈ N G R x, x = v ∧ q = u ∨ x = k ∧ q = s :=
      fun q h => ha x hu nh q (memN.mp h).1 (memN.mp h).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hx).2
    have hh := a q hq
    by_cases h : x = v ∧ x = k
    · have sub : N G R x ⊆ {u,s} := by
        intro z hz
        rw [mem_insert,mem_singleton]
        exact (a z hz).imp And.right And.right
      have le := (card_le_card sub).trans card_le_two
      have d := degree_delete G hr x
      have e : deg G U x = 3 := h.1.symm ▸ dv.resolve_right (fun m => hm (h.1.symm ▸ m))
      have l : 1 ≤ deg G (U \ R) x := by unfold deg at *; omega
      have bound : Gain G (U \ R) (M ∪ T) x ≤ 8 := by
        unfold Gain wt
        split_ifs <;> omega
      unfold delta
      rw [if_neg (fun m => m.1 h.1),if_pos h.1,if_pos h.2]
      have := min_weight M x (deg G U x)
      unfold Gain at *
      omega
    have eq : N G R x = {q} := by
      ext t
      rw [mem_singleton]
      exact ⟨fun m => by have := a t m; grind only,fun e => e.symm ▸ hq⟩
    have e := (b.change hr T hu q eq).2.2 tm
    split_ifs <;> grind only
  have h := sum_le_sum cost
  rw [sum_add_distrib (f := fun x => if x = v then (1 : ℤ) else 0),
      sum_ite_eq',sum_ite_eq'] at h
  have := bonus_le (G := G) (U := U) (M := M)
  unfold B at h
  split_ifs at h <;> omega

set_option maxHeartbeats 2000000 in
theorem Bad.extend_marks (b : Bad G U M) {v u w x y t r s k : V}
    (_mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U) (my : y ∈ U)
    (mt : t ∈ U) (mr : r ∈ U) (ms : s ∈ U)
    (dv : deg G U v = 3) (dx : deg G U x = 3) (dr : deg G U r = 3)
    (dw : deg G U w = 2) (dt : deg G U t = 2)
    (hu : u ∈ M) (hy : y ∈ M) (hs : s ∈ M)
    (nu : N G U u = {v,w}) (nw : N G U w = {u,x})
    (ny : N G U y = {x,t}) (nt : N G U t = {y,r}) (ns : N G U s = {r,k})
    (auw : G.Adj u w) (awx : G.Adj w x) (axy : G.Adj x y)
    (ayt : G.Adj y t) (atr : G.Adj t r) (ars : G.Adj r s)
    (nd : u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ u ≠ t ∧ u ≠ r ∧ u ≠ s ∧
      w ≠ x ∧ w ≠ y ∧ w ≠ t ∧ w ≠ r ∧ w ≠ s ∧
      x ≠ y ∧ x ≠ t ∧ x ≠ r ∧ x ≠ s ∧ y ≠ t ∧ y ≠ r ∧ y ≠ s ∧
      t ≠ r ∧ t ≠ s ∧ r ≠ s) : False := by
  obtain ⟨a,b1,c,d,e,f,g,h,i,j,l,m,n,o,p,q,r1,s1,t1,u1,v1⟩ := nd
  have hw : w ∉ M := fun mw' => b.independent mu mw hu mw' auw
  have ht : t ∉ M := fun mt' => b.independent my mt hy mt' ayt
  have sub : ({u,w,x,y,t,r,s} : Finset V) ⊆ U := by
    simp [insert_subset_iff,mu,mw,mx,my,mt,mr,ms]
  apply b.two_ends sub ⟨u,mem_insert_self ..⟩ {x,r} _ v k u s (.inl dv)
  · intro z hz hh z' hz' az
    have cu := nb_cases nu z (mem_sdiff.mp hz).1
    have cw := nb_cases nw z (mem_sdiff.mp hz).1
    have cy := nb_cases ny z (mem_sdiff.mp hz).1
    have ct := nb_cases nt z (mem_sdiff.mp hz).1
    have cs := nb_cases ns z (mem_sdiff.mp hz).1
    have ax : ¬ G.Adj z x := fun h => hh (.inr ⟨x,by simp,h⟩)
    have ar : ¬ G.Adj z r := fun h => hh (.inr ⟨r,by simp,h⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at cu cw cy ct cs hz hz'
    grind only
  · simp [a,b1,c,d,e,f,g,h,i,j,l,m,n,o,p,q,r1,s1,t1,u1,v1,
      Gain,wt,hu,hw,hy,ht,hs,dw,dt,dx,dr]
    split_ifs <;> omega
  · intro z hz nh
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact .inr ⟨x,by simp,awx⟩
    · exact .inl (by simp)
    · contradiction
    · exact .inr ⟨r,by simp,atr⟩
    · exact .inl (by simp)
    · contradiction

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem NoShortCycles.walk5 (g : NoShortCycles G) {a b c d e f : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
    c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  exact ⟨ab.ne,ac,by rintro rfl; exact g.tri ab bc cd,
    by rintro rfl; exact g.quad ab bc cd de ac bd,
    by rintro rfl; exact g.pent ab bc cd de ef,bc.ne,bd,
    by rintro rfl; exact g.tri bc cd de,
    by rintro rfl; exact g.quad bc cd de ef bd ce,
    cd.ne,ce,by rintro rfl; exact g.tri cd de ef,de.ne,df,ef.ne⟩

theorem Bad.dual (b : Bad G U M) (hx : x ∈ U) : deg G U x = 2 ∨ deg G U x = 3 :=
  (b.kind hx).elim (fun h => .inr h.1) (fun h => .inl h.1)

set_option maxHeartbeats 2000000 in
theorem Bad.after_mark (b : Bad G U M) {v u w x : V}
    (mv : v ∈ U) (mu : u ∈ U) (mw : w ∈ U) (mx : x ∈ U)
    (avu : G.Adj v u) (auw : G.Adj u w) (awx : G.Adj w x)
    (nv : v ≠ w) (nx : u ≠ x) (hu : u ∈ M) (dv : deg G U v = 3) :
    deg G U x = 3 ∧ ∃ y ∈ U, ∃ t ∈ U, y ≠ w ∧ t ≠ x ∧
      G.Adj x y ∧ G.Adj y t ∧ y ∈ M ∧ deg G U t = 2 := by
  have du : deg G U u = 2 := b.mark_two mu hu
  have hw : w ∉ M := fun m => b.independent mu mw hu m auw
  rcases b.dual mw with dw|dw
  swap
  · exact (b.between_roots hu mu mv mw avu.symm auw nv dv dw).elim
  have evx : v ≠ x := by rintro rfl; exact b.girth.tri avu auw awx
  have path : ∀ y, G.Adj x y → y ≠ w →
      v ≠ u ∧ v ≠ w ∧ v ≠ x ∧ v ≠ y ∧ u ≠ w ∧ u ≠ x ∧ u ≠ y ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y :=
    fun y a n => ⟨avu.ne,nv,evx,by rintro rfl; exact b.girth.quad avu auw awx a nv nx,
      auw.ne,nx,by rintro rfl; exact b.girth.tri auw awx a,awx.ne,n.symm,a.ne⟩
  rcases b.dual mx with dx|dx
  · obtain ⟨y,my,a,n⟩ := b.next mx w
    have nd := path y a n
    rcases b.dual my with dy|dy
    · obtain ⟨t,mt,e,h⟩ := b.next my x
      exact (b.two_tail mv mu mw mx my mt avu auw awx a e dv du dw dx dy hu hw
        (b.girth.walk5 avu auw awx a e nv nx n.symm h.symm)).elim
    by_cases hx : x ∈ M
    · exact (b.double_mark mv mu mw mx my avu auw awx a dv du dw dx dy hu hx hw nd).elim
    exact (b.chain_after_mark mv mu mw mx my avu auw awx a dv du dw dx dy hu hw hx nd).elim
  refine ⟨dx,?_⟩
  obtain ⟨y,my,z,mz,ny,nz,ne,ay,az,_⟩ := b.fork mx mw awx.symm dx
  have py := path y ay ny
  have pz := path z az nz
  have aux : ∀ y ∈ U, ∀ z ∈ U, y ≠ w → z ≠ w → y ≠ z → G.Adj x y → G.Adj x z →
      deg G U y = 2 → (∃ l ∈ U, ∃ t ∈ U, l ≠ w ∧ t ≠ x ∧ G.Adj x l ∧
        G.Adj l t ∧ l ∈ M ∧ deg G U t = 2) := by
    intro i mi j mj ni nj nij ai aj di
    obtain ⟨t,mt,at',nt⟩ := b.next mi x
    have pi := b.girth.walk5 avu auw awx ai at' nv nx ni.symm nt.symm
    have pj := path j aj nj
    have tj : t ≠ j := by rintro rfl; exact b.girth.tri ai at' aj.symm
    rcases b.dual mj with dj|dj
    · obtain ⟨h,mh,ah,nh⟩ := b.next mj x
      have ph := b.girth.walk5 avu auw awx aj ah nv nx nj.symm nh.symm
      have hi : h ≠ i := by rintro rfl; exact b.girth.tri aj ah ai.symm
      have ht : h ≠ t := by
        rintro rfl
        exact b.girth.quad ai at' ah.symm aj.symm nh.symm nij
      exact (b.two_arms mv mu mw mx mi mt mj mh avu auw awx ai at' aj ah
        dv du dw dx di dj hu hw (by grind only)).elim
    by_cases hm : i ∈ M
    · rcases b.dual mt with dt|dt
      · exact ⟨i,mi,t,mt,ni,nt,ai,at',hm,dt⟩
      exact (b.one_arm_cubic mv mu mw mx mi mt mj avu auw awx ai at' aj
        dv du dw dx di dt dj hu hm hw (by grind only)).elim
    exact (b.one_arm mv mu mw mx mi mt mj avu auw awx ai at' aj
      dv du dw dx di dj hu hw hm (by grind only)).elim
  rcases b.dual my with dy|dy
  · exact aux y my z mz ny nz ne ay az dy
  rcases b.dual mz with dz|dz
  · exact aux z mz y my nz ny ne.symm az ay dz
  exact (b.fork_after_mark mv mu mw mx my mz avu auw awx ay az dv du dw dx dy dz
    hu hw (by grind only)).elim

set_option maxHeartbeats 3000000 in
theorem Bad.mark_far (b : Bad G U M) {v u : V} (mv : v ∈ U) (mu : u ∈ U)
    (a : G.Adj v u) (hu : u ∈ M) (dv : deg G U v = 3) : False := by
  obtain ⟨w,mw,aw,nw⟩ := b.next mu v
  obtain ⟨x,mx,ax,nx⟩ := b.next mw u
  obtain ⟨dx,y,my,t,mt,ny,nt,ay,at',hy,dt⟩ :=
    b.after_mark mv mu mw mx a aw ax nw.symm nx.symm hu dv
  obtain ⟨r,mr,ar,nr⟩ := b.next mt y
  obtain ⟨dr,s,ms,k,mk,ns,nk,as',ak,hs,_⟩ :=
    b.after_mark mx my mt mr ay at' ar nt.symm nr.symm hy dx
  have p1 := b.girth.walk5 a aw ax ay at' nw.symm nx.symm ny.symm nt.symm
  have p2 := b.girth.walk5 aw ax ay at' ar nx.symm ny.symm nt.symm nr.symm
  have p3 := b.girth.walk5 ax ay at' ar as' ny.symm nt.symm nr.symm ns.symm
  have dw : deg G U w = 2 := by
    rcases b.dual mw with h|h
    · exact h
    exact (b.between_roots hu mu mv mw a.symm aw nw.symm dv h).elim
  have nu := b.dist_two mu mv mw a.symm aw nw.symm (b.mark_two mu hu)
  have ew := b.dist_two mw mu mx aw.symm ax nx.symm dw
  have ey := b.dist_two my mx mt ay.symm at' nt.symm (b.mark_two my hy)
  have et := b.dist_two mt my mr at'.symm ar nr.symm dt
  have es := b.dist_two ms mr mk as'.symm ak nk.symm (b.mark_two ms hs)
  by_cases vr : v = r
  · subst r
    have hr : ({v,u,w,x,y,t} : Finset V) ⊆ U := by
      simp [insert_subset_iff,mv,mu,mw,mx,my,mt]
    have h := b.ih.cover b.conn b.valid hr ⟨v,mem_insert_self ..⟩ {v,x} (by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · contradiction
      · exact .inr ⟨x,by simp,ax⟩
      · exact .inl (by simp)
      · contradiction
      · exact .inr ⟨v,by simp,ar⟩) (by
      intro z hz q hq az
      have i := nb_cases nu z (mem_sdiff.mp hz).1
      have j := nb_cases ew z (mem_sdiff.mp hz).1
      have l := nb_cases ey z (mem_sdiff.mp hz).1
      have m := nb_cases et z (mem_sdiff.mp hz).1
      refine .inr ⟨q,?_,az⟩
      simp only [mem_insert,mem_singleton,mem_sdiff] at hz hq i j l m ⊢
      grind only)
    have hw : w ∉ M := fun m => b.independent mu mw hu m aw
    have ht : t ∉ M := fun m => b.independent my mt hy m at'
    obtain ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ := p1
    apply b.fail
    apply h.weaken
    have lim := b.limit
    unfold deg at dw dt dx dv
    simp [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45,
      wt,hu,hw,hy,ht,dw,dt,dx,dv]
    split_ifs <;> omega
  have su : s ≠ u := by
    intro e
    have h := nb_cases nu r mr (e ▸ as')
    simp only [mem_insert,mem_singleton] at h
    grind only
  exact b.extend_marks mv mu mw mx my mt mr ms dv dx dr dw dt hu hy hs nu ew ey et es
    aw ax ay at' ar as' (by grind only)

/-! ## Degree-two components and the existence of a cubic vertex -/

/-- A path left by cutting a cycle has two edges to its complement. -/
def Cut (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) :=
  ∑ y ∈ C, (N G (U \ C) y).card

theorem Cut.step (hx : x ∈ C) (hs : C ⊆ U) (d : deg G U x = 2) :
    Cut G U (C.erase x) + 2 = Cut G U C + 2 * deg G C x := by
  have diff : U \ C.erase x = insert x (U \ C) := by
    ext a
    simp only [mem_insert,mem_sdiff,mem_erase]
    have := hs hx
    grind only
  have hn : x ∉ U \ C := by simp [hx]
  have eq : ∀ y ∈ C.erase x, (N G (U \ C.erase x) y).card =
      (N G (U \ C) y).card + (if G.Adj x y then 1 else 0) := by
    intro y _
    rw [diff]
    by_cases a : G.Adj x y
    · have ne : x ∉ N G (U \ C) y := fun h => hn (memN.mp h).1
      simp only [N, filter_insert, if_pos a.symm, if_pos a]
      exact card_insert_of_notMem ne
    have na : ¬ G.Adj y x := fun h => a h.symm
    simp [N,filter_insert,na,a]
  have ht : (∑ y ∈ C.erase x, if G.Adj x y then 1 else 0) = deg G C x := by
    have e : N G (C.erase x) x = N G C x := by
      ext y
      simp only [memN,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
    rw [sum_boole]
    exact congrArg card e
  have t := degree_delete G hs x
  unfold deg at d ht ⊢
  unfold Cut
  rw [sum_congr rfl eq,sum_add_distrib,ht]
  have := sum_erase_add (s := C) (fun y => (N G (U \ C) y).card) hx
  omega

theorem Conn.walk_out (c : Conn G U) (reg : ∀ x ∈ U, deg G U x = 2)
    (hs : C ⊆ U) (h : Cut G U C ≤ 2) (hx : x ∈ C)
    (hh : Cut G U (C.erase x) ≤ 2) :
    ∃ l : List V, (x :: l).IsChain G.Adj ∧ (x :: l).toFinset = C ∧
      l.length + 1 = C.card := by
  induction C using Finset.strongInductionOn generalizing x with
  | _ C ih =>
    have he : C.erase x ⊂ C := erase_ssubset hx
    have s := he.1.trans hs
    rcases (C.erase x).eq_empty_or_nonempty with e|hn
    · have hc : C = {x} := by rw [← insert_erase hx,e]; rfl
      exact ⟨[],List.isChain_singleton _,by simp [hc],by simp [hc]⟩
    have hp : 0 < (N G C x).card := by
      by_contra! hz
      have step := Cut.step hx hs (reg x (hs hx))
      unfold deg at step
      have h0 : Cut G U (C.erase x) = 0 := by omega
      obtain ⟨y,hy,z,hz',nz,a⟩ := c.boundary (lt_of_lt_of_le he hs) hn
      have p := card_pos.mpr (show (N G (U \ C.erase x) y).Nonempty from
        ⟨z,memN.mpr ⟨mem_sdiff.mpr ⟨hz',nz⟩,a⟩⟩)
      have q : (N G (U \ C.erase x) y).card ≤ Cut G U (C.erase x) :=
        single_le_sum (f := fun y => (N G (U \ C.erase x) y).card)
          (fun _ _ => Nat.zero_le _) hy
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hp
    obtain ⟨m,a⟩ := memN.mp hy
    have my := mem_erase.mpr ⟨a.ne.symm,m⟩
    have yl : deg G (C.erase x) y ≤ 1 := by
      have e := degree_delete G s y
      have p := card_pos.mpr (show (N G (U \ C.erase x) y).Nonempty from
        ⟨x,memN.mpr ⟨mem_sdiff.mpr ⟨hs hx,notMem_erase _ _⟩,a.symm⟩⟩)
      have r := reg y (hs m)
      unfold deg at *
      omega
    have cy := Cut.step my s (reg y (hs m))
    obtain ⟨l,hc,hl,he'⟩ := ih _ he s hh my (by omega)
    exact ⟨y::l,List.isChain_cons_cons.mpr ⟨a,hc⟩,
      by rw [List.toFinset_cons,hl,insert_erase hx],
      by rw [List.length_cons,he',card_erase_add_one hx]⟩

omit [DecidableRel G.Adj] in
theorem dominate_chain {l : List V} (c : l.IsChain G.Adj) :
    ∃ D : Finset V, (∀ x ∈ l, Hit G D x) ∧ 3 * D.card ≤ l.length + 2 := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    match l with
    | [] => exact ⟨∅,by simp,by simp⟩
    | [x] => exact ⟨{x},by simp [Hit],by simp⟩
    | [x,y] =>
      refine ⟨{y},?_,by simp⟩
      have a := (List.isChain_cons_cons.mp c).1
      simp [Hit,a]
    | x::y::z::l =>
      obtain ⟨a,c⟩ := List.isChain_cons_cons.mp c
      obtain ⟨d,c⟩ := List.isChain_cons_cons.mp c
      obtain ⟨D,hD,hcard⟩ := ih l (by change l.length < (x::y::z::l).length; simp only [List.length_cons]; omega) c.tail
      refine ⟨insert y D,?_,by simp only [List.length_cons]; have := card_insert_le y D; omega⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl|rfl|rfl|hv
      · exact .inr ⟨_,mem_insert_self ..,a⟩
      · exact .inl (mem_insert_self ..)
      · exact .inr ⟨_,mem_insert_self ..,d.symm⟩
      exact (hD v hv).mono (subset_insert ..)

theorem Bad.count_marks (b : Bad G U M) (d : ∀ x ∈ U, deg G U x = 2) :
    2 * (U ∩ M).card ≤ U.card := by
  let A := U ∩ M
  have sub : A ⊆ U := inter_subset_left
  have ha : ∀ x ∈ A, (N G (U \ A) x).card = 2 := by
    intro x hx
    have h : N G (U \ A) x = N G U x := by
      ext y
      simp only [memN,mem_sdiff]
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,fun m => b.independent
        (sub hx) p.1 (mem_inter.mp hx).2 (mem_inter.mp m).2 p.2⟩,p.2⟩⟩
    rw [h]
    exact d x (sub hx)
  have hb : ∀ x ∈ U \ A, (N G A x).card ≤ 2 :=
    fun x hx => (card_le_card (N_mono G sub x)).trans_eq (d x (mem_sdiff.mp hx).1)
  have h := sum_le_sum hb
  rw [cut_count,sum_congr rfl ha,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  change 2 * A.card ≤ _
  have := card_sdiff_add_card_eq_card sub
  omega

theorem Bad.cycle_size (b : Bad G U M) (d : ∀ x ∈ U, deg G U x = 2) :
    U.card = 8 ∧ 3 ≤ (U ∩ M).card ∧ W G U M = 5 * (U.card : ℤ) - (U ∩ M).card := by
  have hsum : W G U M = 5 * (U.card : ℤ) - (U ∩ M).card := by
    have hh : ∀ x ∈ U, wt M x (N G U x).card = 5 - (if x ∈ M then 1 else 0) := by
      intro x hx
      have e : (N G U x).card = 2 := d x hx
      rw [e]
      by_cases h : x ∈ M <;> simp [wt,h]
    unfold W
    rw [sum_congr rfl hh,sum_sub_distrib,sum_boole,filter_mem_eq_inter,sum_const,
      nsmul_eq_mul,mul_comm]
  have low : 6 ≤ U.card := by
    obtain ⟨a,ma⟩ := b.conn.1
    obtain ⟨y,my,ay,_⟩ := b.next ma a
    obtain ⟨z,mz,yz,nz⟩ := b.next my a
    obtain ⟨i,mi,zi,ni⟩ := b.next mz y
    obtain ⟨j,mj,ij,nj⟩ := b.next mi z
    obtain ⟨k,mk,jk,nk⟩ := b.next mj i
    obtain ⟨e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45⟩ :=
      b.girth.walk5 ay yz zi ij jk nz.symm ni.symm nj.symm nk.symm
    have h : ({a,y,z,i,j,k} : Finset V) ⊆ U := by
      simp [insert_subset_iff,ma,my,mz,mi,mj,mk]
    have := card_le_card h
    simpa [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45] using this
  have path (x : V) (hx : x ∈ U) : ∃ l : List V, (x :: l).IsChain G.Adj ∧
      (x :: l).toFinset = U ∧ l.length + 1 = U.card := by
    have e : Cut G U U = 0 := by simp [Cut,N]
    have h := Cut.step hx (Subset.rfl : U ⊆ U) (d x hx)
    rw [d x hx,e] at h
    exact b.conn.walk_out d Subset.rfl (by omega) hx (by omega)
  have m := b.count_marks d
  have lim := b.limit
  obtain ⟨x,hx⟩ := b.conn.1
  obtain ⟨l,hc,hl,hn⟩ := path x hx
  obtain ⟨D,hD,hd⟩ := dominate_chain hc
  simp only [List.length_cons] at hd
  have hbad : W G U M - bonus G U M < 12 * (D.card : ℤ) := by
    by_contra! h
    exact b.fail ⟨D,fun v hv _ => hD _ (List.mem_toFinset.mp (hl.symm ▸ hv)),h⟩
  rcases (U ∩ M).eq_empty_or_nonempty with e|⟨y,hy⟩
  · have hm : ∀ x ∈ U, x ∉ M := fun x hx m => by
      have : x ∈ U ∩ M := mem_inter.mpr ⟨hx,m⟩
      simp [e] at this
    have hc7 : U.card ≠ 7 := fun h => b.not_seven ⟨h,fun v hv => ⟨hm v hv,d v hv⟩⟩
    rw [b.no_marks_bonus hm] at hbad
    rw [e,card_empty] at hsum
    omega
  obtain ⟨l',hc',hl',hn'⟩ := path y (mem_inter.mp hy).1
  obtain ⟨D',hD',hd'⟩ := dominate_chain (show l'.IsChain G.Adj from hc'.tail)
  have bad' : W G U M - bonus G U M < 12 * (D'.card : ℤ) := by
    by_contra! h
    apply b.fail
    refine ⟨D',?_,h⟩
    intro v hv hm
    have m' : v ∈ y :: l' := List.mem_toFinset.mp (hl'.symm ▸ hv)
    exact hD' v ((List.mem_cons.mp m').resolve_left (fun e => hm (e.symm ▸ (mem_inter.mp hy).2)))
  exact ⟨by omega,by omega,hsum⟩

set_option maxHeartbeats 5000000 in
theorem Bad.has_root (b : Bad G U M) : ∃ x ∈ U, deg G U x = 3 := by
  by_contra! hn
  have d : ∀ x ∈ U, deg G U x = 2 := fun x hx => (b.dual hx).resolve_right (hn x hx)
  obtain ⟨sz,m,wt'⟩ := b.cycle_size d
  have upper := b.count_marks d
  obtain ⟨p0,h0⟩ := card_pos.mp (show 0 < (U ∩ M).card by omega)
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,eq,e01,e02,e03,e04,e05,e06,e07,e12,e13,e14,e15,e16,e17,e23,e24,e25,e26,e27,e34,e35,e36,e37,e45,e46,e47,e56,e57,e67,a0,a1,a2,a3,a4,a5,a6,a7⟩ := ring8 b.conn d sz p0 (mem_inter.mp h0).1
  have hmark := (mem_inter.mp h0).2
  have m0 : p0 ∈ U := by simp [eq]
  have m1 : p1 ∈ U := by simp [eq]
  have m2 : p2 ∈ U := by simp [eq]
  have m3 : p3 ∈ U := by simp [eq]
  have m4 : p4 ∈ U := by simp [eq]
  have m5 : p5 ∈ U := by simp [eq]
  have m6 : p6 ∈ U := by simp [eq]
  have m7 : p7 ∈ U := by simp [eq]
  have j0 := b.ind m0 m1 a0
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have j7 := b.ind m7 m0 a7
  have cnt := m
  rw [eq, ← filter_mem_eq_inter,show ∀ A : Finset V, (A.filter (· ∈ M)).card =
      ∑ i ∈ A, if i ∈ M then 1 else 0 from fun A => by simp [filter_mem_eq_inter]] at cnt
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06,e07])] at cnt
  rw [sum_insert (by simp [e12,e13,e14,e15,e16,e17])] at cnt
  rw [sum_insert (by simp [e23,e24,e25,e26,e27])] at cnt
  rw [sum_insert (by simp [e34,e35,e36,e37])] at cnt
  rw [sum_insert (by simp [e45,e46,e47])] at cnt
  rw [sum_insert (by simp [e56,e57])] at cnt
  rw [sum_insert (by simp [e67])] at cnt
  rw [sum_singleton] at cnt
  have alt : (p4 ∈ M) ∨ (p2 ∈ M ∧ p6 ∈ M) ∨
      U ∩ M = {p0,p2,p5} ∨ U ∩ M = {p0,p3,p5} ∨ U ∩ M = {p0,p3,p6} := by
    have eqset : ∀ S : Finset V, (∀ x ∈ U, x ∈ M ↔ x ∈ S) → S ⊆ U → U ∩ M = S := by
      intro S he hs
      ext x
      rw [mem_inter]
      exact ⟨fun h => (he x h.1).mp h.2,fun h => ⟨hs h,(he x (hs h)).mpr h⟩⟩
    by_cases h : p4 ∈ M
    · exact .inl h
    by_cases k : p2 ∈ M ∧ p6 ∈ M
    · exact .inr (.inl k)
    right; right
    have tm : (p2 ∈ M ∧ p5 ∈ M) ∨ (p3 ∈ M ∧ p5 ∈ M) ∨ (p3 ∈ M ∧ p6 ∈ M) :=
      by grind only
    rcases tm with a|a|a
    · left
      apply eqset
      · rw [eq]
        simp only [mem_insert,mem_singleton]
        grind only
      · simp [insert_subset_iff,m0,m2,m5]
    · right; left
      apply eqset
      · rw [eq]
        simp only [mem_insert,mem_singleton]
        grind only
      · simp [insert_subset_iff,m0,m3,m5]
    · right; right
      apply eqset
      · rw [eq]
        simp only [mem_insert,mem_singleton]
        grind only
      · simp [insert_subset_iff,m0,m3,m6]
  have small (s t : V) (h : ∀ x ∈ U, x ∉ M → Hit G {s,t} x) : False := by
    have lim := b.limit
    exact b.fail ⟨{s,t},h,by have := card_le_two (a := s) (b := t); omega⟩
  rcases alt with a|a|a|a|a
  · apply small p2 p6
    intro x hx hm
    rw [eq] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hm hmark).elim
    · exact Or.inr ⟨p2,by simp,a1⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p2,by simp,a2.symm⟩
    · exact (hm a).elim
    · exact Or.inr ⟨p6,by simp,a5⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p6,by simp,a6.symm⟩
  · apply small p0 p4
    intro x hx hm
    rw [eq] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p0,by simp,a0.symm⟩
    · exact (hm a.1).elim
    · exact Or.inr ⟨p4,by simp,a3⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨p4,by simp,a4.symm⟩
    · exact (hm a.2).elim
    · exact Or.inr ⟨p0,by simp,a7⟩
  · apply b.not_eight
    refine ⟨sz,by simp [a,e02,e05,e25],?_,?_⟩
    · intro x hx
      refine ⟨d x hx,?_⟩
      rw [eq] at hx
      rw [a]
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p0,by simp,a0.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p2,by simp,a2.symm⟩
      · exact Or.inr ⟨p5,by simp,a4⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p5,by simp,a5.symm⟩
      · exact Or.inr ⟨p0,by simp,a7⟩
    · rw [a]
      intro x hx y hy n
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      · exact (n rfl).elim
      · exact .inl ⟨p1,m1,a0,a1⟩
      · exact .inr ⟨p7,m7,p6,m6,a7.symm,a6.symm,a5.symm⟩
      · exact .inl ⟨p1,m1,a1.symm,a0.symm⟩
      · exact (n rfl).elim
      · exact .inr ⟨p3,m3,p4,m4,a2,a3,a4⟩
      · exact .inr ⟨p6,m6,p7,m7,a5,a6,a7⟩
      · exact .inr ⟨p4,m4,p3,m3,a4.symm,a3.symm,a2.symm⟩
      · exact (n rfl).elim
  · apply b.not_eight
    refine ⟨sz,by simp [a,e03,e05,e35],?_,?_⟩
    · intro x hx
      refine ⟨d x hx,?_⟩
      rw [eq] at hx
      rw [a]
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p0,by simp,a0.symm⟩
      · exact Or.inr ⟨p3,by simp,a2⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p3,by simp,a3.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p5,by simp,a5.symm⟩
      · exact Or.inr ⟨p0,by simp,a7⟩
    · rw [a]
      intro x hx y hy n
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      · exact (n rfl).elim
      · exact .inr ⟨p1,m1,p2,m2,a0,a1,a2⟩
      · exact .inr ⟨p7,m7,p6,m6,a7.symm,a6.symm,a5.symm⟩
      · exact .inr ⟨p2,m2,p1,m1,a2.symm,a1.symm,a0.symm⟩
      · exact (n rfl).elim
      · exact .inl ⟨p4,m4,a3,a4⟩
      · exact .inr ⟨p6,m6,p7,m7,a5,a6,a7⟩
      · exact .inl ⟨p4,m4,a4.symm,a3.symm⟩
      · exact (n rfl).elim
  · apply b.not_eight
    refine ⟨sz,by simp [a,e03,e06,e36],?_,?_⟩
    · intro x hx
      refine ⟨d x hx,?_⟩
      rw [eq] at hx
      rw [a]
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p0,by simp,a0.symm⟩
      · exact Or.inr ⟨p3,by simp,a2⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p3,by simp,a3.symm⟩
      · exact Or.inr ⟨p6,by simp,a5⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p0,by simp,a7⟩
    · rw [a]
      intro x hx y hy n
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      · exact (n rfl).elim
      · exact .inr ⟨p1,m1,p2,m2,a0,a1,a2⟩
      · exact .inl ⟨p7,m7,a7.symm,a6.symm⟩
      · exact .inr ⟨p2,m2,p1,m1,a2.symm,a1.symm,a0.symm⟩
      · exact (n rfl).elim
      · exact .inr ⟨p4,m4,p5,m5,a3,a4,a5⟩
      · exact .inl ⟨p7,m7,a6,a7⟩
      · exact .inr ⟨p5,m5,p4,m4,a5.symm,a4.symm,a3.symm⟩
      · exact (n rfl).elim

theorem Bad.one_end (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x) (p : V)
    (h : ∀ x ∈ U \ R, x ∉ M → ¬ Hit G S x → ∀ y ∈ R, G.Adj x y → y = p)
    (k : ℤ) (hk : 1 ≤ k)
    (hk' : ∀ x ∈ U \ R, x ∉ M → ¬ Hit G S x → G.Adj x p → deg G U x = 2 → 3 ≤ k)
    (hw : 12 * (S.card : ℤ) + bonus G U M + k * (deg G (U \ R) p : ℤ) ≤
      ∑ x ∈ R, Gain G U M x) : False := by
  classical
  let T := (Boundary G U R).filter (Hit G S)
  have ht : T ⊆ Boundary G U R := filter_subset ..
  have ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ T) := by
    intro B hb cb hs
    obtain ⟨x,hx,y,hy,ne,mx,my,⟨i,hi⟩,⟨j,hj⟩⟩ := b.ports_pair hr hn hb cb hs
    have ex := h x (hb.1 hx) (fun m => (hs.2 x hx).1 (mem_union_left _ m))
      (fun a => mx (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1 hx,⟨i,hi⟩⟩,a⟩))
      i (memN.mp hi).1 (memN.mp hi).2
    have ey := h y (hb.1 hy) (fun m => (hs.2 y hy).1 (mem_union_left _ m))
      (fun a => my (mem_filter.mpr ⟨mem_filter.mpr ⟨hb.1 hy,⟨j,hj⟩⟩,a⟩))
      j (memN.mp hj).1 (memN.mp hj).2
    subst i j
    exact ne (hs.separate cb b.girth hx hy (fun m =>
      (mem_sdiff.mp (hb.1 m)).2 (memN.mp hi).1) (memN.mp hi).2.symm (memN.mp hj).2.symm)
  apply b.free hr hn S T ht (fun x hx hm =>
    (mem_union.mp hx).elim (fun h => hd x h hm) (fun h => (mem_filter.mp h).2)) ns
  have cost : ∀ x ∈ Boundary G U R, delta G U M R T x ≤
      if G.Adj p x then k else 0 := by
    intro x hx
    obtain ⟨hu,⟨y,hy⟩⟩ := mem_filter.mp hx
    by_cases m : x ∈ M ∪ T
    · have e : delta G U M R T x = 4 - Gain G U M x := by simp only [delta,Gain,wt,if_pos m]
      have hh : 4 ≤ Gain G U M x := min_weight ..
      split <;> omega
    obtain ⟨mx,mt⟩ := not_or.mp (mt mem_union.mpr m)
    have nh : ¬ Hit G S x := fun hh => mt (mem_filter.mpr ⟨hx,hh⟩)
    have e := h x hu mx nh y (memN.mp hy).1 (memN.mp hy).2
    subst y
    have a := (memN.mp hy).2
    rw [if_pos a.symm]
    have he : N G R x = {p} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => h x hu mx nh z (memN.mp hz).1 (memN.mp hz).2,fun he => he.symm ▸ hy⟩
    have t := (b.change hr T hu p he).2.2 mt
    exact (b.dual (mem_sdiff.mp hu).1).elim
      (fun d => t.2.trans (hk' x hu mx nh a d)) (fun d => (t.1 d).trans_le hk)
  have he : (∑ x ∈ U \ R, if G.Adj p x then k else 0) = k * (deg G (U \ R) p : ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have le := (sum_le_sum cost).trans (sum_le_sum_of_subset_of_nonneg
    (show Boundary G U R ⊆ U \ R from filter_subset ..) (by intros; split <;> omega))
  rw [he] at le
  omega

theorem Bad.extra (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (ha : ∀ x ∈ U \ R, ∀ y ∈ R, G.Adj x y → Hit G S x)
    (hb : (Boundary G U R).Nonempty)
    (hw : 12 * (S.card : ℤ) + bonus G U M ≤ (∑ x ∈ R, Gain G U M x) + 1) : False := by
  let T := Boundary G U R
  have hit : ∀ x ∈ T, Hit G S x := by
    intro x hx
    obtain ⟨m,y,hy,a⟩ := boundary_iff.mp hx
    exact ha x m y hy a
  by_cases hmin : ∀ y ∈ T, 2 ≤ deg G (U \ R) y
  · obtain ⟨x,hx⟩ := hb
    apply b.save hr hn S T Subset.rfl
      (fun y hy hm => (mem_union.mp hy).elim (fun h => hd y h hm) (hit y))
      (b.clear hr hn (fun _ h nh => (nh h).elim)) x (mem_filter.mp hx).1
      (mem_union_right _ hx) hmin (k := 1)
    · have e : (∑ z ∈ T, delta G U M R T z) ≤ 0 := by
        apply sum_nonpos
        intro z hz
        have g : Gain G (U \ R) (M ∪ T) z = 4 := by simp [Gain,wt,hz]
        rw [delta,g]
        exact sub_nonpos.mpr (min_weight ..)
      unfold T at *
      omega
    · decide
    · intros; decide
  push Not at hmin
  obtain ⟨x,hx,dx⟩ := hmin
  obtain ⟨mx,nx⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  have sub := insert_subset mx hr
  apply b.one_end sub ⟨x,mem_insert_self ..⟩ S
    (by
      intro z hz hm
      rcases mem_insert.mp hz with rfl|m
      · exact hit _ hx
      exact hd z m hm) x (by
      intro z hz _ nh y hy a
      rcases mem_insert.mp hy with e|m
      · exact e
      have h := mem_sdiff.mp hz
      exact (nh (ha z (mem_sdiff.mpr ⟨h.1,fun h' => h.2 (mem_insert_of_mem h')⟩) y m a)).elim)
    3 (by decide) (by intros; decide)
  rw [sum_insert nx]
  have d : deg G (U \ insert x R) x ≤ deg G (U \ R) x :=
    card_le_card (N_mono G (sdiff_subset_sdiff Subset.rfl (subset_insert ..)) _)
  have g : 4 ≤ Gain G U M x := min_weight ..
  omega

/-! ## Bounding the length of a chain of degree-two vertices -/

set_option maxHeartbeats 4000000 in
theorem Bad.gap (b : Bad G U M) {p0 p1 p2 p3 p4 p5 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5)
    (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5)
    (h0 : deg G U p0 = 3 ∨ p0 ∈ M) (h4 : p4 ∈ M) : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by rintro rfl; exact b.girth.tri a0 a1 a2
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by rintro rfl; exact b.girth.quad a0 a1 a2 a3 n1 n2
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by rintro rfl; exact b.girth.pent a0 a1 a2 a3 a4
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have no1 : p1 ∉ M := by
    intro m
    rcases h0 with h|h
    · exact b.mark_far m0 m1 a0 m h
    exact b.independent m0 m1 h m a0
  have no3 : p3 ∉ M := fun m => b.independent m3 m4 m h4 a3
  have sub : ({p1,p2,p3,p4} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4]
  have hd : ∀ z ∈ ({p1,p2,p3,p4} : Finset V), z ∉ M → Hit G {p2} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  apply b.two_ends sub (by simp) _ hd p0 p5 p1 p4 h0
  · intro x hx _ y hy a
    simp only [mem_sdiff,mem_insert,mem_singleton] at hx hy
    grind (splits := 48) only
  · have lim := b.limit
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p2} : Finset V).card = 1 := by simp
    rw [sz]
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.no_nine (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U) (m8 : p8 ∈ U) (m9 : p9 ∈ U) (m10 : p10 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7) (a7 : G.Adj p7 p8) (a8 : G.Adj p8 p9) (a9 : G.Adj p9 p10)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 2) (d8 : deg G U p8 = 2) (d9 : deg G U p9 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7) (n7 : p6 ≠ p8) (n8 : p7 ≠ p9) (n9 : p8 ≠ p10)
     : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have c7 := b.dt m7 m6 m8 a6.symm a7 n7 d7
  have c8 := b.dt m8 m7 m9 a7.symm a8 n8 d8
  have c9 := b.dt m9 m8 m10 a8.symm a9 n9 d9
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have k8 := b.kind m8
  have k9 := b.kind m9
  have k10 := b.kind m10
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6
  have e0_7 : p0 ≠ p7 := by grind (splits := 48) only
  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have e7_8 := a7.ne
  have e6_8 := n7
  have e0_8 : p0 ≠ p8 := by grind (splits := 48) only
  have e1_8 := nn c1 m7 a7 e0_7 e2_7
  have e2_8 := nn c2 m7 a7 e1_7 e3_7
  have e3_8 := nn c3 m7 a7 e2_7 e4_7
  have e4_8 := nn c4 m7 a7 e3_7 e5_7
  have e5_8 := nn c5 m7 a7 e4_7 e6_7
  have e8_9 := a8.ne
  have e7_9 := n8
  have e0_9 : p0 ≠ p9 := by grind (splits := 48) only
  have e1_9 := nn c1 m8 a8 e0_8 e2_8
  have e2_9 := nn c2 m8 a8 e1_8 e3_8
  have e3_9 := nn c3 m8 a8 e2_8 e4_8
  have e4_9 := nn c4 m8 a8 e3_8 e5_8
  have e5_9 := nn c5 m8 a8 e4_8 e6_8
  have e6_9 := nn c6 m8 a8 e5_8 e7_8
  have e9_10 := a9.ne
  have e8_10 := n9

  have e1_10 := nn c1 m9 a9 e0_9 e2_9
  have e2_10 := nn c2 m9 a9 e1_9 e3_9
  have e3_10 := nn c3 m9 a9 e2_9 e4_9
  have e4_10 := nn c4 m9 a9 e3_9 e5_9
  have e5_10 := nn c5 m9 a9 e4_9 e6_9
  have e6_10 := nn c6 m9 a9 e5_9 e7_9
  have e7_10 := nn c7 m9 a9 e6_9 e8_9
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have j7 := b.ind m7 m8 a7
  have j8 := b.ind m8 m9 a8
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have g3 : p3 ∈ M → p7 ∉ M := fun m => b.gap m3 m4 m5 m6 m7 m8 a3 a4 a5 a6 a7 d4 d5 d6 d7 n4 n5 n6 n7 (.inr m)
  have g4 : p4 ∈ M → p8 ∉ M := fun m => b.gap m4 m5 m6 m7 m8 m9 a4 a5 a6 a7 a8 d5 d6 d7 d8 n5 n6 n7 n8 (.inr m)
  have g5 : p5 ∈ M → p9 ∉ M := fun m => b.gap m5 m6 m7 m8 m9 m10 a5 a6 a7 a8 a9 d6 d7 d8 d9 n6 n7 n8 n9 (.inr m)
  have sub : ({p1,p2,p3,p4,p5,p6,p7,p8,p9} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8,m9]
  have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8,p9} : Finset V), z ∉ M → Hit G {p2,p5,p8} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply b.two_ends sub (by simp) _ hd p0 p10 p1 p9 (.inl d0)
  · intro x hx _ y hy a
    simp only [mem_sdiff,mem_insert,mem_singleton] at hx hy
    grind (splits := 48) only
  · have lim := b.limit
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p2,p5,p8} : Finset V).card = 3 := by simp [e2_5,e2_8,e5_8]
    rw [sz]
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.long7 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 p8 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U) (m8 : p8 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7) (a7 : G.Adj p7 p8)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 2) (d8 : deg G U p8 = 3)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7) (n7 : p6 ≠ p8)
    (e0_8 : p0 ≠ p8) : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have c7 := b.dt m7 m6 m8 a6.symm a7 n7 d7
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have k8 := b.kind m8
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6
  have e0_7 : p0 ≠ p7 := by grind (splits := 48) only
  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have e7_8 := a7.ne
  have e6_8 := n7

  have e1_8 := nn c1 m7 a7 e0_7 e2_7
  have e2_8 := nn c2 m7 a7 e1_7 e3_7
  have e3_8 := nn c3 m7 a7 e2_7 e4_7
  have e4_8 := nn c4 m7 a7 e3_7 e5_7
  have e5_8 := nn c5 m7 a7 e4_7 e6_7
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no7 := b.mark_far m8 m7 a7.symm (dv := d8)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have g3 : p3 ∈ M → p7 ∉ M := fun m => b.gap m3 m4 m5 m6 m7 m8 a3 a4 a5 a6 a7 d4 d5 d6 d7 n4 n5 n6 n7 (.inr m)
  have back : p4 ∉ M := b.gap m8 m7 m6 m5 m4 m3 a7.symm a6.symm a5.symm a4.symm a3.symm d7 d6 d5 d4 n7.symm n6.symm n5.symm n4.symm (.inl d8)
  by_cases h : p5 ∈ M
  · have f := h
    have sub : ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7]
    have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V), z ∉ M → Hit G {p0,p3,p7} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p0,by simp,a0.symm⟩
      · exact .inr ⟨p3,by simp,a2⟩
      · exact .inl (by simp)
      · exact .inr ⟨p3,by simp,a3.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p7,by simp,a6⟩
      · exact .inl (by simp)
    have lim := b.limit
    apply b.extra sub (by simp) _ hd
    · intro z hz y hy ay
      by_cases h0 : y = p0
      · exact .inr ⟨y,by simp [h0],ay⟩
      by_cases h3 : y = p3
      · exact .inr ⟨y,by simp [h3],ay⟩
      by_cases h7 : y = p7
      · exact .inr ⟨y,by simp [h7],ay⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
    · rw [Finset.nonempty_iff_ne_empty]
      intro e
      have bad0 : ∀ z ∈ U, G.Adj z p0 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
        intro z mz az
        by_contra m
        have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p0,by simp,az⟩
        rw [e] at h
        exact notMem_empty _ h
      have badn : ∀ z ∈ U, G.Adj z p7 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
        intro z mz az
        by_contra m
        have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p7,by simp,az⟩
        rw [e] at h
        exact notMem_empty _ h
      obtain ⟨i,mi,j,mj,ni,nj,ij,ai,aj,_⟩ := b.fork m0 m1 a0 d0
      have hi := bad0 _ mi ai.symm
      have hj := bad0 _ mj aj.symm
      have sym := @SimpleGraph.Adj.symm V G
      have l := ai.ne
      have q := aj.ne
      simp only [mem_insert,mem_singleton] at hi hj badn
      grind (splits := 48) only
    · have budget := lim
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p0,p3,p7} : Finset V).card = 3 := by simp [e0_3,e0_7,e3_7]
      rw [sz]
      grind (splits := 48) only
  by_cases g : p2 ∈ M
  · have f := g
    have sub : ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7]
    have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V), z ∉ M → Hit G {p0,p4,p7} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p0,by simp,a0.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p4,by simp,a3⟩
      · exact .inl (by simp)
      · exact .inr ⟨p4,by simp,a4.symm⟩
      · exact .inr ⟨p7,by simp,a6⟩
      · exact .inl (by simp)
    have lim := b.limit
    apply b.extra sub (by simp) _ hd
    · intro z hz y hy ay
      by_cases h0 : y = p0
      · exact .inr ⟨y,by simp [h0],ay⟩
      by_cases h4 : y = p4
      · exact .inr ⟨y,by simp [h4],ay⟩
      by_cases h7 : y = p7
      · exact .inr ⟨y,by simp [h7],ay⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
    · rw [Finset.nonempty_iff_ne_empty]
      intro e
      have bad0 : ∀ z ∈ U, G.Adj z p0 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
        intro z mz az
        by_contra m
        have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p0,by simp,az⟩
        rw [e] at h
        exact notMem_empty _ h
      have badn : ∀ z ∈ U, G.Adj z p7 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
        intro z mz az
        by_contra m
        have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p7,by simp,az⟩
        rw [e] at h
        exact notMem_empty _ h
      obtain ⟨i,mi,j,mj,ni,nj,ij,ai,aj,_⟩ := b.fork m0 m1 a0 d0
      have hi := bad0 _ mi ai.symm
      have hj := bad0 _ mj aj.symm
      have sym := @SimpleGraph.Adj.symm V G
      have l := ai.ne
      have q := aj.ne
      simp only [mem_insert,mem_singleton] at hi hj badn
      grind (splits := 48) only
    · have budget := lim
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p0,p4,p7} : Finset V).card = 3 := by simp [e0_4,e0_7,e4_7]
      rw [sz]
      grind (splits := 48) only
  by_cases l : p3 ∈ M ∨ p6 ∈ M
  · have f := l
    by_cases b3 : p3 ∈ M
    · have rev := b3
      have sub : ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8]
      have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p1,p5,p8} z := by
        intro z hz hm
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact .inl (by simp)
        · exact .inr ⟨p1,by simp,a1.symm⟩
        · exact by grind (splits := 48) only
        · exact .inr ⟨p5,by simp,a4⟩
        · exact .inl (by simp)
        · exact .inr ⟨p5,by simp,a5.symm⟩
        · exact .inr ⟨p8,by simp,a7⟩
        · exact .inl (by simp)
      have lim := b.limit
      apply b.extra sub (by simp) _ hd
      · intro z hz y hy ay
        by_cases h1 : y = p1
        · exact .inr ⟨y,by simp [h1],ay⟩
        by_cases h5 : y = p5
        · exact .inr ⟨y,by simp [h5],ay⟩
        by_cases h8 : y = p8
        · exact .inr ⟨y,by simp [h8],ay⟩
        simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
        grind (splits := 48) only
      · exact ⟨p0,boundary_iff.mpr ⟨mem_sdiff.mpr ⟨m0,by simp [e0_1,e0_2,e0_3,e0_4,e0_5,e0_6,e0_7,e0_8]⟩,p1,by simp,a0⟩⟩
      · have budget := lim
        repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
        rw [sum_singleton]
        have sz : ({p1,p5,p8} : Finset V).card = 3 := by simp [e1_5,e1_8,e5_8]
        rw [sz]
        grind (splits := 48) only

    have sub : ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8]
    have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p1,p4,p8} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p1,by simp,a1.symm⟩
      · exact .inr ⟨p4,by simp,a3⟩
      · exact .inl (by simp)
      · exact .inr ⟨p4,by simp,a4.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p8,by simp,a7⟩
      · exact .inl (by simp)
    have lim := b.limit
    apply b.extra sub (by simp) _ hd
    · intro z hz y hy ay
      by_cases h1 : y = p1
      · exact .inr ⟨y,by simp [h1],ay⟩
      by_cases h4 : y = p4
      · exact .inr ⟨y,by simp [h4],ay⟩
      by_cases h8 : y = p8
      · exact .inr ⟨y,by simp [h8],ay⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
    · exact ⟨p0,boundary_iff.mpr ⟨mem_sdiff.mpr ⟨m0,by simp [e0_1,e0_2,e0_3,e0_4,e0_5,e0_6,e0_7,e0_8]⟩,p1,by simp,a0⟩⟩
    · have budget := lim
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p1,p4,p8} : Finset V).card = 3 := by simp [e1_4,e1_8,e4_8]
      rw [sz]
      grind (splits := 48) only

  have sub : ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7]
  have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V), z ∉ M → Hit G {p0,p3,p6} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have lim := b.limit
  apply b.one_end sub (by simp) _ hd p7 _ 1 (by decide)
  · intro z hz _ nh az dz
    have := c7 z (mem_sdiff.mp hz).1 az
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz
    grind only
  · have le : deg G (U \ {p0,p1,p2,p3,p4,p5,p6,p7}) p7 ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u,a⟩ := memN.mp hi
      obtain ⟨w,c⟩ := memN.mp hj
      have ci := c7 i (mem_sdiff.mp u).1 a.symm
      have cj := c7 j (mem_sdiff.mp w).1 c.symm
      simp only [mem_sdiff,mem_insert,mem_singleton] at u w
      grind only
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p0,p3,p6} : Finset V).card = 3 := by simp [e0_3,e0_6,e3_6]
    rw [sz]
    grind (splits := 48) only
  · intro z hz _ nh y hy ay
    have h0 : y ≠ p0 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    have h3 : y ≠ p3 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    have h6 : y ≠ p6 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.long8 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U) (m8 : p8 ∈ U) (m9 : p9 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7) (a7 : G.Adj p7 p8) (a8 : G.Adj p8 p9)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 2) (d8 : deg G U p8 = 2) (d9 : deg G U p9 = 3)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7) (n7 : p6 ≠ p8) (n8 : p7 ≠ p9)
    (e0_9 : p0 ≠ p9) : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have c7 := b.dt m7 m6 m8 a6.symm a7 n7 d7
  have c8 := b.dt m8 m7 m9 a7.symm a8 n8 d8
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have k8 := b.kind m8
  have k9 := b.kind m9
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6
  have e0_7 : p0 ≠ p7 := by grind (splits := 48) only
  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have e7_8 := a7.ne
  have e6_8 := n7
  have e0_8 : p0 ≠ p8 := by grind (splits := 48) only
  have e1_8 := nn c1 m7 a7 e0_7 e2_7
  have e2_8 := nn c2 m7 a7 e1_7 e3_7
  have e3_8 := nn c3 m7 a7 e2_7 e4_7
  have e4_8 := nn c4 m7 a7 e3_7 e5_7
  have e5_8 := nn c5 m7 a7 e4_7 e6_7
  have e8_9 := a8.ne
  have e7_9 := n8

  have e1_9 := nn c1 m8 a8 e0_8 e2_8
  have e2_9 := nn c2 m8 a8 e1_8 e3_8
  have e3_9 := nn c3 m8 a8 e2_8 e4_8
  have e4_9 := nn c4 m8 a8 e3_8 e5_8
  have e5_9 := nn c5 m8 a8 e4_8 e6_8
  have e6_9 := nn c6 m8 a8 e5_8 e7_8
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no8 := b.mark_far m9 m8 a8.symm (dv := d9)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have j7 := b.ind m7 m8 a7
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have g3 : p3 ∈ M → p7 ∉ M := fun m => b.gap m3 m4 m5 m6 m7 m8 a3 a4 a5 a6 a7 d4 d5 d6 d7 n4 n5 n6 n7 (.inr m)
  have g4 : p4 ∈ M → p8 ∉ M := fun m => b.gap m4 m5 m6 m7 m8 m9 a4 a5 a6 a7 a8 d5 d6 d7 d8 n5 n6 n7 n8 (.inr m)
  have back : p5 ∉ M := b.gap m9 m8 m7 m6 m5 m4 a8.symm a7.symm a6.symm a5.symm a4.symm d8 d7 d6 d5 n8.symm n7.symm n6.symm n5.symm (.inl d9)
  by_cases h : p2 ∈ M
  · have f := h
    have sub : ({p0,p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7,m8]
    have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p0,p4,p7} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p0,by simp,a0.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p4,by simp,a3⟩
      · exact .inl (by simp)
      · exact .inr ⟨p4,by simp,a4.symm⟩
      · exact .inr ⟨p7,by simp,a6⟩
      · exact .inl (by simp)
      · exact .inr ⟨p7,by simp,a7.symm⟩
    have lim := b.limit
    apply b.one_end sub (by simp) _ hd p8 _ 1 (by decide)
    · intro z hz _ nh az dz
      have := c8 z (mem_sdiff.mp hz).1 az
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz
      grind only
    · have le : deg G (U \ {p0,p1,p2,p3,p4,p5,p6,p7,p8}) p8 ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨u,a⟩ := memN.mp hi
        obtain ⟨w,c⟩ := memN.mp hj
        have ci := c8 i (mem_sdiff.mp u).1 a.symm
        have cj := c8 j (mem_sdiff.mp w).1 c.symm
        simp only [mem_sdiff,mem_insert,mem_singleton] at u w
        grind only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p0,p4,p7} : Finset V).card = 3 := by simp [e0_4,e0_7,e4_7]
      rw [sz]
      grind (splits := 48) only
    · intro z hz _ nh y hy ay
      have h0 : y ≠ p0 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h4 : y ≠ p4 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h7 : y ≠ p7 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
  by_cases g : p7 ∈ M
  · have f := g
    have sub : ({p1,p2,p3,p4,p5,p6,p7,p8,p9} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8,m9]
    have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8,p9} : Finset V), z ∉ M → Hit G {p2,p5,p9} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inr ⟨p2,by simp,a1⟩
      · exact .inl (by simp)
      · exact .inr ⟨p2,by simp,a2.symm⟩
      · exact .inr ⟨p5,by simp,a4⟩
      · exact .inl (by simp)
      · exact .inr ⟨p5,by simp,a5.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p9,by simp,a8⟩
      · exact .inl (by simp)
    have lim := b.limit
    apply b.one_end sub (by simp) _ hd p1 _ 1 (by decide)
    · intro z hz _ nh az dz
      have := c1 z (mem_sdiff.mp hz).1 az
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz
      grind only
    · have le : deg G (U \ {p1,p2,p3,p4,p5,p6,p7,p8,p9}) p1 ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨u,a⟩ := memN.mp hi
        obtain ⟨w,c⟩ := memN.mp hj
        have ci := c1 i (mem_sdiff.mp u).1 a.symm
        have cj := c1 j (mem_sdiff.mp w).1 c.symm
        simp only [mem_sdiff,mem_insert,mem_singleton] at u w
        grind only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p2,p5,p9} : Finset V).card = 3 := by simp [e2_5,e2_9,e5_9]
      rw [sz]
      grind (splits := 48) only
    · intro z hz _ nh y hy ay
      have h2 : y ≠ p2 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h5 : y ≠ p5 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h9 : y ≠ p9 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
  by_cases l : p3 ∈ M
  · have f := l
    have sub : ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8]
    have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p1,p5,p8} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p1,by simp,a1.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p5,by simp,a4⟩
      · exact .inl (by simp)
      · exact .inr ⟨p5,by simp,a5.symm⟩
      · exact .inr ⟨p8,by simp,a7⟩
      · exact .inl (by simp)
    have lim := b.limit
    apply b.fail
    apply (b.ih.cover b.conn b.valid sub (by simp) _ hd ?_).weaken
    · change _ - (∑ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), Gain G U M z) + _ ≤ _
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p1,p5,p8} : Finset V).card = 3 := by simp [e1_5,e1_8,e5_8]
      rw [sz]
      grind (splits := 48) only
    · intro z hz y hy ay
      by_cases h1 : y = p1
      · exact .inr ⟨y,by simp [h1],ay⟩
      by_cases h5 : y = p5
      · exact .inr ⟨y,by simp [h5],ay⟩
      by_cases h8 : y = p8
      · exact .inr ⟨y,by simp [h8],ay⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
  have sub : ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6,m7,m8]
  have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p1,p4,p7} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have lim := b.limit
  apply b.one_end sub (by simp) _ hd p8 _ 1 (by decide)
  · intro z hz _ nh az dz
    have := c8 z (mem_sdiff.mp hz).1 az
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz
    grind only
  · have le : deg G (U \ {p1,p2,p3,p4,p5,p6,p7,p8}) p8 ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u,a⟩ := memN.mp hi
      obtain ⟨w,c⟩ := memN.mp hj
      have ci := c8 i (mem_sdiff.mp u).1 a.symm
      have cj := c8 j (mem_sdiff.mp w).1 c.symm
      simp only [mem_sdiff,mem_insert,mem_singleton] at u w
      grind only
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p1,p4,p7} : Finset V).card = 3 := by simp [e1_4,e1_7,e4_7]
    rw [sz]
    grind (splits := 48) only
  · intro z hz _ nh y hy ay
    have h1 : y ≠ p1 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    have h4 : y ≠ p4 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    have h7 : y ≠ p7 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.pend5 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p0)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p0)
     : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m0 a4.symm a5 n5 d5
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no5 := b.mark_far m0 m5 a5.symm (dv := d0)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m0 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have back : p2 ∉ M := b.gap m0 m5 m4 m3 m2 m1 a5.symm a4.symm a3.symm a2.symm a1.symm d5 d4 d3 d2 n5.symm n4.symm n3.symm n2.symm (.inl d0)
  have sub : ({p0,p1,p2,p3,p4,p5} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5]
  have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5} : Finset V), z ∉ M → Hit G {p0,p3} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have lim := b.limit
  apply b.fail
  apply (b.ih.cover b.conn b.valid sub (by simp) _ hd ?_).weaken
  · change _ - (∑ z ∈ ({p0,p1,p2,p3,p4,p5} : Finset V), Gain G U M z) + _ ≤ _
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p0,p3} : Finset V).card = 2 := by simp [e0_3]
    rw [sz]
    grind (splits := 48) only
  · intro z hz y hy ay
    by_cases h0 : y = p0
    · exact .inr ⟨y,by simp [h0],ay⟩
    by_cases h3 : y = p3
    · exact .inr ⟨y,by simp [h3],ay⟩
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.pend6 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p0)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p0)
     : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m0 a5.symm a6 n6 d6
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no6 := b.mark_far m0 m6 a6.symm (dv := d0)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m0 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have back : p3 ∉ M := b.gap m0 m6 m5 m4 m3 m2 a6.symm a5.symm a4.symm a3.symm a2.symm d6 d5 d4 d3 n6.symm n5.symm n4.symm n3.symm (.inl d0)
  by_cases h : p2 ∈ M
  · have f := h
    have sub : ({p0,p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6]
    have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6} : Finset V), z ∉ M → Hit G {p0,p4} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p0,by simp,a0.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p4,by simp,a3⟩
      · exact .inl (by simp)
      · exact .inr ⟨p4,by simp,a4.symm⟩
      · exact .inr ⟨p0,by simp,a6⟩
    have lim := b.limit
    apply b.one_end sub (by simp) _ hd p0 _ 3 (by decide)
    · intros; decide
    · have le : deg G (U \ {p0,p1,p2,p3,p4,p5,p6}) p0 ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨u,a⟩ := memN.mp hi
        obtain ⟨w,c⟩ := memN.mp hj
        have e := degree_delete G sub p0
        have sub' : ({p1,p6} : Finset V) ⊆ N G {p0,p1,p2,p3,p4,p5,p6} p0 := by
          simp [insert_subset_iff,a0,a6.symm]
        have hh := card_le_card sub'
        simp [e1_6] at hh
        unfold deg at d0
        exact card_le_one.mp (by omega) i hi j hj
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p0,p4} : Finset V).card = 2 := by simp [e0_4]
      rw [sz]
      grind (splits := 48) only
    · intro z hz _ nh y hy ay
      have h0 : y ≠ p0 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h4 : y ≠ p4 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
  by_cases g : p5 ∈ M
  · have f := g
    have sub : ({p0,p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6]
    have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6} : Finset V), z ∉ M → Hit G {p0,p3} z := by
      intro z hz hm
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl (by simp)
      · exact .inr ⟨p0,by simp,a0.symm⟩
      · exact .inr ⟨p3,by simp,a2⟩
      · exact .inl (by simp)
      · exact .inr ⟨p3,by simp,a3.symm⟩
      · exact by grind (splits := 48) only
      · exact .inr ⟨p0,by simp,a6⟩
    have lim := b.limit
    apply b.one_end sub (by simp) _ hd p0 _ 3 (by decide)
    · intros; decide
    · have le : deg G (U \ {p0,p1,p2,p3,p4,p5,p6}) p0 ≤ 1 := by
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨u,a⟩ := memN.mp hi
        obtain ⟨w,c⟩ := memN.mp hj
        have e := degree_delete G sub p0
        have sub' : ({p1,p6} : Finset V) ⊆ N G {p0,p1,p2,p3,p4,p5,p6} p0 := by
          simp [insert_subset_iff,a0,a6.symm]
        have hh := card_le_card sub'
        simp [e1_6] at hh
        unfold deg at d0
        exact card_le_one.mp (by omega) i hi j hj
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p0,p3} : Finset V).card = 2 := by simp [e0_3]
      rw [sz]
      grind (splits := 48) only
    · intro z hz _ nh y hy ay
      have h0 : y ≠ p0 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      have h3 : y ≠ p3 := fun e => nh (.inr ⟨y,by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
      grind (splits := 48) only
  obtain ⟨z,mz,az,nz⟩ : ∃ z ∈ U, G.Adj p0 z ∧ z ≠ p1 ∧ z ≠ p6 := by
    obtain ⟨i,mi,j,mj,ni,nj,ij,ai,aj,_⟩ := b.fork m0 m1 a0 d0
    by_cases e : i = p6
    · exact ⟨j,mj,aj,nj,by grind only⟩
    exact ⟨i,mi,ai,ni,e⟩
  have nz' : z ∉ ({p0,p1,p2,p3,p4,p5,p6} : Finset V) := by
    have e := az.ne
    have sym := @SimpleGraph.Adj.symm V G
    simp only [mem_insert,mem_singleton]
    grind (splits := 48) only
  have n0 : N G U p0 = {p1,p6,z} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,m1,m6,mz,a0,a6.symm,az]
    · have := b.valid.sub p0 m0
      simpa [e1_6,nz.1.symm,nz.2.symm] using this
  have c0 := nb3 n0
  have sub : ({z,p0,p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by
    simp [insert_subset_iff,mz,m0,m1,m2,m3,m4,m5,m6]
  have kz := b.kind mz
  have hh := b.ih.cover b.conn b.valid sub ⟨z,mem_insert_self ..⟩ {z,p2,p5} (by
    intro i hi _
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨z,by simp,az⟩
    · exact .inr ⟨p2,by simp,a1⟩
    · exact .inl (by simp)
    · exact .inr ⟨p2,by simp,a2.symm⟩
    · exact .inr ⟨p5,by simp,a4⟩
    · exact .inl (by simp)
    · exact .inr ⟨p5,by simp,a5.symm⟩) (by
    intro i hi j hj a
    refine .inr ⟨j,?_,a⟩
    simp only [mem_insert,mem_singleton,mem_sdiff] at hi hj ⊢
    grind (splits := 48) only)
  apply b.fail
  apply hh.weaken
  have lim := b.limit
  have sz' : (#({z,p2,p5} : Finset V)) ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  change _ - (∑ y ∈ ({z,p0,p1,p2,p3,p4,p5,p6} : Finset V), Gain G U M y) + _ ≤ _
  rw [sum_insert nz']
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.pend7 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7) (a7 : G.Adj p7 p0)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7) (n7 : p6 ≠ p0)
     : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have c7 := b.dt m7 m6 m0 a6.symm a7 n7 d7
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6
  have e0_7 : p0 ≠ p7 := by grind (splits := 48) only
  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no7 := b.mark_far m0 m7 a7.symm (dv := d0)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have g3 : p3 ∈ M → p7 ∉ M := fun m => b.gap m3 m4 m5 m6 m7 m0 a3 a4 a5 a6 a7 d4 d5 d6 d7 n4 n5 n6 n7 (.inr m)
  have back : p4 ∉ M := b.gap m0 m7 m6 m5 m4 m3 a7.symm a6.symm a5.symm a4.symm a3.symm d7 d6 d5 d4 n7.symm n6.symm n5.symm n4.symm (.inl d0)
  have sub : ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7]
  have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V), z ∉ M → Hit G {p0,p3,p6} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have lim := b.limit
  apply b.extra sub (by simp) _ hd
  · intro z hz y hy ay
    by_cases h0 : y = p0
    · exact .inr ⟨y,by simp [h0],ay⟩
    by_cases h3 : y = p3
    · exact .inr ⟨y,by simp [h3],ay⟩
    by_cases h6 : y = p6
    · exact .inr ⟨y,by simp [h6],ay⟩
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
    grind (splits := 48) only
  · rw [Finset.nonempty_iff_ne_empty]
    intro e
    have bad0 : ∀ z ∈ U, G.Adj z p0 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
      intro z mz az
      by_contra m
      have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p0,by simp,az⟩
      rw [e] at h
      exact notMem_empty _ h
    have badn : ∀ z ∈ U, G.Adj z p7 → z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7} : Finset V) := by
      intro z mz az
      by_contra m
      have h := boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mz,m⟩,p7,by simp,az⟩
      rw [e] at h
      exact notMem_empty _ h
    obtain ⟨i,mi,j,mj,ni,nj,ij,ai,aj,_⟩ := b.fork m0 m1 a0 d0
    have hi := bad0 _ mi ai.symm
    have hj := bad0 _ mj aj.symm
    have sym := @SimpleGraph.Adj.symm V G
    have l := ai.ne
    have q := aj.ne
    simp only [mem_insert,mem_singleton] at hi hj badn
    grind (splits := 48) only
  · have budget := lim
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p0,p3,p6} : Finset V).card = 3 := by simp [e0_3,e0_6,e3_6]
    rw [sz]
    grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.pend8 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 p8 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U) (m8 : p8 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7) (a7 : G.Adj p7 p8) (a8 : G.Adj p8 p0)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 2) (d8 : deg G U p8 = 2)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7) (n7 : p6 ≠ p8) (n8 : p7 ≠ p0)
     : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have c7 := b.dt m7 m6 m8 a6.symm a7 n7 d7
  have c8 := b.dt m8 m7 m0 a7.symm a8 n8 d8
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have k8 := b.kind m8
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6
  have e0_7 : p0 ≠ p7 := by grind (splits := 48) only
  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have e7_8 := a7.ne
  have e6_8 := n7
  have e0_8 : p0 ≠ p8 := by grind (splits := 48) only
  have e1_8 := nn c1 m7 a7 e0_7 e2_7
  have e2_8 := nn c2 m7 a7 e1_7 e3_7
  have e3_8 := nn c3 m7 a7 e2_7 e4_7
  have e4_8 := nn c4 m7 a7 e3_7 e5_7
  have e5_8 := nn c5 m7 a7 e4_7 e6_7
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no8 := b.mark_far m0 m8 a8.symm (dv := d0)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have j6 := b.ind m6 m7 a6
  have j7 := b.ind m7 m8 a7
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have g3 : p3 ∈ M → p7 ∉ M := fun m => b.gap m3 m4 m5 m6 m7 m8 a3 a4 a5 a6 a7 d4 d5 d6 d7 n4 n5 n6 n7 (.inr m)
  have g4 : p4 ∈ M → p8 ∉ M := fun m => b.gap m4 m5 m6 m7 m8 m0 a4 a5 a6 a7 a8 d5 d6 d7 d8 n5 n6 n7 n8 (.inr m)
  have back : p5 ∉ M := b.gap m0 m8 m7 m6 m5 m4 a8.symm a7.symm a6.symm a5.symm a4.symm d8 d7 d6 d5 n8.symm n7.symm n6.symm n5.symm (.inl d0)
  have sub : ({p0,p1,p2,p3,p4,p5,p6,p7,p8} : Finset V) ⊆ U := by simp [insert_subset_iff,m0,m1,m2,m3,m4,m5,m6,m7,m8]
  have hd : ∀ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), z ∉ M → Hit G {p0,p3,p6} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have lim := b.limit
  apply b.fail
  apply (b.ih.cover b.conn b.valid sub (by simp) _ hd ?_).weaken
  · change _ - (∑ z ∈ ({p0,p1,p2,p3,p4,p5,p6,p7,p8} : Finset V), Gain G U M z) + _ ≤ _
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p0,p3,p6} : Finset V).card = 3 := by simp [e0_3,e0_6,e3_6]
    rw [sz]
    grind (splits := 48) only
  · intro z hz y hy ay
    by_cases h0 : y = p0
    · exact .inr ⟨y,by simp [h0],ay⟩
    by_cases h3 : y = p3
    · exact .inr ⟨y,by simp [h3],ay⟩
    by_cases h6 : y = p6
    · exact .inr ⟨y,by simp [h6],ay⟩
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy
    grind (splits := 48) only

theorem Seven.three (h : Seven G C M) (cc : Conn G C) (hx : x ∈ C)
    (hy : y ∈ C) (ne : x ≠ y) :
    ∃ z, ∀ v ∈ C, Hit G {x,y,z} v := by
  obtain ⟨q1,q2,q3,q4,q5,q6,eq,f01,f02,f03,f04,f05,f06,f12,f13,f14,f15,f16,f23,f24,f25,f26,f34,f35,f36,f45,f46,f56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 cc (fun v hv => (h.2 v hv).2) h.1 x hx
  rw [eq] at hy ⊢
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with hq|hq|hq|hq|hq|hq|hq <;> subst y
  · contradiction
  · refine ⟨q4,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q1,by simp,a1.symm⟩
    · exact Or.inr ⟨q4,by simp,a3⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,a4.symm⟩
    · exact Or.inr ⟨x,by simp,a6⟩
  · refine ⟨q4,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a0.symm⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q2,by simp,a2.symm⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,a4.symm⟩
    · exact Or.inr ⟨x,by simp,a6⟩
  · refine ⟨q4,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a0.symm⟩
    · exact Or.inr ⟨q3,by simp,a2⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,a4.symm⟩
    · exact Or.inr ⟨x,by simp,a6⟩
  · refine ⟨q3,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a0.symm⟩
    · exact Or.inr ⟨q3,by simp,a2⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,a4.symm⟩
    · exact Or.inr ⟨x,by simp,a6⟩
  · refine ⟨q3,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a0.symm⟩
    · exact Or.inr ⟨q3,by simp,a2⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q5,by simp,a4⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a6⟩
  · refine ⟨q3,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,a0.symm⟩
    · exact Or.inr ⟨q3,by simp,a2⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q3,by simp,a3.symm⟩
    · exact Or.inr ⟨q6,by simp,a5⟩
    · exact Or.inl (by simp)

set_option maxHeartbeats 4000000 in
theorem Bad.long6 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 p7 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U) (m7 : p7 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6) (a6 : G.Adj p6 p7)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 2) (d7 : deg G U p7 = 3)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6) (n6 : p5 ≠ p7)
    (e0_7 : p0 ≠ p7) : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have c6 := b.dt m6 m5 m7 a5.symm a6 n6 d6
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have k7 := b.kind m7
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5
  have e0_6 : p0 ≠ p6 := by grind (splits := 48) only
  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have e6_7 := a6.ne
  have e5_7 := n6

  have e1_7 := nn c1 m6 a6 e0_6 e2_6
  have e2_7 := nn c2 m6 a6 e1_6 e3_6
  have e3_7 := nn c3 m6 a6 e2_6 e4_6
  have e4_7 := nn c4 m6 a6 e3_6 e5_6
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no6 := b.mark_far m7 m6 a6.symm (dv := d7)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have j5 := b.ind m5 m6 a5
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have g2 : p2 ∈ M → p6 ∉ M := fun m => b.gap m2 m3 m4 m5 m6 m7 a2 a3 a4 a5 a6 d3 d4 d5 d6 n3 n4 n5 n6 (.inr m)
  have back : p3 ∉ M := b.gap m7 m6 m5 m4 m3 m2 a6.symm a5.symm a4.symm a3.symm a2.symm d6 d5 d4 d3 n6.symm n5.symm n4.symm n3.symm (.inl d7)
  have sub : ({p1,p2,p3,p4,p5,p6} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3,m4,m5,m6]
  have hd : ∀ z ∈ ({p1,p2,p3,p4,p5,p6} : Finset V), z ∉ M → Hit G {p2,p5} z := by
    intro z hz hm
    simp only [mem_insert,mem_singleton] at hz
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have bd : Boundary G U {p1,p2,p3,p4,p5,p6} = {p0,p7} := by
    ext v
    rw [boundary_iff]
    constructor
    · rintro ⟨hx,y,hy,a⟩
      simp only [mem_insert,mem_singleton,mem_sdiff] at hx hy ⊢
      grind (splits := 48) only
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨m0,by simp [e0_1,e0_2,e0_3,e0_4,e0_5,e0_6]⟩,p1,by simp,a0⟩
      · exact ⟨mem_sdiff.mpr ⟨m7,by simp [e1_7.symm,e2_7.symm,e3_7.symm,e4_7.symm,e5_7.symm,e6_7.symm]⟩,p6,by simp,a6.symm⟩
  have label : ∀ B, Closed G (U \ {p1,p2,p3,p4,p5,p6}) B → Conn G B →
      Seven G B (M ∪ ∅) → p0 ∈ B ∧ p7 ∈ B := by
    intro B hb cb hs
    obtain ⟨x,hx,y,hy,ne,_,_,nx,ny⟩ := b.ports_pair sub (by simp) hb cb hs
    have i : x ∈ Boundary G U {p1,p2,p3,p4,p5,p6} := mem_filter.mpr ⟨hb.1 hx,nx⟩
    have j : y ∈ Boundary G U {p1,p2,p3,p4,p5,p6} := mem_filter.mpr ⟨hb.1 hy,ny⟩
    simp only [bd,mem_insert,mem_singleton] at i j
    grind only
  have lim := b.limit
  have u0 := (mem_filter.mp (show p0 ∈ Boundary G U {p1,p2,p3,p4,p5,p6} by simp [bd])).1
  have l0 : N G {p1,p2,p3,p4,p5,p6} p0 = {p1} := by
    ext z
    have sym := @SimpleGraph.Adj.symm V G
    simp only [memN,mem_insert,mem_singleton]
    grind (splits := 48) only
  have ch0 := b.change sub ∅ u0 _ l0
  simp at ch0
  have u7 := (mem_filter.mp (show p7 ∈ Boundary G U {p1,p2,p3,p4,p5,p6} by simp [bd])).1
  have l7 : N G {p1,p2,p3,p4,p5,p6} p7 = {p6} := by
    ext z
    have sym := @SimpleGraph.Adj.symm V G
    simp only [memN,mem_insert,mem_singleton]
    grind (splits := 48) only
  have ch7 := b.change sub ∅ u7 _ l7
  simp at ch7
  have cover : ∀ x ∈ ({p1,p2,p3,p4,p5,p6} : Finset V) ∪ ∅, x ∉ M → Hit G {p2,p5} x :=
    by simpa using hd
  by_cases m : p2 ∈ M ∧ p5 ∈ M
  swap
  · apply b.overpay sub (by simp) _ ∅ (empty_subset _) cover p0 u0
      (fun B hb cb hs => (label B hb cb hs).1)
    rw [bd,sum_insert (by simp [e0_7]),sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p2,p5} : Finset V).card = 2 := by simp [e2_5]
    rw [sz]
    grind (splits := 48) only
  apply b.free sub (by simp) _ ∅ (empty_subset _) cover
  · intro B hb cb hs
    obtain ⟨h0,h7⟩ := label B hb cb hs
    obtain ⟨z,hz⟩ := hs.three cb h0 h7 e0_7
    apply b.absorb sub (by simp) hb (insert p3 {p0,p7,z})
    · intro v hv hm
      rcases mem_union.mp hv with hv|hv
      · simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
        · exact .inr ⟨p0,by simp,a0.symm⟩
        · exact (hm m.1).elim
        · exact .inl (by simp)
        · exact .inr ⟨p3,by simp,a3.symm⟩
        · exact (hm m.2).elim
        · exact .inr ⟨p7,by simp,a6⟩
      exact (hz _ hv).mono (subset_insert ..)
    · intro v hv y hy a
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
      have i := boundary_iff.mpr
        ⟨mem_sdiff.mpr ⟨hu,fun h => hn (mem_union_left _ h)⟩,y,hy,a⟩
      rw [bd,mem_insert,mem_singleton] at i
      exact (hn (mem_union_right _ (i.elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ h7)))).elim
    have lower : 28 ≤ ∑ v ∈ B, Gain G U M v := by
      have e := sum_le_sum (s := B) (fun i _ => min_weight M i (deg G U i))
      rw [sum_const,hs.1] at e
      exact e
    have size : (insert p3 ({p0,p7,z} : Finset V)).card ≤ 4 :=
      (card_insert_le ..).trans (Nat.add_le_add_right
        ((card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)) 1)
    have lower' : 24 ≤ ∑ v ∈ ({p1,p2,p3,p4,p5,p6} : Finset V), Gain G U M v := by
      have e := sum_le_sum (s := ({p1,p2,p3,p4,p5,p6} : Finset V))
        (fun i _ => min_weight M i (deg G U i))
      have six : (#({p1,p2,p3,p4,p5,p6} : Finset V)) = 6 := by
        simp [e1_2,e1_3,e1_4,e1_5,e1_6,e2_3,e2_4,e2_5,e2_6,e3_4,e3_5,e3_6,e4_5,e4_6,e5_6]
      rw [sum_const,six] at e
      exact e
    omega
  · rw [bd,sum_insert (by simp [e0_7]),sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz : ({p2,p5} : Finset V).card = 2 := by simp [e2_5]
    rw [sz]
    grind (splits := 48) only

set_option maxHeartbeats 6000000 in
theorem Bad.singleEight (b : Bad G U M) (hc : C ⊆ U) (cc : Conn G C)
    (he : Eight G C (M ∪ T)) {p0 : V} (m0 : p0 ∈ C) (d0 : deg G U p0 = 3)
    (mt : p0 ∈ T) (h : ∀ y ∈ C, y ≠ p0 → deg G U y = 2) : False := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,eq,f01,f02,f03,f04,f05,f06,f07,f12,f13,f14,f15,f16,f17,f23,f24,f25,f26,f27,f34,f35,f36,f37,f45,f46,f47,f56,f57,f67,j0,j1,j2,j3,j4,j5,j6,j7,marks⟩ := he.shape cc p0 (mem_inter.mpr ⟨m0,mem_union_right _ mt⟩)
  have m1 : q1 ∈ C := by simp [eq]
  have m2 : q2 ∈ C := by simp [eq]
  have m3 : q3 ∈ C := by simp [eq]
  have m4 : q4 ∈ C := by simp [eq]
  have m5 : q5 ∈ C := by simp [eq]
  have m6 : q6 ∈ C := by simp [eq]
  have m7 : q7 ∈ C := by simp [eq]
  exact b.pend7 (hc m0) (hc m1) (hc m2) (hc m3) (hc m4) (hc m5) (hc m6) (hc m7)
    j0 j1 j2 j3 j4 j5 j6 j7 d0
    (h _ m1 f01.symm) (h _ m2 f02.symm) (h _ m3 f03.symm) (h _ m4 f04.symm) (h _ m5 f05.symm) (h _ m6 f06.symm) (h _ m7 f07.symm)
    f02 f13 f24 f35 f46 f57 f06.symm

set_option maxHeartbeats 6000000 in
theorem Bad.angle (b : Bad G U M) (hc : C ⊆ U) (cc : Conn G C)
    (he : Eight G C (M ∪ {x})) (mx : x ∈ C) (my : y ∈ C)
    (dy : deg G U y = 3) (ne : x ≠ y) :
    ∃ t, ∀ v ∈ C, v ∉ M → Hit G {x,y,t} v := by
  have ny : y ∉ M := by have := b.kind (hc my); grind only
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,eq,f01,f02,f03,f04,f05,f06,f07,f12,f13,f14,f15,f16,f17,f23,f24,f25,f26,f27,f34,f35,f36,f37,f45,f46,f47,f56,f57,f67,j0,j1,j2,j3,j4,j5,j6,j7,marks⟩ := he.shape cc x (mem_inter.mpr ⟨mx,by simp⟩)
  have a : G.Adj y x := by
    rcases (he.2.2.1 y my).2 with h|⟨z,hz,a⟩
    · simp [ny,ne.symm] at h
    obtain ⟨m,h⟩ := mem_inter.mp hz
    rcases mem_union.mp h with h|h
    · exact (b.mark_far (hc my) (hc m) a h dy).elim
    rwa [mem_singleton.mp h] at a
  have n1 : q1 ∈ C := by simp [eq]
  have n7 : q7 ∈ C := by simp [eq]
  have sub : ({q1,q7} : Finset V) ⊆ N G C x :=
    insert_subset (memN.mpr ⟨n1,j0⟩) (singleton_subset_iff.mpr (memN.mpr ⟨n7,j7.symm⟩))
  have e := eq_of_subset_of_card_le sub (by rw [(he.2.2.1 x mx).1]; simp [f17])
  have h := memN.mpr ⟨my,a.symm⟩
  rw [← e,mem_insert,mem_singleton] at h
  have clean : ∀ z ∈ C, G.Adj y z → z ∉ M := fun z mz az mh =>
    b.mark_far (hc my) (hc mz) az mh dy
  simp only [mem_union,mem_singleton] at marks
  have no2 := clean q2 (by simp [eq])
  have no6 := clean q6 (by simp [eq])
  have cases' : (y = q1 ∧ q3 ∈ M ∧ q5 ∈ M) ∨ (y = q1 ∧ q3 ∈ M ∧ q6 ∈ M) ∨
      (y = q7 ∧ q2 ∈ M ∧ q5 ∈ M) ∨ (y = q7 ∧ q3 ∈ M ∧ q5 ∈ M) := by
    have := j6.symm
    grind only
  rcases cases' with ⟨a',m,n⟩|⟨a',m,n⟩|⟨a',m,n⟩|⟨a',m,n⟩
  · subst y
    refine ⟨q5,?_⟩
    intro v hv hm
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h'|h'|h'|h'|h'|h'|h'|h' <;> subst v
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q1,by simp,j1.symm⟩
    · exact (hm m).elim
    · exact Or.inr ⟨q5,by simp,j4⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q5,by simp,j5.symm⟩
    · exact Or.inr ⟨x,by simp,j7⟩
  · subst y
    refine ⟨q4,?_⟩
    intro v hv hm
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h'|h'|h'|h'|h'|h'|h'|h' <;> subst v
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q1,by simp,j1.symm⟩
    · exact Or.inr ⟨q4,by simp,j3⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,j4.symm⟩
    · exact (hm n).elim
    · exact Or.inr ⟨x,by simp,j7⟩
  · subst y
    refine ⟨q4,?_⟩
    intro v hv hm
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h'|h'|h'|h'|h'|h'|h'|h' <;> subst v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,j0.symm⟩
    · exact (hm m).elim
    · exact Or.inr ⟨q4,by simp,j3⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q4,by simp,j4.symm⟩
    · exact Or.inr ⟨q7,by simp,j6⟩
    · exact Or.inl (by simp)
  · subst y
    refine ⟨q3,?_⟩
    intro v hv hm
    rw [eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h'|h'|h'|h'|h'|h'|h'|h' <;> subst v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨x,by simp,j0.symm⟩
    · exact Or.inr ⟨q3,by simp,j2⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨q3,by simp,j3.symm⟩
    · exact (hm n).elim
    · exact Or.inr ⟨q7,by simp,j6⟩
    · exact Or.inl (by simp)

set_option maxHeartbeats 4000000 in
theorem Bad.long5 (b : Bad G U M) {p0 p1 p2 p3 p4 p5 p6 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U) (m5 : p5 ∈ U) (m6 : p6 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4) (a4 : G.Adj p4 p5) (a5 : G.Adj p5 p6)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 2) (d5 : deg G U p5 = 2) (d6 : deg G U p6 = 3)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4) (n4 : p3 ≠ p5) (n5 : p4 ≠ p6)
    (e0_6 : p0 ≠ p6) : False := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have c4 := b.dt m4 m3 m5 a3.symm a4 n4 d4
  have c5 := b.dt m5 m4 m6 a4.symm a5 n5 d5
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have k5 := b.kind m5
  have k6 := b.kind m6
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3
  have e0_4 : p0 ≠ p4 := by grind (splits := 48) only
  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have e4_5 := a4.ne
  have e3_5 := n4
  have e0_5 : p0 ≠ p5 := by grind (splits := 48) only
  have e1_5 := nn c1 m4 a4 e0_4 e2_4
  have e2_5 := nn c2 m4 a4 e1_4 e3_4
  have e5_6 := a5.ne
  have e4_6 := n5

  have e1_6 := nn c1 m5 a5 e0_5 e2_5
  have e2_6 := nn c2 m5 a5 e1_5 e3_5
  have e3_6 := nn c3 m5 a5 e2_5 e4_5
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no5 := b.mark_far m6 m5 a5.symm (dv := d6)
  have j1 := b.ind m1 m2 a1
  have j2 := b.ind m2 m3 a2
  have j3 := b.ind m3 m4 a3
  have j4 := b.ind m4 m5 a4
  have g0 : p4 ∉ M := b.gap m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 d1 d2 d3 d4 n1 n2 n3 n4 (.inl d0)
  have g1 : p1 ∈ M → p5 ∉ M := fun m => b.gap m1 m2 m3 m4 m5 m6 a1 a2 a3 a4 a5 d2 d3 d4 d5 n2 n3 n4 n5 (.inr m)
  have back : p2 ∉ M := b.gap m6 m5 m4 m3 m2 m1 a5.symm a4.symm a3.symm a2.symm a1.symm d5 d4 d3 d2 n5.symm n4.symm n3.symm n2.symm (.inl d6)
  have sub : ({p1,p2,p3,p4,p5} : Finset V) ⊆ U := by
    simp [insert_subset_iff,m1,m2,m3,m4,m5]
  have bd : Boundary G U {p1,p2,p3,p4,p5} = {p0,p6} := by
    ext v
    rw [boundary_iff]
    constructor
    · rintro ⟨hx,y,hy,a⟩
      simp only [mem_insert,mem_singleton,mem_sdiff] at hx hy ⊢
      grind (splits := 48) only
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨m0,by simp [e0_1,e0_2,e0_3,e0_4,e0_5]⟩,p1,by simp,a0⟩
      · exact ⟨mem_sdiff.mpr ⟨m6,by simp [e1_6.symm,e2_6.symm,e3_6.symm,e4_6.symm,e5_6.symm]⟩,p5,by simp,a5.symm⟩
  have lim := b.limit
  have final : ∀ T : Finset V, p0 ∈ T → (p3 ∈ M → p6 ∈ T) → (p3 ∉ M → T = {p0}) →
      ∀ B, Closed G (U \ {p1,p2,p3,p4,p5}) B → Conn G B → p0 ∈ B →
      Eight G B (M ∪ T) → (2 : ℤ) ≤ 1 := by
    intro T mt cond0 cond B hb cb m0' he
    exfalso
    have su := hb.1.trans (show U \ {p1,p2,p3,p4,p5} ⊆ U from sdiff_subset)
    have m6' : p6 ∈ B := by
      by_contra hn
      apply b.singleEight su cb he m0' d0 mt
      intro y hy n
      have h : y ∉ Boundary G U {p1,p2,p3,p4,p5} := by
        rw [bd,mem_insert,mem_singleton]
        grind only
      unfold deg
      rw [← offBoundary (hb.1 hy) h,← hb.nb hy,(he.2.2.1 y hy).1]
    have sol : ∃ D : Finset V, D.card ≤ 3 ∧ p0 ∈ D ∧ p6 ∈ D ∧
        ∀ v ∈ B, v ∉ M → Hit G D v := by
      by_cases hm : p3 ∈ M
      · by_cases t : p6 ∈ T
        · exact ⟨B ∩ (M ∪ T),he.2.1.le,mem_inter.mpr ⟨m0',mem_union_right _ mt⟩,
            mem_inter.mpr ⟨m6',mem_union_right _ t⟩,fun v h _ => (he.2.2.1 v h).2⟩
        exact False.elim (by grind only)
      rw [cond hm] at he
      obtain ⟨t,ht⟩ := b.angle su cb he m0' m6' d6 e0_6
      exact ⟨{p0,p6,t},(card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1),
        by simp,by simp,ht⟩
    obtain ⟨D,cd,y0,y6,dom⟩ := sol
    apply b.absorb sub (by simp) hb (insert p3 D)
    · intro v hv hm
      rcases mem_union.mp hv with hv|hv
      · simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl|rfl|rfl|rfl
        · exact .inr ⟨p0,mem_insert_of_mem y0,a0.symm⟩
        · exact .inr ⟨p3,mem_insert_self ..,a2⟩
        · exact .inl (mem_insert_self ..)
        · exact .inr ⟨p3,mem_insert_self ..,a3.symm⟩
        · exact .inr ⟨p6,mem_insert_of_mem y6,a5⟩
      exact (dom _ hv hm).mono (subset_insert ..)
    · intro v hv y hy a
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
      have i := boundary_iff.mpr
        ⟨mem_sdiff.mpr ⟨hu,fun h => hn (mem_union_left _ h)⟩,y,hy,a⟩
      rw [bd,mem_insert,mem_singleton] at i
      exact (hn (mem_union_right _ (i.elim (fun e => e.symm ▸ m0') (fun e => e.symm ▸ m6')))).elim
    have lower : 32 ≤ ∑ v ∈ B, Gain G U M v := by
      have e := sum_le_sum (s := B) (fun i _ => min_weight M i (deg G U i))
      rw [sum_const,he.1] at e
      exact e
    have size := card_insert_le p3 D
    rw [sum_insert (by simp [e1_2,e1_3,e1_4,e1_5]),sum_insert (by simp [e2_3,e2_4,e2_5]),
      sum_insert (by simp [e3_4,e3_5]),sum_insert (by simp [e4_5]),sum_singleton]
    grind (splits := 48) only
  by_cases hm : p3 ∈ M
  · have cond := hm
    have u0 := (mem_filter.mp (show p0 ∈ Boundary G U {p1,p2,p3,p4,p5} by simp [bd])).1
    have l0 : N G {p1,p2,p3,p4,p5} p0 = {p1} := by
      ext z
      have sym := @SimpleGraph.Adj.symm V G
      simp only [memN,mem_insert,mem_singleton]
      grind (splits := 48) only
    have ch0 := b.change sub {p0,p6} u0 _ l0
    have u6 := (mem_filter.mp (show p6 ∈ Boundary G U {p1,p2,p3,p4,p5} by simp [bd])).1
    have l6 : N G {p1,p2,p3,p4,p5} p6 = {p5} := by
      ext z
      have sym := @SimpleGraph.Adj.symm V G
      simp only [memN,mem_insert,mem_singleton]
      grind (splits := 48) only
    have ch6 := b.change sub {p0,p6} u6 _ l6
    simp only [mem_insert,mem_singleton] at ch0 ch6
    have ht : ({p0,p6} : Finset V) ⊆ Boundary G U {p1,p2,p3,p4,p5} := by rw [bd]
    apply b.save sub (by simp) {p1,p5} {p0,p6} ht _ (b.clear sub (by simp) (by
      rw [bd]; simp only [mem_insert,mem_singleton]; grind only)) p0 u0 (by simp)
      (k := 2) (he := final _ (by simp) (by intro; simp) (by intro; contradiction))
    · rw [bd]
      simp only [mem_insert,mem_singleton]
      grind only
    · rw [bd,sum_insert (by simp [e0_6]),sum_singleton]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p1,p5} : Finset V).card = 2 := by simp [e1_5]
      rw [sz]
      grind (splits := 48) only
    · decide
    · intro z hz nz
      simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hz
      have sym := @SimpleGraph.Adj.symm V G
      simp only [Hit,mem_insert,mem_singleton]
      grind (splits := 48) only
  · have cond := hm
    have u0 := (mem_filter.mp (show p0 ∈ Boundary G U {p1,p2,p3,p4,p5} by simp [bd])).1
    have l0 : N G {p1,p2,p3,p4,p5} p0 = {p1} := by
      ext z
      have sym := @SimpleGraph.Adj.symm V G
      simp only [memN,mem_insert,mem_singleton]
      grind (splits := 48) only
    have ch0 := b.change sub {p0} u0 _ l0
    have u6 := (mem_filter.mp (show p6 ∈ Boundary G U {p1,p2,p3,p4,p5} by simp [bd])).1
    have l6 : N G {p1,p2,p3,p4,p5} p6 = {p5} := by
      ext z
      have sym := @SimpleGraph.Adj.symm V G
      simp only [memN,mem_insert,mem_singleton]
      grind (splits := 48) only
    have ch6 := b.change sub {p0} u6 _ l6
    simp only [mem_singleton] at ch0 ch6
    have ht : ({p0} : Finset V) ⊆ Boundary G U {p1,p2,p3,p4,p5} := by rw [bd]; simp
    apply b.save sub (by simp) {p1,p4} {p0} ht _ (b.clear sub (by simp) (by
      rw [bd]; simp only [mem_insert,mem_singleton]; grind only)) p0 u0 (by simp)
      (k := 2) (he := final _ (by simp) (by intro; contradiction) (by intro; rfl))
    · rw [bd]
      simp only [mem_insert,mem_singleton]
      grind only
    · rw [bd,sum_insert (by simp [e0_6]),sum_singleton]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz : ({p1,p4} : Finset V).card = 2 := by simp [e1_4]
      rw [sz]
      grind (splits := 48) only
    · decide
    · intro z hz nz
      simp only [mem_union,mem_insert,mem_singleton,or_assoc] at hz
      have sym := @SimpleGraph.Adj.symm V G
      simp only [Hit,mem_insert,mem_singleton]
      grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.long3 (b : Bad G U M) {p0 p1 p2 p3 p4 : V}
    (m0 : p0 ∈ U) (m1 : p1 ∈ U) (m2 : p2 ∈ U) (m3 : p3 ∈ U) (m4 : p4 ∈ U)
    (a0 : G.Adj p0 p1) (a1 : G.Adj p1 p2) (a2 : G.Adj p2 p3) (a3 : G.Adj p3 p4)
    (d0 : deg G U p0 = 3) (d1 : deg G U p1 = 2) (d2 : deg G U p2 = 2) (d3 : deg G U p3 = 2) (d4 : deg G U p4 = 3)
    (n1 : p0 ≠ p2) (n2 : p1 ≠ p3) (n3 : p2 ≠ p4)
    (e0_4 : p0 ≠ p4) : p2 ∈ M ∧ ∀ x ∈ U, x ∈ M → x = p2 := by
  have c1 := b.dt m1 m0 m2 a0.symm a1 n1 d1
  have c2 := b.dt m2 m1 m3 a1.symm a2 n2 d2
  have c3 := b.dt m3 m2 m4 a2.symm a3 n3 d3
  have k0 := b.kind m0
  have k1 := b.kind m1
  have k2 := b.kind m2
  have k3 := b.kind m3
  have k4 := b.kind m4
  have e0_1 := a0.ne
  have e1_2 := a1.ne
  have e0_2 := n1
  have e2_3 := a2.ne
  have e1_3 := n2
  have e0_3 : p0 ≠ p3 := by grind (splits := 48) only
  have e3_4 := a3.ne
  have e2_4 := n3

  have e1_4 := nn c1 m3 a3 e0_3 e2_3
  have no1 := b.mark_far m0 m1 a0 (dv := d0)
  have no3 := b.mark_far m4 m3 a3.symm (dv := d4)
  have sub : ({p1,p2,p3} : Finset V) ⊆ U := by simp [insert_subset_iff,m1,m2,m3]
  have bd : Boundary G U {p1,p2,p3} = {p0,p4} := by
    ext x
    rw [boundary_iff]
    constructor
    · rintro ⟨hx,y,hy,a⟩
      simp only [mem_insert,mem_singleton,mem_sdiff] at hx hy ⊢
      grind only
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact ⟨mem_sdiff.mpr ⟨m0,by simp [e0_1,e0_2,e0_3]⟩,p1,by simp,a0⟩
      · exact ⟨mem_sdiff.mpr ⟨m4,by simp [e1_4.symm,e2_4.symm,e3_4.symm]⟩,p3,by simp,a3.symm⟩
  have hd : ∀ x ∈ ({p1,p2,p3} : Finset V) ∪ ∅, x ∉ M → Hit G {p2} x := by
    intro x hx _
    simp only [union_empty,mem_insert,mem_singleton] at hx
    have sym := @SimpleGraph.Adj.symm V G
    simp [Hit]
    grind (splits := 48) only
  have u0 := (mem_filter.mp (show p0 ∈ Boundary G U {p1,p2,p3} by simp [bd])).1
  have l0 : N G {p1,p2,p3} p0 = {p1} := by
    ext z
    have sym := @SimpleGraph.Adj.symm V G
    simp only [memN,mem_insert,mem_singleton]
    grind (splits := 48) only
  have ch0 := b.change sub ∅ u0 _ l0
  simp at ch0
  have u4 := (mem_filter.mp (show p4 ∈ Boundary G U {p1,p2,p3} by simp [bd])).1
  have l4 : N G {p1,p2,p3} p4 = {p3} := by
    ext z
    have sym := @SimpleGraph.Adj.symm V G
    simp only [memN,mem_insert,mem_singleton]
    grind (splits := 48) only
  have ch4 := b.change sub ∅ u4 _ l4
  simp at ch4
  have ports : ∀ B, Closed G (U \ {p1,p2,p3}) B → Conn G B → Seven G B (M ∪ ∅) →
      p0 ∈ B ∧ p4 ∈ B ∧ ∀ y ∈ U \ {p1,p2,p3}, y ∈ B := by
    intro B hb cb hs
    obtain ⟨x,hx,y,hy,ne,_,_,nx,ny⟩ := b.ports_pair sub (by simp) hb cb hs
    have i : x ∈ Boundary G U {p1,p2,p3} := mem_filter.mpr ⟨hb.1 hx,nx⟩
    have j : y ∈ Boundary G U {p1,p2,p3} := mem_filter.mpr ⟨hb.1 hy,ny⟩
    simp only [bd,mem_insert,mem_singleton] at i j
    have m : p0 ∈ B ∧ p4 ∈ B := by grind only
    refine ⟨m.1,m.2,?_⟩
    intro z hz
    by_contra nz
    obtain ⟨w,hw,q,hq,a⟩ := b.conn.attach sub (by simp) hb.diff ⟨z,mem_sdiff.mpr ⟨hz,nz⟩⟩
    have md := boundary_iff.mpr ⟨(mem_sdiff.mp hw).1,q,hq,a⟩
    rw [bd,mem_insert,mem_singleton] at md
    exact (mem_sdiff.mp hw).2 (md.elim (fun e => e.symm ▸ m.1) (fun e => e.symm ▸ m.2))
  have uniq : ∀ z ∈ U, z ∈ M → z = p2 := by
    intro z hz mz
    by_contra ne
    have uz : z ∈ U \ {p1,p2,p3} := by
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind only
    have lim := b.limit
    apply b.save sub (by simp) _ ∅ (empty_subset _) hd (fun B hb cb hs =>
      (hs.2 z ((ports B hb cb hs).2.2 z uz)).1 (mem_union_left _ mz)) z uz
      (mem_union_left _ mz) (k := 2)
    · rw [bd]
      simp only [mem_insert,mem_singleton]
      grind only
    · rw [bd,sum_insert (by simp [e0_4]),sum_singleton,sum_insert (by simp [e1_2,e1_3]),
        sum_insert (by simp [e2_3]),sum_singleton,card_singleton]
      grind (splits := 48) only
    · decide
    · intro B hb cb _ he
      obtain ⟨w,hw,q,hq,a⟩ := b.conn.attach sub (by simp) hb cb.1
      have md := boundary_iff.mpr ⟨hb.1 hw,q,hq,a⟩
      rw [bd,mem_insert,mem_singleton] at md
      have dw : deg G U w = 3 := by grind only
      have mw := (mem_sdiff.mp (hb.1 hw)).1
      rcases (he.2.2.1 w hw).2 with h|⟨y,h,ay⟩
      · have mm := (mem_inter.mp h).2
        rw [union_empty] at mm
        have := b.mark_two mw mm
        unfold deg at dw
        omega
      obtain ⟨my,mm⟩ := mem_inter.mp h
      rw [union_empty] at mm
      exact (b.mark_far mw (mem_sdiff.mp (hb.1 my)).1 ay mm dw).elim
  refine ⟨?_,uniq⟩
  by_contra no
  have lim := b.no_marks_bonus (fun v hv h => no (uniq v hv h ▸ h))
  apply b.overpay sub (by simp) _ ∅ (empty_subset _) hd p0 u0
    (fun B hb cb hs => (ports B hb cb hs).1)
  rw [bd,sum_insert (by simp [e0_4]),sum_singleton,sum_insert (by simp [e1_2,e1_3]),
    sum_insert (by simp [e2_3]),sum_singleton,card_singleton]
  grind (splits := 48) only

/-! ## Paths between cubic vertices

An A1 path is a single edge. In A2 through A5, all internal vertices have
degree two. The length determines the color in the compressed graph.
Lengths one and four are black, two and five are green, and three is red. -/

def A1 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p0 p1 : V) :=
  p0 ∈ U ∧ p1 ∈ U ∧ G.Adj p0 p1 ∧ deg G U p0 = 3 ∧ deg G U p1 = 3 ∧ p0 ≠ p1

omit [DecidableEq V] in
theorem A1.rev {p0 p1 : V} (h : A1 G U p0 p1) : A1 G U p1 p0 := by
  unfold A1 at *
  have sym := @SimpleGraph.Adj.symm V G
  grind (splits := 48) only

def A2 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p0 p1 p2 : V) :=
  p0 ∈ U ∧ p1 ∈ U ∧ p2 ∈ U ∧ G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ deg G U p0 = 3 ∧ deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2

omit [DecidableEq V] in
theorem A2.rev {p0 p1 p2 : V} (h : A2 G U p0 p1 p2) : A2 G U p2 p1 p0 := by
  unfold A2 at *
  have sym := @SimpleGraph.Adj.symm V G
  grind (splits := 48) only

def A3 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p0 p1 p2 p3 : V) :=
  p0 ∈ U ∧ p1 ∈ U ∧ p2 ∈ U ∧ p3 ∈ U ∧ G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ deg G U p0 = 3 ∧ deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3

omit [DecidableEq V] in
theorem A3.rev {p0 p1 p2 p3 : V} (h : A3 G U p0 p1 p2 p3) : A3 G U p3 p2 p1 p0 := by
  unfold A3 at *
  have sym := @SimpleGraph.Adj.symm V G
  grind (splits := 48) only

def A4 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p0 p1 p2 p3 p4 : V) :=
  p0 ∈ U ∧ p1 ∈ U ∧ p2 ∈ U ∧ p3 ∈ U ∧ p4 ∈ U ∧ G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 p4 ∧ deg G U p0 = 3 ∧ deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4

omit [DecidableEq V] in
theorem A4.rev {p0 p1 p2 p3 p4 : V} (h : A4 G U p0 p1 p2 p3 p4) : A4 G U p4 p3 p2 p1 p0 := by
  unfold A4 at *
  have sym := @SimpleGraph.Adj.symm V G
  grind (splits := 48) only

def A5 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (p0 p1 p2 p3 p4 p5 : V) :=
  p0 ∈ U ∧ p1 ∈ U ∧ p2 ∈ U ∧ p3 ∈ U ∧ p4 ∈ U ∧ p5 ∈ U ∧ G.Adj p0 p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 p4 ∧ G.Adj p4 p5 ∧ deg G U p0 = 3 ∧ deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧ p0 ≠ p5 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p1 ≠ p5 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p2 ≠ p5 ∧ p3 ≠ p4 ∧ p3 ≠ p5 ∧ p4 ≠ p5

omit [DecidableEq V] in
theorem A5.rev {p0 p1 p2 p3 p4 p5 : V} (h : A5 G U p0 p1 p2 p3 p4 p5) : A5 G U p5 p4 p3 p2 p1 p0 := by
  unfold A5 at *
  have sym := @SimpleGraph.Adj.symm V G
  grind (splits := 48) only

set_option maxHeartbeats 4000000 in
theorem Bad.classify (b : Bad G U M) {p0 p1 : V} (m0 : p0 ∈ U) (m1 : p1 ∈ U)
    (d0 : deg G U p0 = 3) (a0 : G.Adj p0 p1) :
    A1 G U p0 p1 ∨
    (∃ p2, A2 G U p0 p1 p2) ∨
    (∃ p2 p3, A3 G U p0 p1 p2 p3) ∨
    (∃ p2 p3 p4, A4 G U p0 p1 p2 p3 p4) ∨
    (∃ p2 p3 p4 p5, A5 G U p0 p1 p2 p3 p4 p5) := by
  rcases b.dual m1 with d1|d1
  swap
  · left
    unfold A1
    have na := a0.ne
    grind (splits := 48) only
  obtain ⟨p2,m2,a1,h1⟩ := b.next m1 p0
  have n1 := h1.symm
  rcases b.dual m2 with d2|d2
  swap
  · right; left
    refine ⟨p2,?_⟩
    unfold A2
    have na := a1.ne
    have ne := a0.ne
    grind (splits := 48) only
  obtain ⟨p3,m3,a2,h2⟩ := b.next m2 p1
  have n2 := h2.symm
  rcases b.dual m3 with d3|d3
  swap
  · right; right; left
    refine ⟨p2,p3,?_⟩
    unfold A3
    have na := a2.ne
    have ne := a0.ne
    have tri := @NoShortCycles.tri V G b.girth
    have e1 := a1.ne
    grind (splits := 48) only
  obtain ⟨p4,m4,a3,h3⟩ := b.next m3 p2
  have n3 := h3.symm
  rcases b.dual m4 with d4|d4
  swap
  · right; right; right; left
    refine ⟨p2,p3,p4,?_⟩
    unfold A4
    have na := a3.ne
    have ne := a0.ne
    have tri := @NoShortCycles.tri V G b.girth
    have quad := @NoShortCycles.quad V G b.girth
    have e1 := a1.ne
    have e2 := a2.ne
    grind (splits := 48) only
  obtain ⟨p5,m5,a4,h4⟩ := b.next m4 p3
  have n4 := h4.symm
  rcases b.dual m5 with d5|d5
  swap
  · right; right; right; right; refine ⟨p2,p3,p4,p5,?_⟩
    unfold A5
    have na := a4.ne
    have ne := a0.ne
    have tri := @NoShortCycles.tri V G b.girth
    have quad := @NoShortCycles.quad V G b.girth
    have pent := @NoShortCycles.pent V G b.girth
    have e1 := a1.ne
    have e2 := a2.ne
    have e3 := a3.ne
    grind (splits := 48) only
  obtain ⟨p6,m6,a5,h5⟩ := b.next m5 p4
  have n5 := h5.symm
  rcases b.dual m6 with d6|d6
  swap
  · by_cases ne : p0 = p6
    · subst p6
      exact (b.pend5 m0 m1 m2 m3 m4 m5 a0 a1 a2 a3 a4 a5 d0 d1 d2 d3 d4 d5 n1 n2 n3 n4 n5).elim
    exact (b.long5 m0 m1 m2 m3 m4 m5 m6 a0 a1 a2 a3 a4 a5 d0 d1 d2 d3 d4 d5 d6 n1 n2 n3 n4 n5 ne).elim
  obtain ⟨p7,m7,a6,h6⟩ := b.next m6 p5
  have n6 := h6.symm
  rcases b.dual m7 with d7|d7
  swap
  · by_cases ne : p0 = p7
    · subst p7
      exact (b.pend6 m0 m1 m2 m3 m4 m5 m6 a0 a1 a2 a3 a4 a5 a6 d0 d1 d2 d3 d4 d5 d6 n1 n2 n3 n4 n5 n6).elim
    exact (b.long6 m0 m1 m2 m3 m4 m5 m6 m7 a0 a1 a2 a3 a4 a5 a6 d0 d1 d2 d3 d4 d5 d6 d7 n1 n2 n3 n4 n5 n6 ne).elim
  obtain ⟨p8,m8,a7,h7⟩ := b.next m7 p6
  have n7 := h7.symm
  rcases b.dual m8 with d8|d8
  swap
  · by_cases ne : p0 = p8
    · subst p8
      exact (b.pend7 m0 m1 m2 m3 m4 m5 m6 m7 a0 a1 a2 a3 a4 a5 a6 a7 d0 d1 d2 d3 d4 d5 d6 d7 n1 n2 n3 n4 n5 n6 n7).elim
    exact (b.long7 m0 m1 m2 m3 m4 m5 m6 m7 m8 a0 a1 a2 a3 a4 a5 a6 a7 d0 d1 d2 d3 d4 d5 d6 d7 d8 n1 n2 n3 n4 n5 n6 n7 ne).elim
  obtain ⟨p9,m9,a8,h8⟩ := b.next m8 p7
  have n8 := h8.symm
  rcases b.dual m9 with d9|d9
  swap
  · by_cases ne : p0 = p9
    · subst p9
      exact (b.pend8 m0 m1 m2 m3 m4 m5 m6 m7 m8 a0 a1 a2 a3 a4 a5 a6 a7 a8 d0 d1 d2 d3 d4 d5 d6 d7 d8 n1 n2 n3 n4 n5 n6 n7 n8).elim
    exact (b.long8 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 a0 a1 a2 a3 a4 a5 a6 a7 a8 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 n1 n2 n3 n4 n5 n6 n7 n8 ne).elim
  obtain ⟨p10,m10,a9,h9⟩ := b.next m9 p8
  have n9 := h9.symm
  exact (b.no_nine m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 n1 n2 n3 n4 n5 n6 n7 n8 n9).elim

theorem Bad.black_mark (b : Bad G U M) {a c d : V}
    (h : A4 G U x a c d y) : c ∈ M ∧ ∀ v ∈ U, v ∈ M → v = c := by
  unfold A4 at h
  obtain ⟨m0,m1,m2,m3,m4,a0,a1,a2,a3,d0,d1,d2,d3,d4,rest⟩ := h
  exact b.long3 m0 m1 m2 m3 m4 a0 a1 a2 a3 d0 d1 d2 d3 d4
    (by grind only) (by grind only) (by grind only) (by grind only)

theorem Bad.third (bad : Bad G U M) {i j l : V} (mi : i ∈ U) (mj : j ∈ U) (ml : l ∈ U)
    (a : G.Adj i j) (b : G.Adj i l) (n : j ≠ l) (di : deg G U i = 3) :
    ∃ k ∈ U, G.Adj i k ∧ k ≠ j ∧ k ≠ l ∧ N G U i = {j,l,k} := by
  obtain ⟨x,mx,y,my,nx,ny,ne,ax,ay,h⟩ := bad.fork mi mj a di
  have t := memN.mpr ⟨ml,b⟩
  rw [h,mem_insert,mem_insert,mem_singleton] at t
  rcases t with e|e|e
  · exact (n e.symm).elim
  · subst l; exact ⟨y,my,ay,ny,ne.symm,h⟩
  subst l
  exact ⟨x,mx,ax,nx,ne,by rw [h]; ext z; simp only [mem_insert,mem_singleton]; tauto⟩

set_option maxHeartbeats 5000000 in
theorem Bad.par24 (bad : Bad G U M) {u a v d e f : V}
    (path0 : A2 G U u a v) (path1 : A4 G U u d e f v)
     : False := by
  have unique1 := bad.black_mark path1
  obtain ⟨mu,ma,mv,aua,aav,du,da,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,_,aud,ade,aef,afv,_,dd,de,df,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have ca := bad.dt ma mu mv aua.symm aav (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mv aef.symm afv (by grind only) df
  have nof := bad.mark_far mv mf afv.symm (dv := dv)
  have indfe := bad.ind mf me aef.symm
  have euv : u ≠ v := by grind only
  have lim := bad.limit
  have sub : ({u,a,v,d,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mv,md,me,mf]
  have hd : ∀ z' ∈ ({u,a,v,d,e,f} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,v,d,e,f}, ∀ y' ∈ ({u,a,v,d,e,f} : Finset V), G.Adj z' y' → Hit G {u,v} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,v,d,e,f} : Finset V), Gain G U M z') + 12 * (({u,v} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par33 (bad : Bad G U M) {u a b v d e : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u d e v)
    (nead : a ≠ d) : False := by
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,md,me,_,aud,ade,aev,_,dd,de,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mv ade.symm aev (by grind only) de
  have noe := bad.mark_far mv me aev.symm (dv := dv)
  have inded := bad.ind me md ade.symm
  have euv : u ≠ v := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,v,d,e} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,md,me]
  have hd : ∀ z' ∈ ({u,a,b,v,d,e} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,d,e}, ∀ y' ∈ ({u,a,b,v,d,e} : Finset V), G.Adj z' y' → Hit G {u,v} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,v,d,e} : Finset V), Gain G U M z') + 12 * (({u,v} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par34 (bad : Bad G U M) {u a b v d e f : V}
    (path0 : A3 G U u a b v) (path1 : A4 G U u d e f v)
     : False := by
  have unique1 := bad.black_mark path1
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,_,aud,ade,aef,afv,_,dd,de,df,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mv aef.symm afv (by grind only) df
  have nof := bad.mark_far mv mf afv.symm (dv := dv)
  have indfe := bad.ind mf me aef.symm
  have euv : u ≠ v := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,v,d,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,md,me,mf]
  have hd : ∀ z' ∈ ({u,a,b,v,d,e,f} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,d,e,f}, ∀ y' ∈ ({u,a,b,v,d,e,f} : Finset V), G.Adj z' y' → Hit G {u,v} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,v,d,e,f} : Finset V), Gain G U M z') + 12 * (({u,v} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par45 (bad : Bad G U M) {u a b c v d e f g : V}
    (path0 : A4 G U u a b c v) (path1 : A5 G U u d e f g v)
     : False := by
  have unique0 := bad.black_mark path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,mg,_,aud,ade,aef,afg,agv,_,dd,de,df,dg,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mg aef.symm afg (by grind only) df
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mv afg.symm agv (by grind only) dg
  have nog := bad.mark_far mv mg agv.symm (dv := dv)
  have indgf := bad.ind mg mf afg.symm
  have euv : u ≠ v := by grind only
  have euf : u ≠ f := by grind only
  have evf : v ≠ f := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,c,v,d,e,f,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,md,me,mf,mg]
  have hd : ∀ z' ∈ ({u,a,b,c,v,d,e,f,g} : Finset V), z' ∉ M → Hit G {u,v,f} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,c,v,d,e,f,g}, ∀ y' ∈ ({u,a,b,c,v,d,e,f,g} : Finset V), G.Adj z' y' → Hit G {u,v,f} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missf : y' ≠ f := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,c,v,d,e,f,g} : Finset V), Gain G U M z') + 12 * (({u,v,f} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v,f} : Finset V).card = 3 := by simp [euv,euf,evf]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par35 (bad : Bad G U M) {u a b v d e f g : V}
    (path0 : A3 G U u a b v) (path1 : A5 G U u d e f g v)
     : False := by
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,mg,_,aud,ade,aef,afg,agv,_,dd,de,df,dg,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mg aef.symm afg (by grind only) df
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mv afg.symm agv (by grind only) dg
  have nog := bad.mark_far mv mg agv.symm (dv := dv)
  have indgf := bad.ind mg mf afg.symm
  have eub : u ≠ b := by grind only
  have euv : u ≠ v := by grind only
  have eue : u ≠ e := by grind only
  have eav : a ≠ v := by grind only
  have ead : a ≠ d := by grind only
  have eve : v ≠ e := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntd,ou⟩ := bad.third mu ma md aua aud ead du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  have out : t ∉ ( {u,a,b,v,d,e,f,g} : Finset V) := by
    have q : t ≠ v := by
      rintro rfl
      exact bad.girth.quad aua aab abv aut.symm eub eav
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  have sub : ({u,a,b,v,d,e,f,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,md,me,mf,mg]
  have hd : ∀ z' ∈ ({u,a,b,v,d,e,f,g} : Finset V), z' ∉ M → Hit G {u,v,e} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,d,e,f,g}, ∀ y' ∈ ({u,a,b,v,d,e,f,g} : Finset V), G.Adj z' y' → Hit G {u,v,e} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have misse : y' ≠ e := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.extra sub (by simp) _ hd ha (show (Boundary G U {u,a,b,v,d,e,f,g}).Nonempty from ⟨t,boundary_iff.mpr ⟨mem_sdiff.mpr ⟨mt,out⟩,u,by simp,aut.symm⟩⟩)
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v,e} : Finset V).card = 3 := by simp [euv,eue,eve]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par15 (bad : Bad G U M) {u v a b c d : V}
    (path0 : A1 G U u v) (path1 : A5 G U u a b c d v)
     : False := by
  obtain ⟨mu,mv,auv,du,dv,nd0⟩ := path0
  obtain ⟨_,ma,mb,mc,md,_,aua,aab,abc,acd,adv,_,da,db,dc,dd,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kv := bad.kind mv
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc mv acd.symm adv (by grind only) dd
  have nod := bad.mark_far mv md adv.symm (dv := dv)
  have inddc := bad.ind md mc acd.symm
  have euc : u ≠ c := by grind only
  have eud : u ≠ d := by grind only
  have eva : v ≠ a := by grind only
  have evb : v ≠ b := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,ntv,nta,ou⟩ := bad.third mu mv ma auv aua eva du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  obtain ⟨s,ms,avs,nsu,nsd,ov⟩ := bad.third mv mu md auv.symm adv.symm eud dv
  have cv := nb3 ov
  have ks := bad.kind ms
  have nvs := avs.ne
  have q : t ≠ s := by rintro rfl; exact bad.girth.tri auv avs aut.symm
  have nt : t ∉ ({u,v,a,b,c,d} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  have ns : s ∉ ({u,v,a,b,c,d} : Finset V) := by
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  by_cases h : deg G U s = 3
  · have h' := h
    have sub : ({u,v,a,b,c,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mv,ma,mb,mc,md]
    have hd : ∀ z' ∈ ({u,v,a,b,c,d} : Finset V), z' ∉ M → Hit G {u,c} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,auv.symm⟩
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact .inr ⟨c,by simp,abc⟩
      · exact .inl (by simp)
      · exact .inr ⟨c,by simp,acd.symm⟩
    apply bad.one_end sub (by simp) _ hd v _ 1 (by decide)
    · intro z' hz' _ nh az' dz'
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
      grind (splits := 64) only
    · have le : deg G (U \ {u,v,a,b,c,d}) v ≤ 1 := by
        apply card_le_one.mpr
        intro i' hi' j' hj'
        obtain ⟨u',a'⟩ := memN.mp hi'
        obtain ⟨w',c'⟩ := memN.mp hj'
        simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
        grind (splits := 64) only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({u,c} : Finset V).card = 2 := by simp [euc]
      rw [sz']
      grind (splits := 48) only
    · intro z' hz' _ nh y' hy' ay
      have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      have missc : y' ≠ c := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
      grind (splits := 64) only
  have dt : deg G U t = 2 ∨ deg G U t = 3 := bad.dual mt
  rcases dt with dt|dt
  swap
  · have h' := dt
    have sub : ({u,v,a,b,c,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mv,ma,mb,mc,md]
    have hd : ∀ z' ∈ ({u,v,a,b,c,d} : Finset V), z' ∉ M → Hit G {v,b} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inr ⟨v,by simp,auv⟩
      · exact .inl (by simp)
      · exact .inr ⟨b,by simp,aab⟩
      · exact .inl (by simp)
      · exact .inr ⟨b,by simp,abc.symm⟩
      · exact .inr ⟨v,by simp,adv⟩
    apply bad.one_end sub (by simp) _ hd u _ 1 (by decide)
    · intro z' hz' _ nh az' dz'
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
      grind (splits := 64) only
    · have le : deg G (U \ {u,v,a,b,c,d}) u ≤ 1 := by
        apply card_le_one.mpr
        intro i' hi' j' hj'
        obtain ⟨u',a'⟩ := memN.mp hi'
        obtain ⟨w',c'⟩ := memN.mp hj'
        simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
        grind (splits := 64) only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({v,b} : Finset V).card = 2 := by simp [evb]
      rw [sz']
      grind (splits := 48) only
    · intro z' hz' _ nh y' hy' ay
      have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      have missb : y' ≠ b := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
      grind (splits := 64) only
  obtain ⟨l,ml,al,nl⟩ := bad.next mt u
  have ct := bad.dt mt mu ml aut.symm al nl.symm dt
  have ls : l ≠ s := by rintro rfl; exact bad.girth.quad aut al avs.symm auv.symm nl.symm (by grind only)
  have nt' : t ∉ M := fun m => bad.mark_far mu mt aut m du
  have sub : ({t,u,v,a,b,c,d} : Finset V) ⊆ U := by
    simp [insert_subset_iff,mt,mu,mv,ma,mb,mc,md]
  have hd' : ∀ z ∈ ({t,u,v,a,b,c,d} : Finset V) ∪ ∅, z ∉ M → Hit G {u,c} z := by
    intro z hz _
    simp only [union_empty,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨u,by simp,aut.symm⟩
    · exact .inl (by simp)
    · exact .inr ⟨u,by simp,auv.symm⟩
    · exact .inr ⟨u,by simp,aua.symm⟩
    · exact .inr ⟨c,by simp,abc⟩
    · exact .inl (by simp)
    · exact .inr ⟨c,by simp,acd.symm⟩
  let R := ({t,u,v,a,b,c,d} : Finset V)
  have ss : Boundary G U R ⊆ {s,l} := by
    intro z hz
    obtain ⟨h',i,hi,az⟩ := boundary_iff.mp hz
    simp only [R,mem_sdiff,mem_insert,mem_singleton] at h' hi ⊢
    grind (splits := 64) only
  apply bad.toll sub (by simp) {u,c} ∅ (empty_subset _) hd' s
  have bound : ∀ z ∈ Boundary G U R, delta G U M R ∅ z +
      (if z ≠ s ∧ z ∉ (∅ : Finset V) ∧ deg G U z = 3 then (1 : ℤ) else 0) ≤ 3 := by
    intro z hz
    obtain ⟨hu,i,hi,az⟩ := boundary_iff.mp hz
    have eq : N G R z = {i} := by
      ext j
      rw [memN,mem_singleton]
      refine ⟨?_,fun e => e.symm ▸ And.intro hi az⟩
      rintro ⟨hj,aj⟩
      simp only [R,mem_sdiff,mem_insert,mem_singleton] at hu hi hj
      grind (splits := 64) only
    have h' := (bad.change sub ∅ hu i eq).2.2 (notMem_empty _)
    split <;> grind only
  have le := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at le
  have sc := (card_le_card ss).trans card_le_two
  unfold R at *
  rw [sum_insert nt]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,c} : Finset V).card = 2 := by simp [euc]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.par25 (bad : Bad G U M) {u a v b c d e : V}
    (path0 : A2 G U u a v) (path1 : A5 G U u b c d e v)
     : False := by
  obtain ⟨mu,ma,mv,aua,aav,du,da,dv,nd0⟩ := path0
  obtain ⟨_,mb,mc,md,me,_,aub,abc,acd,ade,aev,_,db,dc,dd,de,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kv := bad.kind mv
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have ke := bad.kind me
  have ca := bad.dt ma mu mv aua.symm aav (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb mu mc aub.symm abc (by grind only) db
  have nob := bad.mark_far mu mb aub (dv := du)
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc me acd.symm ade (by grind only) dd
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me md mv ade.symm aev (by grind only) de
  have noe := bad.mark_far mv me aev.symm (dv := dv)
  have inded := bad.ind me md ade.symm
  have euv : u ≠ v := by grind only
  have eue : u ≠ e := by grind only
  have eab : a ≠ b := by grind only
  have eae : a ≠ e := by grind only
  have evb : v ≠ b := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntb,ou⟩ := bad.third mu ma mb aua aub eab du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  obtain ⟨s,ms,avs,nsa,nse,ov⟩ := bad.third mv ma me aav.symm aev.symm eae dv
  have cv := nb3 ov
  have ks := bad.kind ms
  have nvs := avs.ne
  have nt : t ∉ ({u,a,v,b,c,d,e} : Finset V) := by
    have n : t ≠ v := by rintro rfl; exact bad.girth.tri aua aav aut.symm
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  by_cases h : c ∈ M
  · have f := h
    have sub : ({u,a,v,b,c,d,e} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mv,mb,mc,md,me]
    have hd : ∀ z' ∈ ({u,a,v,b,c,d,e} : Finset V), z' ∉ M → Hit G {u,e} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact .inr ⟨e,by simp,aev.symm⟩
      · exact .inr ⟨u,by simp,aub.symm⟩
      · exact (hm' (by grind only)).elim
      · exact .inr ⟨e,by simp,ade⟩
      · exact .inl (by simp)
    apply bad.one_end sub (by simp) _ hd v _ 3 (by decide)
    · intro z' hz' _ nh az' dz'
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
      decide
    · have le : deg G (U \ {u,a,v,b,c,d,e}) v ≤ 1 := by
        apply card_le_one.mpr
        intro i' hi' j' hj'
        obtain ⟨u',a'⟩ := memN.mp hi'
        obtain ⟨w',c'⟩ := memN.mp hj'
        simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
        grind (splits := 64) only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({u,e} : Finset V).card = 2 := by simp [eue]
      rw [sz']
      grind (splits := 48) only
    · intro z' hz' _ nh y' hy' ay
      have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      have misse : y' ≠ e := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
      grind (splits := 64) only
  by_cases k : d ∈ M
  · have f := k
    have sub : ({u,a,v,b,c,d,e} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mv,mb,mc,md,me]
    have hd : ∀ z' ∈ ({u,a,v,b,c,d,e} : Finset V), z' ∉ M → Hit G {v,b} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inr ⟨b,by simp,aub⟩
      · exact .inr ⟨v,by simp,aav⟩
      · exact .inl (by simp)
      · exact .inl (by simp)
      · exact .inr ⟨b,by simp,abc.symm⟩
      · exact (hm' (by grind only)).elim
      · exact .inr ⟨v,by simp,aev⟩
    apply bad.one_end sub (by simp) _ hd u _ 3 (by decide)
    · intro z' hz' _ nh az' dz'
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
      decide
    · have le : deg G (U \ {u,a,v,b,c,d,e}) u ≤ 1 := by
        apply card_le_one.mpr
        intro i' hi' j' hj'
        obtain ⟨u',a'⟩ := memN.mp hi'
        obtain ⟨w',c'⟩ := memN.mp hj'
        simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
        grind (splits := 64) only
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({v,b} : Finset V).card = 2 := by simp [evb]
      rw [sz']
      grind (splits := 48) only
    · intro z' hz' _ nh y' hy' ay
      have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      have missb : y' ≠ b := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
      grind (splits := 64) only
  have ns : s ∉ ({t,u,a,v,b,c,d,e} : Finset V) := by
    have st : s ≠ t := by
      rintro rfl
      exact bad.girth.quad aua aav avs aut.symm euv (by grind only)
    have su : s ≠ u := by rintro rfl; exact bad.girth.tri aua aav avs
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  have sub : ({t,u,a,v,b,c,d,e} : Finset V) ⊆ U := by
    simp [insert_subset_iff,mt,mu,ma,mv,mb,mc,md,me]
  have hit : ∀ z ∈ ({t,u,a,v,b,c,d,e} : Finset V), z ∉ M → Hit G {t,v,c} z := by
    intro z hz _
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨t,by simp,aut⟩
    · exact .inr ⟨v,by simp,aav⟩
    · exact .inl (by simp)
    · exact .inr ⟨c,by simp,abc⟩
    · exact .inl (by simp)
    · exact .inr ⟨c,by simp,acd.symm⟩
    · exact .inr ⟨v,by simp,aev⟩
  apply bad.extra sub ⟨t,mem_insert_self ..⟩ {t,v,c} hit _
    ⟨s,boundary_iff.mpr ⟨mem_sdiff.mpr ⟨ms,ns⟩,v,by simp,avs.symm⟩⟩
  · rw [sum_insert nt]
    have sz : (#({t,v,c} : Finset V)) ≤ 3 :=
      (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    grind (splits := 64) only
  · intro z hz y hy az
    refine .inr ⟨y,?_,az⟩
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz hy ⊢
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.par55 (bad : Bad G U M) {u a b c d v e f g h : V}
    (path0 : A5 G U u a b c d v) (path1 : A5 G U u e f g h v)
    (neae : a ≠ e) : False := by
  have uv : ¬ G.Adj u v := fun a => bad.par15 (by unfold A1; unfold A5 at path0; grind only) path0
  obtain ⟨mu,ma,mb,mc,md,mv,aua,aab,abc,acd,adv,du,da,db,dc,dd,dv,nd0⟩ := path0
  obtain ⟨_,me,mf,mg,mh,_,aue,aef,afg,agh,ahv,_,de,df,dg,dh,_,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have kv := bad.kind mv
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have kh := bad.kind mh
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc mv acd.symm adv (by grind only) dd
  have nod := bad.mark_far mv md adv.symm (dv := dv)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have of := bad.dist_two mf me mg (by grind only) (by grind only) (by grind only) df
  have cf := nb_cases of
  simp only [mem_insert,mem_singleton] at cf
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mh afg.symm agh (by grind only) dg
  have indgf := bad.ind mg mf afg.symm
  have ch := bad.dt mh mg mv agh.symm ahv (by grind only) dh
  have noh := bad.mark_far mv mh ahv.symm (dv := dv)
  have indhg := bad.ind mh mg agh.symm
  have euc : u ≠ c := by grind only
  have eug : u ≠ g := by grind only
  have eae : a ≠ e := by grind only
  have ecg : c ≠ g := by grind (splits := 48) only
  have edh : d ≠ h := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,nte,ou⟩ := bad.third mu ma me aua aue eae du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  have sub : ({u,a,b,c,d,e,f,g,h} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,md,me,mf,mg,mh]
  have hd : ∀ z' ∈ ({u,a,b,c,d,e,f,g,h} : Finset V), z' ∉ M → Hit G {u,c,g} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have un : v ∈ U \ {u,a,b,c,d,e,f,g,h} := by
    simp only [mem_sdiff,mem_insert,mem_singleton]; grind only
  have lose : N G {u,a,b,c,d,e,f,g,h} v = {d,h} := by
    ext z
    simp only [memN,mem_insert,mem_singleton]
    grind (splits := 64) only
  have bd : Boundary G U {u,a,b,c,d,e,f,g,h} = {v,t} := by
    ext z
    rw [boundary_iff]
    constructor
    · rintro ⟨hz,y,hy,a'⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz hy ⊢
      grind (splits := 64) only
    intro h'
    rcases mem_insert.mp h' with rfl|h'
    · exact ⟨un,d,by simp,adv.symm⟩
    rw [mem_singleton.mp h']
    exact ⟨mem_sdiff.mpr ⟨mt,by simp only [mem_insert,mem_singleton]; grind (splits := 64) only⟩,
      u,by simp,aut.symm⟩
  have vt : v ≠ t := by grind only
  have chv := degree_delete G sub v
  rw [lose,show (#({d,h} : Finset V)) = 2 by simp [edh]] at chv
  have diff : delta G U M {u,a,b,c,d,e,f,g,h} {t} v = 4 := by
    have de' : deg G (U \ {u,a,b,c,d,e,f,g,h}) v = 1 := by unfold deg at *; omega
    have nm : v ∉ M := by grind only
    unfold delta Gain
    rw [de',dv]
    simp [wt,vt,nm]
  have dt' : delta G U M {u,a,b,c,d,e,f,g,h} {t} t ≤ 0 := by
    have m := min_weight M t (deg G U t)
    unfold delta
    have ee : Gain G (U \ {u,a,b,c,d,e,f,g,h}) (M ∪ {t}) t = 4 := by simp [Gain,wt]
    rw [ee]
    exact sub_nonpos.mpr m
  apply bad.free sub (by simp) {u,c,g} {t} (by simp [bd]) (by
    intro z hz m
    rcases mem_union.mp hz with hh|hh
    · exact hd z hh m
    rw [mem_singleton.mp hh]
    exact .inr ⟨u,by simp,aut.symm⟩) (bad.clear sub (by simp) (by
      rw [bd]
      simp only [mem_insert,mem_singleton]; grind only))
  rw [bd,sum_insert (by simp [vt]),sum_singleton]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
  rw [sum_singleton]
  have sz' : ({u,c,g} : Finset V).card = 3 := by simp [euc,eug,ecg]
  rw [sz']
  grind (splits := 48) only

/-! ## Lower bounds on the number of cubic vertices on a seven-cycle -/

def AtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (U M : Finset V) (n : ℕ) :=
  ∀ B, B ⊆ U → Conn G B → Seven G B M → (Ports G U B).Nonempty → n ≤ (Ports G U B).card

theorem Bad.avoid (b : Bad G U M) {n : ℕ} (law : AtLeast G U M n)
    (hr : R ⊆ U) (hn : R.Nonempty)
    (L : Finset V) (hl : L.card < n)
    (ha : ∀ x ∈ Boundary G U R, x ∉ T → deg G (U \ R) x = 2 → x ∈ L)
    (B : Finset V) (hb : Closed G (U \ R) B) (cb : Conn G B) :
    ¬ Seven G B (M ∪ T) := by
  intro hs
  have h : Seven G B M :=
    ⟨hs.1,fun x hx => ⟨fun h => (hs.2 x hx).1 (mem_union_left _ h),(hs.2 x hx).2⟩⟩
  obtain ⟨x,hx,y,hy,a⟩ := b.conn.attach hr hn hb cb.1
  have p := law B (hb.1.trans sdiff_subset) cb h
    ⟨x,(b.port_iff hr hb h hx).mpr ⟨y,memN.mpr ⟨hy,a⟩⟩⟩
  apply (not_lt_of_ge p) (lt_of_le_of_lt (card_le_card ?_) hl)
  intro z hz
  have m := (mem_filter.mp hz).1
  apply ha z (mem_filter.mpr ⟨hb.1 m,(b.port_iff hr hb h m).mp hz⟩)
    (fun h => (hs.2 z m).1 (mem_union_right _ h))
  unfold deg
  rw [← hb.nb m,(h.2 z m).2]

set_option maxHeartbeats 5000000 in
theorem Bad.ports3 (b : Bad G U M)  : AtLeast G U M 3 := by
  intro B su cc hs hn
  obtain ⟨p0,h0⟩ := hn
  obtain ⟨m0,d0⟩ := mem_filter.mp h0
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 cc (fun v hv => (hs.2 v hv).2) hs.1 p0 m0
  have sym := @SimpleGraph.Adj.symm V G
  have h0u := su m0
  have n0 := (hs.2 _ m0).1
  have m1 : p1 ∈ B := by simp [eq]
  have h1u := su m1
  have n1 := (hs.2 _ m1).1
  have k1 := b.dual h1u
  have m2 : p2 ∈ B := by simp [eq]
  have h2u := su m2
  have n2 := (hs.2 _ m2).1
  have k2 := b.dual h2u
  have m3 : p3 ∈ B := by simp [eq]
  have h3u := su m3
  have n3 := (hs.2 _ m3).1
  have k3 := b.dual h3u
  have m4 : p4 ∈ B := by simp [eq]
  have h4u := su m4
  have n4 := (hs.2 _ m4).1
  have k4 := b.dual h4u
  have m5 : p5 ∈ B := by simp [eq]
  have h5u := su m5
  have n5 := (hs.2 _ m5).1
  have k5 := b.dual h5u
  have m6 : p6 ∈ B := by simp [eq]
  have h6u := su m6
  have n6 := (hs.2 _ m6).1
  have k6 := b.dual h6u
  have e : (Ports G U B).card = ∑ i ∈ B, if deg G U i = 3 then 1 else 0 := by simp [Ports]
  rw [e,eq]
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06])]
  rw [sum_insert (by simp [e12,e13,e14,e15,e16])]
  rw [sum_insert (by simp [e23,e24,e25,e26])]
  rw [sum_insert (by simp [e34,e35,e36])]
  rw [sum_insert (by simp [e45,e46])]
  rw [sum_insert (by simp [e56])]
  rw [sum_singleton,if_pos d0]
  have unique : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    apply b.two_ports su cc hs p0 m0 d0
    rw [eq]
    simp only [mem_insert,mem_singleton]
    grind only
  have fail1 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    apply b.long5 h1u h2u h3u h4u h5u h6u h0u a1 a2 a3 a4 a5 a6 <;> grind only
  have fail2 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have g : A2 G U p0 p1 p2 := by unfold A2; grind only
    have h : A5 G U p2 p3 p4 p5 p6 p0 := by unfold A5; grind only
    exact b.par25 g h.rev
  have fail3 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p3 p4 p5 p6 p0 := by unfold A4; grind only
    exact n5 (b.black_mark h).1
  have fail4 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p0 p1 p2 p3 p4 := by unfold A4; grind only
    exact n2 (b.black_mark h).1
  have fail5 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have g : A2 G U p5 p6 p0 := by unfold A2; grind only
    have h : A5 G U p0 p1 p2 p3 p4 p5 := by unfold A5; grind only
    exact b.par25 g h.rev
  have fail6 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    apply b.long5 h0u h1u h2u h3u h4u h5u h6u a0 a1 a2 a3 a4 a5 <;> grind only
  grind (splits := 64) only

theorem Bad.budget (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (L J : Finset V) (n : ℕ) (law : AtLeast G U M n) (size : L.card < n)
    (ha : ∀ x ∈ U \ R, ¬ Hit G S x → ∀ y ∈ R, G.Adj x y →
      ((x ∈ L ∧ deg G U x = 3) ∨ x ∈ J) ∧
      ∀ z ∈ R, G.Adj x z → z = y)
    (hw : 12 * (S.card : ℤ) + bonus G U M + L.card + 3 * J.card ≤
      ∑ x ∈ R, Gain G U M x) : False := by
  classical
  let B := Boundary G U R
  let T := B.filter (Hit G S)
  let f := fun x => if x ∈ B ∧ x ∉ T ∧ x ∉ L ∧ deg G U x = 3 then (-1 : ℤ) else 0
  have ht : T ⊆ B := filter_subset ..
  apply b.pay hr hn S T ht (fun x hx hm =>
    (mem_union.mp hx).elim (fun h => hd x h hm) (fun h => (mem_filter.mp h).2)) f
  · intro C hb cb
    have nn : ∀ x ∈ C, f x ≤ 0 := by intro x _; unfold f; split <;> decide
    by_cases hs : Seven G C (M ∪ T)
    · have ex : ∃ x ∈ C, x ∈ B ∧ x ∉ T ∧ x ∉ L ∧ deg G U x = 3 := by
        have h : Seven G C M :=
          ⟨hs.1,fun x hx => ⟨fun h => (hs.2 x hx).1 (mem_union_left _ h),(hs.2 x hx).2⟩⟩
        obtain ⟨x,hx,y,hy,a⟩ := b.conn.attach hr hn hb cb.1
        have p := law C (hb.1.trans sdiff_subset) cb h
          ⟨x,(b.port_iff hr hb h hx).mpr ⟨y,memN.mpr ⟨hy,a⟩⟩⟩
        have nsub : ¬ Ports G U C ⊆ L := fun hh => (not_lt_of_ge p)
          (lt_of_le_of_lt (card_le_card hh) size)
        obtain ⟨z,hz,nz⟩ := not_subset.mp nsub
        have m := (mem_filter.mp hz).1
        exact ⟨z,m,mem_filter.mpr ⟨hb.1 m,(b.port_iff hr hb h m).mp hz⟩,
          fun h => (hs.2 z m).1 (mem_union_right _ h),nz,(mem_filter.mp hz).2⟩
      obtain ⟨x,hx,ex⟩ := ex
      rw [bonus,if_pos hs]
      have e : f x = -1 := if_pos ex
      have he := sum_erase_add C f hx
      have := sum_nonpos (s := C.erase x) (f := f) (fun y hy => nn y (mem_erase.mp hy).2)
      omega
    exact (sum_nonpos nn).trans (bonus_nonneg hs)
  have bound : ∀ x ∈ B, delta G U M R T x - f x ≤
      (if x ∈ L then (1 : ℤ) else 0) + (if x ∈ J then 3 else 0) := by
    intro x hx
    obtain ⟨hu,⟨y,hy⟩⟩ := mem_filter.mp hx
    by_cases m : x ∈ T
    · have e : delta G U M R T x = 4 - Gain G U M x := by simp [delta,Gain,wt,m]
      have g : 4 ≤ Gain G U M x := min_weight ..
      unfold f
      split_ifs <;> grind only
    have nh : ¬ Hit G S x := fun h => m (mem_filter.mpr ⟨hx,h⟩)
    obtain ⟨pos,h⟩ := ha x hu nh y (memN.mp hy).1 (memN.mp hy).2
    have e : N G R x = {y} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun m => h z (memN.mp m).1 (memN.mp m).2,fun e => e.symm ▸ hy⟩
    have t := (b.change hr T hu y e).2.2 m
    unfold f
    split_ifs <;> grind only
  have l := sum_le_sum bound
  rw [sum_sub_distrib,sum_add_distrib,sum_boole,← sum_filter (fun x => x ∈ J),sum_const,nsmul_eq_mul,
    filter_mem_eq_inter,filter_mem_eq_inter] at l
  have eq : ∑ x ∈ U \ R, f x = ∑ x ∈ B, f x :=
    (sum_subset (show B ⊆ U \ R from filter_subset ..) (by
      intro x _ hx; simp [f,hx])).symm
  rw [eq]
  have := card_le_card (show B ∩ L ⊆ L from inter_subset_right)
  have := card_le_card (show B ∩ J ⊆ J from inter_subset_right)
  unfold B at *
  omega

set_option maxHeartbeats 5000000 in
theorem Bad.blackGreen2 (bad : Bad G U M) {u a b c v d w : V}
    (path0 : A4 G U u a b c v) (path1 : A2 G U v d w)
    (necd : c ≠ d) : False := by
  have unique0 := bad.black_mark path0
  have diff : u ≠ w := by intro eq; subst w; exact bad.par24 path1 path0.rev
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,md,mw,avd,adw,_,dd,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kd := bad.kind md
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mv mw avd.symm adw (by grind only) dd
  have nod := bad.mark_far mv md avd (dv := dv)
  have euv : u ≠ v := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,c,v,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,md]
  have hd : ∀ z' ∈ ({u,a,b,c,v,d} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.one_end sub (by simp) _ hd d _ 1 (by decide)
  · intro z' hz' _ nh az' dz'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
    grind (splits := 64) only
  · have le : deg G (U \ {u,a,b,c,v,d}) d ≤ 1 := by
      apply card_le_one.mpr
      intro i' hi' j' hj'
      obtain ⟨u',a'⟩ := memN.mp hi'
      obtain ⟨w',c'⟩ := memN.mp hj'
      simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
      grind (splits := 64) only
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz' _ nh y' hy' ay
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.blackGreen5 (bad : Bad G U M) {u a b c v d e f g w : V}
    (path0 : A4 G U u a b c v) (path1 : A5 G U v d e f g w)
    (necd : c ≠ d) : False := by
  have unique0 := bad.black_mark path0
  have diff : u ≠ w := by intro eq; subst w; exact bad.par45 path0.rev path1
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,mg,mw,avd,ade,aef,afg,agw,_,dd,de,df,dg,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mv me avd.symm ade (by grind only) dd
  have nod := bad.mark_far mv md avd (dv := dv)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mg aef.symm afg (by grind only) df
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mw afg.symm agw (by grind only) dg
  have nog := bad.mark_far mw mg agw.symm (dv := dw)
  have indgf := bad.ind mg mf afg.symm
  have euv : u ≠ v := by grind only
  have euf : u ≠ f := by grind only
  have evf : v ≠ f := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,c,v,d,e,f,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,md,me,mf,mg]
  have hd : ∀ z' ∈ ({u,a,b,c,v,d,e,f,g} : Finset V), z' ∉ M → Hit G {u,v,f} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.one_end sub (by simp) _ hd g _ 1 (by decide)
  · intro z' hz' _ nh az' dz'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
    grind (splits := 64) only
  · have le : deg G (U \ {u,a,b,c,v,d,e,f,g}) g ≤ 1 := by
      apply card_le_one.mpr
      intro i' hi' j' hj'
      obtain ⟨u',a'⟩ := memN.mp hi'
      obtain ⟨w',c'⟩ := memN.mp hj'
      simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
      grind (splits := 64) only
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v,f} : Finset V).card = 3 := by simp [euv,euf,evf]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz' _ nh y' hy' ay
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missf : y' ≠ f := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only

theorem Bad.adj_exception (bad : Bad G U M) {u v w t a d : V}
    (mc : C ⊆ U) (cc : Conn G C) (he : Eight G C (M ∪ {t}))
    (_mu : u ∈ U) (_mv : v ∈ U) (_mw : w ∈ U)
    (dt : deg G U t = 3) (_dv : deg G U v = 3) (_dw : deg G U w = 3)
    (ut : G.Adj u t) (ua : G.Adj u a) (av : G.Adj a v) (ud : G.Adj u d) (dw' : G.Adj d w)
    (uv : u ≠ v) (uw : u ≠ w) (at' : a ≠ t) (dt' : d ≠ t)
    (mt : t ∈ C) (only : ∀ x ∈ C, deg G U x = 3 → x = t ∨ x = v ∨ x = w) : False := by
  apply bad.singleEight mc cc he mt dt (mem_singleton_self _)
  intro x hx n
  rcases bad.dual (mc hx) with h|h
  · exact h
  have nx : x ∉ M := by have := bad.kind (mc hx); grind only
  have xt : G.Adj x t := by
    rcases (he.2.2.1 x hx).2 with m|⟨z,m,a'⟩
    · simp [nx,n] at m
    obtain ⟨hz,mz⟩ := mem_inter.mp m
    rcases mem_union.mp mz with mz|mz
    · exact (bad.mark_far (mc hx) (mc hz) a' mz h).elim
    rwa [mem_singleton.mp mz] at a'
  rcases (only x hx h).resolve_left n with rfl|rfl
  · exact (bad.girth.quad ua av xt ut.symm uv at').elim
  · exact (bad.girth.quad ud dw' xt ut.symm uw dt').elim

set_option maxHeartbeats 5000000 in
theorem Bad.greenPair22 (bad : Bad G U M) {u a v d w : V}
    (path0 : A2 G U u a v) (path1 : A2 G U u d w)
    (nead : a ≠ d) : False := by
  have end_ne : v ≠ w := by
    intro e
    subst w
    have tri := @NoShortCycles.quad V G bad.girth
    unfold A2 at path0 path1
    have sym := @SimpleGraph.Adj.symm V G; grind only
  obtain ⟨mu,ma,mv,aua,aav,du,da,dv,nd0⟩ := path0
  obtain ⟨_,md,mw,aud,adw,_,dd,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kv := bad.kind mv
  have kd := bad.kind md
  have kw := bad.kind mw
  have ca := bad.dt ma mu mv aua.symm aav (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cd := bad.dt md mu mw aud.symm adw (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have euv : u ≠ v := by grind only
  have euw : u ≠ w := by grind only
  have ead : a ≠ d := by grind only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntd,ou⟩ := bad.third mu ma md aua aud ead du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  have vt : v ≠ t := by
    intro e'
    subst t
    exact bad.girth.tri aua aav aut.symm
  have wt' : w ≠ t := by
    intro e'
    subst t
    exact bad.girth.tri aud adw aut.symm
  have eat : a ≠ t := by grind (splits := 64) only
  have evt : v ≠ t := by grind (splits := 64) only
  have edt : d ≠ t := by grind (splits := 64) only
  have ewt : w ≠ t := by grind (splits := 64) only
  rcases bad.dual mt with dt|dt
  · obtain ⟨l,ml,al,nl⟩ := bad.next mt u
    have ot := bad.dist_two mt mu ml aut.symm al nl.symm dt
    have ct := nb_cases ot
    simp only [mem_insert,mem_singleton] at ct
    have nt : t ∉ M := fun m => bad.mark_far mu mt aut m du
    have at2 : G.Adj t u := aut.symm
    have lv : l ≠ v := by
      intro ee
      subst l
      have pp : A2 G U u t v := by unfold A2; have := al.ne; grind only
      exact bad.girth.quad aut al aav.symm aua.symm euv eat.symm
    have lw : l ≠ w := by
      intro ee
      subst l
      have pp : A2 G U u t w := by unfold A2; have := al.ne; grind only
      exact bad.girth.quad aut al adw.symm aud.symm euw edt.symm
    have sub : ({u,a,d,t} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,md,mt]
    have hd : ∀ z' ∈ ({u,a,d,t} : Finset V), z' ∉ M → Hit G {u} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact .inr ⟨u,by simp,aud.symm⟩
      · exact .inr ⟨u,by simp,aut.symm⟩
    apply bad.budget sub (by simp) _ hd {v,w} {l} 3 bad.ports3
    · have e := card_le_two (a := v) (b := w); omega
    · intro z' hz' nh y' hy' ay
      have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
      grind (splits := 100) only
    · simp only [card_singleton,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [evw])]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      grind (splits := 48) only
  have sub : ({u,a,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,md]
  have hd : ∀ z' ∈ ({u,a,d} : Finset V), z' ∉ M → Hit G {u} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit]
    grind (splits := 48) only
  have bd : Boundary G U {u,a,d} = {t,v,w} := by
    ext z
    rw [boundary_iff]
    constructor
    · rintro ⟨mz,y,hy,ay⟩
      simp only [mem_sdiff,mem_insert,mem_singleton] at mz hy ⊢
      grind only
    intro h
    simp only [mem_insert,mem_singleton] at h
    rcases h with ee|ee|ee <;> subst z
    · exact ⟨mem_sdiff.mpr ⟨mt,by simp only [mem_insert,mem_singleton]; grind only⟩,u,by simp,aut.symm⟩
    · exact ⟨mem_sdiff.mpr ⟨mv,by simp only [mem_insert,mem_singleton]; grind only⟩,a,by simp,aav.symm⟩
    · exact ⟨mem_sdiff.mpr ⟨mw,by simp only [mem_insert,mem_singleton]; grind only⟩,d,by simp,adw.symm⟩
  have ut := (mem_filter.mp (show t ∈ Boundary G U {u,a,d} by simp [bd])).1
  have lt : N G {u,a,d} t = {u} := by
    ext z
    simp only [memN,mem_insert,mem_singleton]
    grind only
  have cht := bad.change sub {t} ut _ lt
  simp only [mem_singleton] at cht
  have uv := (mem_filter.mp (show v ∈ Boundary G U {u,a,d} by simp [bd])).1
  have lv : N G {u,a,d} v = {a} := by
    ext z
    simp only [memN,mem_insert,mem_singleton]
    grind only
  have chv := bad.change sub {t} uv _ lv
  simp only [mem_singleton] at chv
  have uw := (mem_filter.mp (show w ∈ Boundary G U {u,a,d} by simp [bd])).1
  have lw : N G {u,a,d} w = {d} := by
    ext z
    simp only [memN,mem_insert,mem_singleton]
    grind only
  have chw := bad.change sub {t} uw _ lw
  simp only [mem_singleton] at chw
  apply bad.save sub (by simp) {u} {t} (by simp [bd]) (by
    intro z hz hm
    rcases mem_union.mp hz with m|m
    · exact hd z m hm
    rw [mem_singleton.mp m]
    exact .inr ⟨u,by simp,aut.symm⟩)
    (bad.avoid bad.ports3 sub (by simp) {v,w} (by simp [evw]) (by
      rw [bd]; simp only [mem_insert,mem_singleton]; grind only)) t ut (by simp) (k := 2)
  · rw [bd]; simp only [mem_insert,mem_singleton]; grind only
  · rw [bd,sum_insert (by simp [evt.symm,ewt.symm]),sum_insert (by simp [evw]),sum_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u} : Finset V).card = 1 := by simp
    rw [sz']
    grind (splits := 48) only
  · decide
  · intro B hb cb m he
    exfalso
    apply bad.adj_exception (hb.1.trans sdiff_subset) cb he mu mv mw dt dv dw aut aua aav aud adw
      euv euw eat edt m
    intro z hz dz
    by_cases h : z ∈ Boundary G U {u,a,d}
    · simpa only [bd,mem_insert,mem_singleton] using h
    unfold deg at dz
    rw [← offBoundary (hb.1 hz) h,← hb.nb hz,(he.2.2.1 z hz).1] at dz
    contradiction

set_option maxHeartbeats 5000000 in
theorem Bad.greenPair25 (bad : Bad G U M) {u a v d e f g w : V}
    (path0 : A2 G U u a v) (path1 : A5 G U u d e f g w)
    (nead : a ≠ d) : False := by
  have end_ne : v ≠ w := by
    intro e
    subst w
    exact bad.par25 path0 path1
  obtain ⟨mu,ma,mv,aua,aav,du,da,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,mg,mw,aud,ade,aef,afg,agw,_,dd,de,df,dg,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have kw := bad.kind mw
  have ca := bad.dt ma mu mv aua.symm aav (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mg aef.symm afg (by grind only) df
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mw afg.symm agw (by grind only) dg
  have nog := bad.mark_far mw mg agw.symm (dv := dw)
  have indgf := bad.ind mg mf afg.symm
  have euv : u ≠ v := by grind only
  have euf : u ≠ f := by grind only
  have ead : a ≠ d := by grind only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntd,ou⟩ := bad.third mu ma md aua aud ead du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  have vt : v ≠ t := by
    intro e'
    subst t
    exact bad.girth.tri aua aav aut.symm
  have wt' : w ≠ t := by
    intro e'
    subst t
    exact bad.par15 (by unfold A1; grind only) (by unfold A5; grind only : A5 G U u d e f g w)
  have eat : a ≠ t := by grind (splits := 64) only
  rcases bad.dual mt with dt|dt
  · obtain ⟨l,ml,al,nl⟩ := bad.next mt u
    have ot := bad.dist_two mt mu ml aut.symm al nl.symm dt
    have ct := nb_cases ot
    simp only [mem_insert,mem_singleton] at ct
    have nt : t ∉ M := fun m => bad.mark_far mu mt aut m du
    have at2 : G.Adj t u := aut.symm
    have lv : l ≠ v := by
      intro ee
      subst l
      have pp : A2 G U u t v := by unfold A2; have := al.ne; grind only
      exact bad.girth.quad aut al aav.symm aua.symm euv eat.symm
    have lw : l ≠ w := by
      intro ee
      subst l
      have pp : A2 G U u t w := by unfold A2; have := al.ne; grind only
      exact bad.par25 pp (by unfold A5; grind only : A5 G U u d e f g w)
    have sub : ({u,a,d,e,f,g,t} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,md,me,mf,mg,mt]
    have hd : ∀ z' ∈ ({u,a,d,e,f,g,t} : Finset V), z' ∉ M → Hit G {u,f} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact .inr ⟨u,by simp,aud.symm⟩
      · exact .inr ⟨f,by simp,aef⟩
      · exact .inl (by simp)
      · exact .inr ⟨f,by simp,afg.symm⟩
      · exact .inr ⟨u,by simp,aut.symm⟩
    apply bad.budget sub (by simp) _ hd {v,w} {l} 3 bad.ports3
    · have e := card_le_two (a := v) (b := w); omega
    · intro z' hz' nh y' hy' ay
      have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
      have missf : ¬ G.Adj z' f := fun a' => nh (.inr ⟨f,by simp,a'⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
      grind (splits := 100) only
    · simp only [card_singleton,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [evw])]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({u,f} : Finset V).card = 2 := by simp [euf]
      rw [sz']
      grind (splits := 48) only
  have sub : ({u,a,d,e,f,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,md,me,mf,mg]
  have hd : ∀ z' ∈ ({u,a,d,e,f,g} : Finset V), z' ∉ M → Hit G {u,f} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {v,w} ∅ 3 bad.ports3
  · have e := card_le_two (a := v) (b := w); omega
  · intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missf : ¬ G.Adj z' f := fun a' => nh (.inr ⟨f,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton,notMem_empty] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_empty,card_singleton,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [evw])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,f} : Finset V).card = 2 := by simp [euf]
    rw [sz']
    grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.greenPair55 (bad : Bad G U M) {u a b c h v d e f g w : V}
    (path0 : A5 G U u a b c h v) (path1 : A5 G U u d e f g w)
    (nead : a ≠ d) : False := by
  have end_ne : v ≠ w := by
    intro e
    subst w
    exact bad.par55 path0 path1 nead
  obtain ⟨mu,ma,mb,mc,mh,mv,aua,aab,abc,ach,ahv,du,da,db,dc,dh,dv,nd0⟩ := path0
  obtain ⟨_,md,me,mf,mg,mw,aud,ade,aef,afg,agw,_,dd,de,df,dg,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kd := bad.kind md
  have ke := bad.kind me
  have kf := bad.kind mf
  have kg := bad.kind mg
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mh abc.symm ach (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have ch := bad.dt mh mc mv ach.symm ahv (by grind only) dh
  have noh := bad.mark_far mv mh ahv.symm (dv := dv)
  have indhc := bad.ind mh mc ach.symm
  have cd := bad.dt md mu me aud.symm ade (by grind only) dd
  have nod := bad.mark_far mu md aud (dv := du)
  have ce := bad.dt me md mf ade.symm aef (by grind only) de
  have inded := bad.ind me md ade.symm
  have cf := bad.dt mf me mg aef.symm afg (by grind only) df
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mf mw afg.symm agw (by grind only) dg
  have nog := bad.mark_far mw mg agw.symm (dv := dw)
  have indgf := bad.ind mg mf afg.symm
  have euc : u ≠ c := by grind only
  have euf : u ≠ f := by grind only
  have ead : a ≠ d := by grind only
  have ecf : c ≠ f := by grind (splits := 48) only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntd,ou⟩ := bad.third mu ma md aua aud ead du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  have vt : v ≠ t := by
    intro e'
    subst t
    exact bad.par15 (by unfold A1; grind only) (by unfold A5; grind only : A5 G U u a b c h v)
  have wt' : w ≠ t := by
    intro e'
    subst t
    exact bad.par15 (by unfold A1; grind only) (by unfold A5; grind only : A5 G U u d e f g w)
  rcases bad.dual mt with dt|dt
  · obtain ⟨l,ml,al,nl⟩ := bad.next mt u
    have ot := bad.dist_two mt mu ml aut.symm al nl.symm dt
    have ct := nb_cases ot
    simp only [mem_insert,mem_singleton] at ct
    have nt : t ∉ M := fun m => bad.mark_far mu mt aut m du
    have at2 : G.Adj t u := aut.symm
    have lv : l ≠ v := by
      intro ee
      subst l
      have pp : A2 G U u t v := by unfold A2; have := al.ne; grind only
      exact bad.par25 pp (by unfold A5; grind only : A5 G U u a b c h v)
    have lw : l ≠ w := by
      intro ee
      subst l
      have pp : A2 G U u t w := by unfold A2; have := al.ne; grind only
      exact bad.par25 pp (by unfold A5; grind only : A5 G U u d e f g w)
    have sub : ({u,a,b,c,h,d,e,f,g,t} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mh,md,me,mf,mg,mt]
    have hd : ∀ z' ∈ ({u,a,b,c,h,d,e,f,g,t} : Finset V), z' ∉ M → Hit G {u,c,f} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact .inr ⟨c,by simp,abc⟩
      · exact .inl (by simp)
      · exact .inr ⟨c,by simp,ach.symm⟩
      · exact .inr ⟨u,by simp,aud.symm⟩
      · exact .inr ⟨f,by simp,aef⟩
      · exact .inl (by simp)
      · exact .inr ⟨f,by simp,afg.symm⟩
      · exact .inr ⟨u,by simp,aut.symm⟩
    apply bad.budget sub (by simp) _ hd {v,w} {l} 3 bad.ports3
    · have e := card_le_two (a := v) (b := w); omega
    · intro z' hz' nh y' hy' ay
      have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
      have missc : ¬ G.Adj z' c := fun a' => nh (.inr ⟨c,by simp,a'⟩)
      have missf : ¬ G.Adj z' f := fun a' => nh (.inr ⟨f,by simp,a'⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
      grind (splits := 100) only
    · simp only [card_singleton,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [evw])]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
      rw [sum_singleton]
      have sz' : ({u,c,f} : Finset V).card = 3 := by simp [euc,euf,ecf]
      rw [sz']
      grind (splits := 48) only
  have sub : ({u,a,b,c,h,d,e,f,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mh,md,me,mf,mg]
  have hd : ∀ z' ∈ ({u,a,b,c,h,d,e,f,g} : Finset V), z' ∉ M → Hit G {u,c,f} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {v,w} ∅ 3 bad.ports3
  · have e := card_le_two (a := v) (b := w); omega
  · intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missc : ¬ G.Adj z' c := fun a' => nh (.inr ⟨c,by simp,a'⟩)
    have missf : ¬ G.Adj z' f := fun a' => nh (.inr ⟨f,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton,notMem_empty] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_empty,card_singleton,card_insert_of_notMem (show v ∉ ({w} : Finset V) by simp [evw])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
    rw [sum_singleton]
    have sz' : ({u,c,f} : Finset V).card = 3 := by simp [euc,euf,ecf]
    rw [sz']
    grind (splits := 48) only

/-! ## Leaf estimates for smaller components -/

theorem Smaller.down (ih : Smaller G U) (s : F ⊆ U) : Smaller G F :=
  fun _ h => ih (lt_of_lt_of_le h s)

theorem Smaller.at_vertex (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M)
    (hx : x ∈ F) (r : ℤ)
    (grant : ∀ C, Closed G F C → Conn G C → x ∈ C → Bound G C M (W G C M - r)) :
    Bound G F M (W G F M - r) := by
  let f := fun y => wt M y (N G F y).card - if y = x then r else 0
  have he (B : Finset V) (h : Closed G F B) :
      ∑ y ∈ B, f y = W G B M - if x ∈ B then r else 0 := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq',h.weight]
  rw [← if_pos hx (t := r) (e := (0 : ℤ)),← he F ⟨Subset.rfl,fun _ _ _ h _ => h⟩]
  apply by_components
  intro C hc cc
  rw [he C hc]
  split
  next h => exact grant C hc cc h
  next =>
    exact (ih (lt_of_le_of_lt hc.1 s) M cc (v.closed hc)).weaken
      (sub_le_sub_left (bonus_nonneg (ns C hc cc)) _)

theorem Smaller.leaf_mark (ih : Smaller G F) (c : Conn G F) (v : Valid G F M)
    (hx : x ∈ F) (mx : x ∈ M) (dx : deg G F x ≤ 1)
    (h : ∀ y ∈ F, G.Adj y x → y ∉ M → 2 ≤ deg G F y) :
    Bound G F M (W G F M - 1) := by
  have hr := singleton_subset_iff.mpr hx
  have b := ih.trim c v hr (singleton_nonempty x) ∅
    (by simp [mx]) (fun _ _ => (card_le_card (filter_subset ..)).trans_eq (card_singleton x))
    (by
      intro y hy e
      obtain ⟨z,hz⟩ := e
      obtain ⟨m,a⟩ := memN.mp hz
      rw [mem_singleton.mp m] at a
      exact h _ (mem_sdiff.mp hy).1 a)
  apply b.weaken
  rw [sum_singleton,sum_singleton,card_empty,wt,if_pos mx]
  have := card_le_card (N_mono G (show F \ {x} ⊆ F from sdiff_subset) x)
  unfold deg at dx
  omega

theorem Smaller.all_marked (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (hx : x ∈ F) (mx : x ∈ M)
    (h : ∀ y ∈ F, y ∉ M → 2 ≤ deg G F y)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M) :
    Bound G F M (W G F M - 1) := by
  apply ih.at_vertex s v ns hx
  intro C hc cc m
  by_cases lo : ∀ y ∈ C, 2 ≤ deg G C y
  · have sp : Special G C M := ⟨lo,x,m,mx⟩
    apply (ih (lt_of_le_of_lt hc.1 s) M cc (v.closed hc)).weaken
    rw [bonus,if_neg (ns C hc cc),if_pos sp]
    split <;> omega
  push Not at lo
  obtain ⟨y,hy,dy⟩ := lo
  have min' : ∀ z ∈ C, z ∉ M → 2 ≤ deg G C z := by
    intro z hz mz
    unfold deg
    rw [hc.nb hz]
    exact h z (hc.1 hz) mz
  exact (ih.down (hc.1.trans s.1)).leaf_mark cc (v.closed hc) hy
    (by_contra fun n => (not_lt_of_ge (min' y hy n)) dy)
    (by omega) (fun z hz _ => min' z hz)

theorem peel
    (hx : x ∈ F) (mx : x ∉ M) (e : N G F x = {y}) (hy : y ∈ F)
    (r : ℤ)
    (rest : Bound G (F \ {x,y}) (M ∪ Boundary G F {x,y})
      (W G (F \ {x,y}) (M ∪ Boundary G F {x,y}) - r)) :
    Bound G F M (W G F M + 4 - Gain G F M y -
      (∑ z ∈ Boundary G F {x,y}, (Gain G F M z - 4)) - r) := by
  have sub := insert_subset hx (singleton_subset_iff.mpr hy)
  have a := (memN.mp (show y ∈ N G F x by simp [e])).2
  let R : Finset V := {x,y}
  let T := M ∪ Boundary G F R
  have dif : W G F M - W G (F \ R) T = 8 + Gain G F M y +
      ∑ z ∈ Boundary G F R, (Gain G F M z - 4) := by
    have h : ∀ z ∈ F \ R, wt T z (N G (F \ R) z).card - wt M z (N G F z).card =
        -(if z ∈ Boundary G F R then Gain G F M z - 4 else 0) := by
      intro z hz
      by_cases m : z ∈ Boundary G F R
      · have mt : z ∈ T := mem_union_right _ m
        simp only [wt,Gain,deg,if_pos m,if_pos mt]
        omega
      simp [offBoundary hz m,T,wt,m]
    rw [weight_delete G sub M T,sum_congr rfl h,sum_neg_distrib,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr (show Boundary G F R ⊆ F \ R from filter_subset ..)]
    have sum : ∀ f : V → ℤ, R.sum f = f x + f y := by intro f; simp [R,a.ne]
    rw [sum,e,card_singleton,show wt M x 1 = 8 by simp [wt,mx]]
    unfold Gain deg
    omega
  apply (liftBound {y} (R := R) (M := M) (by
    intro z hz _
    rcases mem_insert.mp hz with rfl|m
    · exact .inr ⟨y,by simp,a⟩
    exact .inl m) (by
    intro z hz m n
    obtain ⟨_,p,hp,ap⟩ := boundary_iff.mp ((mem_union.mp m).resolve_left n)
    rcases mem_insert.mp hp with h|h
    · subst p
      have h := memN.mpr ⟨(mem_sdiff.mp hz).1,ap.symm⟩
      rw [e] at h
      exact .inl h
    exact .inr ⟨p,h,ap⟩) rest).weaken
  rw [card_singleton]
  unfold T at dif
  unfold R at *
  omega

structure Leaf (G : SimpleGraph V) [DecidableRel G.Adj] (F M : Finset V) (x y : V) : Prop where
  conn : Conn G F
  valid : Valid G F M
  mem : x ∈ F
  bare : x ∉ M
  nb : N G F x = {y}
  low : ∀ v ∈ F, v ≠ x → 2 ≤ deg G F v

omit [DecidableEq V] in
theorem Leaf.edge (l : Leaf G F M x y) : y ∈ F ∧ G.Adj x y :=
  memN.mp (show y ∈ N G F x by rw [l.nb]; simp)

theorem Leaf.sub (l : Leaf G F M x y) : ({x,y} : Finset V) ⊆ F :=
  insert_subset l.mem (singleton_subset_iff.mpr l.edge.1)

theorem Leaf.side (l : Leaf G F M x y) :
    Boundary G F {x,y} = (N G F y).erase x := by
  ext z
  rw [boundary_iff,mem_erase,memN]
  constructor
  · rintro ⟨h,w,hw,a⟩
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    refine ⟨fun e => n (mem_insert.mpr (.inl e)),m,?_⟩
    rcases mem_insert.mp hw with e|e
    · subst w
      have i := memN.mpr ⟨m,a.symm⟩
      rw [l.nb] at i
      exact (n (mem_insert_of_mem i)).elim
    rw [← mem_singleton.mp e]
    exact a.symm
  rintro ⟨n,m,a⟩
  exact ⟨mem_sdiff.mpr ⟨m,by simp [n,a.ne.symm]⟩,y,by simp,a.symm⟩

theorem Leaf.card (l : Leaf G F M x y) :
    (Boundary G F {x,y}).card + 1 = deg G F y := by
  rw [l.side]
  exact card_erase_add_one (memN.mpr ⟨l.mem,l.edge.2.symm⟩)

theorem Leaf.pos (l : Leaf G F M x y) : (Boundary G F {x,y}).Nonempty := by
  have := l.low y l.edge.1 l.edge.2.ne.symm
  have := l.card
  exact card_pos.mp (by omega)

theorem Leaf.neighbor (l : Leaf G F M x y) (hz : z ∈ Boundary G F {x,y}) :
    z ∈ F ∧ G.Adj y z ∧ deg G (F \ {x,y}) z + 1 = deg G F z := by
  obtain ⟨m,_⟩ := mem_filter.mp hz
  obtain ⟨mz,nz⟩ := mem_sdiff.mp m
  rw [l.side] at hz
  have a := (memN.mp (mem_erase.mp hz).2).2
  have e : N G {x,y} z = {y} := by
    ext t
    simp only [memN,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,b⟩
      rcases h with e|e
      · subst t
        have hh := memN.mpr ⟨mz,b.symm⟩
        rw [l.nb] at hh
        exact (nz (mem_insert_of_mem hh)).elim
      exact e
    rintro rfl
    exact ⟨.inr rfl,a.symm⟩
  have d := degree_delete G l.sub z
  rw [e,card_singleton] at d
  exact ⟨mz,a,d⟩

theorem Leaf.no7 (l : Leaf G F M x y) (C : Finset V) (hc : Closed G (F \ {x,y}) C)
    (cc : Conn G C) : ¬ Seven G C (M ∪ Boundary G F {x,y}) := by
  obtain ⟨z,hz,w,hw,a⟩ := l.conn.attach l.sub ⟨x,mem_insert_self ..⟩ hc cc.1
  exact fun h => (h.2 z hz).1 (mem_union_right _ (boundary_iff.mpr ⟨hc.1 hz,w,hw,a⟩))

theorem Leaf.reg (l : Leaf G F M x y) :
    ∀ z ∈ F \ {x,y}, z ∉ Boundary G F {x,y} → 2 ≤ deg G (F \ {x,y}) z := by
  intro z hz m
  unfold deg
  rw [offBoundary hz m]
  exact l.low z (mem_sdiff.mp hz).1 (fun e => (mem_sdiff.mp hz).2 (mem_insert.mpr (.inl e)))

theorem Leaf.weight (_l : Leaf G F M x y) :
    ∀ z ∈ Boundary G F {x,y}, 0 ≤ Gain G F M z - 4 :=
  fun z _ => sub_nonneg.mpr (min_weight M z (deg G F z))

theorem Smaller.L1 (ih : Smaller G F) (l : Leaf G F M x y) :
    Bound G F M (W G F M - 1) := by
  obtain ⟨z,hz⟩ := l.pos
  have t := l.valid.add_marks l.sub (Subset.rfl : Boundary G F {x,y} ⊆ _)
  have rest := ih.all_marked (sdiff_ssubset l.sub ⟨x,mem_insert_self ..⟩) t
    (mem_filter.mp hz).1 (mem_union_right _ hz)
    (fun v hv m => l.reg v hv (fun h => m (mem_union_right _ h))) l.no7
  apply (peel l.mem l.bare l.nb l.edge.1 1 rest).weaken
  have a : 4 ≤ Gain G F M y := min_weight ..
  have := sum_nonneg l.weight
  omega

theorem Smaller.unique_mark (ih : Smaller G F) (c : Conn G F) (v : Valid G F M)
    (hx : x ∈ F) (mx : x ∈ M) (dx : deg G F x ≤ 1)
    (h : ∀ y ∈ F, y ≠ x → 2 ≤ deg G F y) : Bound G F M (W G F M - 2) := by
  have sub := singleton_subset_iff.mpr hx
  have pos := singleton_nonempty x
  by_cases g : ∃ y ∈ F, G.Adj y x ∧ y ∉ M ∧ deg G F y = 2
  · obtain ⟨y,hy,a,my,dy⟩ := g
    have n : N G F x = {y} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (memN.mpr ⟨hy,a.symm⟩)) (by rw [card_singleton]; exact dx)).symm
    have m := mem_sdiff.mpr ⟨hy,show y ∉ ({x} : Finset V) by simp [a.ne]⟩
    have ey : deg G (F \ {x}) y = 1 := by
      have e := degree_delete G sub y
      have hh : N G {x} y = {x} := by ext z; simp; grind only
      rw [hh,card_singleton] at e
      unfold deg at *
      omega
    have every : ∀ C, Closed G (F \ {x}) C → Conn G C → y ∈ C := by
      intro C hc cc
      obtain ⟨z,hz,t,ht,az⟩ := c.attach sub (by simp) hc cc.1
      rw [mem_singleton.mp ht] at az
      have h' := memN.mpr ⟨(mem_sdiff.mp (hc.1 hz)).1,az.symm⟩
      rw [n,mem_singleton] at h'
      exact h' ▸ hz
    have ns : ∀ C, Closed G (F \ {x}) C → Conn G C → ¬ Seven G C M := by
      intro C hc cc hs
      have d := (hs.2 y (every C hc cc)).2
      rw [hc.nb (every C hc cc)] at d
      unfold deg at ey
      omega
    have reg : ∀ z ∈ F \ {x}, z ≠ y → N G (F \ {x}) z = N G F z := by
      intro z hz ne
      apply offBoundary hz
      rintro hb
      obtain ⟨_,w,hw,b⟩ := boundary_iff.mp hb
      rw [mem_singleton.mp hw] at b
      have := memN.mpr ⟨(mem_sdiff.mp hz).1,b.symm⟩
      rw [n,mem_singleton] at this
      exact ne this
    have rest := ih.at_vertex (sdiff_ssubset sub pos) (v.restrict sdiff_subset) ns m 1
      (by
        intro C hc cc mc
        have e : (N G C y).card = 1 := by rw [hc.nb mc]; exact ey
        obtain ⟨z,ez⟩ := card_eq_one.mp e
        apply (ih.down (hc.1.trans sdiff_subset)).L1
          (x := y) (y := z) ⟨cc,(v.restrict sdiff_subset).closed hc,mc,my,ez,?_⟩
        intro u hu ne
        unfold deg
        rw [hc.nb hu,reg _ (hc.1 hu) ne]
        have i := mem_sdiff.mp (hc.1 hu)
        exact h u i.1 (by simpa using i.2))
    have e := weight_delete G sub M M
    rw [sum_singleton,wt,if_pos mx,sum_eq_single_of_mem y m
      (fun z hz ne => by rw [reg z hz ne,sub_self])] at e
    unfold deg at dy ey
    rw [dy,ey] at e
    simp [wt,my] at e
    apply (liftBound ∅ (M := M) (R := {x}) (by simp [mx])
      (fun _ _ h hn => (hn h).elim) rest).weaken
    rw [card_empty]
    omega
  have rest := ih.prune c v sub (by simp) (fun z => 2 * ((N G {x} z).card : ℤ)) (by
    intro z hz
    obtain ⟨mz,nz⟩ := mem_sdiff.mp hz
    have ez := degree_delete G sub z
    have low := h z mz (by simpa using nz)
    have high := v.sub z mz
    have l : (N G {x} z).card ≤ 1 := (card_le_card (filter_subset ..)).trans_eq (card_singleton x)
    have d : 0 < (N G {x} z).card → z ∉ M → deg G F z ≠ 2 := by
      intro p m e
      obtain ⟨w,hw⟩ := card_pos.mp p
      obtain ⟨i,a⟩ := memN.mp hw
      rw [mem_singleton.mp i] at a
      exact g ⟨z,mz,a,m,e⟩
    unfold deg at d low
    simp only [wt,← card_pos]
    split_ifs <;> grind only)
  rw [sum_singleton,wt,if_pos mx,← mul_sum,← Nat.cast_sum,cut_count,sum_singleton] at rest
  apply (liftBound ∅ (M := M) (R := {x}) (by simp [mx])
    (fun _ _ h hn => (hn h).elim) rest).weaken
  have := card_le_card (N_mono G (show F \ {x} ⊆ F from sdiff_subset) x)
  unfold deg at dx
  rw [card_empty]
  omega

theorem Smaller.combine_credit (_ih : Smaller G U) (_s : F ⊂ U) (_v : Valid G F M)
    (f : V → ℤ) (h : ∀ C, Closed G F C → Conn G C →
      Bound G C M (W G C M - ∑ x ∈ C, f x)) :
    Bound G F M (W G F M - ∑ x ∈ F, f x) := by
  unfold W
  rw [← sum_sub_distrib]
  apply by_components
  intro C hc cc
  rw [sum_sub_distrib,← hc.weight M]
  exact h C hc cc

theorem Smaller.double_low (ih : Smaller G F) (c : Conn G F) (v : Valid G F M)
    (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) (mx : x ∈ M) (my : y ∈ M)
    (dx : deg G F x ≤ 1) (dy : deg G F y ≤ 1)
    (h : ∀ w ∈ F, w ∉ M → 2 ≤ deg G F w)
    (sep : ∀ w ∈ F, G.Adj w x → G.Adj w y → False) :
    Bound G F M (W G F M - 2) := by
  have sub := insert_subset hx (singleton_subset_iff.mpr hy)
  have q := ih.trim c v sub ⟨x,mem_insert_self ..⟩ ∅ (by simp [mx,my]) (by
    intro w hw
    apply card_le_one.mpr
    intro i hi j hj
    have := sep w (mem_sdiff.mp hw).1
    simp only [memN,mem_insert,mem_singleton] at hi hj
    grind only) (fun z hz _ => h z (mem_sdiff.mp hz).1)
  apply q.weaken
  simp only [sum_insert (show x ∉ ({y} : Finset V) by simp [ne]),sum_singleton,
    wt,if_pos mx,if_pos my,card_empty]
  have := card_le_card (N_mono G (show F \ {x,y} ⊆ F from sdiff_subset) x)
  have := card_le_card (N_mono G (show F \ {x,y} ⊆ F from sdiff_subset) y)
  unfold deg at dx dy
  omega

theorem Smaller.two_low (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M)
    (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) (mx : x ∈ M) (my : y ∈ M)
    (dx : deg G F x ≤ 1) (dy : deg G F y ≤ 1)
    (h : ∀ w ∈ F, w ∉ M → 2 ≤ deg G F w)
    (sep : ∀ w ∈ F, G.Adj w x → G.Adj w y → False) :
    Bound G F M (W G F M - 2) := by
  let f := fun z => (if z = x then (1 : ℤ) else 0) + (if z = y then 1 else 0)
  have he : ∑ z ∈ F, f z = 2 := by simp [f,sum_add_distrib,hx,hy]
  rw [← he]
  apply ih.combine_credit s v
  intro C hc cc
  unfold f
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  have low : ∀ w ∈ C, w ∉ M → 2 ≤ deg G C w := by
    intro w hw m
    unfold deg
    rw [hc.nb hw]
    exact h w (hc.1 hw) m
  have sub := ih.down (hc.1.trans s.1)
  have ax : x ∈ C → deg G C x ≤ 1 := fun m =>
    (card_le_card (N_mono G hc.1 _)).trans dx
  have ay : y ∈ C → deg G C y ≤ 1 := fun m =>
    (card_le_card (N_mono G hc.1 _)).trans dy
  by_cases a : x ∈ C <;> by_cases d : y ∈ C
  · simp only [if_pos a,if_pos d]
    exact sub.double_low cc (v.closed hc) a d ne mx my (ax a) (ay d) low
      (fun w m => sep w (hc.1 m))
  · simp only [if_pos a,if_neg d,add_zero]
    exact sub.leaf_mark cc (v.closed hc) a mx (ax a) (fun w m _ => low w m)
  · simp only [if_neg a,if_pos d,zero_add]
    exact sub.leaf_mark cc (v.closed hc) d my (ay d) (fun w m _ => low w m)
  simp only [if_neg a,if_neg d,add_zero,sub_zero]
  exact (ih (lt_of_le_of_lt hc.1 s) _ cc (v.closed hc)).weaken
    (sub_le_self _ (bonus_nonneg (ns C hc cc)))

theorem Smaller.reserve (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M)
    (h : ∀ w ∈ F, deg G F w < 2 → w ∈ M)
    (sep : ∀ x ∈ F, deg G F x < 2 → ∀ y ∈ F, deg G F y < 2 → x ≠ y →
      ∀ w ∈ F, G.Adj w x → G.Adj w y → False)
    (bonus' : (∀ w ∈ F, 2 ≤ deg G F w) →
      Bound G F M (W G F M - 2)) :
    Bound G F M (W G F M - 2) := by
  by_cases reg : ∀ w ∈ F, 2 ≤ deg G F w
  · exact bonus' reg
  push Not at reg
  obtain ⟨x,hx,dx⟩ := reg
  by_cases e : ∃ y ∈ F, deg G F y < 2 ∧ x ≠ y
  · obtain ⟨y,hy,dy,ne⟩ := e
    exact ih.two_low s v ns hx hy ne (h x hx dx) (h y hy dy) (by omega) (by omega)
      (fun w hw mw => le_of_not_gt fun d => mw (h w hw d)) (sep x hx dx y hy dy ne)
  apply ih.at_vertex s v ns hx
  intro C hc cc m
  apply (ih.down (hc.1.trans s.1)).unique_mark cc (v.closed hc) m (h x hx dx)
  · unfold deg
    rw [hc.nb m]
    exact Nat.le_of_lt_succ dx
  intro y hy ny
  unfold deg
  rw [hc.nb hy]
  exact le_of_not_gt fun d => e ⟨y,hc.1 hy,d,ny.symm⟩

theorem Smaller.shared (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M)
    (g : NoShortCycles G) (hz : z ∉ F)
    (hx : x ∈ F) (hy : y ∈ F) (ne : x ≠ y) (mx : x ∈ M) (my : y ∈ M)
    (a : G.Adj z x) (d : G.Adj z y) (reg : ∀ w ∈ F, 2 ≤ deg G F w) :
    Bound G F M (W G F M - 2) := by
  let f := fun w => (if w = x then (1 : ℤ) else 0) + (if w = y then 1 else 0)
  have he : ∑ w ∈ F, f w = 2 := by simp [f,sum_add_distrib,hx,hy]
  rw [← he]
  apply ih.combine s v
  intro B hb cb
  unfold f
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  by_cases e : x ∈ B ∨ y ∈ B
  · have hs : Special G B M := by
      refine ⟨?_,e.elim (fun h => ⟨x,h,mx⟩) (fun h => ⟨y,h,my⟩)⟩
      intro w hw
      rw [hb.nb hw]
      exact reg _ (hb.1 hw)
    have no : Eight G B M → x ∈ B → y ∈ B → False :=
      fun i j k => ne (i.separate g (mem_inter.mpr ⟨j,mx⟩) (mem_inter.mpr ⟨k,my⟩)
        (fun h => hz (hb.1 h)) a d)
    rw [bonus,if_neg (ns B hb cb),if_pos hs]
    split_ifs <;> first | decide | exact (no ‹_› ‹_› ‹_›).elim
  rw [if_neg (not_or.mp e).1,if_neg (not_or.mp e).2,add_zero]
  exact bonus_nonneg (ns B hb cb)

theorem Smaller.few (ih : Smaller G U) (s : F ⊂ U) (v : Valid G F M)
    (ns : ∀ C, Closed G F C → Conn G C → ¬ Seven G C M)
    (hx : x ∈ F) (mx : x ∈ M) (reg : ∀ w ∈ F, 2 ≤ deg G F w)
    (cnt : (F ∩ M).card ≤ 2) : Bound G F M (W G F M - 2) := by
  apply ih.at_vertex s v ns hx
  intro C hc cc m
  have spec : Special G C M := by
    refine ⟨?_,x,m,mx⟩
    intro y hy
    rw [hc.nb hy]
    exact reg y (hc.1 hy)
  have no : ¬ Eight G C M := by
    intro e
    have le := (card_le_card (show C ∩ M ⊆ F ∩ M from fun _ h => mem_inter.mpr ⟨hc.1 (mem_inter.mp h).1,(mem_inter.mp h).2⟩)).trans cnt
    rw [e.2.1] at le
    omega
  rw [show (2 : ℤ) = bonus G C M by
    rw [bonus,if_neg (ns C hc cc),if_pos spec,if_neg no]]
  exact ih (lt_of_le_of_lt hc.1 s) M cc (v.closed hc)

theorem Smaller.peel_two (ih : Smaller G F) (g : NoShortCycles G) (l : Leaf G F M x y)
    (case' : deg G F y = 3 ∨ (y ∈ M ∧ (F ∩ M).card ≤ 2)) :
    Bound G F M (W G F M - 2 - ∑ z ∈ Boundary G F {x,y}, (Gain G F M z - 4)) := by
  let B := Boundary G F {x,y}
  let H := F \ {x,y}
  have s : H ⊂ F := sdiff_ssubset l.sub ⟨x,mem_insert_self ..⟩
  have val : Valid G H (M ∪ B) := l.valid.add_marks l.sub Subset.rfl
  have sub : B ⊆ H := filter_subset ..
  have low : ∀ v ∈ H, deg G H v < 2 → v ∈ B :=
    fun v m h => by_contra fun n => (not_lt_of_ge (l.reg v m n)) h
  have rest : Bound G H (M ∪ B) (W G H (M ∪ B) - 2) := by
    apply ih.reserve s val l.no7 (fun v m h => mem_union_right _ (low v m h))
    · intro i mi di j mj dj ne w mw a d
      have hi := (l.neighbor (low i mi di)).2.1
      have hj := (l.neighbor (low j mj dj)).2.1
      exact g.quad hi a.symm d hj.symm
        (fun e => (mem_sdiff.mp mw).2 (by simp [e])) ne
    intro reg
    obtain ⟨i,mi⟩ := l.pos
    by_cases d : deg G F y = 3
    · have count : B.card = 2 := by have := l.card; unfold B; omega
      obtain ⟨j,mj,ne⟩ := exists_mem_ne (show 1 < B.card by omega) i
      exact ih.shared s val l.no7 g (show y ∉ H by simp [H]) (sub mi) (sub mj) ne.symm
        (mem_union_right _ mi) (mem_union_right _ mj) (l.neighbor mi).2.1 (l.neighbor mj).2.1 reg
    obtain ⟨my,ct⟩ := case'.resolve_left d
    have dy := l.valid.mark y l.edge.1 my
    have cb : B.card ≤ 1 := by have := l.card; unfold B; unfold deg at *; omega
    apply ih.few s val l.no7 (sub mi) (mem_union_right _ mi) reg
    have su : H ∩ (M ∪ B) ⊆ (F ∩ M).erase y ∪ B := by
      intro z hz
      obtain ⟨m,h⟩ := mem_inter.mp hz
      obtain ⟨mz,nz⟩ := mem_sdiff.mp m
      rcases mem_union.mp h with m|m
      · exact mem_union_left _ (mem_erase.mpr
          ⟨fun e => nz (by simp [e]),mem_inter.mpr ⟨mz,m⟩⟩)
      exact mem_union_right _ m
    have e := card_erase_add_one (mem_inter.mpr ⟨l.edge.1,my⟩)
    have := (card_le_card su).trans (card_union_le ..)
    omega
  apply (peel l.mem l.bare l.nb l.edge.1 2 rest).weaken
  have a : 4 ≤ Gain G F M y := min_weight ..
  omega

theorem Smaller.L2 (ih : Smaller G F) (g : NoShortCycles G) (l : Leaf G F M x y)
    (hm : (F ∩ M).card ≤ 2) : Bound G F M (W G F M - 2) := by
  have nn := sum_nonneg l.weight
  by_cases h : deg G F y = 3 ∨ y ∈ M
  · exact (ih.peel_two g l (h.imp_right fun m => ⟨m,hm⟩)).weaken (by omega)
  have dy : deg G F y = 2 := by
    have := l.low _ l.edge.1 l.edge.2.ne.symm
    have e : deg G F y ≤ 3 := l.valid.sub y l.edge.1
    have := (not_or.mp h).1
    omega
  have w : Gain G F M y = 5 := by unfold Gain; rw [dy]; simp [wt,(not_or.mp h).2]
  obtain ⟨z,hz⟩ := l.pos
  have rest := ih.all_marked (sdiff_ssubset l.sub ⟨x,mem_insert_self ..⟩)
    (l.valid.add_marks l.sub (Subset.rfl : Boundary G F {x,y} ⊆ _))
    (mem_filter.mp hz).1 (mem_union_right _ hz)
    (fun v hv m => l.reg v hv (fun h => m (mem_union_right _ h))) l.no7
  apply (peel l.mem l.bare l.nb l.edge.1 1 rest).weaken
  omega

theorem Smaller.L3 (ih : Smaller G F) (g : NoShortCycles G) (l : Leaf G F M x y)
    (dy : deg G F y = 3) (hz : z ∈ F) (mz : z ∉ M) (a : G.Adj y z)
    (dz : deg G F z = 2) : Bound G F M (W G F M - 3) := by
  have ne : z ≠ x := by
    intro e
    subst z
    unfold deg at dz
    rw [l.nb,card_singleton] at dz
    omega
  have m : z ∈ Boundary G F {x,y} := by
    rw [l.side]
    exact mem_erase.mpr ⟨ne,memN.mpr ⟨hz,a⟩⟩
  have h := single_le_sum l.weight m
  have w : Gain G F M z = 5 := by unfold Gain; rw [dz]; simp [wt,mz]
  apply (ih.peel_two g l (.inl dy)).weaken
  omega

theorem Smaller.T2 (ih : Smaller G F) (g : NoShortCycles G) (c : Conn G F) (v : Valid G F M)
    (un : ∀ i ∈ F, i ∉ M) {u w : V} (hx : x ∈ F) (hu : u ∈ F) (ne : x ≠ u)
    (e : N G F x = {y}) (a : N G F u = {w}) (dy : deg G F y = 3) (dw : deg G F w = 3)
    (yw : y ≠ w) (low : ∀ i ∈ F, i ≠ x → i ≠ u → 2 ≤ deg G F i) :
    Bound G F M (W G F M - 2) := by
  have dx : deg G F x = 1 := by simp [deg,e]
  have du : deg G F u = 1 := by simp [deg,a]
  have hy := memN.mp (show y ∈ N G F x by simp [e])
  have hw := memN.mp (show w ∈ N G F u by simp [a])
  let H := F \ {x,y}
  let B := Boundary G F {x,y}
  have hr := insert_subset hx (singleton_subset_iff.mpr hy.1)
  have s : H ⊂ F := sdiff_ssubset hr ⟨x,mem_insert_self ..⟩
  have val : Valid G H (M ∪ B) := v.add_marks hr Subset.rfl
  have sub : B ⊆ H := filter_subset ..
  have mu : u ∈ H := by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only
  have mw : w ∈ H := by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only
  have au : N G H u = {w} := eq_of_subset_of_card_le
    ((N_mono G s.1 u).trans_eq a) (card_le_card (singleton_subset_iff.mpr (memN.mpr ⟨mw,hw.2⟩)))
  have nu : u ∉ B := by
    intro m
    have p := card_pos.mpr (mem_filter.mp m).2
    have h := degree_delete G hr u
    change (N G H u).card + _ = _ at h
    simp only [au,a,card_singleton] at h
    omega
  have nb : ∀ z ∈ B, G.Adj y z ∧ deg G H z + 1 = deg G F z := by
    intro z m
    have h := sub m
    have nn : N G {x,y} z = {y} := by
      have i : ∀ t ∈ N G {x,y} z, t = y := by
        intro t mt
        obtain ⟨ht,az⟩ := memN.mp mt
        rcases mem_insert.mp ht with eq|eq
        · subst t
          have hz := memN.mpr ⟨s.1 h,az.symm⟩
          rw [e] at hz
          exact ((mem_sdiff.mp h).2 (mem_insert_of_mem hz)).elim
        exact mem_singleton.mp eq
      obtain ⟨t,mt⟩ := (mem_filter.mp m).2
      have := i t mt
      subst t
      ext p
      rw [mem_singleton]
      exact ⟨i p,fun he => he.symm ▸ mt⟩
    have a' := (memN.mp (show y ∈ N G {x,y} z by simp [nn])).2.symm
    have t := degree_delete G hr z
    rw [nn,card_singleton] at t
    exact ⟨a',t⟩
  have reg : ∀ i ∈ H, i ≠ u → i ∉ B → 2 ≤ deg G H i := by
    intro i hi n m
    unfold deg H
    rw [offBoundary hi m]
    exact low i (s.1 hi) (fun e => (mem_sdiff.mp hi).2 (mem_insert.mpr (.inl e))) n
  have ns : ∀ C, Closed G H C → Conn G C → ¬ Seven G C (M ∪ B) := by
    intro C hc cc hs
    obtain ⟨z,hz,t,ht,az⟩ := c.attach hr ⟨x,mem_insert_self ..⟩ hc cc.1
    exact (hs.2 z hz).1 (mem_union_right _ (boundary_iff.mpr ⟨hc.1 hz,t,ht,az⟩))
  have nonneg : ∀ z ∈ B, 0 ≤ Gain G F M z - 4 := fun _ _ => sub_nonneg.mpr (min_weight ..)
  have gy : Gain G F M y = 4 := by unfold Gain; rw [dy]; simp [wt]
  by_cases h : ∃ z ∈ B, deg G F z = 2
  · obtain ⟨z,mz,dz⟩ := h
    have gw : Gain G F M z = 5 := by unfold Gain; rw [dz]; simp [wt,un z (s.1 (sub mz))]
    have d := (nb z mz).2
    have rest := ih.at_vertex s val ns (sub mz) 1 (by
      intro C hc cc mc
      apply (ih.down (hc.1.trans s.1)).leaf_mark cc (val.closed hc) mc (mem_union_right _ mz)
      · unfold deg
        rw [hc.nb mc]
        unfold deg at d dz
        omega
      intro i hi az nm
      have n : i ≠ u := by
        rintro rfl
        have hh := memN.mpr ⟨sub mz,az⟩
        rw [au,mem_singleton] at hh
        grind only
      unfold deg
      rw [hc.nb hi]
      exact reg _ (hc.1 hi) n (fun h => nm (mem_union_right _ h)))
    have := single_le_sum nonneg mz
    apply (peel hx (un x hx) e hy.1 1 rest).weaken
    unfold B at *
    omega
  have sm : (H ∩ (M ∪ B)).card ≤ 2 := by
    have sb : H ∩ (M ∪ B) ⊆ B := fun _ hm =>
      (mem_union.mp (mem_inter.mp hm).2).resolve_left (un _ (s.1 (mem_inter.mp hm).1))
    have sb' : B ⊆ (N G F y).erase x := by
      intro z mz
      exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (sub mz)).2 (mem_insert.mpr (.inl e)),
        memN.mpr ⟨s.1 (sub mz),(nb z mz).1⟩⟩
    have := card_le_card (sb.trans sb')
    have := card_erase_add_one (memN.mpr ⟨hx,hy.2.symm⟩)
    unfold deg at dy
    omega
  have rest := ih.at_vertex s val ns mu 2 (by
    intro C hc cc mc
    have nn : u ∉ M ∪ B := fun h => (mem_union.mp h).elim (un u hu) nu
    apply (ih.down (hc.1.trans s.1)).L2 g
      (x := u) (y := w) ⟨cc,val.closed hc,mc,nn,(hc.nb mc).trans au,?_⟩
    · exact (card_le_card (show C ∩ (M ∪ B) ⊆ H ∩ (M ∪ B) from
        fun _ h => mem_inter.mpr ⟨hc.1 (mem_inter.mp h).1,(mem_inter.mp h).2⟩)).trans sm
    intro i hi n
    unfold deg
    rw [hc.nb hi]
    by_cases m : i ∈ B
    · have d := (nb i m).2
      have min' := low i (s.1 (hc.1 hi))
        (fun e => (mem_sdiff.mp (hc.1 hi)).2 (mem_insert.mpr (.inl e))) n
      have n2 : deg G F i ≠ 2 := fun q => h ⟨i,m,q⟩
      unfold deg at *
      omega
    exact reg i (hc.1 hi) n m)
  have := sum_nonneg nonneg
  apply (peel hx (un x hx) e hy.1 2 rest).weaken
  unfold B at *
  omega

noncomputable def Covered (G : SimpleGraph V) [DecidableRel G.Adj] (U S R : Finset V) :=
  open scoped Classical in (Boundary G U R).filter (Hit G S)

theorem cov_iff : x ∈ Covered G U S R ↔ x ∈ Boundary G U R ∧ Hit G S x := by
  classical
  exact mem_filter

/-! ## Reductions with a marked boundary

The vertices in Covered already have a neighbor in the chosen set.
Only uncovered vertices can increase the weight. The tight case needs
two units of credit from the remaining marked components. -/

theorem Bad.win (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (L : Finset V) (hp : (Covered G U S R).Nonempty)
    (ha : ∀ x ∈ Boundary G U R, ¬ Hit G S x →
      x ∈ L ∧ deg G U x = 3 ∧ (N G R x).card = 1)
    (ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ Covered G U S R))
    (hw : 12 * (S.card : ℤ) + bonus G U M + L.card ≤ (∑ x ∈ R, Gain G U M x) + 2)
    (more : (∀ x ∈ Covered G U S R, Gain G U M x = 4) →
      (∀ x ∈ L, x ∈ Boundary G U R ∧ ¬ Hit G S x) →
      12 * (S.card : ℤ) + bonus G U M + L.card = (∑ x ∈ R, Gain G U M x) + 2 →
      Bound G (U \ R) (M ∪ Covered G U S R) (W G (U \ R) (M ∪ Covered G U S R) - 2)) :
    False := by
  let T := Covered G U S R
  let B := Boundary G U R
  let H := U \ R
  have ht : T ⊆ B := fun _ h => (cov_iff.mp h).1
  have sub : B ⊆ H := filter_subset ..
  have sm : H ⊂ U := sdiff_ssubset hr hn
  have val := b.valid.add_marks hr ht
  have low : ∀ x ∈ H, x ∉ M ∪ T → 2 ≤ deg G H x := by
    intro x hx m
    by_cases h : x ∈ B
    · obtain ⟨_,d,l⟩ := ha x h (fun a => m (mem_union_right _ (cov_iff.mpr ⟨h,a⟩)))
      have := degree_delete G hr x
      unfold H deg at *
      omega
    unfold deg H
    rw [offBoundary hx h]
    exact b.low (mem_sdiff.mp hx).1
  obtain ⟨x,hx⟩ := hp
  have one := b.ih.all_marked sm val (sub (ht hx)) (mem_union_right _ hx) low ns
  have step (k : ℤ) (rest : Bound G H (M ∪ T) (W G H (M ∪ T) - k)) :
      W G U M - W G H (M ∪ T) + k < 12 * (S.card : ℤ) + bonus G U M := by
    by_contra! h
    apply b.fail
    apply (liftBound S hd (fun y _ m n =>
      (cov_iff.mp ((mem_union.mp m).resolve_left n)).2) rest).weaken
    omega
  have deltaEq : W G U M - W G H (M ∪ T) =
      (∑ v ∈ R, Gain G U M v) - (∑ v ∈ B, delta G U M R T v) := by
    have eq : ∑ v ∈ B, delta G U M R T v = ∑ v ∈ H, delta G U M R T v := by
      apply sum_subset sub
      intro v hv m
      have n : v ∉ T := fun h => m (ht h)
      simp [delta,Gain,deg,offBoundary hv m,wt,n]
    rw [eq]
    exact weight_delete G hr M _
  have su : B \ T ⊆ L := by
    intro v hv
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    exact (ha _ m (fun h => n (cov_iff.mpr ⟨m,h⟩))).1
  have eq : (∑ v ∈ B, delta G U M R T v) =
      ((B \ T).card : ℤ) - ∑ v ∈ T, (Gain G U M v - 4) := by
    have a : ∀ v ∈ B \ T, delta G U M R T v = 1 := by
      intro v hv
      obtain ⟨m,n⟩ := mem_sdiff.mp hv
      obtain ⟨_,d,l⟩ := ha _ m (fun h => n (cov_iff.mpr ⟨m,h⟩))
      obtain ⟨y,e⟩ := card_eq_one.mp l
      exact ((b.change hr T (sub m) y e).2.2 n).1 d
    have c : ∀ v ∈ T, delta G U M R T v = -(Gain G U M v - 4) := by
      intro v hv
      have w : Gain G H (M ∪ T) v = 4 := by simp [Gain,wt,hv]
      unfold delta
      rw [w]
      omega
    rw [← sum_sdiff ht,sum_congr rfl a,sum_congr rfl c,sum_neg_distrib,sum_const,
      nsmul_eq_mul,mul_one,sub_eq_add_neg]
  have nn : ∀ v ∈ T, 0 ≤ Gain G U M v - 4 := fun _ _ => sub_nonneg.mpr (min_weight ..)
  have := sum_nonneg nn
  have := card_le_card su
  have first := step 1 one
  have e : B \ T = L := eq_of_subset_of_card_le su (by omega)
  have rest := more (by
    intro v hv
    have := single_le_sum nn hv
    have := nn _ hv
    omega) (by
      intro v hv
      rw [← e] at hv
      obtain ⟨m,n⟩ := mem_sdiff.mp hv
      exact ⟨m,fun h => n (cov_iff.mpr ⟨m,h⟩)⟩) (by omega)
  have := step 2 rest
  omega

theorem Bad.reserve_cov (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V)
    (ha : ∀ x ∈ Boundary G U R, ¬ Hit G S x → deg G U x = 3 ∧ (N G R x).card = 1)
    (ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ Covered G U S R))
    (h : ∀ x ∈ Covered G U S R, Gain G U M x = 4)
    (hm : ∀ x ∈ Covered G U S R, x ∉ M)
    (sep : ∀ x ∈ Covered G U S R, 2 ≤ (N G R x).card →
      ∀ y ∈ Covered G U S R, 2 ≤ (N G R y).card → x ≠ y →
      ∀ w ∈ U \ R, G.Adj w x → G.Adj w y → False)
    (finish : (∀ x ∈ U \ R, 2 ≤ deg G (U \ R) x) →
      Bound G (U \ R) (M ∪ Covered G U S R) (W G (U \ R) (M ∪ Covered G U S R) - 2)) :
    Bound G (U \ R) (M ∪ Covered G U S R) (W G (U \ R) (M ∪ Covered G U S R) - 2) := by
  have ht : Covered G U S R ⊆ Boundary G U R := fun _ m => (cov_iff.mp m).1
  have low : ∀ x ∈ U \ R, deg G (U \ R) x < 2 →
      x ∈ Covered G U S R ∧ 2 ≤ (N G R x).card := by
    intro x hx dx
    have hb : x ∈ Boundary G U R := by
      by_contra n
      unfold deg at dx
      rw [offBoundary hx n] at dx
      exact (not_lt_of_ge (b.low (mem_sdiff.mp hx).1)) dx
    have e := degree_delete G hr x
    have mx : x ∈ Covered G U S R := by
      apply cov_iff.mpr
      refine ⟨hb,?_⟩
      by_contra n
      obtain ⟨d,l⟩ := ha x hb n
      unfold deg at *
      omega
    have g := b.kind (mem_sdiff.mp hx).1
    have w := h x mx
    have m := hm x mx
    unfold deg at *
    exact ⟨mx,by grind only⟩
  exact b.ih.reserve (sdiff_ssubset hr hn) (b.valid.add_marks hr ht) ns
    (fun x hx dx => mem_union_right _ (low _ hx dx).1)
    (fun x hx dx y hy dy => sep _ (low _ hx dx).1 (low _ hx dx).2
      _ (low _ hy dy).1 (low _ hy dy).2) finish

theorem Bad.win_pair (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (L : Finset V)
    (ha : ∀ x ∈ U \ R, ¬ Hit G S x → ∀ y ∈ R, G.Adj x y →
      (x ∈ L ∧ deg G U x = 3) ∧ ∀ z ∈ R, G.Adj x z → z = y)
    (ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ Covered G U S R))
    (hw : 12 * (S.card : ℤ) + bonus G U M + L.card ≤ (∑ x ∈ R, Gain G U M x) + 2)
    (hm : ∀ x ∈ Boundary G U R, x ∉ M)
    (hx : x ∈ U \ R) (hy : y ∈ U \ R) (hz : z ∈ R) (ms : z ∈ S)
    (ne : x ≠ y) (a : G.Adj z x) (d : G.Adj z y)
    (p : V) (hp : p ∈ R)
    (sep : (∀ x ∈ L, x ∈ Boundary G U R ∧ ¬ Hit G S x) →
      ∀ w ∈ U \ R, ∀ i ∈ R, ∀ j ∈ R, G.Adj w i → G.Adj w j → i ≠ j → G.Adj w p) :
    False := by
  have m : ∀ w ∈ U \ R, G.Adj z w → w ∈ Covered G U S R :=
    fun w h e => cov_iff.mpr ⟨boundary_iff.mpr ⟨h,z,hz,e.symm⟩,.inr ⟨z,ms,e.symm⟩⟩
  have mx := m x hx a
  have my := m y hy d
  have hb : ∀ w ∈ Boundary G U R, ¬ Hit G S w →
      w ∈ L ∧ deg G U w = 3 ∧ (N G R w).card = 1 := by
    intro w h n
    obtain ⟨u,i,hi,ai⟩ := boundary_iff.mp h
    obtain ⟨⟨m,r⟩,e⟩ := ha w u n i hi ai
    exact ⟨m,r,card_eq_one.mpr ⟨i,by
      ext j; rw [memN,mem_singleton]
      exact ⟨fun h => e _ h.1 h.2,fun he => he.symm ▸ And.intro hi ai⟩⟩⟩
  apply b.win hr hn S hd L ⟨x,mx⟩ hb ns hw
  intro h l _
  apply b.reserve_cov hr hn S (fun i m n => (hb i m n).2) ns h
    (fun w h => hm w (cov_iff.mp h).1)
  · have many : ∀ w ∈ Covered G U S R, 2 ≤ (N G R w).card → G.Adj w p := by
      intro w mw c
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (N G R w).card by omega)
      obtain ⟨j,hj,n⟩ := exists_mem_ne c i
      exact sep l w (mem_filter.mp (cov_iff.mp mw).1).1 i (memN.mp hi).1 j
        (memN.mp hj).1 (memN.mp hi).2 (memN.mp hj).2 n.symm
    intro i mi ci j mj cj ij w mw ai aj
    exact b.girth.quad (many i mi ci).symm ai.symm aj (many j mj cj)
      (fun e => (mem_sdiff.mp mw).2 (e ▸ hp)) ij
  intro reg
  exact b.ih.shared (sdiff_ssubset hr hn)
    (b.valid.add_marks hr (fun _ h => (cov_iff.mp h).1)) ns b.girth
    (fun h => (mem_sdiff.mp h).2 hz) hx hy ne (mem_union_right _ mx)
    (mem_union_right _ my) a d reg

theorem Bad.outside (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S L : Finset V) (n : ℕ) (law : AtLeast G U M n) (size : L.card < n)
    (ha : ∀ x ∈ U \ R, ¬ Hit G S x → ∀ y ∈ R, G.Adj x y → x ∈ L)
    (B : Finset V) (hb : Closed G (U \ R) B) (cb : Conn G B) :
    ¬ Seven G B (M ∪ Covered G U S R) := by
  apply b.avoid law hr hn L size _ B hb cb
  intro x hx m _
  obtain ⟨h,y,hy,a⟩ := boundary_iff.mp hx
  exact ha x h (fun h => m (cov_iff.mpr ⟨hx,h⟩)) y hy a

/-! ## Edges incident with long black and long green paths -/

set_option maxHeartbeats 5000000 in
theorem Bad.blackRed (bad : Bad G U M) {u a b c v r q w : V}
    (path0 : A4 G U u a b c v) (path1 : A3 G U v r q w)
    (necr : c ≠ r) : False := by
  have unique0 := bad.black_mark path0
  have uw : u ≠ w := by intro he; subst w; exact bad.par34 path1 path0.rev
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mr,mq,mw,avr,arq,aqw,_,dr,dq,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kr := bad.kind mr
  have kq := bad.kind mq
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cr := bad.dt mr mv mq avr.symm arq (by grind only) dr
  have nor := bad.mark_far mv mr avr (dv := dv)
  have indrq := bad.ind mr mq arq
  have cq := bad.dt mq mr mw arq.symm aqw (by grind only) dq
  have noq := bad.mark_far mw mq aqw.symm (dv := dw)
  have eua : u ≠ a := by grind only
  have eub : u ≠ b := by grind only
  have euc : u ≠ c := by grind only
  have euv : u ≠ v := by grind only
  have eur : u ≠ r := by grind only
  have euq : u ≠ q := by grind only
  have euw : u ≠ w := by grind only
  have eab : a ≠ b := by grind only
  have eac : a ≠ c := by grind only
  have eav : a ≠ v := by grind only
  have ear : a ≠ r := by grind only
  have eaq : a ≠ q := by grind only
  have eaw : a ≠ w := by grind only
  have ebc : b ≠ c := by grind only
  have ebv : b ≠ v := by grind only
  have ebr : b ≠ r := by grind only
  have ebq : b ≠ q := by grind only
  have ebw : b ≠ w := by grind only
  have ecv : c ≠ v := by grind only
  have ecr : c ≠ r := by grind only
  have ecq : c ≠ q := by grind only
  have ecw : c ≠ w := by grind only
  have evr : v ≠ r := by grind only
  have evq : v ≠ q := by grind only
  have evw : v ≠ w := by grind only
  have erq : r ≠ q := by grind only
  have erw : r ≠ w := by grind only
  have eqw : q ≠ w := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,c,v,w,r,q} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw,mr,mq]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w,r,q} : Finset V), z' ∉ M → Hit G {u,v,w} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have all : ∀ z' ∈ Boundary G U {u,a,b,c,v,w,r,q}, z' ∉ M ∧ Hit G {u,v,w} z' := by
    intro z' hz'
    obtain ⟨mz,y,hy,ay⟩ := boundary_iff.mp hz'
    simp only [mem_sdiff,mem_insert,mem_singleton] at mz hy
    refine ⟨by grind only,.inr ⟨y,?_,ay⟩⟩
    simp only [mem_insert,mem_singleton]
    grind (splits := 64) only
  have ns := bad.outside sub (by simp) {u,v,w} ∅ 3 bad.ports3 (by simp)
    (fun i mi nh j mj aj =>
      (nh (all i (boundary_iff.mpr ⟨mi,j,mj,aj⟩)).2).elim)
  have wt' : 12 * (({u,v,w} : Finset V).card : ℤ) + bonus G U M + ((∅ : Finset V).card : ℤ)
      ≤ (∑ z' ∈ ({u,a,b,c,v,w,r,q} : Finset V), Gain G U M z') + 2 := by
    rw [card_empty]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v,w} : Finset V).card = 3 := by simp [euv,euw,evw]
    rw [sz']
    grind (splits := 48) only
  let R := ({u,a,b,c,v,w,r,q} : Finset V)
  let T := Covered G U {u,v,w} R
  have sep : ∀ z' ∈ U \ R, ∀ i ∈ R, ∀ j ∈ R, G.Adj z' i → G.Adj z' j → i ≠ j → G.Adj z' u := by
    intro z' hz' i hi j hj ai aj n
    have no : G.Adj z' v → G.Adj z' w → False :=
      fun a' d' => bad.girth.pent a' avr arq aqw d'.symm
    simp only [R,mem_insert,mem_singleton,mem_sdiff] at hz' hi hj
    grind (splits := 64) only
  have nv : ¬ G.Adj u v := fun a' => bad.girth.pent aua aab abc acv a'.symm
  have ext : ∀ i ∈ U, G.Adj u i → i ≠ a → i ≠ w → i ∈ U \ R := by
    intro i mi ai na nw
    have := ai.ne
    simp only [R,mem_insert,mem_singleton,mem_sdiff]
    grind (splits := 64) only
  by_cases ad : G.Adj u w
  swap
  · obtain ⟨i,mi,j,mj,ni,nj,ij,ai,aj,_⟩ := bad.fork mu ma aua du
    have ui := ext i mi ai ni (by grind only)
    have uj := ext j mj aj nj (by grind only)
    exact bad.win_pair sub (by simp) _ hd ∅ (fun z' hz' nh y hy ay =>
      (nh (all z' (boundary_iff.mpr ⟨hz',y,hy,ay⟩)).2).elim) ns wt'
      (fun z' hz' => (all _ hz').1) ui uj (by simp [R] : u ∈ R) (by simp) ij ai aj u
      (by simp) (fun _ => sep)
  obtain ⟨i,mi,ai,ni,ni',oi⟩ := bad.third mu ma mw aua ad eaw du
  obtain ⟨j,mj,aj,nj,nj',oj⟩ := bad.third mw mq mu aqw.symm ad.symm euq.symm dw
  obtain ⟨l,ml,al,nl,nl',ol⟩ := bad.third mv mc mr acv.symm avr ecr dv
  have ci := nb_cases oi
  have cj := nb_cases oj
  have cl := nb_cases ol
  simp only [mem_insert,mem_singleton] at ci cj cl
  have out := ext i mi ai ni ni'
  have hit : ∀ x ∈ Boundary G U R, x = i ∨ x = j ∨ x = l := by
    intro x hx
    obtain ⟨m,y,hy,a'⟩ := boundary_iff.mp hx
    simp only [R,mem_sdiff,mem_insert,mem_singleton] at m hy
    grind (splits := 64) only
  have side : T ⊆ Boundary G U R := fun _ m => (cov_iff.mp m).1
  have at_i : i ∈ T := cov_iff.mpr
    ⟨boundary_iff.mpr ⟨out,u,by simp [R],ai.symm⟩,.inr ⟨u,by simp,ai.symm⟩⟩
  apply bad.win sub (by simp) _ hd ∅ ⟨i,at_i⟩ (fun x h nh => (nh (all x h).2).elim) ns wt'
  intro hw _ _
  apply bad.reserve_cov sub (by simp) {u,v,w} (fun x h nh => (nh (all x h).2).elim)
    ns hw (fun x h => (all x (side h)).1)
  · have many : ∀ x ∈ T, 2 ≤ (N G R x).card → G.Adj x u := by
      intro x hx h2
      obtain ⟨p,mp⟩ := card_pos.mp (show 0 < (N G R x).card by omega)
      obtain ⟨t,mt,ne⟩ := exists_mem_ne h2 p
      exact sep _ (mem_filter.mp (side hx)).1 _ (memN.mp mp).1 _ (memN.mp mt).1
        (memN.mp mp).2 (memN.mp mt).2 ne.symm
    intro x hx dx y hy dy ne z hz a' d'
    exact bad.girth.quad (many x hx dx).symm a'.symm d' (many y hy dy)
      (fun e => (mem_sdiff.mp hz).2 (by rw [← e]; simp)) ne
  intro reg
  have hv := bad.valid.add_marks sub side
  apply bad.ih.at_vertex (sdiff_ssubset sub (by simp)) hv ns out
  intro C hc cc m
  have spec : Special G C (M ∪ T) := by
    refine ⟨?_,i,m,mem_union_right _ at_i⟩
    intro z hz
    rw [hc.nb hz]
    exact reg z (hc.1 hz)
  by_cases he : Eight G C (M ∪ T)
  swap
  · have bd := bad.ih (lt_of_le_of_lt hc.1 (sdiff_ssubset sub (by simp))) _ cc (hv.closed hc)
    unfold Estimate at bd
    rw [bonus,if_neg (ns _ hc cc),if_pos spec,if_neg he] at bd
    exact bd
  exfalso
  let D := C ∩ (M ∪ T)
  have subD : D ⊆ {i,j,l} := by
    intro z hz
    obtain ⟨h,h'⟩ := mem_inter.mp hz
    have n : z ∉ M := fun a' => (mem_sdiff.mp (hc.1 h)).2
      (by rw [unique0.2 _ (mem_sdiff.mp (hc.1 h)).1 a']; simp)
    simp only [mem_insert,mem_singleton]
    exact hit z (side ((mem_union.mp h').resolve_left n))
  have cardD : D.card = 3 := he.2.1
  have eqD : D = {i,j,l} := eq_of_subset_of_card_le subD
    ((card_insert_le ..).trans ((Nat.add_le_add_right card_le_two 1).trans_eq cardD.symm))
  have inC : ∀ z ∈ Boundary G U R, z ∈ C := by
    intro z hz
    have mz : z ∈ D := by rw [eqD,mem_insert,mem_insert,mem_singleton]; exact hit z hz
    exact (mem_inter.mp mz).1
  apply bad.absorb sub (by simp) hc (insert b (insert r D))
  · intro z hz nh
    rcases mem_union.mp hz with hz|hz
    · simp only [mem_insert,mem_singleton] at hz
      rcases hz with e|e|e|e|e|e|e|e <;> subst z
      · exact .inr ⟨i,by simp [eqD],ai⟩
      · exact .inr ⟨b,by simp,aab⟩
      · exact .inl (by simp)
      · exact .inr ⟨b,by simp,abc.symm⟩
      · exact .inr ⟨l,by simp [eqD],al⟩
      · exact .inr ⟨j,by simp [eqD],aj⟩
      · exact .inl (by simp)
      · exact .inr ⟨r,by simp,arq.symm⟩
    exact (he.2.2.1 _ hz).2.mono ((subset_insert ..).trans (subset_insert ..))
  · intro z hz y hy a'
    obtain ⟨mz,nz⟩ := mem_sdiff.mp hz
    exact (nz (mem_union_right _ (inC _ (boundary_iff.mpr
      ⟨mem_sdiff.mpr ⟨mz,fun h => nz (mem_union_left _ h)⟩,y,hy,a'⟩)))).elim
  have low : 32 ≤ ∑ z ∈ C, Gain G U M z := by
    have h := sum_le_sum (s := C) (fun z _ => min_weight M z (deg G U z))
    rw [sum_const,he.1] at h
    exact h
  have := card_insert_le b (insert r D)
  have := card_insert_le r D
  have h : 32 ≤ ∑ z ∈ R, Gain G U M z := by
    have h := sum_le_sum (s := R) (fun z _ => min_weight M z (deg G U z))
    have cr : R.card = 8 := by simp [R,eua,eub,euc,euv,euw,eur,euq,eab,eac,eav,eaw,ear,eaq,ebc,ebv,ebw,ebr,ebq,ecv,ecw,ecr,ecq,evw,evr,evq,erw.symm,eqw.symm,erq]
    rw [sum_const,cr] at h
    exact h
  unfold R at h
  omega

set_option maxHeartbeats 5000000 in
theorem Bad.redLong (bad : Bad G U M) {u r s v a b c d w : V}
    (path0 : A3 G U u r s v) (path1 : A5 G U v a b c d w)
    (nesa : s ≠ a) : False := by
  have uw : u ≠ w := by intro e; subst w; exact bad.par35 path0 path1.rev
  obtain ⟨mu,mr,ms,mv,aur,ars,asv,du,dr,ds,dv,nd0⟩ := path0
  obtain ⟨_,ma,mb,mc,md,mw,ava,aab,abc,acd,adw,_,da,db,dc,dd,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kr := bad.kind mr
  have ks := bad.kind ms
  have kv := bad.kind mv
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have cr := bad.dt mr mu ms aur.symm ars (by grind only) dr
  have nor := bad.mark_far mu mr aur (dv := du)
  have cs := bad.dt ms mr mv ars.symm asv (by grind only) ds
  have nos := bad.mark_far mv ms asv.symm (dv := dv)
  have indsr := bad.ind ms mr ars.symm
  have ca := bad.dt ma mv mb ava.symm aab (by grind only) da
  have noa := bad.mark_far mv ma ava (dv := dv)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have eus : u ≠ s := by grind only
  have euv : u ≠ v := by grind only
  have euc : u ≠ c := by grind only
  have erv : r ≠ v := by grind only
  have evc : v ≠ c := by grind only
  have lim := bad.limit
  obtain ⟨x,mx,y,my,nxr,nyr,nxy,aux,auy,ou⟩ := bad.fork mu mr aur du
  have cu := nb3 ou
  have nv : ¬ G.Adj u v := fun a => bad.girth.quad aur ars asv a.symm eus erv
  have no : ∀ p, G.Adj p u → G.Adj p v → False :=
    fun p m n => bad.girth.pent m aur ars asv n.symm
  have nx := aux.ne
  have ny := auy.ne
  have sub : ({u,r,s,v,a,b,c,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mr,ms,mv,ma,mb,mc,md]
  have hd : ∀ z' ∈ ({u,r,s,v,a,b,c,d} : Finset V), z' ∉ M → Hit G {u,v,c} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,r,s,v,a,b,c,d}, ¬ Hit G {u,v,c} z' → ∀ y' ∈ ({u,r,s,v,a,b,c,d} : Finset V), G.Adj z' y' →
      (z' ∈ ({w} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,r,s,v,a,b,c,d} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have missc : ¬ G.Adj z' c := fun a' => nh (.inr ⟨c,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {u,v,c} {w} 3 bad.ports3 (by simp)
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {w} aa ns _ _ (x := x) (y := y) (z := u)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) u (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({w} : Finset V), ¬ Hit G {u,v,c} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({w} : Finset V), ∀ t' ∈ ({u,v,c} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · simp only [card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v,c} : Finset V).card = 3 := by simp [euv,euc,evc]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    intro m'
    have far : ∀ p ∈ U, deg G U p = 3 → ¬ G.Adj z' p :=
      fun p mp dp ap => bad.mark_far mp mz'.1 ap.symm m' dp
    grind (splits := 80) only

set_option maxHeartbeats 1000000 in
theorem Bad.side4 (b : Bad G U M) {u a i c v : V}
    (p : A4 G U u a i c v) (mx : x ∈ U) (ax : G.Adj u x) (ne : a ≠ x) :
    deg G U x = 3 := by
  rcases b.classify (by unfold A4 at p; grind only : u ∈ U) mx
      (by unfold A4 at p; grind only) ax with
    h|⟨y,h⟩|⟨y,z,h⟩|⟨y,z,w,h⟩|⟨y,z,w,t,h⟩
  · unfold A1 at h; grind only
  · exact (b.blackGreen2 p.rev h ne).elim
  · exact (b.blackRed p.rev h ne).elim
  · have q := b.black_mark p
    have r := b.black_mark h
    unfold A4 at p h
    have sym := @SimpleGraph.Adj.symm V G
    have nb := nb_cases (b.dist_two (x := i) (y := a) (z := c)
      (by grind only) (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) (by grind only))
    have other := nb_cases (b.dist_two (x := a) (y := u) (z := i)
      (by grind only) (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) (by grind only))
    have tr := @NoShortCycles.tri V G b.girth
    have quad := @NoShortCycles.quad V G b.girth
    simp only [mem_insert,mem_singleton] at nb other
    grind (splits := 64) only
  · exact (b.blackGreen5 p.rev h ne).elim
set_option maxHeartbeats 1000000 in
theorem Bad.side5 (b : Bad G U M) {u a i c d v : V}
    (p : A5 G U u a i c d v) (mx : x ∈ U) (ax : G.Adj u x) (ne : a ≠ x) :
    deg G U x = 3 := by
  rcases b.classify (by unfold A5 at p; grind only : u ∈ U) mx
      (by unfold A5 at p; grind only) ax with
    h|⟨y,h⟩|⟨y,z,h⟩|⟨y,z,w,h⟩|⟨y,z,w,t,h⟩
  · unfold A1 at h; grind only
  · exact (b.greenPair25 h p ne.symm).elim
  · exact (b.redLong h.rev p ne.symm).elim
  · exact (b.blackGreen5 h.rev p ne.symm).elim
  · exact (b.greenPair55 p h ne).elim
set_option maxHeartbeats 1000000 in
theorem Bad.side2 (b : Bad G U M) {u a v : V}
    (p : A2 G U u a v) (mx : x ∈ U) (ax : G.Adj u x) (ne : a ≠ x) :
    deg G U x = 3 ∨ ∃ y z, A3 G U u x y z := by
  rcases b.classify (by unfold A2 at p; grind only : u ∈ U) mx
      (by unfold A2 at p; grind only) ax with
    h|⟨y,h⟩|⟨y,z,h⟩|⟨y,z,w,h⟩|⟨y,z,w,t,h⟩
  · left; unfold A1 at h; grind only
  · exact (b.greenPair22 p h ne).elim
  · exact .inr ⟨y,z,h⟩
  · exact (b.blackGreen2 h.rev p ne.symm).elim
  · exact (b.greenPair25 p h ne).elim

theorem Bad.win_one (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ i ∈ R, i ∉ M → Hit G S i)
    (L : Finset V) (hp : (Covered G U S R).Nonempty)
    (ha : ∀ i ∈ U \ R, ¬ Hit G S i → ∀ j ∈ R, G.Adj i j →
      (i ∈ L ∧ deg G U i = 3) ∧ ∀ z ∈ R, G.Adj i z → z = j)
    (size : L.card < 3)
    (hw : 12 * (S.card : ℤ) + bonus G U M + L.card ≤ (∑ i ∈ R, Gain G U M i) + 1) :
    False := by
  have ns := b.outside hr hn S L 3 b.ports3 size
    (fun i hi nh j hj aj => (ha i hi nh j hj aj).1.1)
  apply b.win hr hn S hd L hp _ ns (by omega) (by intros; omega)
  intro i hi nh
  obtain ⟨m,j,mj,aj⟩ := boundary_iff.mp hi
  obtain ⟨⟨ml,d⟩,e⟩ := ha i m nh j mj aj
  refine ⟨ml,d,card_eq_one.mpr ⟨j,?_⟩⟩
  ext k
  rw [memN,mem_singleton]
  exact ⟨fun h => e _ h.1 h.2,fun he => he.symm ▸ And.intro mj aj⟩

set_option maxHeartbeats 5000000 in
theorem Bad.greenMark (bad : Bad G U M) {u a b c d v : V}
    (path0 : A5 G U u a b c d v)
    (hp0 : c ∈ M) : False := by
  have pu {z : V} := bad.side5 (x := z) path0
  have pv {z : V} := bad.side5 (x := z) path0.rev
  obtain ⟨mu,ma,mb,mc,md,mv,aua,aab,abc,acd,adv,du,da,db,dc,dd,dv,nd0⟩ := path0
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have kv := bad.kind mv
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc mv acd.symm adv (by grind only) dd
  have nod := bad.mark_far mv md adv.symm (dv := dv)
  have inddc := bad.ind md mc acd.symm
  have eav : a ≠ v := by grind only
  have lim := bad.limit
  obtain ⟨i,mi,j,mj,nia,nja,nij,aui,auj,ou⟩ := bad.fork mu ma aua du
  have cu := nb3 ou
  obtain ⟨l,ml,t,mt,nld,ntd,nlt,avl,avt,ov⟩ := bad.fork mv md adv.symm dv
  have cv := nb3 ov
  have uv : ¬ G.Adj u v := fun a' => bad.par15 (by unfold A1; grind only)
    (by unfold A5; grind only : A5 G U u a b c d v)
  have di := pu mi aui nia.symm
  have dj := pu mj auj nja.symm
  have dl := pv ml avl nld.symm
  have nl := avl.ne
  have eij := nij
  have sub : ({u,a,b,c,d,v} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,md,mv]
  have hd : ∀ z' ∈ ({u,a,b,c,d,v} : Finset V), z' ∉ M → Hit G {a,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have good : l ∈ Covered G U {a,v} {u,a,b,c,d,v} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,v,by simp,by grind only⟩,.inr ⟨v,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_one sub (by simp) _ hd {i,j} ⟨l,good⟩ _ (by simp [eij])
  · rw [card_insert_of_notMem (show i ∉ ({j} : Finset V) by simp [eij]),card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({a,v} : Finset V).card = 2 := by simp [eav]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz' nh y' hy' ay
    have missa : ¬ G.Adj z' a := fun a' => nh (.inr ⟨a,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
    grind (splits := 80) only

set_option maxHeartbeats 5000000 in
theorem Bad.triangle (bad : Bad G U M) {u a b c v w : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U w v)
    (neaw : a ≠ w) (necw : c ≠ w) : False := by
  have unique0 := bad.black_mark path0
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,_,awv,_,_,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have euv : u ≠ v := by grind only
  have eaw : a ≠ w := by grind only
  have ebw : b ≠ w := by grind only
  have ecw : c ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨x,mx,aux,nxa,nxw,ou⟩ := bad.third mu ma mw aua auw eaw du
  have cu := nb3 ou
  have kx := bad.kind mx
  have nux := aux.ne
  obtain ⟨e,me,ave,nec,new,ov⟩ := bad.third mv mc mw acv.symm awv.symm ecw dv
  have cv := nb3 ov
  have ke := bad.kind me
  have nve := ave.ne
  obtain ⟨t,mt,awt,ntu,ntv,ow⟩ := bad.third mw mu mv auw.symm awv euv dw
  have cw := nb3 ow
  have kt := bad.kind mt
  have nwt := awt.ne
  have dx := pu mx aux nxa.symm
  have de := pv me ave nec.symm
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have n : x ≠ e := by
    rintro rfl
    exact bad.girth.quad auw awv ave aux.symm euv nxw.symm
  have ex : u ≠ e := by grind only
  have ev : v ≠ x := by grind only
  have nuv : ¬ G.Adj u v := fun h => bad.girth.tri auw awv h.symm
  have nux := aux.ne
  have nve := ave.ne
  rcases bad.dual mt with dt|dt
  swap
  · have hh := dt
    have sub : ({u,a,b,c,v,w} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw]
    have hd : ∀ z' ∈ ({u,a,b,c,v,w} : Finset V), z' ∉ M → Hit G {u,v} z' := by
      intro z' hz' hm'
      simp only [mem_insert,mem_singleton] at hz'
      rcases hz' with eq|eq|eq|eq|eq|eq <;> subst z'
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,aua.symm⟩
      · exact (hm' (by grind only)).elim
      · exact .inr ⟨v,by simp,acv⟩
      · exact .inl (by simp)
      · exact .inr ⟨u,by simp,auw.symm⟩
    have good : x ∈ Covered G U {u,v} {u,a,b,c,v,w} := by
      apply cov_iff.mpr
      refine ⟨boundary_iff.mpr ⟨?_,u,by simp,by grind only⟩,.inr ⟨u,by simp,by grind only⟩⟩
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind (splits := 64) only
    apply bad.win_one sub (by simp) _ hd {t} ⟨x,good⟩ _ (by simp)
    · rw [card_singleton]
      repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
      rw [sum_singleton]
      have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
      rw [sz']
      grind (splits := 48) only
    · intro z' hz' nh y' hy' ay
      have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
      have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
      simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
      grind (splits := 80) only
  obtain ⟨z,mz,az,nz⟩ := bad.next mt w
  have ct := bad.dt mt mw mz awt.symm az nz.symm dt
  have nt : t ∉ M := fun h => bad.mark_far mw mt awt h dw
  have xz : x ≠ z := by
    intro e'
    subst z
    exact bad.girth.quad auw awt az aux.symm ntu.symm nxw.symm
  have ez : e ≠ z := by
    intro e'
    subst z
    exact bad.girth.quad awv.symm awt az ave.symm ntv.symm new.symm
  have exe := n
  have sub : ({u,a,b,c,v,w,t} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw,mt]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w,t} : Finset V), z' ∉ M → Hit G {w,b} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {x,e} {z} 3 bad.ports3
  · have e := card_le_two (a := x) (b := e); omega
  · intro z' hz' nh y' hy' ay
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    have missb : ¬ G.Adj z' b := fun a' => nh (.inr ⟨b,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_singleton,card_insert_of_notMem (show x ∉ ({e} : Finset V) by simp [exe])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({w,b} : Finset V).card = 2 := by simp [ebw.symm]
    rw [sz']
    grind (splits := 48) only

/-! ## Excluding long black paths -/

theorem Bad.full (b : Bad G U M) {n : ℕ} (law : AtLeast G U M n)
    (hr : R ⊆ U) (hn : R.Nonempty) (S L : Finset V) (size : L.card ≤ n)
    (ha : ∀ x ∈ U \ R, ¬ Hit G S x → ∀ y ∈ R, G.Adj x y → x ∈ L)
    (B : Finset V) (hb : Closed G (U \ R) B) (cb : Conn G B)
    (hs : Seven G B (M ∪ Covered G U S R)) : Ports G U B = L := by
  have h : Seven G B M :=
    ⟨hs.1,fun x hx => ⟨fun h => (hs.2 x hx).1 (mem_union_left _ h),(hs.2 x hx).2⟩⟩
  obtain ⟨x,hx,y,hy,a⟩ := b.conn.attach hr hn hb cb.1
  have p := law B (hb.1.trans sdiff_subset) cb h
    ⟨x,(b.port_iff hr hb h hx).mpr ⟨y,memN.mpr ⟨hy,a⟩⟩⟩
  apply eq_of_subset_of_card_le _ (size.trans p)
  intro z hz
  have m := (mem_filter.mp hz).1
  obtain ⟨i,hi⟩ := (b.port_iff hr hb h m).mp hz
  have e := memN.mp hi
  exact ha z (hb.1 m) (fun hit => (hs.2 z m).1 (mem_union_right _
    (cov_iff.mpr ⟨boundary_iff.mpr ⟨hb.1 m,i,e⟩,hit⟩))) i e.1 e.2

theorem Bad.win_few (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    (S : Finset V) (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (L : Finset V) (hp : (Covered G U S R).Nonempty)
    (ha : ∀ i ∈ U \ R, ¬ Hit G S i → ∀ j ∈ R, G.Adj i j →
      (i ∈ L ∧ deg G U i = 3) ∧ ∀ z ∈ R, G.Adj i z → z = j)
    (ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B (M ∪ Covered G U S R))
    (hw : 12 * (S.card : ℤ) + bonus G U M + L.card ≤ (∑ x ∈ R, Gain G U M x) + 2)
    (un : ∀ i ∈ U \ R, i ∉ M)
    (few : (∀ i ∈ L, i ∈ Boundary G U R ∧ ¬ Hit G S i) →
      (Covered G U S R).card ≤ 1) : False := by
  have hb : ∀ w ∈ Boundary G U R, ¬ Hit G S w →
      w ∈ L ∧ deg G U w = 3 ∧ (N G R w).card = 1 := by
    intro w h n
    obtain ⟨u,i,hi,ai⟩ := boundary_iff.mp h
    obtain ⟨⟨m,r⟩,e⟩ := ha w u n i hi ai
    exact ⟨m,r,card_eq_one.mpr ⟨i,by
      ext j; rw [memN,mem_singleton]
      exact ⟨fun h => e _ h.1 h.2,fun he => he.symm ▸ And.intro hi ai⟩⟩⟩
  apply b.win hr hn S hd L hp hb ns hw
  intro h l _
  have small := few l
  have sub : Covered G U S R ⊆ Boundary G U R := fun _ h => (cov_iff.mp h).1
  apply b.reserve_cov hr hn S (fun i m n => (hb i m n).2) ns h
    (fun w h => un w (mem_filter.mp (sub h)).1)
  · intro i mi _ j mj _ ne
    exact (ne (card_le_one.mp small i mi j mj)).elim
  intro reg
  obtain ⟨w,m⟩ := hp
  apply b.ih.few (sdiff_ssubset hr hn) (b.valid.add_marks hr sub) ns
    (mem_filter.mp (sub m)).1 (mem_union_right _ m) reg
  apply le_trans _ (show (Covered G U S R).card ≤ 2 by omega)
  apply card_le_card
  intro i mi
  obtain ⟨a,d⟩ := mem_inter.mp mi
  exact (mem_union.mp d).resolve_left (un i a)

theorem Bad.no_cross (b : Bad G U M) {u a i c v : V} (p : A4 G U u a i c v)
    (m : x ∈ U) (h : G.Adj u x) (d : G.Adj v x) : False := by
  have e := b.side4 (x := x) p
  apply b.triangle p (w := x)
  all_goals
    unfold A4 at p
    try unfold A1
    have := h.ne
    have := d.ne
    have := d.symm
    have := h.symm
    have := @SimpleGraph.Adj.ne V G
    have := @NoShortCycles.quad V G b.girth
    grind only

set_option maxHeartbeats 5000000 in
theorem Bad.allShort (bad : Bad G U M) {u a b c v w f h : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U w f) (path3 : A1 G U w h)
    (neuf : u ≠ f) (neuh : u ≠ h) (nefh : f ≠ h) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mf,awf,_,df,nd2⟩ := path2
  obtain ⟨_,mh,awh,_,dh,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kf := bad.kind mf
  have kh := bad.kind mh
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have euv : u ≠ v := by grind only
  have euf : u ≠ f := by grind only
  have euh : u ≠ h := by grind only
  have eaw : a ≠ w := by grind only
  have efh : f ≠ h := by grind only
  have lim := bad.limit
  obtain ⟨x,mx,aux,nxa,nxw,ou⟩ := bad.third mu ma mw aua auw eaw du
  have cu := nb3 ou
  have kx := bad.kind mx
  have nux := aux.ne
  have dx := pu mx aux nxa.symm
  have ow : N G U w = {u,f,h} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U w ≤ _
      simp [euf,euh,efh,dw]
  have cw := nb3 ow
  obtain ⟨d,md,e,me,ndc,nec,nde,avd,ave,ov⟩ := bad.fork mv mc acv.symm dv
  have cv := nb3 ov
  have dde := nde
  have sub : ({u,a,b,c,v,w} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,a,b,c,v,w}, ¬ Hit G {u,v} z' → ∀ y' ∈ ({u,a,b,c,v,w} : Finset V), G.Adj z' y' →
      (z' ∈ ({f,h} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,a,b,c,v,w} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {u,v} {f,h} 3 bad.ports3 (by simp [efh])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {f,h} aa ns _ _ (x := d) (y := e) (z := v)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) v (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({f,h} : Finset V), ¬ Hit G {u,v} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({f,h} : Finset V), ∀ t' ∈ ({u,v} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · simp only [card_insert_of_notMem (show f ∉ ({h} : Finset V) by simp [efh]),card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.sameGreen (bad : Bad G U M) {u a b c v w x g h i j : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A5 G U w g h i j x)
    (_newx : w ≠ x) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  have pw {z : V} := bad.side5 (x := z) path3
  have px {z : V} := bad.side5 (x := z) path3.rev
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mg,mh,mi,mj,_,awg,agh,ahi,aij,ajx,_,dg,dh,di,dj,_,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kg := bad.kind mg
  have kh := bad.kind mh
  have ki := bad.kind mi
  have kj := bad.kind mj
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cg := bad.dt mg mw mh awg.symm agh (by grind only) dg
  have nog := bad.mark_far mw mg awg (dv := dw)
  have ch := bad.dt mh mg mi agh.symm ahi (by grind only) dh
  have indhg := bad.ind mh mg agh.symm
  have ci := bad.dt mi mh mj ahi.symm aij (by grind only) di
  have indih := bad.ind mi mh ahi.symm
  have cj := bad.dt mj mi mx aij.symm ajx (by grind only) dj
  have noj := bad.mark_far mx mj ajx.symm (dv := dx)
  have indji := bad.ind mj mi aij.symm
  have euv : u ≠ v := by grind only
  have eug : u ≠ g := by grind only
  have euh : u ≠ h := by grind only
  have euj : u ≠ j := by grind only
  have eaw : a ≠ w := by grind only
  have eax : a ≠ x := by grind only
  have evh : v ≠ h := by grind only
  have evj : v ≠ j := by grind only
  have ewx : w ≠ x := by grind only
  have ehj : h ≠ j := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  obtain ⟨f,mf,awf,nfu,nfg,ow⟩ := bad.third mw mu mg auw.symm awg eug dw
  have cw := nb3 ow
  have kf := bad.kind mf
  have nwf := awf.ne
  obtain ⟨l,ml,axl,nlu,nlj,ox⟩ := bad.third mx mu mj aux.symm ajx.symm euj dx
  have cx := nb3 ox
  have kl := bad.kind ml
  have nxl := axl.ne
  have df := pw mf awf nfg.symm
  have dl := px ml axl nlj.symm
  have efl : f ≠ l := by rintro rfl; exact bad.girth.quad auw awf axl.symm aux.symm nfu.symm ewx
  obtain ⟨d,md,e,me,ndc,nec,nde,avd,ave,ov⟩ := bad.fork mv mc acv.symm dv
  have cv := nb3 ov
  have dde := nde
  have sub : ({u,a,b,c,v,w,x,g,h,i,j} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw,mx,mg,mh,mi,mj]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w,x,g,h,i,j} : Finset V), z' ∉ M → Hit G {u,v,h,j} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,a,b,c,v,w,x,g,h,i,j}, ¬ Hit G {u,v,h,j} z' → ∀ y' ∈ ({u,a,b,c,v,w,x,g,h,i,j} : Finset V), G.Adj z' y' →
      (z' ∈ ({f,l} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,a,b,c,v,w,x,g,h,i,j} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have missh : ¬ G.Adj z' h := fun a' => nh (.inr ⟨h,by simp,a'⟩)
    have missj : ¬ G.Adj z' j := fun a' => nh (.inr ⟨j,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {u,v,h,j} {f,l} 3 bad.ports3 (by simp [efl])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {f,l} aa ns _ _ (x := d) (y := e) (z := v)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) v (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({f,l} : Finset V), ¬ Hit G {u,v,h,j} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({f,l} : Finset V), ∀ t' ∈ ({u,v,h,j} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · simp only [card_insert_of_notMem (show f ∉ ({l} : Finset V) by simp [efl]),card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
    rw [sum_singleton]
    have sz' : ({u,v,h,j} : Finset V).card = 4 := by simp [euv,euh,euj,evh,evj,ehj]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.otherGreen2 (bad : Bad G U M) {u a b c v w x g y : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A2 G U w g y)
    (newx : w ≠ x) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mg,my,awg,agy,_,dg,dy,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kg := bad.kind mg
  have ky := bad.kind my
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cg := bad.dt mg mw my awg.symm agy (by grind only) dg
  have nog := bad.mark_far mw mg awg (dv := dw)
  have eug : u ≠ g := by grind only
  have eaw : a ≠ w := by grind only
  have eax : a ≠ x := by grind only
  have ebw : b ≠ w := by grind only
  have evx : v ≠ x := by grind only
  have evw : v ≠ w := fun h => bad.girth.pent aua aab abc acv (h.symm ▸ auw.symm)
  have ecg : c ≠ g := fun h => (cc w mw (h.symm ▸ awg)).elim ebw.symm evw.symm
  have evy : v ≠ y := by
    intro e
    have := pv mg (e.symm ▸ agy.symm) ecg
    omega
  have ewx : w ≠ x := by grind only
  have exy : x ≠ y := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  obtain ⟨t,mt,awt,ntu,ntg,ow⟩ := bad.third mw mu mg auw.symm awg eug dw
  have cw := nb3 ow
  have kt := bad.kind mt
  have nwt := awt.ne
  have ntw := awt.ne
  have sub : ({u,a,b,c,w,g} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mw,mg]
  have hd : ∀ z' ∈ ({u,a,b,c,w,g} : Finset V), z' ∉ M → Hit G {w,b} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,a,b,c,w,g}, ¬ Hit G {w,b} z' → ∀ y' ∈ ({u,a,b,c,w,g} : Finset V), G.Adj z' y' →
      (z' ∈ ({v,x,y} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,a,b,c,w,g} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    have missb : ¬ G.Adj z' b := fun a' => nh (.inr ⟨b,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns : ∀ B, Closed G (U \ {u,a,b,c,w,g}) B → Conn G B → ¬ Seven G B (M ∪ Covered G U {w,b} {u,a,b,c,w,g}) := by
    intro B hb cb hs
    have eq := bad.full bad.ports3 sub (by simp) {w,b} {v,x,y} (by simp [evx,evy,exy])
      (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1) B hb cb hs
    have subB := hb.1.trans (sdiff_subset : U \ {u,a,b,c,w,g} ⊆ U)
    have m' : v ∈ B := (mem_filter.mp (show v ∈ Ports G U B by simp [eq])).1
    have n' : (N G B v).card ≤ 1 := by
      have sub' : N G B v ⊆ {y} := by
        intro z' mz'
        obtain ⟨m'',a'⟩ := memN.mp mz'
        have hz' := hb.1 m''
        have d' := pv (subB m'') a' (by simp only [mem_sdiff,mem_insert,mem_singleton] at hz'; grind only)
        have e' : z' ∈ Ports G U B := mem_filter.mpr ⟨m'',d'⟩
        rw [eq] at e'
        simp only [mem_insert,mem_singleton] at e' ⊢
        grind only
      exact (card_le_card sub').trans (by simp)
    have := (hs.2 v m').2
    omega
  have good : t ∈ Covered G U {w,b} {u,a,b,c,w,g} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,w,by simp,by grind only⟩,.inr ⟨w,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {v,x,y} ⟨t,good⟩ aa ns
  · have size : ({v,x,y} : Finset V).card = 3 := by simp [evx,evy,exy]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({w,b} : Finset V).card = 2 := by simp [ebw.symm]
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({v,x,y} : Finset V), ¬ Hit G {w,b} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {w,b} {u,a,b,c,w,g} ⊆ {t} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

set_option maxHeartbeats 5000000 in
theorem Bad.otherGreen5 (bad : Bad G U M) {u a b c v w x g h i j y : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A5 G U w g h i j y)
    (newx : w ≠ x) (nexy : x ≠ y) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  have diff : u ≠ y := by intro e; subst y; exact bad.par15 path1.rev path3
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mg,mh,mi,mj,my,awg,agh,ahi,aij,ajy,_,dg,dh,di,dj,dy,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kg := bad.kind mg
  have kh := bad.kind mh
  have ki := bad.kind mi
  have kj := bad.kind mj
  have ky := bad.kind my
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cg := bad.dt mg mw mh awg.symm agh (by grind only) dg
  have nog := bad.mark_far mw mg awg (dv := dw)
  have ch := bad.dt mh mg mi agh.symm ahi (by grind only) dh
  have indhg := bad.ind mh mg agh.symm
  have ci := bad.dt mi mh mj ahi.symm aij (by grind only) di
  have indih := bad.ind mi mh ahi.symm
  have cj := bad.dt mj mi my aij.symm ajy (by grind only) dj
  have noj := bad.mark_far my mj ajy.symm (dv := dy)
  have indji := bad.ind mj mi aij.symm
  have eug : u ≠ g := by grind only
  have eaw : a ≠ w := by grind only
  have eax : a ≠ x := by grind only
  have ebw : b ≠ w := by grind only
  have ebi : b ≠ i := by grind only
  have evx : v ≠ x := by grind only
  have evi : v ≠ i := by grind only
  have ecj : c ≠ j := fun h => (cc i mi (h.symm ▸ aij)).elim ebi.symm evi.symm
  have evy : v ≠ y := by
    intro e
    have := pv mj (e.symm ▸ ajy.symm) ecj
    omega
  have ewx : w ≠ x := by grind only
  have ewi : w ≠ i := by grind only
  have exy : x ≠ y := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  obtain ⟨t,mt,awt,ntu,ntg,ow⟩ := bad.third mw mu mg auw.symm awg eug dw
  have cw := nb3 ow
  have kt := bad.kind mt
  have nwt := awt.ne
  have wy : ¬ G.Adj w y := fun a' => bad.par15 (by unfold A1; grind only) (by unfold A5; grind only : A5 G U w g h i j y)
  have ntw := awt.ne
  have sub : ({u,a,b,c,w,g,h,i,j} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mw,mg,mh,mi,mj]
  have hd : ∀ z' ∈ ({u,a,b,c,w,g,h,i,j} : Finset V), z' ∉ M → Hit G {w,b,i} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,a,b,c,w,g,h,i,j}, ¬ Hit G {w,b,i} z' → ∀ y' ∈ ({u,a,b,c,w,g,h,i,j} : Finset V), G.Adj z' y' →
      (z' ∈ ({v,x,y} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,a,b,c,w,g,h,i,j} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    have missb : ¬ G.Adj z' b := fun a' => nh (.inr ⟨b,by simp,a'⟩)
    have missi : ¬ G.Adj z' i := fun a' => nh (.inr ⟨i,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns : ∀ B, Closed G (U \ {u,a,b,c,w,g,h,i,j}) B → Conn G B → ¬ Seven G B (M ∪ Covered G U {w,b,i} {u,a,b,c,w,g,h,i,j}) := by
    intro B hb cb hs
    have eq := bad.full bad.ports3 sub (by simp) {w,b,i} {v,x,y} (by simp [evx,evy,exy])
      (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1) B hb cb hs
    have subB := hb.1.trans (sdiff_subset : U \ {u,a,b,c,w,g,h,i,j} ⊆ U)
    have m' : v ∈ B := (mem_filter.mp (show v ∈ Ports G U B by simp [eq])).1
    have n' : (N G B v).card ≤ 1 := by
      have sub' : N G B v ⊆ {y} := by
        intro z' mz'
        obtain ⟨m'',a'⟩ := memN.mp mz'
        have hz' := hb.1 m''
        have d' := pv (subB m'') a' (by simp only [mem_sdiff,mem_insert,mem_singleton] at hz'; grind only)
        have e' : z' ∈ Ports G U B := mem_filter.mpr ⟨m'',d'⟩
        rw [eq] at e'
        simp only [mem_insert,mem_singleton] at e' ⊢
        grind only
      exact (card_le_card sub').trans (by simp)
    have := (hs.2 v m').2
    omega
  have good : t ∈ Covered G U {w,b,i} {u,a,b,c,w,g,h,i,j} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,w,by simp,by grind only⟩,.inr ⟨w,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {v,x,y} ⟨t,good⟩ aa ns
  · have size : ({v,x,y} : Finset V).card = 3 := by simp [evx,evy,exy]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
    rw [sum_singleton]
    have sz' : ({w,b,i} : Finset V).card = 3 := by simp [ebw.symm,ewi,ebi]
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({v,x,y} : Finset V), ¬ Hit G {w,b,i} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {w,b,i} {u,a,b,c,w,g,h,i,j} ⊆ {t} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

theorem Bad.rebate (b : Bad G U M) (hr : R ⊆ U)
    (S T : Finset V) (ht : T ⊆ Boundary G U R)
    (hd : ∀ x ∈ R, x ∉ M → Hit G S x)
    (hit : ∀ x ∈ T, Hit G S x)
    (rest : Bound G (U \ R) (M ∪ T) (W G (U \ R) (M ∪ T) - k))
    (hw : 12 * (S.card : ℤ) + bonus G U M + ∑ x ∈ Boundary G U R, delta G U M R T x ≤
      (∑ x ∈ R, Gain G U M x) + k) : False := by
  apply b.fail
  apply (liftBound S hd (fun y _ m n => hit y ((mem_union.mp m).resolve_left n)) rest).weaken
  have he : ∑ x ∈ Boundary G U R, delta G U M R T x =
      ∑ x ∈ U \ R, delta G U M R T x := by
    apply sum_subset (filter_subset ..)
    intro x hx h
    have n : x ∉ T := fun m => h (ht m)
    simp [delta,Gain,deg,offBoundary hx h,wt,n]
  rw [he] at hw
  have h : W G U M - W G (U \ R) (M ∪ T) =
      (∑ x ∈ R, Gain G U M x) - ∑ x ∈ U \ R, delta G U M R T x := weight_delete G hr M _
  omega

theorem Bad.doubleLeaf (b : Bad G U M) (hr : R ⊆ U) (hn : R.Nonempty)
    {p q : V} (un : ∀ i ∈ U \ R, i ∉ M) (mx : x ∈ U \ R) (my : y ∈ U \ R)
    (ex : N G (U \ R) x = {p}) (ey : N G (U \ R) y = {q})
    (dp : deg G (U \ R) p = 3) (dq : deg G (U \ R) q = 3) (pq : p ≠ q)
    (low : ∀ i ∈ U \ R, i ≠ x → i ≠ y → 2 ≤ deg G (U \ R) i)
    (ns : ∀ B, Closed G (U \ R) B → Conn G B → ¬ Seven G B M) :
    Bound G (U \ R) M (W G (U \ R) M - 2) := by
  have v := b.valid.restrict (sdiff_subset : U \ R ⊆ U)
  have sm := sdiff_ssubset hr hn
  let f := fun i => (if i = x then (1:ℤ) else 0) + (if i = y then (1:ℤ) else 0)
  have r := b.ih.combine_credit sm v f
  have sum (C : Finset V) : ∑ i ∈ C, f i =
      (if x ∈ C then 1 else 0) + (if y ∈ C then 1 else 0) := by
    simp only [f,sum_add_distrib,sum_ite_eq']
  rw [sum,if_pos mx,if_pos my] at r
  apply r
  intro C hc cc
  have s : C ⊂ U := lt_of_le_of_lt hc.1 sm
  have ih := b.ih.down s.1
  have vc := v.restrict hc.1
  have l (i) (m : i ∈ C) (a : i ≠ x) (d : i ≠ y) : 2 ≤ deg G C i := by
    unfold deg
    rw [hc.nb m]
    exact low _ (hc.1 m) a d
  rw [sum]
  by_cases a : x ∈ C <;> by_cases d : y ∈ C <;> simp only [a,d,↓reduceIte,add_zero,zero_add]
  · have ne : x ≠ y := by intro e; subst y; rw [ex] at ey; simp [pq] at ey
    have x' := (hc.nb a).trans ex
    have y' := (hc.nb d).trans ey
    have mp := (memN.mp (show p ∈ N G C x by simp [x'])).1
    have mq := (memN.mp (show q ∈ N G C y by simp [y'])).1
    exact ih.T2 b.girth cc vc (fun i h => un i (hc.1 h)) a d ne x' y'
      (by unfold deg; rw [hc.nb mp]; exact dp) (by unfold deg; rw [hc.nb mq]; exact dq) pq l
  · exact ih.L1 (y := p) ⟨cc,vc,a,un _ mx,(hc.nb a).trans ex,
      fun i h e => l i h e (by grind only)⟩
  · exact ih.L1 (y := q) ⟨cc,vc,d,un _ my,(hc.nb d).trans ey,
      fun i h e => l i h (by grind only) e⟩
  · exact (b.ih s M cc vc).weaken (by have := bonus_nonneg (ns C hc cc); omega)

set_option maxHeartbeats 5000000 in
theorem Bad.redFork (bad : Bad G U M) {u a b c v w x r s y p q z : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A3 G U w r s y) (path4 : A3 G U w p q z)
    (newx : w ≠ x) (nerp : r ≠ p) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  have yz : y ≠ z := by intro e; subst z; exact bad.par33 path3 path4 nerp
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mr,ms,my,awr,ars,asy,_,dr,ds,dy,nd3⟩ := path3
  obtain ⟨_,mp,mq,mz,awp,apq,aqz,_,dp,dq,dz,nd4⟩ := path4
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kr := bad.kind mr
  have ks := bad.kind ms
  have ky := bad.kind my
  have kp := bad.kind mp
  have kq := bad.kind mq
  have kz := bad.kind mz
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cr := bad.dt mr mw ms awr.symm ars (by grind only) dr
  have nor := bad.mark_far mw mr awr (dv := dw)
  have cs := bad.dt ms mr my ars.symm asy (by grind only) ds
  have nos := bad.mark_far my ms asy.symm (dv := dy)
  have indsr := bad.ind ms mr ars.symm
  have cp := bad.dt mp mw mq awp.symm apq (by grind only) dp
  have nop := bad.mark_far mw mp awp (dv := dw)
  have cq := bad.dt mq mp mz apq.symm aqz (by grind only) dq
  have noq := bad.mark_far mz mq aqz.symm (dv := dz)
  have indqp := bad.ind mq mp apq.symm
  have eur : u ≠ r := by grind only
  have eup : u ≠ p := by grind only
  have eaw : a ≠ w := by grind only
  have eax : a ≠ x := by grind only
  have ebw : b ≠ w := by grind only
  have evx : v ≠ x := by grind only
  have ewx : w ≠ x := by grind only
  have erp : r ≠ p := by grind only
  have ecw : c ≠ w := by grind only
  have ebr : b ≠ r := fun h => (cb w mw (h.symm ▸ awr)).elim eaw.symm ecw.symm
  have ebp : b ≠ p := fun h => (cb w mw (h.symm ▸ awp)).elim eaw.symm ecw.symm
  have evr : v ≠ r := by grind only
  have evp : v ≠ p := by grind only
  have ecs : c ≠ s := fun h => (cc r mr (h.symm ▸ ars)).elim ebr.symm evr.symm
  have ecq : c ≠ q := fun h => (cc p mp (h.symm ▸ apq)).elim ebp.symm evp.symm
  have evy : v ≠ y := by
    intro e
    have := pv ms (e.symm ▸ asy.symm) ecs
    omega
  have evz : v ≠ z := by
    intro e
    have := pv mq (e.symm ▸ aqz.symm) ecq
    omega
  have lim := bad.limit
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  have ow : N G U w = {u,r,p} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U w ≤ _
      simp [eur,eup,erp,dw]
  have cw := nb3 ow
  have sub : ({u,a,b,c,w,r,p} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mw,mr,mp]
  have hd : ∀ z' ∈ ({u,a,b,c,w,r,p} : Finset V), z' ∉ M → Hit G {w,b} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  let H := U \ ({u,a,b,c,w,r,p} : Finset V)
  have eqB : Boundary G U {u,a,b,c,w,r,p} = {v,x,s,q} := by
    ext i'
    rw [boundary_iff]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 100) only
  have hv : v ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rv : N G {u,a,b,c,w,r,p} v = {c} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gv := degree_delete G sub v
  rw [rv,card_singleton] at gv
  change deg G H v + 1 = deg G U v at gv
  have hx : x ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rx : N G {u,a,b,c,w,r,p} x = {u} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gx := degree_delete G sub x
  rw [rx,card_singleton] at gx
  change deg G H x + 1 = deg G U x at gx
  have hs : s ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rs : N G {u,a,b,c,w,r,p} s = {r} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gs := degree_delete G sub s
  rw [rs,card_singleton] at gs
  change deg G H s + 1 = deg G U s at gs
  have hq : q ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rq : N G {u,a,b,c,w,r,p} q = {p} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gq := degree_delete G sub q
  rw [rq,card_singleton] at gq
  change deg G H q + 1 = deg G U q at gq
  have ns : ∀ B, Closed G H B → Conn G B → ¬ Seven G B M := by
    rw [← union_empty M]
    apply bad.avoid bad.ports3 sub (by simp) {v,x} (by simp [evx])
    intro i' hi' _ d'
    rw [eqB] at hi'
    change deg G H i' = 2 at d'
    simp only [mem_insert,mem_singleton] at hi' ⊢
    grind only
  have off (i') (m' : i' ∈ H) (n' : i' ∉ ({v,x,s,q} : Finset V)) : deg G H i' = deg G U i' :=
    congrArg card (offBoundary m' (by rw [eqB]; exact n'))
  have rest : Bound G H M (W G H M - 2) := by
    refine bad.doubleLeaf sub (by simp) (p := y) (q := z) ?_ hs hq ?_ ?_ ?_ ?_ yz ?_ ns
    · intro i' m'
      simp only [mem_sdiff,mem_insert,mem_singleton] at m'
      grind only
    · ext i'
      simp only [memN,mem_sdiff,mem_insert,mem_singleton]
      grind (splits := 48) only
    · ext i'
      simp only [memN,mem_sdiff,mem_insert,mem_singleton]
      grind (splits := 48) only
    · change deg G H y = 3; rw [off y (by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only)
        (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
      exact dy
    · change deg G H z = 3; rw [off z (by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only)
        (by simp only [mem_insert,mem_singleton]; grind (splits := 48) only)]
      exact dz
    · intro i' m' n' e'
      change 2 ≤ deg G H i'
      by_cases h' : i' ∈ ({v,x,s,q} : Finset V)
      · simp only [mem_insert,mem_singleton] at h'
        grind only
      rw [off _ m' h']
      exact bad.low (mem_sdiff.mp m').1
  apply bad.rebate sub _ ∅ (empty_subset _) hd (by simp) (k := 2) (by rw [union_empty]; exact rest)
  have billv := (bad.change sub ∅ hv c rv).2.2 (by simp)
  have billx := (bad.change sub ∅ hx u rx).2.2 (by simp)
  have bills := (bad.change sub ∅ hs r rs).2.2 (by simp)
  have billq := (bad.change sub ∅ hq p rq).2.2 (by simp)
  rw [eqB]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton,sum_singleton]
  have sz' : ({w,b} : Finset V).card = 2 := by simp [ebw.symm]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.farTouch (bad : Bad G U M) {u a b c v w x r s y : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A3 G U w r s y) (path4 : A1 G U v y)
    (newx : w ≠ x) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mr,ms,my,awr,ars,asy,_,dr,ds,dy,nd3⟩ := path3
  obtain ⟨_,_,avy,_,_,nd4⟩ := path4
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kr := bad.kind mr
  have ks := bad.kind ms
  have ky := bad.kind my
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cr := bad.dt mr mw ms awr.symm ars (by grind only) dr
  have nor := bad.mark_far mw mr awr (dv := dw)
  have cs := bad.dt ms mr my ars.symm asy (by grind only) ds
  have nos := bad.mark_far my ms asy.symm (dv := dy)
  have indsr := bad.ind ms mr ars.symm
  have eaw : a ≠ w := by grind only
  have eax : a ≠ x := by grind only
  have ebw : b ≠ w := by grind only
  have eby : b ≠ y := by grind only
  have ecy : c ≠ y := by grind only
  have ewx : w ≠ x := by grind only
  have ewy : w ≠ y := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  obtain ⟨l,ml,avl,nlc,nly,ov⟩ := bad.third mv mc my acv.symm avy ecy dv
  have cv := nb3 ov
  have kl := bad.kind ml
  have nvl := avl.ne
  have dl := pv ml avl nlc.symm
  have exl : x ≠ l := by grind only
  have sub : ({u,a,b,c,v,w,r,s,y} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw,mr,ms,my]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w,r,s,y} : Finset V), z' ∉ M → Hit G {w,y,b} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {x,l} ∅ 3 bad.ports3
  · have e := card_le_two (a := x) (b := l); omega
  · intro z' hz' nh y' hy' ay
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    have missy : ¬ G.Adj z' y := fun a' => nh (.inr ⟨y,by simp,a'⟩)
    have missb : ¬ G.Adj z' b := fun a' => nh (.inr ⟨b,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton,notMem_empty] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_empty,card_singleton,card_insert_of_notMem (show x ∉ ({l} : Finset V) by simp [exl])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({w,y,b} : Finset V).card = 3 := by simp [ewy,ebw.symm,eby.symm]
    rw [sz']
    grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.finalBlack (bad : Bad G U M) {u a b c v w x r s y p q z f h : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A1 G U u x) (path3 : A3 G U w r s y) (path4 : A3 G U x p q z) (path5 : A1 G U w f) (path6 : A1 G U x h)
    (newx : w ≠ x) (neuf : u ≠ f) (neuh : u ≠ h) (_hp0 : ¬ G.Adj y v) (hp1 : ¬ G.Adj z v) : False := by
  have unique0 := bad.black_mark path0
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mx,aux,_,dx,nd2⟩ := path2
  obtain ⟨_,mr,ms,my,awr,ars,asy,_,dr,ds,dy,nd3⟩ := path3
  obtain ⟨_,mp,mq,mz,axp,apq,aqz,_,dp,dq,dz,nd4⟩ := path4
  obtain ⟨_,mf,awf,_,df,nd5⟩ := path5
  obtain ⟨_,mh,axh,_,dh,nd6⟩ := path6
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kx := bad.kind mx
  have kr := bad.kind mr
  have ks := bad.kind ms
  have ky := bad.kind my
  have kp := bad.kind mp
  have kq := bad.kind mq
  have kz := bad.kind mz
  have kf := bad.kind mf
  have kh := bad.kind mh
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cr := bad.dt mr mw ms awr.symm ars (by grind only) dr
  have nor := bad.mark_far mw mr awr (dv := dw)
  have cs := bad.dt ms mr my ars.symm asy (by grind only) ds
  have nos := bad.mark_far my ms asy.symm (dv := dy)
  have indsr := bad.ind ms mr ars.symm
  have cp := bad.dt mp mx mq axp.symm apq (by grind only) dp
  have nop := bad.mark_far mx mp axp (dv := dx)
  have cq := bad.dt mq mp mz apq.symm aqz (by grind only) dq
  have noq := bad.mark_far mz mq aqz.symm (dv := dz)
  have indqp := bad.ind mq mp apq.symm
  have lim := bad.limit
  have euv : u ≠ v := by grind (splits := 80) only
  have eur : u ≠ r := by grind (splits := 80) only
  have eus : u ≠ s := by grind (splits := 80) only
  have eup : u ≠ p := by grind (splits := 80) only
  have euq : u ≠ q := by grind (splits := 80) only
  have euf : u ≠ f := by grind (splits := 80) only
  have euh : u ≠ h := by grind (splits := 80) only
  have eaw : a ≠ w := by grind (splits := 80) only
  have eax : a ≠ x := by grind (splits := 80) only
  have evs : v ≠ s := by grind (splits := 80) only
  have evq : v ≠ q := by grind (splits := 80) only
  have ewx : w ≠ x := by grind (splits := 80) only
  have erf : r ≠ f := by grind (splits := 80) only
  have esq : s ≠ q := by grind (splits := 80) only
  have eph : p ≠ h := by grind (splits := 80) only
  have efh : f ≠ h := by rintro rfl; exact bad.girth.quad auw awf axh.symm aux.symm neuf newx
  have ou : N G U u = {a,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eaw,eax,ewx,du]
  have cu := nb3 ou
  have ow : N G U w = {u,r,f} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U w ≤ _
      simp [eur,euf,erf,dw]
  have cw := nb3 ow
  have ox : N G U x = {u,p,h} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U x ≤ _
      simp [eup,euh,eph,dx]
  have cx := nb3 ox
  obtain ⟨d,md,e,me,ndc,nec,nde,avd,ave,ov⟩ := bad.fork mv mc acv.symm dv
  have cv := nb3 ov
  have dde := nde
  have sub : ({u,a,b,c,v,w,x,r,s,p,q} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mc,mv,mw,mx,mr,ms,mp,mq]
  have hd : ∀ z' ∈ ({u,a,b,c,v,w,x,r,s,p,q} : Finset V), z' ∉ M → Hit G {u,v,s,q} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,a,b,c,v,w,x,r,s,p,q}, ¬ Hit G {u,v,s,q} z' → ∀ y' ∈ ({u,a,b,c,v,w,x,r,s,p,q} : Finset V), G.Adj z' y' →
      (z' ∈ ({f,h} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,a,b,c,v,w,x,r,s,p,q} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have misss : ¬ G.Adj z' s := fun a' => nh (.inr ⟨s,by simp,a'⟩)
    have missq : ¬ G.Adj z' q := fun a' => nh (.inr ⟨q,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {u,v,s,q} {f,h} 3 bad.ports3 (by simp [efh])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {f,h} aa ns _ _ (x := d) (y := e) (z := v)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) s (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({f,h} : Finset V), ¬ Hit G {u,v,s,q} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({f,h} : Finset V), ∀ t' ∈ ({u,v,s,q} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · simp only [card_insert_of_notMem (show f ∉ ({h} : Finset V) by simp [efh]),card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind (splits := 80) only)]
    rw [sum_singleton]
    have sz' : ({u,v,s,q} : Finset V).card = 4 := by simp [euv,eus,euq,evs,evq,esq]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.secondBlack (bad : Bad G U M) {u a b c v w g h i j : V}
    (path0 : A4 G U u a b c v) (path1 : A1 G U u w) (path2 : A4 G U w g h i j)
     : False := by
  have unique0 := bad.black_mark path0
  have unique2 := bad.black_mark path2
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pu {z : V} := bad.side4 (x := z) path0
  have pv {z : V} := bad.side4 (x := z) path0.rev
  have cross {z : V} := bad.no_cross (x := z) path0
  obtain ⟨mu,ma,mb,mc,mv,aua,aab,abc,acv,du,da,db,dc,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mg,mh,mi,mj,awg,agh,ahi,aij,_,dg,dh,di,dj,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kg := bad.kind mg
  have kh := bad.kind mh
  have ki := bad.kind mi
  have kj := bad.kind mj
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb mv abc.symm acv (by grind only) dc
  have noc := bad.mark_far mv mc acv.symm (dv := dv)
  have indcb := bad.ind mc mb abc.symm
  have cg := bad.dt mg mw mh awg.symm agh (by grind only) dg
  have nog := bad.mark_far mw mg awg (dv := dw)
  have ch := bad.dt mh mg mi agh.symm ahi (by grind only) dh
  have indhg := bad.ind mh mg agh.symm
  have ci := bad.dt mi mh mj ahi.symm aij (by grind only) di
  have noi := bad.mark_far mj mi aij.symm (dv := dj)
  have indih := bad.ind mi mh ahi.symm
  have lim := bad.limit
  grind (splits := 100) only

theorem Bad.branch8 (b : Bad G U M) {u a i c v w : V}
    (h : A4 G U u a i c v) (p : A1 G U u w) (q : A1 G U u x) (e : w ≠ x) :
    ∃ r s y f, A3 G U w r s y ∧ A1 G U w f ∧ u ≠ f ∧ ¬ G.Adj y v := by
  obtain ⟨mu,mw,au,du,dw,_⟩ := show A1 G U u w from p
  have arm (j) (mj : j ∈ U) (d : G.Adj w j) :
      A1 G U w j ∨ ∃ s y, A3 G U w j s y ∧ ¬ G.Adj y v := by
    rcases b.classify mw mj dw d with r|⟨y,r⟩|⟨s,y,r⟩|⟨s,y,z,r⟩|⟨s,y,z,t,r⟩
    · exact .inl r
    · exact (b.otherGreen2 h p q r e).elim
    · refine .inr ⟨s,y,r,fun m => b.farTouch h p q r ?_ e⟩
      have := m.symm
      have := m.ne.symm
      unfold A4 at h
      unfold A3 at r
      unfold A1
      grind only
    · exact (b.secondBlack h p r).elim
    · by_cases n : x = t
      · subst t
        exact (b.sameGreen h p q r e).elim
      exact (b.otherGreen5 h p q r e n).elim
  obtain ⟨f,mf,j,mj,nf,nj,ne,af,aj,_⟩ := b.fork mw mu au.symm dw
  rcases arm f mf af with s|⟨r,y,s,n⟩ <;> rcases arm j mj aj with t|⟨l,z,t,o⟩
  · exact (b.allShort h p s t nf.symm nj.symm ne).elim
  · exact ⟨j,l,z,f,t,s,nf.symm,o⟩
  · exact ⟨f,r,y,j,s,t,nj.symm,n⟩
  · exact (b.redFork h p q s t e ne).elim

theorem Bad.no_black (b : Bad G U M) {u a i c v : V} (h : A4 G U u a i c v) : False := by
  have h' := h
  unfold A4 at h'
  obtain ⟨w,mw,x,mx,nw,nx,ne,aw,ax,_⟩ := b.fork (x := u) (y := a)
    (by grind only) (by grind only) (by grind only) (by grind only)
  have p : A1 G U u w := ⟨by grind only,mw,aw,by grind only,b.side4 h mw aw nw.symm,aw.ne⟩
  have q : A1 G U u x := ⟨by grind only,mx,ax,by grind only,b.side4 h mx ax nx.symm,ax.ne⟩
  obtain ⟨r,s,y,f,a1,a2,nf,my⟩ := b.branch8 h p q ne
  obtain ⟨j,l,z,g,a3,a4,ng,mz⟩ := b.branch8 h q p ne.symm
  exact b.finalBlack h p q a1 a3 a2 a4 ne nf ng my mz

/-! ## Removing the marks and excluding long green paths -/

theorem Bad.unmarked (b : Bad G U M) : ∀ i ∈ U, i ∉ M := by
  classical
  let P := fun i => deg G U i = 3 ∨
    (∃ u ∈ U, deg G U u = 3 ∧ G.Adj u i) ∨ ∃ u a c d v, A5 G U u a i c d v
  have sym := @SimpleGraph.Adj.symm V G
  have nb {i j l y : V} (mi : i ∈ U) (mj : j ∈ U) (ml : l ∈ U)
      (a : G.Adj i j) (d : G.Adj i l) (ne : j ≠ l) (di : deg G U i = 2)
      (my : y ∈ U) (e : G.Adj i y) : y = j ∨ y = l := by
    simpa only [mem_insert,mem_singleton] using nb_cases (b.dist_two mi mj ml a d ne di) y my e.symm
  have step (i) (mi : i ∈ U) (p : P i) (y) (my : y ∈ U) (a : G.Adj i y) : P y := by
    rcases p with h|⟨u,mu,d,e⟩|⟨u,j,c,l,v,h⟩
    · exact .inr (.inl ⟨i,mi,h,a⟩)
    · rcases b.classify mu mi d e with h|⟨v,h⟩|⟨s,v,h⟩|⟨s,v,l,h⟩|⟨s,v,l,z,h⟩
      · exact .inr (.inl ⟨i,mi,by unfold A1 at h; grind only,a⟩)
      · unfold A2 at h
        left
        have n := nb mi mu (show v ∈ U by grind only) e.symm
          (by grind only) (by grind only) (by grind only) my a
        grind only
      · unfold A3 at h
        rcases nb mi mu (show s ∈ U by grind only) e.symm
            (by grind only) (by grind only) (by grind only) my a with n|n
        · exact .inl (n.symm ▸ d)
        exact .inr (.inl ⟨v,by grind only,by grind only,by grind only⟩)
      · exact (b.no_black h).elim
      · have h' := h
        unfold A5 at h'
        rcases nb mi mu (show s ∈ U by grind only) e.symm
            (by grind only) (by grind only) (by grind only) my a with n|n
        · exact .inl (n.symm ▸ d)
        subst y
        exact .inr (.inr ⟨u,i,v,l,z,h⟩)
    · have h' := h.rev
      unfold A5 at h
      rcases nb mi (show j ∈ U by grind only) (show c ∈ U by grind only)
          (by grind only) (by grind only) (by grind only) (by grind only) my a with n|n
      · exact .inr (.inl ⟨u,by grind only,by grind only,by grind only⟩)
      subst y
      exact .inr (.inr ⟨v,l,i,j,u,h'⟩)
  obtain ⟨x,hx,dx⟩ := b.has_root
  have eq : U.filter P = U := b.conn.2 _ ⟨filter_subset ..,fun i m j h a =>
    mem_filter.mpr ⟨h,step i (mem_filter.mp m).1 (mem_filter.mp m).2 j h a⟩⟩
    ⟨x,mem_filter.mpr ⟨hx,.inl dx⟩⟩
  intro i m h
  have p : P i := (mem_filter.mp (show i ∈ U.filter P by rw [eq]; exact m)).2
  rcases p with d|⟨u,mu,d,e⟩|⟨u,j,c,l,v,q⟩
  · exact absurd (d.symm.trans (b.mark_two m h)) (by decide)
  · exact b.mark_far mu m e h d
  · exact b.greenMark q.rev h

theorem Bad.zero (b : Bad G U M) : bonus G U M = 0 := b.no_marks_bonus b.unmarked

set_option maxHeartbeats 5000000 in
theorem Bad.no_long_green (bad : Bad G U M) {u a b c d v : V}
    (path0 : A5 G U u a b c d v)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have pv {z : V} := bad.side5 (x := z) path0.rev
  have non : ¬ G.Adj u v := fun e => bad.par15 (by have p := path0; unfold A5 at p; unfold A1; grind only) path0
  have bare := bad.unmarked
  have zero := bad.zero
  obtain ⟨mu,ma,mb,mc,md,mv,aua,aab,abc,acd,adv,du,da,db,dc,dd,dv,nd0⟩ := path0
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kc := bad.kind mc
  have kd := bad.kind md
  have kv := bad.kind mv
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mc aab.symm abc (by grind only) db
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mb md abc.symm acd (by grind only) dc
  have indcb := bad.ind mc mb abc.symm
  have cd := bad.dt md mc mv acd.symm adv (by grind only) dd
  have nod := bad.mark_far mv md adv.symm (dv := dv)
  have inddc := bad.ind md mc acd.symm
  have ead : a ≠ d := by grind only
  have lim := bad.limit
  obtain ⟨i,mi,j,mj,nid,njd,nij,avi,avj,ov⟩ := bad.fork mv md adv.symm dv
  have cv := nb3 ov
  have di := pv mi avi nid.symm
  have dj := pv mj avj njd.symm
  have eij := nij
  have sub : ({a,b,c,d,v} : Finset V) ⊆ U := by simp [insert_subset_iff,ma,mb,mc,md,mv]
  have hd : ∀ z' ∈ ({a,b,c,d,v} : Finset V), z' ∉ M → Hit G {a,d} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {a,b,c,d,v}, ¬ Hit G {a,d} z' → ∀ y' ∈ ({a,b,c,d,v} : Finset V), G.Adj z' y' →
      (z' ∈ ({i,j} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({a,b,c,d,v} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missa : ¬ G.Adj z' a := fun a' => nh (.inr ⟨a,by simp,a'⟩)
    have missd : ¬ G.Adj z' d := fun a' => nh (.inr ⟨d,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {a,d} {i,j} 3 bad.ports3 (by simp [eij])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  have good : u ∈ Covered G U {a,d} {a,b,c,d,v} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,a,by simp,by grind only⟩,.inr ⟨a,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {i,j} ⟨u,good⟩ aa ns
  · have size : ({i,j} : Finset V).card = 2 := by simp [eij]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({a,d} : Finset V).card = 2 := by simp [ead]
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({i,j} : Finset V), ¬ Hit G {a,d} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {a,d} {a,b,c,d,v} ⊆ {u} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

theorem Bad.short (b : Bad G U M) (mx : x ∈ U) (my : y ∈ U) (d : deg G U x = 3)
    (a : G.Adj x y) : A1 G U x y ∨ (∃ z, A2 G U x y z) ∨ ∃ z t, A3 G U x y z t := by
  rcases b.classify mx my d a with r|r|r|⟨s,t,u,r⟩|⟨s,t,u,v,r⟩
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr r)
  · exact (b.no_black r).elim
  · exact (b.no_long_green r).elim

/-! ## Step 1. Green and red paths cannot meet -/

set_option maxHeartbeats 5000000 in
theorem Bad.closeMixed (bad : Bad G U M) {u h v r s w : V}
    (path0 : A2 G U u h v) (path1 : A3 G U v r s w) (path2 : A1 G U u w)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  obtain ⟨mu,mh,mv,auh,ahv,du,dh,dv,nd0⟩ := path0
  obtain ⟨_,mr,ms,mw,avr,ars,asw,_,dr,ds,dw,nd1⟩ := path1
  obtain ⟨_,_,auw,_,_,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kr := bad.kind mr
  have ks := bad.kind ms
  have kw := bad.kind mw
  have ch := bad.dt mh mu mv auh.symm ahv (by grind only) dh
  have noh := bad.mark_far mu mh auh (dv := du)
  have cr := bad.dt mr mv ms avr.symm ars (by grind only) dr
  have nor := bad.mark_far mv mr avr (dv := dv)
  have cs := bad.dt ms mr mw ars.symm asw (by grind only) ds
  have nos := bad.mark_far mw ms asw.symm (dv := dw)
  have indsr := bad.ind ms mr ars.symm
  have ehw : h ≠ w := by grind only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨l,ml,aul,nlh,nlw,ou⟩ := bad.third mu mh mw auh auw ehw du
  have cu := nb3 ou
  have kl := bad.kind ml
  have nul := aul.ne
  have sub : ({u,h,v,r,s,w} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mh,mv,mr,ms,mw]
  have hd : ∀ z' ∈ ({u,h,v,r,s,w} : Finset V), z' ∉ M → Hit G {v,w} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.one_end sub (by simp) _ hd u _ 3 (by decide)
  · intro z' hz' _ nh az' dz'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz'
    grind (splits := 64) only
  · have le : deg G (U \ {u,h,v,r,s,w}) u ≤ 1 := by
      apply card_le_one.mpr
      intro i' hi' j' hj'
      obtain ⟨u',a'⟩ := memN.mp hi'
      obtain ⟨w',c'⟩ := memN.mp hj'
      simp only [mem_sdiff,mem_insert,mem_singleton] at u' w'
      grind (splits := 64) only
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({v,w} : Finset V).card = 2 := by simp [evw]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz' _ nh y' hy' ay
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missw : y' ≠ w := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only

set_option maxHeartbeats 5000000 in
theorem Bad.noMixed (bad : Bad G U M) {u h v r s w : V}
    (path0 : A2 G U u h v) (path1 : A3 G U v r s w)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  by_cases n : G.Adj u w
  · exact bad.closeMixed path0 path1 (by
      have := n.ne
      unfold A2 at path0
      unfold A3 at path1
      unfold A1
      grind only)
  obtain ⟨mu,mh,mv,auh,ahv,du,dh,dv,nd0⟩ := path0
  obtain ⟨_,mr,ms,mw,avr,ars,asw,_,dr,ds,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kr := bad.kind mr
  have ks := bad.kind ms
  have kw := bad.kind mw
  have ch := bad.dt mh mu mv auh.symm ahv (by grind only) dh
  have noh := bad.mark_far mu mh auh (dv := du)
  have cr := bad.dt mr mv ms avr.symm ars (by grind only) dr
  have nor := bad.mark_far mv mr avr (dv := dv)
  have cs := bad.dt ms mr mw ars.symm asw (by grind only) ds
  have nos := bad.mark_far mw ms asw.symm (dv := dw)
  have indsr := bad.ind ms mr ars.symm
  have ehr : h ≠ r := by grind only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,avt,nth,ntr,ov⟩ := bad.third mv mh mr ahv.symm avr ehr dv
  have cv := nb3 ov
  have kt := bad.kind mt
  have nvt := avt.ne
  obtain ⟨i,mi,j,mj,nis,njs,nij,awi,awj,ow⟩ := bad.fork mw ms asw.symm dw
  have cw := nb3 ow
  have sub : ({h,v,r,s,w} : Finset V) ⊆ U := by simp [insert_subset_iff,mh,mv,mr,ms,mw]
  have hd : ∀ z' ∈ ({h,v,r,s,w} : Finset V), z' ∉ M → Hit G {v,w} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {h,v,r,s,w}, ¬ Hit G {v,w} z' → ∀ y' ∈ ({h,v,r,s,w} : Finset V), G.Adj z' y' →
      (z' ∈ ({u} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({h,v,r,s,w} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {v,w} {u} 3 bad.ports3 (by simp)
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {u} aa ns _ _ (x := i) (y := j) (z := w)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) w (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({u} : Finset V), ¬ Hit G {v,w} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({u} : Finset V), ∀ t' ∈ ({v,w} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · simp only [card_singleton]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({v,w} : Finset V).card = 2 := by simp [evw]
    rw [sz']
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    grind (splits := 64) only

theorem Bad.greenSide (b : Bad G U M) {u a v : V} (p : A2 G U u a v)
    (mx : x ∈ U) (ax : G.Adj u x) (ne : a ≠ x) : deg G U x = 3 := by
  rcases b.side2 p mx ax ne with d|⟨y,z,h⟩
  · exact d
  · exact (b.noMixed p.rev h).elim

theorem Bad.redSide (b : Bad G U M) {u a c v : V} (p : A3 G U u a c v)
    (mx : x ∈ U) (ax : G.Adj u x) :
    deg G U x = 3 ∨ ∃ y z, A3 G U u x y z := by
  have h := p
  unfold A3 at h
  rcases b.short (by grind only : u ∈ U) mx (by grind only) ax with q|⟨y,q⟩|q
  · left; unfold A1 at q; grind only
  · exact (b.noMixed q.rev p).elim
  · exact .inr q

/-! ## Step 2. Red paths form a matching -/

set_option maxHeartbeats 5000000 in
theorem Bad.redTriangle (bad : Bad G U M) {u a b v c d w e f : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U v c d w) (path2 : A3 G U w e f u)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,avc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,_,awe,aef,afu,_,de,df,_,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mv md avc.symm acd (by grind only) dc
  have noc := bad.mark_far mv mc avc (dv := dv)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mw mf awe.symm aef (by grind only) de
  have noe := bad.mark_far mw me awe (dv := dw)
  have cf := bad.dt mf me mu aef.symm afu (by grind only) df
  have nof := bad.mark_far mu mf afu.symm (dv := du)
  have indfe := bad.ind mf me aef.symm
  have euv : u ≠ v := by grind only
  have euw : u ≠ w := by grind only
  have evw : v ≠ w := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,v,c,d,w,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), z' ∉ M → Hit G {u,v,w} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,c,d,w,e,f}, ∀ y' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), G.Adj z' y' → Hit G {u,v,w} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missw : y' ≠ w := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), Gain G U M z') + 12 * (({u,v,w} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v,w} : Finset V).card = 3 := by simp [euv,euw,evw]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.redTree (bad : Bad G U M) {u a b v c d w e f x g h y : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x) (path3 : A3 G U v g h y)
    (nevw : v ≠ w) (nevx : v ≠ x) (newx : w ≠ x) (neuy : u ≠ y) (newy : w ≠ y) (nexy : x ≠ y) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  obtain ⟨_,mg,mh,my,avg,agh,ahy,_,dg,dh,dy,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have kg := bad.kind mg
  have kh := bad.kind mh
  have ky := bad.kind my
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have cg := bad.dt mg mv mh avg.symm agh (by grind only) dg
  have nog := bad.mark_far mv mg avg (dv := dv)
  have ch := bad.dt mh mg my agh.symm ahy (by grind only) dh
  have noh := bad.mark_far my mh ahy.symm (dv := dy)
  have indhg := bad.ind mh mg agh.symm
  have euv : u ≠ v := by grind only
  have euw : u ≠ w := by grind only
  have eux : u ≠ x := by grind only
  have euy : u ≠ y := by grind only
  have evw : v ≠ w := by grind only
  have evx : v ≠ x := by grind only
  have evy : v ≠ y := by grind only
  have ewx : w ≠ x := by grind only
  have ewy : w ≠ y := by grind only
  have exy : x ≠ y := by grind only
  have lim := bad.limit
  have sub : ({u,a,b,v,c,d,w,e,f,x,g,h,y} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf,mx,mg,mh,my]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f,x,g,h,y} : Finset V), z' ∉ M → Hit G {u,v,w,x,y} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,c,d,w,e,f,x,g,h,y}, ∀ y' ∈ ({u,a,b,v,c,d,w,e,f,x,g,h,y} : Finset V), G.Adj z' y' → Hit G {u,v,w,x,y} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missw : y' ≠ w := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missx : y' ≠ x := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missy : y' ≠ y := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,v,c,d,w,e,f,x,g,h,y} : Finset V), Gain G U M z') + 12 * (({u,v,w,x,y} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v,w,x,y} : Finset V).card = 5 := by simp [euv,euw,eux,euy,evw,evx,evy,ewx,ewy,exy]
  rw [sz']
  grind (splits := 48) only

theorem Bad.redDiff (b : Bad G U M) {u a c v i j w : V}
    (p : A3 G U u a c v) (q : A3 G U u i j w) (e : a ≠ i) : v ≠ w := by
  intro r
  subst w
  exact b.par33 p q e

theorem Bad.starSide (b : Bad G U M) {u a c v i j w l m t : V}
    (p : A3 G U u a c v) (q : A3 G U u i j w) (r : A3 G U u l m t)
    (e : a ≠ i) (f : a ≠ l) (g : i ≠ l)
    (mx : x ∈ U) (ax : G.Adj v x) (ne : c ≠ x) : deg G U x = 3 := by
  rcases b.redSide p.rev mx ax with d|⟨y,z,h⟩
  · exact d
  have vw := b.redDiff p q e
  have vt := b.redDiff p r f
  have wt := b.redDiff q r g
  have nu := b.redDiff p.rev h ne
  by_cases n : w = z
  · subst z
    exact (b.redTriangle p h q.rev).elim
  by_cases k : t = z
  · subst z
    exact (b.redTriangle p h r.rev).elim
  exact (b.redTree p q r h vw vt wt nu n k).elim

theorem Bad.sources (b : Bad G U M) {n : ℕ} (law : AtLeast G U M n)
    (hr : R ⊆ U) (hn : R.Nonempty)
    (L : Finset V) (hl : L.card < n)
    (B : Finset V) (hb : Closed G (U \ R) B) (cb : Conn G B)
    (hs : Seven G B (M ∪ T))
    (ha : ∀ x ∈ B, ∀ y ∈ R, G.Adj x y → y ∈ L) : False := by
  have h : Seven G B M :=
    ⟨hs.1,fun x hx => ⟨fun h => (hs.2 x hx).1 (mem_union_left _ h),(hs.2 x hx).2⟩⟩
  obtain ⟨x,hx,y,hy,a⟩ := b.conn.attach hr hn hb cb.1
  have p := law B (hb.1.trans sdiff_subset) cb h
    ⟨x,(b.port_iff hr hb h hx).mpr ⟨y,memN.mpr ⟨hy,a⟩⟩⟩
  have ex : ∀ i ∈ Ports G U B, ∃ j, j ∈ R ∧ G.Adj i j := by
    intro i mi
    obtain ⟨j,m⟩ := (b.port_iff hr hb h (mem_filter.mp mi).1).mp mi
    exact ⟨j,memN.mp m⟩
  classical
  let inst : Nonempty V := ⟨x⟩
  choose! f hf using ex
  apply (not_lt_of_ge p) (lt_of_le_of_lt (card_le_card_of_injOn f ?_ ?_) hl)
  · exact fun i m => ha i (mem_filter.mp m).1 _ (hf i m).1 (hf i m).2
  intro i mi j mj e
  have ad := (hf j mj).2
  change f i = f j at e
  rw [← e] at ad
  exact h.separate cb b.girth (mem_filter.mp mi).1 (mem_filter.mp mj).1
    (fun m => (mem_sdiff.mp (hb.1 m)).2 (hf i mi).1) (hf i mi).2.symm ad.symm

set_option maxHeartbeats 5000000 in
theorem Bad.starDouble (bad : Bad G U M) {u a b v c d w e f x : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x) (path3 : A1 G U v w) (path4 : A1 G U v x)
    (neac : a ≠ c) (neae : a ≠ e) (nece : c ≠ e) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have vw := bad.redDiff path0 path1 neac
  have vx := bad.redDiff path0 path2 neae
  have wx := bad.redDiff path1 path2 nece
  have sv {z : V} := bad.starSide (x := z) path0 path1 path2 neac neae nece
  have sw {z : V} := bad.starSide (x := z) path1 path0 path2 neac.symm nece neae
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  obtain ⟨_,_,avw,_,_,nd3⟩ := path3
  obtain ⟨_,_,avx,_,_,nd4⟩ := path4
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have eac : a ≠ c := by grind only
  have eae : a ≠ e := by grind only
  have ebd : b ≠ d := by grind only
  have ebw : b ≠ w := by grind only
  have ebe : b ≠ e := by grind only
  have ebx : b ≠ x := by grind only
  have evd : v ≠ d := by grind only
  have evf : v ≠ f := by grind only
  have ece : c ≠ e := by grind only
  have ede : d ≠ e := by grind only
  have ewx : w ≠ x := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,c,e} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eac,eae,ece,du]
  have cu := nb3 ou
  have ov : N G U v = {b,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U v ≤ _
      simp [ebw,ebx,ewx,dv]
  have cv := nb3 ov
  obtain ⟨l,ml,awl,nld,nlv,ow⟩ := bad.third mw md mv adw.symm avw.symm evd.symm dw
  have cw := nb3 ow
  have kl := bad.kind ml
  have nwl := awl.ne
  have dl := sw ml awl nld.symm
  have exl : x ≠ l := fun eq => bad.girth.tri avw (eq.symm ▸ awl) avx.symm
  have sub : ({u,a,b,v,c,d,w,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), z' ∉ M → Hit G {b,d,e} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  let H := U \ ({u,a,b,v,c,d,w,e,f} : Finset V)
  have eqB : Boundary G U {u,a,b,v,c,d,w,e,f} = {x,l} := by
    ext i'
    rw [boundary_iff]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 100) only
  have hx : x ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rx : N G {u,a,b,v,c,d,w,e,f} x = {f,v} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gx := degree_delete G sub x
  rw [rx,card_insert_of_notMem (by simp [evf.symm]),card_singleton] at gx
  change deg G H x + 2 = deg G U x at gx
  have hl : l ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rl : N G {u,a,b,v,c,d,w,e,f} l = {w} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gl := degree_delete G sub l
  rw [rl,card_singleton] at gl
  change deg G H l + 1 = deg G U l at gl
  apply bad.free sub (by simp) _ ∅ (empty_subset _) (by rw [union_empty]; exact hd)
  · apply bad.avoid bad.ports3 sub (by simp) {x,l} (by simp [exl])
    intro i' mi' _ _
    rwa [eqB] at mi'
  have bill := (bad.change sub ∅ hl w rl).2.2 (by simp)
  have tx : delta G U M {u,a,b,v,c,d,w,e,f} ∅ x = 4 := by
    have d : deg G H x = 1 := by omega
    unfold delta
    rw [union_empty]
    change Gain G H M x - _ = 4
    simp [Gain,wt,d,dx,bare x mx]
  rw [eqB]
  rw [sum_insert (by simp [exl])]
  rw [sum_singleton]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({b,d,e} : Finset V).card = 3 := by simp [ebd,ebe,ede]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.starTouch (bad : Bad G U M) {u a b v c d w e f x : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x) (path3 : A1 G U v w)
    (neac : a ≠ c) (neae : a ≠ e) (nece : c ≠ e) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have vw := bad.redDiff path0 path1 neac
  have vx := bad.redDiff path0 path2 neae
  have wx := bad.redDiff path1 path2 nece
  have sv {z : V} := bad.starSide (x := z) path0 path1 path2 neac neae nece
  have sw {z : V} := bad.starSide (x := z) path1 path0 path2 neac.symm nece neae
  have nv : ¬ G.Adj v x := fun e => bad.starDouble path0 path1 path2 path3
    (by have := e.ne; unfold A3 at path0 path2; unfold A1; grind only) neac neae nece
  have nw : ¬ G.Adj w x := fun e => bad.starDouble path1 path0 path2 path3.rev
    (by have := e.ne; unfold A3 at path1 path2; unfold A1; grind only) neac.symm nece neae
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  obtain ⟨_,_,avw,_,_,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have eac : a ≠ c := by grind only
  have eae : a ≠ e := by grind only
  have ebd : b ≠ d := by grind only
  have ebw : b ≠ w := by grind only
  have ebe : b ≠ e := by grind only
  have evd : v ≠ d := by grind only
  have ece : c ≠ e := by grind only
  have ede : d ≠ e := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,c,e} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eac,eae,ece,du]
  have cu := nb3 ou
  obtain ⟨i,mi,avi,nib,niw,ov⟩ := bad.third mv mb mw abv.symm avw ebw dv
  have cv := nb3 ov
  have ki := bad.kind mi
  have nvi := avi.ne
  obtain ⟨j,mj,awj,njd,njv,ow⟩ := bad.third mw md mv adw.symm avw.symm evd.symm dw
  have cw := nb3 ow
  have kj := bad.kind mj
  have nwj := awj.ne
  have di := sv mi avi nib.symm
  have dj := sw mj awj njd.symm
  have eij : i ≠ j := by rintro rfl; exact bad.girth.tri avw awj avi.symm
  have sub : ({u,a,b,v,c,d,w,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), z' ∉ M → Hit G {b,d,e} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {i,j} {x} 3 bad.ports3
  · have e := card_le_two (a := i) (b := j); omega
  · intro z' hz' nh y' hy' ay
    have missb : ¬ G.Adj z' b := fun a' => nh (.inr ⟨b,by simp,a'⟩)
    have missd : ¬ G.Adj z' d := fun a' => nh (.inr ⟨d,by simp,a'⟩)
    have misse : ¬ G.Adj z' e := fun a' => nh (.inr ⟨e,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_singleton,card_insert_of_notMem (show i ∉ ({j} : Finset V) by simp [eij])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({b,d,e} : Finset V).card = 3 := by simp [ebd,ebe,ede]
    rw [sz']
    grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.starApart (bad : Bad G U M) {u a b v c d w e f x : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x)
    (neac : a ≠ c) (neae : a ≠ e) (nece : c ≠ e) (hp0 : ¬ G.Adj v w) (hp1 : ¬ G.Adj v x) (hp2 : ¬ G.Adj w x) (hp3 : ∀ i ∈ U, G.Adj v i → G.Adj w i → False) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have vw := bad.redDiff path0 path1 neac
  have vx := bad.redDiff path0 path2 neae
  have wx := bad.redDiff path1 path2 nece
  have sv {z : V} := bad.starSide (x := z) path0 path1 path2 neac neae nece
  have sw {z : V} := bad.starSide (x := z) path1 path0 path2 neac.symm nece neae
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have eac : a ≠ c := by grind only
  have eae : a ≠ e := by grind only
  have ebd : b ≠ d := by grind only
  have ebe : b ≠ e := by grind only
  have evw : v ≠ w := by grind only
  have ece : c ≠ e := by grind only
  have ede : d ≠ e := by grind only
  have lim := bad.limit
  have ou : N G U u = {a,c,e} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U u ≤ _
      simp [eac,eae,ece,du]
  have cu := nb3 ou
  obtain ⟨i,mi,j,mj,nib,njb,nij,avi,avj,ov⟩ := bad.fork mv mb abv.symm dv
  have cv := nb3 ov
  obtain ⟨k,mk,l,ml,nkd,nld,nkl,awk,awl,ow⟩ := bad.fork mw md adw.symm dw
  have cw := nb3 ow
  have di := sv mi avi nib.symm
  have dj := sv mj avj njb.symm
  have dk := sw mk awk nkd.symm
  have dl := sw ml awl nld.symm
  have sub : ({u,a,b,v,c,d,w,e,f} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f} : Finset V), z' ∉ M → Hit G {b,d,e} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  let H := U \ ({u,a,b,v,c,d,w,e,f} : Finset V)
  have eqB : Boundary G U {u,a,b,v,c,d,w,e,f} = {x,i,j,k,l} := by
    ext i'
    rw [boundary_iff]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 100) only
  have hx : x ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rx : N G {u,a,b,v,c,d,w,e,f} x = {f} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gx := degree_delete G sub x
  rw [rx,card_singleton] at gx
  change deg G H x + 1 = deg G U x at gx
  have hi : i ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have ri : N G {u,a,b,v,c,d,w,e,f} i = {v} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gi := degree_delete G sub i
  rw [ri,card_singleton] at gi
  change deg G H i + 1 = deg G U i at gi
  have hj : j ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rj : N G {u,a,b,v,c,d,w,e,f} j = {v} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gj := degree_delete G sub j
  rw [rj,card_singleton] at gj
  change deg G H j + 1 = deg G U j at gj
  have hk : k ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rk : N G {u,a,b,v,c,d,w,e,f} k = {w} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gk := degree_delete G sub k
  rw [rk,card_singleton] at gk
  change deg G H k + 1 = deg G U k at gk
  have hl : l ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rl : N G {u,a,b,v,c,d,w,e,f} l = {w} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gl := degree_delete G sub l
  rw [rl,card_singleton] at gl
  change deg G H l + 1 = deg G U l at gl
  apply bad.overpay sub (by simp) _ ∅ (empty_subset _) (by rw [union_empty]; exact hd) x hx
  · intro B hb cb hs
    by_contra n
    apply bad.sources bad.ports3 sub (by simp) {v,w} (by simp [evw]) B hb cb hs
    intro i' h' j' k' a'
    have m' := hb.1 h'
    simp only [mem_sdiff,mem_insert,mem_singleton] at m' k' ⊢
    grind (splits := 64) only
  have billx := (bad.change sub ∅ hx f rx).2.2 (by simp)
  have billi := (bad.change sub ∅ hi v ri).2.2 (by simp)
  have billj := (bad.change sub ∅ hj v rj).2.2 (by simp)
  have billk := (bad.change sub ∅ hk w rk).2.2 (by simp)
  have billl := (bad.change sub ∅ hl w rl).2.2 (by simp)
  rw [eqB]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton,sum_singleton]
  have sz' : ({b,d,e} : Finset V).card = 3 := by simp [ebd,ebe,ede]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.starHub (bad : Bad G U M) {u a b v c d w e f x i : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x) (path3 : A1 G U v i) (path4 : A1 G U w i) (path5 : A1 G U x i)
    (neac : a ≠ c) (neae : a ≠ e) (nece : c ≠ e) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have vw := bad.redDiff path0 path1 neac
  have vx := bad.redDiff path0 path2 neae
  have wx := bad.redDiff path1 path2 nece
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  obtain ⟨_,mi,avi,_,di,nd3⟩ := path3
  obtain ⟨_,_,awi,_,_,nd4⟩ := path4
  obtain ⟨_,_,axi,_,_,nd5⟩ := path5
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have ki := bad.kind mi
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have euv : u ≠ v := by grind only
  have euw : u ≠ w := by grind only
  have eux : u ≠ x := by grind only
  have evw : v ≠ w := by grind only
  have evx : v ≠ x := by grind only
  have ewx : w ≠ x := by grind only
  have lim := bad.limit
  have oi : N G U i = {v,w,x} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,memN]
      grind only
    · change deg G U i ≤ _
      simp [evw,evx,ewx,di]
  have ci := nb3 oi
  have sub : ({u,a,b,v,c,d,w,e,f,x,i} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf,mx,mi]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f,x,i} : Finset V), z' ∉ M → Hit G {u,v,w,x} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have ha : ∀ z' ∈ U \ {u,a,b,v,c,d,w,e,f,x,i}, ∀ y' ∈ ({u,a,b,v,c,d,w,e,f,x,i} : Finset V), G.Adj z' y' → Hit G {u,v,w,x} z' := by
    intro z' hz' y' hy' ay
    by_contra nh
    have missu : y' ≠ u := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missv : y' ≠ v := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missw : y' ≠ w := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    have missx : y' ≠ x := fun e => nh (.inr ⟨y',by simp [e],ay⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton] at hz' hy'
    grind (splits := 64) only
  apply bad.fail
  apply (bad.ih.cover bad.conn bad.valid sub (by simp) _ hd ha).weaken
  change W G U M - (∑ z' ∈ ({u,a,b,v,c,d,w,e,f,x,i} : Finset V), Gain G U M z') + 12 * (({u,v,w,x} : Finset V).card : ℤ) ≤ _
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton]
  have sz' : ({u,v,w,x} : Finset V).card = 4 := by simp [euv,euw,eux,evw,evx,ewx]
  rw [sz']
  grind (splits := 48) only

set_option maxHeartbeats 5000000 in
theorem Bad.starRing (bad : Bad G U M) {u a b v c d w e f x i j k : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U u c d w) (path2 : A3 G U u e f x) (path3 : A1 G U v i) (path4 : A1 G U w i) (path5 : A1 G U w j) (path6 : A1 G U x j) (path7 : A1 G U x k) (path8 : A1 G U v k)
    (neac : a ≠ c) (neae : a ≠ e) (nece : c ≠ e) (neij : i ≠ j) (neik : i ≠ k) (nejk : j ≠ k) (hp0 : ¬ G.Adj v w) (hp1 : ¬ G.Adj v x) (_hp2 : ¬ G.Adj w x) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have vw := bad.redDiff path0 path1 neac
  have vx := bad.redDiff path0 path2 neae
  have wx := bad.redDiff path1 path2 nece
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,auc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  obtain ⟨_,me,mf,mx,aue,aef,afx,_,de,df,dx,nd2⟩ := path2
  obtain ⟨_,mi,avi,_,di,nd3⟩ := path3
  obtain ⟨_,_,awi,_,_,nd4⟩ := path4
  obtain ⟨_,mj,awj,_,dj,nd5⟩ := path5
  obtain ⟨_,_,axj,_,_,nd6⟩ := path6
  obtain ⟨_,mk,axk,_,dk,nd7⟩ := path7
  obtain ⟨_,_,avk,_,_,nd8⟩ := path8
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ke := bad.kind me
  have kf := bad.kind mf
  have kx := bad.kind mx
  have ki := bad.kind mi
  have kj := bad.kind mj
  have kk := bad.kind mk
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mu md auc.symm acd (by grind only) dc
  have noc := bad.mark_far mu mc auc (dv := du)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have ce := bad.dt me mu mf aue.symm aef (by grind only) de
  have noe := bad.mark_far mu me aue (dv := du)
  have cf := bad.dt mf me mx aef.symm afx (by grind only) df
  have nof := bad.mark_far mx mf afx.symm (dv := dx)
  have indfe := bad.ind mf me aef.symm
  have euv : u ≠ v := by grind only
  have euw : u ≠ w := by grind only
  have eux : u ≠ x := by grind only
  have evw : v ≠ w := by grind only
  have evx : v ≠ x := by grind only
  have ewx : w ≠ x := by grind only
  have lim := bad.limit
  obtain ⟨l,ml,ail,nlv,nlw,oi⟩ := bad.third mi mv mw avi.symm awi.symm evw di
  have ci := nb3 oi
  have kl := bad.kind ml
  have nil := ail.ne
  obtain ⟨m,mm,ajm,nmw,nmx,oj⟩ := bad.third mj mw mx awj.symm axj.symm ewx dj
  have cj := nb3 oj
  have km := bad.kind mm
  have njm := ajm.ne
  obtain ⟨n,mn,akn,nnx,nnv,ok⟩ := bad.third mk mx mv axk.symm avk.symm evx.symm dk
  have ck := nb3 ok
  have kn := bad.kind mn
  have nkn := akn.ne
  have elm : l ≠ m := by rintro rfl; exact bad.girth.quad awi ail ajm.symm awj.symm nlw.symm neij
  have eln : l ≠ n := by rintro rfl; exact bad.girth.quad avi ail akn.symm avk.symm nlv.symm neik
  have emn : m ≠ n := by rintro rfl; exact bad.girth.quad axj ajm akn.symm axk.symm nmx.symm nejk
  have sub : ({u,a,b,v,c,d,w,e,f,x,i,j,k} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mv,mc,md,mw,me,mf,mx,mi,mj,mk]
  have hd : ∀ z' ∈ ({u,a,b,v,c,d,w,e,f,x,i,j,k} : Finset V), z' ∉ M → Hit G {u,v,w,x} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd ∅ {l,m,n} 3 bad.ports3
  · simp
  · intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have missw : ¬ G.Adj z' w := fun a' => nh (.inr ⟨w,by simp,a'⟩)
    have missx : ¬ G.Adj z' x := fun a' => nh (.inr ⟨x,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton,notMem_empty] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_empty,card_singleton,card_insert_of_notMem (show l ∉ ({m,n} : Finset V) by simp [elm,eln]),card_insert_of_notMem (show m ∉ ({n} : Finset V) by simp [emn])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v,w,x} : Finset V).card = 4 := by simp [euv,euw,eux,evw,evx,ewx]
    rw [sz']
    grind (splits := 48) only

theorem Bad.starLink (b : Bad G U M) {u a i v c d w e f t : V}
    (p : A3 G U u a i v) (q : A3 G U u c d w) (r : A3 G U u e f t)
    (ac : a ≠ c) (ae : a ≠ e) (ce : c ≠ e)
    (vw : ¬ G.Adj v w) (vt : ¬ G.Adj v t) (wt : ¬ G.Adj w t) :
    ∃ j, A1 G U v j ∧ A1 G U w j := by
  by_contra n
  apply b.starApart p q r ac ae ce vw vt wt
  intro j mj av aw
  have ne := b.redDiff p q ac
  have g := p
  have h := q
  unfold A3 at g h
  have nb := nb_cases (b.dist_two (x := i) (y := a) (z := v)
    (by grind only) (by grind only) (by grind only) (by have := @SimpleGraph.Adj.symm V G; grind only)
    (by grind only) (by grind only) (by grind only))
  simp only [mem_insert,mem_singleton] at nb
  have dj := b.starSide p q r ac ae ce mj av (by grind only)
  exact n ⟨j,⟨by grind only,mj,av,by grind only,dj,av.ne⟩,
    ⟨by grind only,mj,aw,by grind only,dj,aw.ne⟩⟩

theorem Bad.no_star (b : Bad G U M) {u a i v c d w e f t : V}
    (p : A3 G U u a i v) (q : A3 G U u c d w) (r : A3 G U u e f t)
    (ac : a ≠ c) (ae : a ≠ e) (ce : c ≠ e) : False := by
  have g := p
  have h := q
  have l := r
  unfold A3 at g h l
  have vw : ¬ G.Adj v w := fun m => b.starTouch p q r
    ⟨by grind only,by grind only,m,by grind only,by grind only,m.ne⟩ ac ae ce
  have vt : ¬ G.Adj v t := fun m => b.starTouch p r q
    ⟨by grind only,by grind only,m,by grind only,by grind only,m.ne⟩ ae ac ce.symm
  have wt : ¬ G.Adj w t := fun m => b.starTouch q r p
    ⟨by grind only,by grind only,m,by grind only,by grind only,m.ne⟩ ce ac.symm ae.symm
  obtain ⟨j,aj,bj⟩ := b.starLink p q r ac ae ce vw vt wt
  obtain ⟨k,bk,ck⟩ := b.starLink q r p ce ac.symm ae.symm wt
    (fun m => vw m.symm) (fun m => vt m.symm)
  obtain ⟨m,cm,am⟩ := b.starLink r p q ae.symm ce.symm ac
    (fun m => vt m.symm) (fun m => wt m.symm) vw
  have jk : j ≠ k := by intro E; subst k; exact b.starHub p q r aj bj ck ac ae ce
  have jm : j ≠ m := by intro E; subst m; exact b.starHub p q r aj bj cm ac ae ce
  have km : k ≠ m := by intro E; subst m; exact b.starHub p q r am bk ck ac ae ce
  exact b.starRing p q r aj bj bk ck cm am ac ae ce jk jm km vw vt wt

theorem Bad.middle (b : Bad G U M) {u a i v c d w : V}
    (p : A3 G U v a i u) (q : A3 G U v c d w) (ac : a ≠ c)
    (mx : x ∈ U) (ax : G.Adj v x) (n : x ≠ a) (m : x ≠ c) : deg G U x = 3 := by
  rcases b.redSide p mx ax with s|⟨j,y,s⟩
  · exact s
  · exact (b.no_star p q s ac n.symm m.symm).elim

set_option maxHeartbeats 5000000 in
theorem Bad.noPair (bad : Bad G U M) {u a b v c d w : V}
    (path0 : A3 G U u a b v) (path1 : A3 G U v c d w)
    (nebc : b ≠ c) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have uw := bad.redDiff path0.rev path1 nebc
  have mid {z : V} := bad.middle (x := z) path0.rev path1 nebc
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mc,md,mw,avc,acd,adw,_,dc,dd,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kc := bad.kind mc
  have kd := bad.kind md
  have kw := bad.kind mw
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mv md avc.symm acd (by grind only) dc
  have noc := bad.mark_far mv mc avc (dv := dv)
  have cd := bad.dt md mc mw acd.symm adw (by grind only) dd
  have nod := bad.mark_far mw md adw.symm (dv := dw)
  have inddc := bad.ind md mc acd.symm
  have eub : u ≠ b := by grind only
  have eav : a ≠ v := by grind only
  have eac : a ≠ c := by grind only
  have ebc : b ≠ c := by grind only
  have evd : v ≠ d := by grind only
  have ecw : c ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,avt,ntb,ntc,ov⟩ := bad.third mv mb mc abv.symm avc ebc dv
  have cv := nb3 ov
  have kt := bad.kind mt
  have nvt := avt.ne
  have dt := mid mt avt ntb ntc
  have ewt : w ≠ t := by
    intro e
    subst t
    exact bad.girth.quad avc acd adw avt.symm evd ecw
  have eut : u ≠ t := by
    intro e
    subst t
    exact bad.girth.quad aua aab abv avt eub eav
  have sub : ({a,b,v,c,d} : Finset V) ⊆ U := by simp [insert_subset_iff,ma,mb,mv,mc,md]
  have hd : ∀ z' ∈ ({a,b,v,c,d} : Finset V), z' ∉ M → Hit G {a,c} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {a,b,v,c,d}, ¬ Hit G {a,c} z' → ∀ y' ∈ ({a,b,v,c,d} : Finset V), G.Adj z' y' →
      (z' ∈ ({w,t} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({a,b,v,c,d} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missa : ¬ G.Adj z' a := fun a' => nh (.inr ⟨a,by simp,a'⟩)
    have missc : ¬ G.Adj z' c := fun a' => nh (.inr ⟨c,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {a,c} {w,t} 3 bad.ports3 (by simp [ewt])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  have good : u ∈ Covered G U {a,c} {a,b,v,c,d} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,a,by simp,by grind only⟩,.inr ⟨a,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {w,t} ⟨u,good⟩ aa ns
  · have size : ({w,t} : Finset V).card = 2 := by simp [ewt]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({a,c} : Finset V).card = 2 := by simp [eac]
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({w,t} : Finset V), ¬ Hit G {a,c} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {a,c} {a,b,v,c,d} ⊆ {u} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

theorem Bad.redBlack (b : Bad G U M) {u a i v : V} (p : A3 G U u a i v)
    (mx : x ∈ U) (ax : G.Adj u x) (n : a ≠ x) : deg G U x = 3 := by
  rcases b.redSide p mx ax with d|⟨j,y,h⟩
  · exact d
  · exact (b.noPair p.rev h n).elim

set_option maxHeartbeats 5000000 in
theorem Bad.ports4 (b : Bad G U M)  : AtLeast G U M 4 := by
  intro B su cc hs hn
  obtain ⟨p0,h0⟩ := hn
  obtain ⟨m0,d0⟩ := mem_filter.mp h0
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 cc (fun v hv => (hs.2 v hv).2) hs.1 p0 m0
  have sym := @SimpleGraph.Adj.symm V G
  have h0u := su m0
  have n0 := (hs.2 _ m0).1
  have m1 : p1 ∈ B := by simp [eq]
  have h1u := su m1
  have n1 := (hs.2 _ m1).1
  have k1 := b.dual h1u
  have m2 : p2 ∈ B := by simp [eq]
  have h2u := su m2
  have n2 := (hs.2 _ m2).1
  have k2 := b.dual h2u
  have m3 : p3 ∈ B := by simp [eq]
  have h3u := su m3
  have n3 := (hs.2 _ m3).1
  have k3 := b.dual h3u
  have m4 : p4 ∈ B := by simp [eq]
  have h4u := su m4
  have n4 := (hs.2 _ m4).1
  have k4 := b.dual h4u
  have m5 : p5 ∈ B := by simp [eq]
  have h5u := su m5
  have n5 := (hs.2 _ m5).1
  have k5 := b.dual h5u
  have m6 : p6 ∈ B := by simp [eq]
  have h6u := su m6
  have n6 := (hs.2 _ m6).1
  have k6 := b.dual h6u
  have e : (Ports G U B).card = ∑ i ∈ B, if deg G U i = 3 then 1 else 0 := by simp [Ports]
  rw [e,eq]
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06])]
  rw [sum_insert (by simp [e12,e13,e14,e15,e16])]
  rw [sum_insert (by simp [e23,e24,e25,e26])]
  rw [sum_insert (by simp [e34,e35,e36])]
  rw [sum_insert (by simp [e45,e46])]
  rw [sum_insert (by simp [e56])]
  rw [sum_singleton,if_pos d0]
  have lower := b.ports3 B su cc hs ⟨p0,h0⟩
  rw [e,eq] at lower
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06])] at lower
  rw [sum_insert (by simp [e12,e13,e14,e15,e16])] at lower
  rw [sum_insert (by simp [e23,e24,e25,e26])] at lower
  rw [sum_insert (by simp [e34,e35,e36])] at lower
  rw [sum_insert (by simp [e45,e46])] at lower
  rw [sum_insert (by simp [e56])] at lower
  rw [sum_singleton,if_pos d0] at lower
  have fail12 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A5 G U p2 p3 p4 p5 p6 p0 := by unfold A5; grind only
    exact b.no_long_green h
  have fail13 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p3 p4 p5 p6 p0 := by unfold A4; grind only
    exact b.no_black h
  have fail14 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A3 G U p1 p2 p3 p4 := by unfold A3; grind only
    have g : A3 G U p4 p5 p6 p0 := by unfold A3; grind only
    exact b.noPair h g (by grind only)
  have fail15 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p1 p2 p3 p4 p5 := by unfold A4; grind only
    exact b.no_black h
  have fail16 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A5 G U p1 p2 p3 p4 p5 p6 := by unfold A5; grind only
    exact b.no_long_green h
  have fail23 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p3 p4 p5 p6 p0 := by unfold A4; grind only
    exact b.no_black h
  have fail24 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    have g : A2 G U p2 p3 p4 := by unfold A2; grind only
    exact b.greenPair22 h.rev g (by grind only)
  have fail25 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p5 p6 p0 := by unfold A2; grind only
    have g : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.greenPair22 h.rev g (by grind only)
  have fail26 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A4 G U p2 p3 p4 p5 p6 := by unfold A4; grind only
    exact b.no_black h
  have fail34 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A3 G U p4 p5 p6 p0 := by unfold A3; grind only
    have g : A3 G U p0 p1 p2 p3 := by unfold A3; grind only
    exact b.noPair h g (by grind only)
  have fail35 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p3 p4 p5 := by unfold A2; grind only
    have g : A2 G U p5 p6 p0 := by unfold A2; grind only
    exact b.greenPair22 h.rev g (by grind only)
  have fail36 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A3 G U p0 p1 p2 p3 := by unfold A3; grind only
    have g : A3 G U p3 p4 p5 p6 := by unfold A3; grind only
    exact b.noPair h g (by grind only)
  have fail45 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p0 p1 p2 p3 p4 := by unfold A4; grind only
    exact b.no_black h
  have fail46 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A4 G U p0 p1 p2 p3 p4 := by unfold A4; grind only
    exact b.no_black h
  have fail56 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 3) := by
    intro q
    have h : A5 G U p0 p1 p2 p3 p4 p5 := by unfold A5; grind only
    exact b.no_long_green h
  grind (splits := 100) only

/-! ## Step 3. Propagating green endpoints along black edges -/

set_option maxHeartbeats 5000000 in
theorem Bad.greenBlack (bad : Bad G U M) {u h v w : V}
    (path0 : A2 G U u h v) (path1 : A1 G U v w)
    (hp0 : ∀ i ∈ U, G.Adj w i → deg G U i = 3) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have sv {z : V} := bad.greenSide (x := z) path0.rev
  obtain ⟨mu,mh,mv,auh,ahv,du,dh,dv,nd0⟩ := path0
  obtain ⟨_,mw,avw,_,dw,nd1⟩ := path1
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kw := bad.kind mw
  have ch := bad.dt mh mu mv auh.symm ahv (by grind only) dh
  have noh := bad.mark_far mu mh auh (dv := du)
  have euv : u ≠ v := by grind only
  have ehw : h ≠ w := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,avt,nth,ntw,ov⟩ := bad.third mv mh mw ahv.symm avw ehw dv
  have cv := nb3 ov
  have kt := bad.kind mt
  have nvt := avt.ne
  obtain ⟨i,mi,j,mj,niv,njv,nij,awi,awj,ow⟩ := bad.fork mw mv avw.symm dw
  have cw := nb3 ow
  have dt := sv mt avt nth.symm
  have di := hp0 i mi awi
  have dj := hp0 j mj awj
  have eij := nij
  have eui : u ≠ i := by
    rintro rfl
    exact bad.girth.quad auh ahv avw awi euv ehw
  have euj : u ≠ j := by
    rintro rfl
    exact bad.girth.quad auh ahv avw awj euv ehw
  have sub : ({h,v,w} : Finset V) ⊆ U := by simp [insert_subset_iff,mh,mv,mw]
  have hd : ∀ z' ∈ ({h,v,w} : Finset V), z' ∉ M → Hit G {v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {h,v,w}, ¬ Hit G {v} z' → ∀ y' ∈ ({h,v,w} : Finset V), G.Adj z' y' →
      (z' ∈ ({u,i,j} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({h,v,w} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {v} {u,i,j} 4 bad.ports4 (by simp [eui,euj,eij])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  have good : t ∈ Covered G U {v} {h,v,w} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,v,by simp,by grind only⟩,.inr ⟨v,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {u,i,j} ⟨t,good⟩ aa ns
  · have size : ({u,i,j} : Finset V).card = 3 := by simp [eui,euj,eij]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({v} : Finset V).card = 1 := by simp
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({u,i,j} : Finset V), ¬ Hit G {v} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {v} {h,v,w} ⊆ {t} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

theorem Bad.greenNext (b : Bad G U M) {u h v w : V} (p : A2 G U u h v) (q : A1 G U v w) :
    ∃ z ∈ U, G.Adj w z ∧ deg G U z = 2 := by
  by_contra n
  exact b.greenBlack p q (fun z mz a => (b.dual mz).resolve_left
    (fun d => n ⟨z,mz,a,d⟩))

set_option maxHeartbeats 5000000 in
theorem Bad.nextRed (bad : Bad G U M) {u h v w p q x : V}
    (path0 : A2 G U u h v) (path1 : A1 G U v w) (path2 : A3 G U w p q x)
    (hp0 : ¬ G.Adj u x) : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have sv {z : V} := bad.greenSide (x := z) path0.rev
  have sw {z : V} := bad.redBlack (x := z) path2
  have sx {z : V} := bad.redBlack (x := z) path2.rev
  have diff : u ≠ x := by intro e; subst x; exact bad.noMixed path0.rev path2.rev
  obtain ⟨mu,mh,mv,auh,ahv,du,dh,dv,nd0⟩ := path0
  obtain ⟨_,mw,avw,_,dw,nd1⟩ := path1
  obtain ⟨_,mp,mq,mx,awp,apq,aqx,_,dp,dq,dx,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kp := bad.kind mp
  have kq := bad.kind mq
  have kx := bad.kind mx
  have ch := bad.dt mh mu mv auh.symm ahv (by grind only) dh
  have noh := bad.mark_far mu mh auh (dv := du)
  have cp := bad.dt mp mw mq awp.symm apq (by grind only) dp
  have nop := bad.mark_far mw mp awp (dv := dw)
  have cq := bad.dt mq mp mx apq.symm aqx (by grind only) dq
  have noq := bad.mark_far mx mq aqx.symm (dv := dx)
  have indqp := bad.ind mq mp apq.symm
  have euv : u ≠ v := by grind only
  have ehw : h ≠ w := by grind only
  have evp : v ≠ p := by grind only
  have evq : v ≠ q := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,avt,nth,ntw,ov⟩ := bad.third mv mh mw ahv.symm avw ehw dv
  have cv := nb3 ov
  have kt := bad.kind mt
  have nvt := avt.ne
  obtain ⟨b,mb,awb,nbv,nbp,ow⟩ := bad.third mw mv mp avw.symm awp evp dw
  have cw := nb3 ow
  have kb := bad.kind mb
  have nwb := awb.ne
  obtain ⟨i,mi,j,mj,niq,njq,nij,axi,axj,ox⟩ := bad.fork mx mq aqx.symm dx
  have cx := nb3 ox
  have dt := sv mt avt nth.symm
  have db := sw mb awb nbp.symm
  have di := sx mi axi niq.symm
  have dj := sx mj axj njq.symm
  have eij := nij
  have eui : u ≠ i := by grind only
  have euj : u ≠ j := by grind only
  have eub : u ≠ b := by rintro rfl; exact bad.girth.quad auh ahv avw awb euv ehw
  have ebi : b ≠ i := by rintro rfl; exact bad.girth.pent awp apq aqx axi awb.symm
  have ebj : b ≠ j := by rintro rfl; exact bad.girth.pent awp apq aqx axj awb.symm
  have sub : ({h,v,w,p,q,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mh,mv,mw,mp,mq,mx]
  have hd : ∀ z' ∈ ({h,v,w,p,q,x} : Finset V), z' ∉ M → Hit G {v,q} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {h,v,w,p,q,x}, ¬ Hit G {v,q} z' → ∀ y' ∈ ({h,v,w,p,q,x} : Finset V), G.Adj z' y' →
      (z' ∈ ({u,b,i,j} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({h,v,w,p,q,x} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    have missq : ¬ G.Adj z' q := fun a' => nh (.inr ⟨q,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns : ∀ B, Closed G (U \ {h,v,w,p,q,x}) B → Conn G B → ¬ Seven G B (M ∪ Covered G U {v,q} {h,v,w,p,q,x}) := by
    intro B hb cb hs
    have eq := bad.full bad.ports4 sub (by simp) {v,q} {u,b,i,j} (by simp [eub,eui,euj,ebi,ebj,eij])
      (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1) B hb cb hs
    have subB := hb.1.trans (sdiff_subset : U \ {h,v,w,p,q,x} ⊆ U)
    have m' : i ∈ B := (mem_filter.mp (show i ∈ Ports G U B by simp [eq])).1
    have n' : j ∈ B := (mem_filter.mp (show j ∈ Ports G U B by simp [eq])).1
    exact nij (hs.separate cb bad.girth m' n' (fun h' => (mem_sdiff.mp (hb.1 h')).2
      (show x ∈ ({h,v,w,p,q,x} : Finset V) by simp)) axi axj)
  have good : t ∈ Covered G U {v,q} {h,v,w,p,q,x} := by
    apply cov_iff.mpr
    refine ⟨boundary_iff.mpr ⟨?_,v,by simp,by grind only⟩,.inr ⟨v,by simp,by grind only⟩⟩
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 64) only
  apply bad.win_few sub (by simp) _ hd {u,b,i,j} ⟨t,good⟩ aa ns
  · have size : ({u,b,i,j} : Finset V).card = 4 := by simp [eub,eui,euj,ebi,ebj,eij]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({v,q} : Finset V).card = 2 := by simp [evq]
    rw [sz']
    grind (splits := 48) only
  · intro i' hi'
    simp only [mem_sdiff,mem_insert,mem_singleton] at hi'
    grind only
  · intro tight
    have hh : ∀ y' ∈ ({u,b,i,j} : Finset V), ¬ Hit G {v,q} y' := fun y' h' => (tight y' h').2
    have ss : Covered G U {v,q} {h,v,w,p,q,x} ⊆ {t} := by
      intro i' hi'
      obtain ⟨hb,hit⟩ := cov_iff.mp hi'
      obtain ⟨m',j',h',a'⟩ := boundary_iff.mp hb
      simp only [mem_insert,mem_singleton,mem_sdiff] at m' h' hh ⊢
      grind (splits := 100) only
    exact (card_le_card ss).trans (by simp)

set_option maxHeartbeats 5000000 in
theorem Bad.mixedSeven (bad : Bad G U M) {u h v w p q x : V}
    (path0 : A2 G U u h v) (path1 : A1 G U v w) (path2 : A3 G U w p q x) (path3 : A1 G U u x)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have p0 := path0
  have su {z : V} := bad.greenSide (x := z) path0
  have sv {z : V} := bad.greenSide (x := z) path0.rev
  have sw {z : V} := bad.redBlack (x := z) path2
  have sx {z : V} := bad.redBlack (x := z) path2.rev
  obtain ⟨mu,mh,mv,auh,ahv,du,dh,dv,nd0⟩ := path0
  obtain ⟨_,mw,avw,_,dw,nd1⟩ := path1
  obtain ⟨_,mp,mq,mx,awp,apq,aqx,_,dp,dq,dx,nd2⟩ := path2
  obtain ⟨_,_,aux,_,_,nd3⟩ := path3
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kh := bad.kind mh
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kp := bad.kind mp
  have kq := bad.kind mq
  have kx := bad.kind mx
  have ch := bad.dt mh mu mv auh.symm ahv (by grind only) dh
  have noh := bad.mark_far mu mh auh (dv := du)
  have cp := bad.dt mp mw mq awp.symm apq (by grind only) dp
  have nop := bad.mark_far mw mp awp (dv := dw)
  have cq := bad.dt mq mp mx apq.symm aqx (by grind only) dq
  have noq := bad.mark_far mx mq aqx.symm (dv := dx)
  have indqp := bad.ind mq mp apq.symm
  have euv : u ≠ v := by grind only
  have euq : u ≠ q := by grind only
  have ehw : h ≠ w := by grind only
  have ehx : h ≠ x := by grind only
  have evp : v ≠ p := by grind only
  have evq : v ≠ q := by grind only
  have lim := bad.limit
  obtain ⟨a,ma,aua,nah,nax,ou⟩ := bad.third mu mh mx auh aux ehx du
  have cu := nb3 ou
  have ka := bad.kind ma
  have nua := aua.ne
  obtain ⟨t,mt,avt,nth,ntw,ov⟩ := bad.third mv mh mw ahv.symm avw ehw dv
  have cv := nb3 ov
  have kt := bad.kind mt
  have nvt := avt.ne
  obtain ⟨b,mb,awb,nbv,nbp,ow⟩ := bad.third mw mv mp avw.symm awp evp dw
  have cw := nb3 ow
  have kb := bad.kind mb
  have nwb := awb.ne
  obtain ⟨c,mc,axc,ncq,ncu,ox⟩ := bad.third mx mq mu aqx.symm aux.symm euq.symm dx
  have cx := nb3 ox
  have kc := bad.kind mc
  have nxc := axc.ne
  have da := su ma aua nah.symm
  have dt := sv mt avt nth.symm
  have db := sw mb awb nbp.symm
  have dc := sx mc axc ncq.symm
  have etb : t ≠ b := by rintro rfl; exact bad.girth.tri avw awb avt.symm
  have etc : t ≠ c := by rintro rfl; exact bad.girth.pent auh ahv avt axc.symm aux.symm
  have ebc : b ≠ c := by rintro rfl; exact bad.girth.pent awp apq aqx axc awb.symm
  have eat : a ≠ t := by rintro rfl; exact bad.girth.quad auh ahv avt aua.symm euv nah.symm
  have eab : a ≠ b := by rintro rfl; exact bad.girth.pent auh ahv avw awb aua.symm
  have eac : a ≠ c := by rintro rfl; exact bad.girth.tri aux axc aua.symm
  obtain ⟨z,mz,aaz,dz⟩ := bad.greenNext p0.rev ⟨mu,ma,aua,du,da,aua.ne⟩
  have eua : u ≠ a := by grind (splits := 64) only
  have eut : u ≠ t := by grind (splits := 64) only
  have eub : u ≠ b := by grind (splits := 64) only
  have euc : u ≠ c := by grind (splits := 64) only
  have sub : ({h,v,w,p,q,x} : Finset V) ⊆ U := by simp [insert_subset_iff,mh,mv,mw,mp,mq,mx]
  have hd : ∀ z' ∈ ({h,v,w,p,q,x} : Finset V), z' ∉ M → Hit G {v,q} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  let H := U \ ({h,v,w,p,q,x} : Finset V)
  have eqB : Boundary G U {h,v,w,p,q,x} = {u,t,b,c} := by
    ext i'
    rw [boundary_iff]
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind (splits := 100) only
  have hu : u ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have ru : N G {h,v,w,p,q,x} u = {h,x} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gu := degree_delete G sub u
  rw [ru,card_insert_of_notMem (by simp [ehx]),card_singleton] at gu
  change deg G H u + 2 = deg G U u at gu
  have ht : t ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rt : N G {h,v,w,p,q,x} t = {v} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gt := degree_delete G sub t
  rw [rt,card_singleton] at gt
  change deg G H t + 1 = deg G U t at gt
  have hb : b ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rb : N G {h,v,w,p,q,x} b = {w} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gb := degree_delete G sub b
  rw [rb,card_singleton] at gb
  change deg G H b + 1 = deg G U b at gb
  have hc : c ∈ H := by
    simp only [H,mem_sdiff,mem_insert,mem_singleton]
    grind only
  have rc : N G {h,v,w,p,q,x} c = {x} := by
    ext i'
    rw [memN]
    simp only [mem_insert,mem_singleton]
    grind (splits := 100) only
  have gc := degree_delete G sub c
  rw [rc,card_singleton] at gc
  change deg G H c + 1 = deg G U c at gc
  have ts : ({t} : Finset V) ⊆ Boundary G U {h,v,w,p,q,x} := by simp [eqB]
  have val := bad.valid.add_marks sub ts
  have ns : ∀ B, Closed G H B → Conn G B → ¬ Seven G B (M ∪ {t}) := by
    apply bad.avoid bad.ports4 sub (by simp) {u,b,c} (by simp [eub,euc,ebc])
    intro i' h' n' _
    rw [eqB] at h'
    simp only [mem_insert,mem_singleton] at h' n' ⊢
    grind only
  have ha : a ∈ H := by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only
  have hz : z ∈ H := by simp only [H,mem_sdiff,mem_insert,mem_singleton]; grind only
  have ga : deg G H a = 3 := by
    unfold deg
    rw [offBoundary ha (by rw [eqB]; simp [eua.symm,eat,eab,eac])]
    exact da
  have gz : deg G H z = 2 := by
    unfold deg
    rw [offBoundary hz (by rw [eqB]; simp only [mem_insert,mem_singleton]; grind only)]
    exact dz
  have low (i') (mi' : i' ∈ H) (n' : i' ≠ u) : 2 ≤ deg G H i' := by
    by_cases g' : i' ∈ Boundary G U {h,v,w,p,q,x}
    · rw [eqB] at g'
      simp only [mem_insert,mem_singleton] at g'
      grind only
    unfold deg
    rw [offBoundary mi' g']
    exact bad.low (mem_sdiff.mp mi').1
  have rest : Bound G H (M ∪ {t}) (W G H (M ∪ {t}) - 3) := by
    apply bad.ih.at_vertex (sdiff_ssubset sub (by simp)) val ns hu
    intro C hc cc m'
    have ca := hc.2 u m' a ha aua
    have cz := hc.2 a ca z hz aaz
    have leaf : Leaf G C (M ∪ {t}) u a := by
      refine ⟨cc,val.restrict hc.1,m',by simp [bare u mu,eut],?_,?_⟩
      · rw [hc.nb m']
        ext i'
        simp only [memN,mem_sdiff,mem_insert,mem_singleton]
        grind only
      intro i' m'' n'
      unfold deg
      rw [hc.nb m'']
      exact low _ (hc.1 m'') n'
    exact (bad.ih.down (hc.1.trans sdiff_subset)).L3 bad.girth leaf
      (by unfold deg; rw [hc.nb ca]; exact ga) cz
      (by simp only [mem_union,mem_singleton]; grind only) aaz
      (by unfold deg; rw [hc.nb cz]; exact gz)
  apply bad.rebate sub _ {t} ts hd (by
    intro i' m'
    rw [mem_singleton] at m'
    subst i'
    exact .inr ⟨v,by simp,avt.symm⟩) rest
  have billt := (bad.change sub {t} ht v rt).2.1 (by simp)
  have billb := (bad.change sub {t} hb w rb).2.2 (by simp [etb.symm])
  have billc := (bad.change sub {t} hc x rc).2.2 (by simp [etc.symm])
  have billu : delta G U M {h,v,w,p,q,x} {t} u = 4 := by
    have d : deg G H u = 1 := by omega
    change Gain G H (M ∪ {t}) u - Gain G U M u = 4
    simp [Gain,wt,d,du,bare u mu,eut]
  rw [eqB]
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
  rw [sum_singleton,sum_singleton]
  have sz' : ({v,q} : Finset V).card = 2 := by simp [evq]
  rw [sz']
  grind (splits := 48) only

theorem Bad.nextGreen (b : Bad G U M) {u h v w : V} (p : A2 G U u h v) (q : A1 G U v w) :
    ∃ a t, A2 G U w a t := by
  obtain ⟨z,mz,az,dz⟩ := b.greenNext p q
  have r := q
  unfold A1 at r
  rcases b.short (by grind only : w ∈ U) mz (by grind only) az with s|s|⟨j,x,s⟩
  · unfold A1 at s; grind only
  · exact ⟨z,s⟩
  · by_cases e : G.Adj u x
    · apply False.elim
      apply b.mixedSeven p q s
      have := e.ne
      unfold A2 at p
      unfold A3 at s
      unfold A1
      grind only
    exact (b.nextRed p q s e).elim

theorem Bad.noGreen (b : Bad G U M) {u h v : V} (p : A2 G U u h v) : False := by
  classical
  let P := fun x => (∃ a t, A2 G U x a t) ∨ ∃ s t, A2 G U s x t
  have sym := @SimpleGraph.Adj.symm V G
  have step (i) (mi : i ∈ U) (pi : P i) (j) (mj : j ∈ U) (a : G.Adj i j) : P j := by
    rcases pi with ⟨s,t,q⟩|⟨s,t,q⟩
    · by_cases e : s = j
      · subst j; exact .inr ⟨i,t,q⟩
      exact .inl (b.nextGreen q.rev ⟨mi,mj,a,by unfold A2 at q; grind only,
        b.greenSide q mj a e,a.ne⟩)
    · have r := q
      unfold A2 at r
      have m := nb_cases (b.dist_two mi (show s ∈ U by grind only) (show t ∈ U by grind only)
        (by grind only) (by grind only) (by grind only) (by grind only)) j mj a.symm
      rcases mem_insert.mp m with e|e
      · subst j; exact .inl ⟨i,t,q⟩
      rw [mem_singleton] at e
      subst j
      exact .inl ⟨i,s,q.rev⟩
  have mu : u ∈ U := by unfold A2 at p; grind only
  have eq : U.filter P = U := b.conn.2 _ ⟨filter_subset ..,fun i m j h a =>
    mem_filter.mpr ⟨h,step i (mem_filter.mp m).1 (mem_filter.mp m).2 j h a⟩⟩
    ⟨u,mem_filter.mpr ⟨mu,.inl ⟨h,v,p⟩⟩⟩
  have allP (i) (m : i ∈ U) : P i :=
    (mem_filter.mp (show i ∈ U.filter P by rw [eq]; exact m)).2
  let D := U.filter (fun i => deg G U i = 2)
  have limit (i) (m : i ∈ U) :
      4 * ((N G D i).card : ℤ) + (if i ∈ D then 4 else 0) ≤ Gain G U M i := by
    have kind := b.kind m
    rcases allP i m with ⟨s,t,q⟩|⟨s,t,q⟩
    · have r := q
      unfold A2 at r
      have sub : N G D i ⊆ {s} := by
        intro j hj
        obtain ⟨a,d⟩ := memN.mp hj
        obtain ⟨mj,dj⟩ := mem_filter.mp a
        rw [mem_singleton]
        exact by_contra fun e => by have := b.greenSide q mj d (Ne.symm e); omega
      have l := card_le_card sub
      rw [card_singleton] at l
      have n : i ∉ D := by simp only [D,mem_filter]; grind only
      rw [if_neg n]
      grind only
    · unfold A2 at q
      have emp : N G D i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨a,d⟩ := memN.mp hj
        obtain ⟨mj,dj⟩ := mem_filter.mp a
        have h' := nb_cases (b.dist_two m (show s ∈ U by grind only) (show t ∈ U by grind only)
          (by grind only) (by grind only) (by grind only) (by grind only)) j mj d.symm
        simp only [mem_insert,mem_singleton] at h'
        grind only
      rw [emp,card_empty]
      split <;> grind only
  apply b.fail
  refine ⟨D,?_,?_⟩
  · intro i m _
    rcases allP i m with ⟨s,t,q⟩|⟨s,t,q⟩
    · unfold A2 at q
      exact .inr ⟨s,mem_filter.mpr ⟨by grind only,by grind only⟩,by grind only⟩
    unfold A2 at q
    exact .inl (mem_filter.mpr ⟨m,by grind only⟩)
  have l := sum_le_sum limit
  have eqD : U.filter (fun i => i ∈ D) = D :=
    by ext i; simp only [D,mem_filter]; tauto
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,eqD,nsmul_eq_mul,
    ← Nat.cast_sum,cut_count] at l
  have count : ∑ z ∈ D, (N G U z).card = D.card * 2 := by
    rw [sum_congr rfl (g := fun _ => 2) (fun i m => (mem_filter.mp m).2),sum_const,smul_eq_mul]
  rw [count] at l
  rw [b.zero]
  change _ ≤ (∑ i ∈ U, Gain G U M i) - 0
  omega

set_option maxHeartbeats 5000000 in
theorem Bad.ports5 (b : Bad G U M)  : AtLeast G U M 5 := by
  intro B su cc hs hn
  obtain ⟨p0,h0⟩ := hn
  obtain ⟨m0,d0⟩ := mem_filter.mp h0
  obtain ⟨p1,p2,p3,p4,p5,p6,eq,e01,e02,e03,e04,e05,e06,e12,e13,e14,e15,e16,e23,e24,e25,e26,e34,e35,e36,e45,e46,e56,a0,a1,a2,a3,a4,a5,a6⟩ := ring7 cc (fun v hv => (hs.2 v hv).2) hs.1 p0 m0
  have sym := @SimpleGraph.Adj.symm V G
  have h0u := su m0
  have n0 := (hs.2 _ m0).1
  have m1 : p1 ∈ B := by simp [eq]
  have h1u := su m1
  have n1 := (hs.2 _ m1).1
  have k1 := b.dual h1u
  have m2 : p2 ∈ B := by simp [eq]
  have h2u := su m2
  have n2 := (hs.2 _ m2).1
  have k2 := b.dual h2u
  have m3 : p3 ∈ B := by simp [eq]
  have h3u := su m3
  have n3 := (hs.2 _ m3).1
  have k3 := b.dual h3u
  have m4 : p4 ∈ B := by simp [eq]
  have h4u := su m4
  have n4 := (hs.2 _ m4).1
  have k4 := b.dual h4u
  have m5 : p5 ∈ B := by simp [eq]
  have h5u := su m5
  have n5 := (hs.2 _ m5).1
  have k5 := b.dual h5u
  have m6 : p6 ∈ B := by simp [eq]
  have h6u := su m6
  have n6 := (hs.2 _ m6).1
  have k6 := b.dual h6u
  have e : (Ports G U B).card = ∑ i ∈ B, if deg G U i = 3 then 1 else 0 := by simp [Ports]
  rw [e,eq]
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06])]
  rw [sum_insert (by simp [e12,e13,e14,e15,e16])]
  rw [sum_insert (by simp [e23,e24,e25,e26])]
  rw [sum_insert (by simp [e34,e35,e36])]
  rw [sum_insert (by simp [e45,e46])]
  rw [sum_insert (by simp [e56])]
  rw [sum_singleton,if_pos d0]
  have lower := b.ports4 B su cc hs ⟨p0,h0⟩
  rw [e,eq] at lower
  rw [sum_insert (by simp [e01,e02,e03,e04,e05,e06])] at lower
  rw [sum_insert (by simp [e12,e13,e14,e15,e16])] at lower
  rw [sum_insert (by simp [e23,e24,e25,e26])] at lower
  rw [sum_insert (by simp [e34,e35,e36])] at lower
  rw [sum_insert (by simp [e45,e46])] at lower
  rw [sum_insert (by simp [e56])] at lower
  rw [sum_singleton,if_pos d0] at lower
  have fail123 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 3 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A4 G U p3 p4 p5 p6 p0 := by unfold A4; grind only
    exact b.no_black h
  have fail124 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p2 p3 p4 := by unfold A2; grind only
    exact b.noGreen h
  have fail125 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p5 p6 p0 := by unfold A2; grind only
    exact b.noGreen h
  have fail126 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A4 G U p2 p3 p4 p5 p6 := by unfold A4; grind only
    exact b.no_black h
  have fail134 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p1 p2 p3 := by unfold A2; grind only
    exact b.noGreen h
  have fail135 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p1 p2 p3 := by unfold A2; grind only
    exact b.noGreen h
  have fail136 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p1 p2 p3 := by unfold A2; grind only
    exact b.noGreen h
  have fail145 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p5 p6 p0 := by unfold A2; grind only
    exact b.noGreen h
  have fail146 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p4 p5 p6 := by unfold A2; grind only
    exact b.noGreen h
  have fail156 : ¬ (deg G U p1 = 3 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 3) := by
    intro q
    have h : A4 G U p1 p2 p3 p4 p5 := by unfold A4; grind only
    exact b.no_black h
  have fail234 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 3 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail235 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail236 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail245 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail246 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail256 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 3 ∧ deg G U p3 = 2 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p0 p1 p2 := by unfold A2; grind only
    exact b.noGreen h
  have fail345 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 3 ∧ deg G U p5 = 3 ∧ deg G U p6 = 2) := by
    intro q
    have h : A2 G U p5 p6 p0 := by unfold A2; grind only
    exact b.noGreen h
  have fail346 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 3 ∧ deg G U p5 = 2 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p4 p5 p6 := by unfold A2; grind only
    exact b.noGreen h
  have fail356 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 3 ∧ deg G U p4 = 2 ∧ deg G U p5 = 3 ∧ deg G U p6 = 3) := by
    intro q
    have h : A2 G U p3 p4 p5 := by unfold A2; grind only
    exact b.noGreen h
  have fail456 : ¬ (deg G U p1 = 2 ∧ deg G U p2 = 2 ∧ deg G U p3 = 2 ∧ deg G U p4 = 3 ∧ deg G U p5 = 3 ∧ deg G U p6 = 3) := by
    intro q
    have h : A4 G U p0 p1 p2 p3 p4 := by unfold A4; grind only
    exact b.no_black h
  grind (splits := 100) only

/-! ## Step 4. Excluding the last red path -/

set_option maxHeartbeats 5000000 in
theorem Bad.redAdjacent (bad : Bad G U M) {u a b v w c d x : V}
    (path0 : A3 G U u a b v) (path1 : A1 G U u w) (path2 : A3 G U w c d x)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have su {z : V} := bad.redBlack (x := z) path0
  have sw {z : V} := bad.redBlack (x := z) path2
  have vx : b ≠ d → v ≠ x := by
    intro ne e
    subst x
    exact bad.noPair path0 path2.rev ne
  obtain ⟨mu,ma,mb,mv,aua,aab,abv,du,da,db,dv,nd0⟩ := path0
  obtain ⟨_,mw,auw,_,dw,nd1⟩ := path1
  obtain ⟨_,mc,md,mx,awc,acd,adx,_,dc,dd,dx,nd2⟩ := path2
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have ka := bad.kind ma
  have kb := bad.kind mb
  have kv := bad.kind mv
  have kw := bad.kind mw
  have kc := bad.kind mc
  have kd := bad.kind md
  have kx := bad.kind mx
  have ca := bad.dt ma mu mb aua.symm aab (by grind only) da
  have noa := bad.mark_far mu ma aua (dv := du)
  have cb := bad.dt mb ma mv aab.symm abv (by grind only) db
  have nob := bad.mark_far mv mb abv.symm (dv := dv)
  have indba := bad.ind mb ma aab.symm
  have cc := bad.dt mc mw md awc.symm acd (by grind only) dc
  have noc := bad.mark_far mw mc awc (dv := dw)
  have cd := bad.dt md mc mx acd.symm adx (by grind only) dd
  have nod := bad.mark_far mx md adx.symm (dv := dx)
  have inddc := bad.ind md mc acd.symm
  have eub : u ≠ b := by grind only
  have euc : u ≠ c := by grind only
  have eav : a ≠ v := by grind only
  have eaw : a ≠ w := by grind only
  have eac : a ≠ c := by grind only
  have evx : v ≠ x := by grind only
  have ewd : w ≠ d := by grind only
  have ecx : c ≠ x := by grind only
  have lim := bad.limit
  obtain ⟨t,mt,aut,nta,ntw,ou⟩ := bad.third mu ma mw aua auw eaw du
  have cu := nb3 ou
  have kt := bad.kind mt
  have nut := aut.ne
  obtain ⟨i,mi,awi,niu,nic,ow⟩ := bad.third mw mu mc auw.symm awc euc dw
  have cw := nb3 ow
  have ki := bad.kind mi
  have nwi := awi.ne
  have dt := su mt aut nta.symm
  have di := sw mi awi nic.symm
  have eti : t ≠ i := by rintro rfl; exact bad.girth.tri auw awi aut.symm
  have evt : v ≠ t := by rintro rfl; exact bad.girth.quad aua aab abv aut.symm eub eav
  have evi : v ≠ i := by rintro rfl; exact bad.girth.pent aua aab abv awi.symm auw.symm
  have ext' : x ≠ t := by rintro rfl; exact bad.girth.pent awc acd adx aut.symm auw
  have exi : x ≠ i := by rintro rfl; exact bad.girth.quad awc acd adx awi.symm ewd ecx
  have ext := ext'
  have sub : ({u,a,b,w,c,d} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,ma,mb,mw,mc,md]
  have hd : ∀ z' ∈ ({u,a,b,w,c,d} : Finset V), z' ∉ M → Hit G {a,c} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  apply bad.budget sub (by simp) _ hd {v,x,t,i} ∅ 5 bad.ports5
  · simp [evx,evt,evi,ext,exi,eti]
  · intro z' hz' nh y' hy' ay
    have missa : ¬ G.Adj z' a := fun a' => nh (.inr ⟨a,by simp,a'⟩)
    have missc : ¬ G.Adj z' c := fun a' => nh (.inr ⟨c,by simp,a'⟩)
    simp only [mem_sdiff,mem_insert,mem_singleton,notMem_empty] at hz' hy' ⊢
    grind (splits := 100) only
  · simp only [card_empty,card_singleton,card_insert_of_notMem (show v ∉ ({x,t,i} : Finset V) by simp [evx,evt,evi]),card_insert_of_notMem (show x ∉ ({t,i} : Finset V) by simp [ext,exi]),card_insert_of_notMem (show t ∉ ({i} : Finset V) by simp [eti])]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({a,c} : Finset V).card = 2 := by simp [eac]
    rw [sz']
    grind (splits := 48) only

theorem Bad.beyond (b : Bad G U M) {u a i v w : V} (p : A3 G U u a i v)
    (q : A1 G U u w) (mx : x ∈ U) (ax : G.Adj w x) : deg G U x = 3 := by
  have r := q
  unfold A1 at r
  rcases b.short (by grind only : w ∈ U) mx (by grind only) ax with s|⟨z,s⟩|⟨z,t,s⟩
  · unfold A1 at s; grind only
  · exact (b.noGreen s).elim
  · exact (b.redAdjacent p q s).elim

set_option maxHeartbeats 5000000 in
theorem Bad.noRed (bad : Bad G U M) {u p q v : V}
    (path0 : A3 G U u p q v)
     : False := by
  have tri := @NoShortCycles.tri V G bad.girth
  have quad := @NoShortCycles.quad V G bad.girth
  have pent := @NoShortCycles.pent V G bad.girth
  have ir := @SimpleGraph.Adj.ne V G
  have bare := bad.unmarked
  have zero := bad.zero
  have red := path0
  have su {z : V} := bad.redBlack (x := z) path0
  have sv {z : V} := bad.redBlack (x := z) path0.rev
  obtain ⟨mu,mp,mq,mv,aup,apq,aqv,du,dp,dq,dv,nd0⟩ := path0
  have sym := @SimpleGraph.Adj.symm V G
  have ku := bad.kind mu
  have kp := bad.kind mp
  have kq := bad.kind mq
  have kv := bad.kind mv
  have cp := bad.dt mp mu mq aup.symm apq (by grind only) dp
  have nop := bad.mark_far mu mp aup (dv := du)
  have cq := bad.dt mq mp mv apq.symm aqv (by grind only) dq
  have noq := bad.mark_far mv mq aqv.symm (dv := dv)
  have indqp := bad.ind mq mp apq.symm
  have euq : u ≠ q := by grind only
  have euv : u ≠ v := by grind only
  have epv : p ≠ v := by grind only
  have lim := bad.limit
  obtain ⟨i,mi,j,mj,nip,njp,nij,aui,auj,ou⟩ := bad.fork mu mp aup du
  have cu := nb3 ou
  obtain ⟨d,md,e,me,ndq,neq,nde,avd,ave,ov⟩ := bad.fork mv mq aqv.symm dv
  have cv := nb3 ov
  have di := su mi aui nip.symm
  have dj := su mj auj njp.symm
  have dd := sv md avd ndq.symm
  have de := sv me ave neq.symm
  have si {z : V} := bad.beyond (x := z) red (show A1 G U u i from ⟨mu,mi,aui,du,di,aui.ne⟩)
  have sj {z : V} := bad.beyond (x := z) red (show A1 G U u j from ⟨mu,mj,auj,du,dj,auj.ne⟩)
  have eiv : i ≠ v := by rintro rfl; exact bad.girth.quad aup apq aqv aui.symm euq epv
  have ejv : j ≠ v := by rintro rfl; exact bad.girth.quad aup apq aqv auj.symm euq epv
  have euv' : ¬ G.Adj u v := fun h => bad.girth.quad aup apq aqv h.symm euq epv
  have nid : i ≠ d := by rintro rfl; exact bad.girth.pent aup apq aqv avd aui.symm
  have nie : i ≠ e := by rintro rfl; exact bad.girth.pent aup apq aqv ave aui.symm
  have njd : j ≠ d := by rintro rfl; exact bad.girth.pent aup apq aqv avd auj.symm
  have nje : j ≠ e := by rintro rfl; exact bad.girth.pent aup apq aqv ave auj.symm
  obtain ⟨f,mf,h,mh,nfu,nhu,nfh,aif,aih,oi⟩ := bad.fork mi mu aui.symm di
  have ci := nb3 oi
  obtain ⟨k,mk,l,ml,nku,nlu,nkl,ajk,ajl,oj⟩ := bad.fork mj mu auj.symm dj
  have cj := nb3 oj
  have df := si mf aif
  have dh := si mh aih
  have dk := sj mk ajk
  have dl := sj ml ajl
  have efh := nfh
  have ekl := nkl
  have efk : f ≠ k := by rintro rfl; exact bad.girth.quad aui aif ajk.symm auj.symm nfu.symm nij
  have efl : f ≠ l := by rintro rfl; exact bad.girth.quad aui aif ajl.symm auj.symm nfu.symm nij
  have ehk : h ≠ k := by rintro rfl; exact bad.girth.quad aui aih ajk.symm auj.symm nhu.symm nij
  have ehl : h ≠ l := by rintro rfl; exact bad.girth.quad aui aih ajl.symm auj.symm nhu.symm nij
  have sub : ({u,p,q,v,i,j} : Finset V) ⊆ U := by simp [insert_subset_iff,mu,mp,mq,mv,mi,mj]
  have hd : ∀ z' ∈ ({u,p,q,v,i,j} : Finset V), z' ∉ M → Hit G {u,v} z' := by
    intro z' hz' hm'
    simp only [mem_insert,mem_singleton] at hz'
    simp [Hit,or_and_right,exists_or]
    grind (splits := 48) only
  have aa : ∀ z' ∈ U \ {u,p,q,v,i,j}, ¬ Hit G {u,v} z' → ∀ y' ∈ ({u,p,q,v,i,j} : Finset V), G.Adj z' y' →
      (z' ∈ ({f,h,k,l} : Finset V) ∧ deg G U z' = 3) ∧ ∀ i' ∈ ({u,p,q,v,i,j} : Finset V), G.Adj z' i' → i' = y' := by
    intro z' hz' nh y' hy' ay
    have missu : ¬ G.Adj z' u := fun a' => nh (.inr ⟨u,by simp,a'⟩)
    have missv : ¬ G.Adj z' v := fun a' => nh (.inr ⟨v,by simp,a'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hy' ⊢
    grind (splits := 100) only
  have ns := bad.outside sub (by simp) {u,v} {f,h,k,l} 5 bad.ports5 (by simp [efh,efk,efl,ehk,ehl,ekl])
    (fun i' hi' nh j' hj' a' => (aa i' hi' nh j' hj' a').1.1)
  apply bad.win_pair sub (by simp) _ hd {f,h,k,l} aa ns _ _ (x := d) (y := e) (z := v)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp only [mem_sdiff,mem_insert,mem_singleton]; grind (splits := 100) only)
    (by simp) (by simp) (by grind only) (by grind only) (by grind only) v (by simp)
  · intro tight z' hz' i' hi' j' hj' ai' aj' nij'
    have hh : ∀ y' ∈ ({f,h,k,l} : Finset V), ¬ Hit G {u,v} y' := fun y' h' => (tight y' h').2
    have un : ∀ y' ∈ ({f,h,k,l} : Finset V), ∀ t' ∈ ({u,v} : Finset V), ¬ G.Adj y' t' :=
      fun y' hy' t' ht' m' => hh y' hy' (.inr ⟨t',ht',m'⟩)
    simp only [mem_insert,mem_singleton,mem_sdiff] at hz' hi' hj' un
    grind (splits := 100) only
  · have size : ({f,h,k,l} : Finset V).card = 4 := by simp [efh,efk,efl,ehk,ehl,ekl]
    rw [size]
    repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton]; grind only)]
    rw [sum_singleton]
    have sz' : ({u,v} : Finset V).card = 2 := by simp [euv]
    rw [sz']
    have ki := bad.kind mi
    have kj := bad.kind mj
    grind (splits := 48) only
  · intro z' hz'
    obtain ⟨mz',i',hi',ai'⟩ := boundary_iff.mp hz'
    simp only [mem_insert,mem_singleton,mem_sdiff] at mz' hi'
    grind (splits := 64) only

/-! ## Completing the induction -/

theorem Bad.impossible (b : Bad G U M) : False := by
  obtain ⟨u,m,d⟩ := b.has_root
  let C := U.filter (fun v => deg G U v = 3)
  have closed : Closed G U C := by
    refine ⟨filter_subset ..,?_⟩
    intro i mi j mj a
    obtain ⟨m',d'⟩ := mem_filter.mp mi
    rcases b.short m' mj d' a with s|⟨v,s⟩|⟨v,w,s⟩
    · exact mem_filter.mpr ⟨mj,by unfold A1 at s; grind only⟩
    · exact (b.noGreen s).elim
    · exact (b.noRed s).elim
  have e := b.conn.2 C closed ⟨u,mem_filter.mpr ⟨m,d⟩⟩
  exact b.not_cubic (fun i mi => (mem_filter.mp (show i ∈ C by rw [e]; exact mi)).2)

/-- Weighted domination estimate for connected marked subcubic graphs. -/
theorem estimate (g : NoShortCycles G) (c : Conn G U) (v : Valid G U M) : Estimate G U M := by
  induction U using Finset.strongInductionOn generalizing M with
  | _ U ih =>
    by_contra n
    exact Bad.impossible (G := G) (U := U) (M := M)
      ⟨g,c,v,fun C h T cc vv => ih C h cc vv,n⟩

end CubicGirthSix

namespace CubicGirthSix
open Finset SimpleGraph

/-- Cheng, Shen and Zhang, Theorem 1.5. A finite cubic graph of girth at least
six has a dominating set of size at most one third of its order. -/
theorem cubic_girth_ge_six_dom {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hns : NoShortCycles G) :
    ∃ D : Finset V, OMA.S_opg_domination_in_cubic_graphs.IsDominating G D ∧
      3 * D.card ≤ Fintype.card V := by
  have reg (x : V) : (N G univ x).card = 3 := by
    have e : N G univ x = G.neighborFinset x := by ext y; simp [N]
    rw [e,card_neighborFinset_eq_degree,hreg x]
  have total : Bound G univ ∅ (∑ _ : V, (4 : ℤ)) := by
    apply by_components
    intro C hc cc
    have d (i) (m : i ∈ C) : (N G C i).card = 3 := by rw [hc.nb m,reg]
    have v : Valid G C ∅ := ⟨fun i m => (d i m).le,by simp⟩
    have ns : ¬ Seven G C ∅ := by
      obtain ⟨i,mi⟩ := cc.1
      exact fun h => absurd ((d i mi).symm.trans (h.2 i mi).2) (by decide)
    apply (estimate hns cc v).weaken
    apply le_trans (sub_le_self _ (bonus_nonneg ns))
    exact le_of_eq (sum_congr rfl fun i m => by simp [wt,d i m])
  obtain ⟨D,dom,size⟩ := total
  refine ⟨D,fun x => dom x (mem_univ x) (notMem_empty x),?_⟩
  simp only [sum_const,card_univ,nsmul_eq_mul] at size
  omega

end CubicGirthSix

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R1_H2_R1.H2 := by
  intro V _ _ G _ hreg _ _ _ _ hshort
  obtain ⟨D,hD,size⟩ := CubicGirthSix.cubic_girth_ge_six_dom G hreg
    (CubicGirthSix.noShortCycles_of_no_short_fin hshort)
  exact ⟨D,hD,by omega⟩
