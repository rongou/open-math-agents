import OMAReductions.R_mo_123918_R1
import Mathlib

/-!
Sample one palette color independently in each piece of the graph left after
removing the edges of a permutation. A vertex is active if the color of its
piece belongs to its palette. Along each permutation orbit keep vertices
starting an active run of odd length 1, 3 or 5 followed by an inactive vertex.
Two consecutive vertices cannot both be kept. Residual edges are protected by
having disjoint palettes in the same piece.

Six different pieces in each window make its six activity bits independent.
At activation probability 5/11 the inclusion probability is
(1-5/11)((5/11)+(5/11)^3+(5/11)^5), strictly greater than 4/13.
-/

-- Credit: @Deldor14
namespace OMA.R_mo_123918_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

/-- The probability of a cylinder on distinct coordinates of a finite uniform product. -/
private theorem cylinder {I : Type} [Fintype I] [DecidableEq I] {m r : ℕ} (hm : 0 < m)
    (d : Fin r → I) (inj : Function.Injective d) (opts : Fin r → Finset (Fin m)) :
    (((univ : Finset (I → Fin m)).filter (fun w => ∀ j, w (d j) ∈ opts j)).card : ℝ) /
      (Fintype.card (I → Fin m) : ℝ) = ∏ j, ((opts j).card : ℝ) / m := by
  classical
  let E (i : I) := if h : ∃ j, d j = i then opts h.choose else univ
  have atD (j : Fin r) : E (d j) = opts j := by
    have ex : ∃ a, d a = d j := ⟨j,rfl⟩
    simp [E,ex,inj ex.choose_spec]
  have box : univ.filter (fun w : I → Fin m => ∀ j, w (d j) ∈ opts j) = Fintype.piFinset E := by
    ext w
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases ex : ∃ j, d j = i
      · obtain ⟨j,rfl⟩ := ex; simpa [atD] using h j
      · simp [E,ex]
    · intro h j; simpa [atD] using h (d j)
  rw [box,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have denom : (m : ℝ) ^ Fintype.card I = ∏ _i : I, (m : ℝ) := by simp
  rw [denom,← prod_div_distrib]
  let term (i : I) := ((E i).card : ℝ) / m
  calc
    ∏ i, term i = ∏ i ∈ univ.image d, term i := by
      symm
      apply prod_subset (subset_univ _)
      intro i _ h
      have no : ¬∃ j, d j = i := by simpa using h
      simp [term,E,no,hm.ne']
    _ = ∏ j, term (d j) := prod_image (fun _ _ _ _ eq => inj eq)
    _ = _ := by simp [term,atD]

private def pattern (b : ℕ → Prop) : Prop :=
  b 0 ∧ (¬ b 1 ∨ (b 1 ∧ b 2 ∧ (¬ b 3 ∨ (b 3 ∧ b 4 ∧ ¬ b 5))))

private theorem separated (b : ℕ → Prop) (h : pattern b) : ¬ pattern (fun n => b (n+1)) := by
  simp only [pattern] at *
  norm_num at *
  tauto

private theorem run_prob {V : Type} [Fintype V] [DecidableEq V] (f : Equiv.Perm V)
    (piece : V → V) (A : V → Finset (Fin 11)) (sz : ∀ v, (A v).card = 5) (v : V)
    (inj : Function.Injective (fun j : Fin 6 => piece (f^[j.val] v))) :
    let good (w : V → Fin 11) := pattern (fun n => w (piece (f^[n] v)) ∈ A (f^[n] v))
    4/13 ≤ (((univ : Finset (V → Fin 11)).filter good).card : ℝ) / Fintype.card (V → Fin 11) := by
  classical
  dsimp only
  let d (j : Fin 6) := piece (f^[j.val] v)
  let P (j : Fin 6) := A (f^[j.val] v)
  let opts (t : ℕ) (j : Fin 6) : Finset (Fin 11) :=
    if j.val < t then P j else if j.val = t then (P j)ᶜ else univ
  let box (t : ℕ) := (univ : Finset (V → Fin 11)).filter (fun w => ∀ j, w (d j) ∈ opts t j)
  let hit (w : V → Fin 11) (i : ℕ) := w (piece (f^[i] v)) ∈ A (f^[i] v)
  have one (w) : w ∈ box 1 ↔ hit w 0 ∧ ¬ hit w 1 := by
    simp [box,opts,Fin.forall_fin_succ,d,P,hit]
  have three (w) : w ∈ box 3 ↔ hit w 0 ∧ hit w 1 ∧ hit w 2 ∧ ¬ hit w 3 := by
    simp [box,opts,Fin.forall_fin_succ,d,P,hit]
  have five (w) : w ∈ box 5 ↔ hit w 0 ∧ hit w 1 ∧ hit w 2 ∧ hit w 3 ∧ hit w 4 ∧ ¬ hit w 5 := by
    simp [box,opts,Fin.forall_fin_succ,d,P,hit]
  have parts : univ.filter (fun w => pattern (hit w)) = (box 1 ∪ box 3) ∪ box 5 := by
    ext w
    rw [Finset.mem_filter]
    simp only [mem_univ,true_and,mem_union,one,three,five,pattern]
    tauto
  have d13 : Disjoint (box 1) (box 3) := by
    apply Finset.disjoint_left.mpr; intro w a b; exact ((one w).mp a).2 ((three w).mp b).2.1
  have d5 : Disjoint (box 1 ∪ box 3) (box 5) := by
    apply Finset.disjoint_left.mpr; intro w a b
    rcases mem_union.mp a with a | a
    · exact ((one w).mp a).2 ((five w).mp b).2.1
    · exact ((three w).mp a).2.2.2 ((five w).mp b).2.2.2.1
  have cnt (t : ℕ) := cylinder (m := 11) (by decide) d inj (opts t)
  have num (t : ℕ) (j : Fin 6) : ((opts t j).card : ℝ) =
      (if j.val < t then 5 else if j.val = t then 6 else 11) := by
    dsimp [opts]; split_ifs <;> simp [P,sz,card_compl]
  change 4/13 ≤ ((univ.filter (fun w => pattern (hit w))).card : ℝ) / _
  rw [parts,card_union_of_disjoint d5,card_union_of_disjoint d13]
  push_cast
  rw [add_div,add_div]
  change 4/13 ≤ (((box 1).card : ℝ) / _ + ((box 3).card : ℝ) / _) + ((box 5).card : ℝ) / _
  rw [show ((box 1).card : ℝ) / (Fintype.card (V → Fin 11) : ℝ) = _ from cnt 1,
      show ((box 3).card : ℝ) / (Fintype.card (V → Fin 11) : ℝ) = _ from cnt 3,
      show ((box 5).card : ℝ) / (Fintype.card (V → Fin 11) : ℝ) = _ from cnt 5]
  simp_rw [num]
  norm_num [Fin.prod_univ_succ]

-- Pool identical outcomes as in the parent reduction by @Oceanswave.
private lemma pool {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (t : ℝ) (G : SimpleGraph V) (A : I → Finset V) (u : I → ℝ)
    (pos : ∀ i, 0 ≤ u i) (ind : ∀ i, u i ≠ 0 → G.IsIndepSet (A i))
    (cov : ∀ v, t ≤ ∑ i ∈ Finset.univ.filter (fun i => v ∈ A i), u i) :
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S = ∑ i, u i) ∧
      (∀ S, w S ≠ 0 → G.IsIndepSet S) ∧
      ∀ v, t ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), w S := by
  classical
  let w (S : Finset V) := ∑ i, if A i = S then u i else 0
  have eval (P : Finset V → Prop) [DecidablePred P] :
      ∑ S ∈ Finset.univ.filter P, w S = ∑ i ∈ Finset.univ.filter (fun i => P (A i)), u i := by
    unfold w
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp
  refine ⟨w,fun S => Finset.sum_nonneg (fun i _ => ?_),?_,?_,fun v =>
    (cov v).trans_eq (eval (fun S => v ∈ S)).symm⟩
  · split <;> simp [pos]
  · simpa using eval (fun _ => True)
  · intro S hs
    by_contra h
    apply hs
    apply Finset.sum_eq_zero
    intro i _
    split
    next hi =>
      by_contra hu
      exact h (hi ▸ ind i hu)
    next => rfl

private def Target {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
    (∀ S, p S ≠ 0 → G.IsIndepSet S) ∧
    ∀ v, 4/13 ≤ ∑ S ∈ univ.filter (fun S : Finset V => v ∈ S), p S

/-- Along a permutation, thin the independent seed on the residual pieces by
keeping the starts of odd active runs of lengths at most five. -/
theorem color_from_runs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : Equiv.Perm V) (piece : V → V) (A : V → Finset (Fin 11)) (sz : ∀ v, (A v).card = 5)
    (res : ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → piece x = piece y ∧ Disjoint (A x) (A y))
    (win : ∀ v, Function.Injective fun j : Fin 6 => piece (f^[j.val] v)) : Target G := by
  classical
  let live (w : V → Fin 11) (v : V) := w (piece v) ∈ A v
  let good (w : V → Fin 11) (v : V) := pattern (fun n => live w (f^[n] v))
  let I (w : V → Fin 11) := univ.filter (good w)
  have get {v : V} {w : V → Fin 11} (hv : v ∈ I w) : good w v := (mem_filter.mp hv).2
  have at0 {v : V} {w : V → Fin 11} (hv : v ∈ I w) : live w v := (get hv).1
  have next {v : V} {w : V → Fin 11} (hv : v ∈ I w) (hw : f v ∈ I w) : False := by
    apply separated _ (get hv)
    exact get hw
  have independent (w : V → Fin 11) : G.IsIndepSet (I w) := by
    intro x hx y hy _ adj
    by_cases xy : f x = y
    · exact next hx (xy ▸ hy)
    by_cases yx : f y = x
    · exact next hy (yx ▸ hx)
    obtain ⟨eq,dis⟩ := res x y adj xy yx
    exact Finset.disjoint_left.mp dis (at0 hx) (by simpa only [live,eq] using at0 hy)
  let N := Fintype.card (V → Fin 11)
  have npos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have cov (v : V) : 4/13 ≤ ∑ w ∈ univ.filter (fun w => v ∈ I w), (1 / (N : ℝ)) := by
    have ev : univ.filter (fun w => v ∈ I w) = univ.filter (fun w => good w v) := by
      ext w; simp [I]
    rw [ev,sum_const,nsmul_eq_mul]
    simpa only [mul_one_div] using run_prob f piece A sz v (win v)
  obtain ⟨p,hp,total,ind,marg⟩ := pool (4/13) G I (fun _ => 1 / (N : ℝ))
    (fun _ => by positivity) (fun w _ => independent w) cov
  refine ⟨p,hp,?_,ind,marg⟩
  rw [total,sum_const,nsmul_eq_mul,card_univ]
  change (N : ℝ) * (1/N) = 1
  field_simp

/-- An eleven-cycle labeling of the residual edges gives five permissible
colors per vertex by taking alternating residues. -/
theorem cycle_labels {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : Equiv.Perm V) (piece : V → V) (z : V → Fin 11)
    (res : ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → piece x = piece y ∧
      (z x + 1 = z y ∨ z y + 1 = z x))
    (win : ∀ v, Function.Injective fun j : Fin 6 => piece (f^[j.val] v)) : Target G := by
  let pal (i : Fin 11) : Finset (Fin 11) := {i,i+2,i+4,i+6,i+8}
  have sz : ∀ i : Fin 11, (pal i).card = 5 := by decide +revert
  have adj : ∀ i : Fin 11, Disjoint (pal i) (pal (i+1)) := by decide +revert
  apply color_from_runs G f piece (fun x => pal (z x)) (fun v => sz _) ?_ win
  intro x y he hx hy
  obtain ⟨same,eq | eq⟩ := res x y he hx hy
  · exact ⟨same,eq ▸ adj (z x)⟩
  · exact ⟨same,eq ▸ (adj (z y)).symm⟩

/-- Even cycles map to a single edge of C11. On an odd cycle of length at least
11 first go once around C11, then use an even number of alternating steps. -/
private def cycleLabel (n i : ℕ) : Fin 11 :=
  if Even n then ⟨i % 2,by omega⟩ else if h : i < 11 then ⟨i,h⟩ else ⟨(i-11)%2,by omega⟩

private theorem label_step {n i j : ℕ} (allowed : Even n ∨ 11 ≤ n) (lt : i < n)
    (step : j = (i+1)%n) :
    cycleLabel n i + 1 = cycleLabel n j ∨ cycleLabel n j + 1 = cycleLabel n i := by
  have edge : j=i+1 ∨ (i+1=n ∧ j=0) := by
    by_cases h : i+1 < n
    · left; rwa [Nat.mod_eq_of_lt h] at step
    · have h' : i+1 = n := by omega
      exact Or.inr ⟨h',by simpa [h'] using step⟩
  by_cases e : Even n
  · simp only [cycleLabel,if_pos e,Fin.ext_iff,Fin.val_add,Fin.val_one]
    obtain ⟨k,hk⟩ := e
    omega
  · have hn := allowed.resolve_left e
    have odd := Nat.not_even_iff_odd.mp e
    obtain ⟨k,hk⟩ := odd
    simp only [cycleLabel,if_neg e,Fin.ext_iff,Fin.val_add,Fin.val_one]
    split_ifs <;> simp only <;> omega

/-- A sufficient decomposition into permutation edges and pieces mapped to
cycles of even length or length at least eleven. For a 2-factorization the
pieces may be the cycles of one factor; only the other factor's six-vertex
windows need to be tested for repeated pieces. -/
theorem cycle_pieces {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : Equiv.Perm V) (piece : V → V) (period : V → ℕ) (index : V → ℕ)
    (lt : ∀ v, index v < period (piece v)) (long : ∀ v, Even (period (piece v)) ∨ 11 ≤ period (piece v))
    (res : ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → piece x = piece y ∧
      (index y = (index x+1) % period (piece x) ∨ index x = (index y+1) % period (piece y)))
    (win : ∀ v, Function.Injective fun j : Fin 6 => piece (f^[j.val] v)) : Target G := by
  apply cycle_labels G f piece (fun x => cycleLabel (period (piece x)) (index x)) ?_ win
  intro x y he hx hy
  obtain ⟨eq,h | h⟩ := res x y he hx hy
  · refine ⟨eq,?_⟩
    rw [← eq]; exact label_step (long x) (lt x) h
  · refine ⟨eq,?_⟩
    rw [eq]; exact (label_step (long y) (lt y) h).symm

/-- No removal of permutation edges leaves an (11:5)-colorable graph. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → G.CliqueFree 3 → (∀ v, G.degree v = 4) → ¬G.Colorable 3 →
  (¬∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (¬ ∃ (f : Equiv.Perm V) (A : V → Finset (Fin 11)), (∀ v, (A v).card = 5) ∧
      ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → Disjoint (A x) (A y)) →
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
    (∀ S, p S ≠ 0 → G.IsIndepSet S) ∧
    ∀ v, 4/13 ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), p S

/-- Residual palettes exist, but every admissible choice revisits a piece
within six consecutive positions somewhere. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → G.CliqueFree 3 → (∀ v, G.degree v = 4) → ¬G.Colorable 3 →
  (¬∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
  (∃ (f : Equiv.Perm V) (A : V → Finset (Fin 11)), (∀ v, (A v).card = 5) ∧
      ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → Disjoint (A x) (A y)) →
  (∀ (f : Equiv.Perm V) (A : V → Finset (Fin 11)), (∀ v, (A v).card = 5) →
    (∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → Disjoint (A x) (A y)) →
    ∀ piece : V → V, (∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → piece x = piece y) →
      ∃ (v : V) (i j : Fin 6), i ≠ j ∧ piece (f^[i.val] v) = piece (f^[j.val] v)) →
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ (∑ S, p S = 1) ∧
    (∀ S, p S ≠ 0 → G.IsIndepSet S) ∧
    ∀ v, 4/13 ≤ ∑ S ∈ Finset.univ.filter (fun S => v ∈ S), p S

theorem main : H1 → H2 → OMA.R_mo_123918_R1.H1 := by
  classical
  intro unavailable collisions V _ _ G _ con triangle deg notthree square
  by_cases base : ∃ (f : Equiv.Perm V) (A : V → Finset (Fin 11)), (∀ v, (A v).card = 5) ∧
      ∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → Disjoint (A x) (A y)
  · by_cases sep : ∃ (f : Equiv.Perm V) (A : V → Finset (Fin 11)) (piece : V → V),
        (∀ v, (A v).card = 5) ∧
        (∀ x y, G.Adj x y → f x ≠ y → f y ≠ x → piece x = piece y ∧ Disjoint (A x) (A y)) ∧
        ∀ v, Function.Injective fun j : Fin 6 => piece (f^[j.val] v)
    · obtain ⟨f,A,b,sz,res,win⟩ := sep
      exact color_from_runs G f b A sz res win
    · apply collisions V G con triangle deg notthree square base
      intro f A sz dis piece within
      by_contra! no
      apply sep
      refine ⟨f,A,piece,sz,fun x y e h h' => ⟨within x y e h h',dis x y e h h'⟩,?_⟩
      intro v i j eq
      by_contra ne
      exact no v i j ne eq
  · exact unavailable V G con triangle deg notthree square base

end OMA.R_mo_123918_R1_H1_R1
