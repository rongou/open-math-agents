import OMAReductions.R_mo_251558_R1
import Mathlib

-- Step mo-251558.R1.H1: hypothesis H1 of reduction mo-251558.R1 (the parity case)
-- Credit: @oceancheol

/-!
# The parity case of mo-251558 (step `mo-251558.R1.H1`)

This proves one case of the conjecture, not the conjecture.

Let `P` be an `s`-`t` path of `G` such that every edge of `G` off `P` joins a vertex of `P` to a
vertex outside `P`, and let `B` be `G` minus the edges of `P`. If every connected component of `B`
that contains neither `s` nor `t` contains an even number of vertices of `P`, then `G` has a
longer `s`-`t` path (minimum degree 3 is used only to get an interior vertex of `P`;
connectedness of `G` is not used).

Method: a lollipop argument in the style of Thomason (1978) with optional vertices
(`even_card_paths`: in a finite graph the number of `s`-`t` paths through all vertices of a set
`W` is even when the degrees are odd exactly on `W`, with the matching convention at `t`).
Inside each component of `B` the parities of the degrees are corrected along walks
(`toggle`, `flip_walk`, `flip_set2`), which gives a subgraph containing `P` in which the count
applies; the second path contains all vertices of `P` and is longer because `P` has no chords.
The use of Thomason's theorem for this conjecture, when the degrees already have the right
parities, is pointed out in an answer to MathOverflow question 251558.

Paths are stored as lists with the END first and `s` last.
-/

namespace OMA.Lollipop

variable {V : Type} [DecidableEq V]

/-- Reverse the part of the list before the first occurrence of `x`. -/
def rotAux (x : V) : List V → List V → List V
  | acc, [] => acc
  | acc, y :: ys => if y = x then acc ++ y :: ys else rotAux x (y :: acc) ys

theorem rotAux_eq (x : V) (pre A : List V) (h : x ∉ pre) (acc : List V) :
    rotAux x acc (pre ++ x :: A) = pre.reverse ++ acc ++ x :: A := by
  induction pre generalizing acc with
  | nil => simp [rotAux]
  | cons y ys ih =>
    have hy : y ≠ x := fun e => h (by simp [e])
    have hx : x ∉ ys := fun e => h (by simp [e])
    simp [rotAux, hy, ih hx]

def rot (x : V) (l : List V) : List V := rotAux x [] l

theorem rot_eq (x : V) (pre A : List V) (h : x ∉ pre) :
    rot x (pre ++ x :: A) = pre.reverse ++ x :: A := by
  simp [rot, rotAux_eq x pre A h]

omit [DecidableEq V] in
theorem last_app (pre : List V) (x : V) (A : List V) :
    (pre ++ x :: A).getLast? = (x :: A).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: A).getLast? with
  | none => simp at h
  | some a => rfl

omit [DecidableEq V] in
theorem mem_of_head {l : List V} {a : V} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons b r =>
    simp at h
    simp [h]

variable (H : SimpleGraph V) (s : V) (W : Finset V)

/-- A path from `s` (stored last) through all of `W`. -/
def IsP (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain H.Adj ∧ l.getLast? = some s ∧ ∀ w ∈ W, w ∈ l

/-- A move at the end `e` of the path: a neighbour `x` of `e`; if `x` is the vertex before `e`
(the move then deletes `e`), `e` must be optional. -/
def IsDart (l : List V) (x : V) : Prop :=
  ∃ e rest, l = e :: rest ∧ H.Adj e x ∧ (rest.head? = some x → e ∉ W)

/-- Perform the move. -/
def step (l : List V) (x : V) : List V × V :=
  match l with
  | [] => ([], x)
  | e :: rest =>
    if x ∈ rest then
      if rest.head? = some x then (rest, e) else (rot x (e :: rest), x)
    else (x :: e :: rest, e)

theorem step_del (e x : V) (r : List V) : step (e :: x :: r) x = (x :: r, e) := by
  simp [step]

theorem step_ext (e x : V) (rest : List V) (h : x ∉ rest) :
    step (e :: rest) x = (x :: e :: rest, e) := by
  simp [step, h]

theorem step_rot (e x : V) (rest : List V) (h : x ∈ rest) (h2 : rest.head? ≠ some x) :
    step (e :: rest) x = (rot x (e :: rest), x) := by
  simp [step, h, h2]

theorem step_spec {l : List V} {x : V} (hP : IsP H s W l) (hD : IsDart H W l x) :
    IsP H s W (step l x).1 ∧ IsDart H W (step l x).1 (step l x).2 ∧
      step (step l x).1 (step l x).2 = (l, x) ∧ (step l x).1 ≠ l := by
  obtain ⟨e, rest, rfl, hadj, hW⟩ := hD
  obtain ⟨hnd, hch, hlast, hWl⟩ := hP
  have hxe : x ≠ e := (H.ne_of_adj hadj).symm
  have herest : e ∉ rest := (List.nodup_cons.mp hnd).1
  by_cases hx : x ∈ rest
  · by_cases hh : rest.head? = some x
    · -- deletion of the end
      obtain ⟨r, rfl⟩ : ∃ r, rest = x :: r := by
        cases rest with
        | nil => simp at hh
        | cons y r =>
          simp at hh
          exact ⟨r, by rw [hh]⟩
      have heW : e ∉ W := hW rfl
      rw [step_del]
      refine ⟨⟨(List.nodup_cons.mp hnd).2, (List.isChain_cons_cons.mp hch).2, ?_, ?_⟩,
        ⟨x, r, rfl, hadj.symm, ?_⟩, ?_, ?_⟩
      · simpa using hlast
      · intro w hw
        rcases List.mem_cons.mp (hWl w hw) with h | h
        · exact absurd (h ▸ hw) heW
        · exact h
      · intro h
        exact absurd (List.mem_cons_of_mem x (mem_of_head h)) herest
      · show step (x :: r) e = (e :: x :: r, x)
        have : e ∉ r := fun h => herest (List.mem_cons_of_mem x h)
        rw [step_ext x e r this]
      · intro h
        have := congrArg List.length h
        simp at this
    · -- rotation
      obtain ⟨pre0, A, rfl⟩ := List.append_of_mem hx
      have hpre0 : pre0 ≠ [] := by
        rintro rfl
        simp at hh
      obtain ⟨y, B, rfl⟩ : ∃ (y : V) (B : List V), pre0 = B.reverse ++ [y] := by
        have h1 : pre0.reverse ≠ [] := by simpa using hpre0
        obtain ⟨y, B, h2⟩ := List.exists_cons_of_ne_nil h1
        exact ⟨y, B, by simpa using congrArg List.reverse h2⟩
      -- l = pre ++ x :: A with pre = e :: (B.reverse ++ [y])
      have hl : e :: (B.reverse ++ [y] ++ x :: A) = (e :: (B.reverse ++ [y])) ++ x :: A := by
        simp
      have hxpre : x ∉ e :: (B.reverse ++ [y]) := by
        rw [hl] at hnd
        have := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
        intro h
        exact this (List.mem_append_left _ h)
      have hrot : rot x (e :: (B.reverse ++ [y] ++ x :: A))
          = (e :: (B.reverse ++ [y])).reverse ++ x :: A := by
        rw [hl]
        exact rot_eq x _ A hxpre
      have hform : (e :: (B.reverse ++ [y])).reverse ++ x :: A = y :: (B ++ e :: x :: A) := by
        simp
      have hperm : ((e :: (B.reverse ++ [y])).reverse ++ x :: A).Perm
          ((e :: (B.reverse ++ [y])) ++ x :: A) :=
        (List.reverse_perm _).append_right _
      have hch2 := hch
      rw [hl, List.isChain_split] at hch2
      have hyx : H.Adj y x := by
        have h3 : (e :: (B.reverse ++ [y]) ++ [x]) = (e :: B.reverse) ++ y :: x :: [] := by simp
        have h4 := hch2.1
        rw [h3, List.isChain_append_cons_cons] at h4
        exact h4.2.1
      have hhead : (B ++ e :: x :: A).head? ≠ some x := by
        intro h
        cases B with
        | nil =>
          simp at h
          exact hxe h.symm
        | cons b B' =>
          simp at h
          exact hxpre (by simp [h])
      have hxtail : x ∈ B ++ e :: x :: A := by simp
      rw [step_rot e x _ hx hh, hrot]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hl] at hnd
        exact (hperm.nodup_iff).mpr hnd
      · rw [List.isChain_split]
        refine ⟨?_, hch2.2⟩
        have h5 : (e :: (B.reverse ++ [y])).reverse ++ [x] = (x :: e :: (B.reverse ++ [y])).reverse := by
          simp
        rw [h5, List.isChain_reverse, List.isChain_cons_cons]
        exact ⟨hadj, (hch2.1.left_of_append).imp (fun a b h => h.symm)⟩
      · rw [last_app]
        rw [hl, last_app] at hlast
        exact hlast
      · intro w hw
        have := hWl w hw
        rw [hl] at this
        exact (hperm.mem_iff).mpr this
      · rw [hform]
        exact ⟨y, B ++ e :: x :: A, rfl, hyx, fun h => absurd h hhead⟩
      · show step ((e :: (B.reverse ++ [y])).reverse ++ x :: A) x = _
        rw [hform, step_rot y x _ hxtail hhead, ← hform]
        have hx2 : x ∉ (e :: (B.reverse ++ [y])).reverse := by
          rw [List.mem_reverse]
          exact hxpre
        rw [rot_eq x _ A hx2, List.reverse_reverse, ← hl]
      · rw [hform]
        intro h
        have hye : y = e := (List.cons.inj h).1
        apply herest
        rw [← hye]
        simp
  · -- extension
    rw [step_ext e x rest hx]
    have hxl : x ∉ e :: rest := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hxe h
      · exact hx h
    refine ⟨⟨List.nodup_cons.mpr ⟨hxl, hnd⟩, List.isChain_cons_cons.mpr ⟨hadj.symm, hch⟩, ?_, ?_⟩,
      ⟨x, e :: rest, rfl, hadj.symm, ?_⟩, ?_, ?_⟩
    · simpa using hlast
    · intro w hw
      exact List.mem_cons_of_mem x (hWl w hw)
    · intro _ hxW
      exact hxl (hWl x hxW)
    · show step (x :: e :: rest) e = (e :: rest, x)
      rw [step_del]
    · intro h
      have := congrArg List.length h
      simp at this

section Count

variable [Fintype V] [DecidableRel H.Adj]

/-- All duplicate-free lists of vertices. -/
noncomputable def NL : Finset (List V) :=
  (Finset.univ : Finset {l : List V // l.Nodup}).map ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq V] in
theorem mem_NL (l : List V) : l ∈ (NL : Finset (List V)) ↔ l.Nodup := by
  simp [NL]

open Classical in
/-- The paths from `s` through all of `W`, as a finite set. -/
noncomputable def Pset : Finset (List V) := NL.filter (fun l => IsP H s W l)

omit [DecidableEq V] [DecidableRel H.Adj] in
theorem mem_Pset (l : List V) : l ∈ Pset H s W ↔ IsP H s W l := by
  classical
  simp only [Pset, Finset.mem_filter, mem_NL]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

open Classical in
/-- The indicator of the moves, with values in the integers modulo two. -/
noncomputable def g (p : List V × V) : ZMod 2 := if IsDart H W p.1 p.2 then 1 else 0

open Classical in
/-- The involution on pairs (path, move). -/
noncomputable def iota (p : List V × V) : List V × V :=
  if IsDart H W p.1 p.2 then step p.1 p.2 else p

theorem two_zero (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

omit [DecidableRel H.Adj] in
/-- The total number of moves is even. -/
theorem sum_g : ∑ p ∈ Pset H s W ×ˢ (Finset.univ : Finset V), g H W p = 0 := by
  classical
  refine Finset.sum_involution (fun p _ => iota H W p) ?_ ?_ ?_ ?_
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [g, iota, if_pos hD, if_pos h.2.1]
      exact two_zero 1
    · simp [g, iota, hD]
  · intro p hp hne
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD]
      intro heq
      exact h.2.2.2 (congrArg Prod.fst heq)
    · simp [g, hD] at hne
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD]
      exact Finset.mem_product.mpr ⟨(mem_Pset H s W _).mpr h.1, Finset.mem_univ _⟩
    · simp only [iota, if_neg hD]
      exact hp
  · intro p hp
    have hP : IsP H s W p.1 := (mem_Pset H s W p.1).mp (Finset.mem_product.mp hp).1
    by_cases hD : IsDart H W p.1 p.2
    · have h := step_spec H s W hP hD
      simp only [iota, if_pos hD, if_pos h.2.1]
      exact h.2.2.1
    · simp only [iota, if_neg hD]

/-- The number of moves at a path with end `e` and at least two vertices. -/
theorem sum_g_row (e p : V) (r : List V) (hP : IsP H s W (e :: p :: r)) :
    ∑ x : V, g H W (e :: p :: r, x) = (H.degree e : ZMod 2) + (if e ∈ W then 1 else 0) := by
  classical
  have hadj : H.Adj e p := (List.isChain_cons_cons.mp hP.2.1).1
  have hD : ∀ x, IsDart H W (e :: p :: r) x ↔ (H.Adj e x ∧ (p = x → e ∉ W)) := by
    intro x
    constructor
    · rintro ⟨e', rest', heq, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨h1, fun hpx => h2 (by simp [hpx])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨e, p :: r, rfl, h1, fun h => h2 (by simpa using h)⟩
  have hsum : ∑ x : V, g H W (e :: p :: r, x)
      = ((Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W))).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [g]
    by_cases h : IsDart H W (e :: p :: r) x
    · rw [if_pos h, if_pos ((hD x).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hD x).mpr h'))]
  rw [hsum]
  by_cases heW : e ∈ W
  · have hf : Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W))
        = (H.neighborFinset e).erase p := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun hxp => h2 hxp.symm heW, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun hpx => absurd hpx.symm h1⟩
    have hp : p ∈ H.neighborFinset e := by simpa using hadj
    have hc : ((H.neighborFinset e).erase p).card + 1 = H.degree e := by
      rw [Finset.card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree]
      have : 0 < H.degree e := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p, hp⟩
      omega
    rw [hf, if_pos heW, ← hc]
    push_cast
    rw [add_assoc, two_zero, add_zero]
  · have hf : Finset.univ.filter (fun x => H.Adj e x ∧ (p = x → e ∉ W)) = H.neighborFinset e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ => heW⟩⟩
    rw [hf, if_neg heW, add_zero, SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
/-- **Parity lemma.** Let `s ≠ t` be vertices of a finite graph `H` and let `W` be a set of
vertices that contains a vertex other than `s`. Suppose that a vertex `v ∉ {s, t}` lies in `W`
exactly when its degree is odd, and that `t` lies in `W` exactly when its degree is even.
Then the number of paths from `s` to `t` that pass through every vertex of `W` is even. -/
theorem even_card_paths (t : V)
    (h1 : ∀ v, v ≠ s → v ≠ t → (v ∈ W ↔ Odd (H.degree v)))
    (ht : t ∈ W ↔ Even (H.degree t)) (hne : ∃ w ∈ W, w ≠ s) :
    Even ((Pset H s W).filter (fun l => l.head? = some t)).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter]
  have key_row : ∀ l ∈ Pset H s W, (if l.head? = some t then (1 : ZMod 2) else 0)
      = ∑ x : V, g H W (l, x) := by
    intro l hl
    have hP : IsP H s W l := (mem_Pset H s W l).mp hl
    obtain ⟨hnd, hch, hlast, hWl⟩ := hP
    cases l with
    | nil => simp at hlast
    | cons e rest =>
      cases rest with
      | nil =>
        exfalso
        obtain ⟨w, hw, hws⟩ := hne
        have h2 := hWl w hw
        simp at hlast
        simp at h2
        exact hws (h2.trans hlast)
      | cons p r =>
        rw [sum_g_row H s W e p r ⟨hnd, hch, hlast, hWl⟩]
        have hes : e ≠ s := by
          intro hes
          have h3 : s ∈ p :: r := by
            have h4 : (p :: r).getLast? = some s := by simpa using hlast
            exact List.mem_of_getLast? h4
          exact (List.nodup_cons.mp hnd).1 (hes ▸ h3)
        by_cases het : e = t
        · subst het
          rw [if_pos (by simp)]
          by_cases heW : e ∈ W
          · rw [if_pos heW, ZMod.natCast_eq_zero_iff_even.mpr (ht.mp heW), zero_add]
          · have hodd : Odd (H.degree e) := by
              rw [← Nat.not_even_iff_odd]
              exact fun h => heW (ht.mpr h)
            rw [if_neg heW, ZMod.natCast_eq_one_iff_odd.mpr hodd, add_zero]
        · rw [if_neg (by simpa using het)]
          by_cases heW : e ∈ W
          · rw [if_pos heW, ZMod.natCast_eq_one_iff_odd.mpr ((h1 e hes het).mp heW)]
            exact (two_zero 1).symm
          · have hev : Even (H.degree e) := by
              rw [← Nat.not_odd_iff_even]
              exact fun h => heW ((h1 e hes het).mpr h)
            rw [if_neg heW, ZMod.natCast_eq_zero_iff_even.mpr hev, add_zero]
  push_cast
  have key : ∑ l ∈ Pset H s W, (if l.head? = some t then (1 : ZMod 2) else 0)
      = ∑ l ∈ Pset H s W, ∑ x : V, g H W (l, x) := by
    refine Finset.sum_congr rfl (fun l hl => ?_)
    exact key_row l hl
  rw [key, ← Finset.sum_product, sum_g]

end Count

section Bridge

variable {V : Type} [DecidableEq V]

/-- A chain from `a` to `b` is the support of a walk. -/
theorem exists_walk (G : SimpleGraph V) : ∀ (l : List V) (a b : V), l.IsChain G.Adj →
    l.head? = some a → l.getLast? = some b → ∃ q : G.Walk a b, q.support = l
  | [], a, b, _, h, _ => by simp at h
  | [x], a, b, _, h1, h2 => by
    simp at h1 h2
    subst h1
    subst h2
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: r, a, b, hc, h1, h2 => by
    simp at h1
    subst h1
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨q, hq⟩ := exists_walk G (y :: r) y b hc' rfl (by simpa using h2)
    exact ⟨SimpleGraph.Walk.cons hxy q, by simp [hq]⟩

omit [DecidableEq V] in
theorem chain_imp_mem {R S : V → V → Prop} : ∀ (l : List V), l.IsChain R →
    (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.IsChain S
  | [], _, _ => List.IsChain.nil
  | [x], _, _ => List.IsChain.singleton x
  | x :: y :: r, hc, h => by
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.mp hc
    refine List.isChain_cons_cons.mpr ⟨h x (by simp) y (by simp) hxy, ?_⟩
    exact chain_imp_mem (y :: r) hc'
      (fun a ha b hb => h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

/-- In the graph formed by the edges of a path `P`, the only duplicate-free chain that starts at
the first vertex of `P` and visits exactly the vertices of `P` is `P` itself. -/
theorem path_unique {G : SimpleGraph V} : ∀ {s t : V} (P : G.Walk s t), P.IsPath →
    ∀ m : List V, m.Nodup → m.IsChain (fun a b => s(a, b) ∈ P.edges) → m.head? = some s →
      m.Perm P.support → m = P.support := by
  intro s t P
  induction P with
  | nil =>
    intro _ m _ _ _ hperm
    simpa using hperm
  | @cons s u t h p ih =>
    intro hP m hnd hch hhead hperm
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    obtain ⟨hp, hsp⟩ := hP
    rw [SimpleGraph.Walk.support_cons] at hperm
    cases m with
    | nil => simp at hhead
    | cons x m' =>
      simp at hhead
      subst hhead
      have hperm' : m'.Perm p.support := List.Perm.cons_inv hperm
      have hsm' : x ∉ m' := (List.nodup_cons.mp hnd).1
      have hnd' : m'.Nodup := (List.nodup_cons.mp hnd).2
      cases m' with
      | nil =>
        exfalso
        have := hperm'.length_eq
        simp [SimpleGraph.Walk.length_support] at this
      | cons w m'' =>
        obtain ⟨hxw, hch'⟩ := List.isChain_cons_cons.mp hch
        rw [SimpleGraph.Walk.edges_cons] at hxw
        have hwu : w = u := by
          rcases List.mem_cons.mp hxw with h1 | h1
          · rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
            · exact h2
            · exact absurd h2 (SimpleGraph.ne_of_adj _ h)
          · exact absurd (p.fst_mem_support_of_mem_edges h1) hsp
        subst hwu
        have hch'' : (w :: m'').IsChain (fun a b => s(a, b) ∈ p.edges) := by
          refine chain_imp_mem (w :: m'') hch' (fun a ha b hb hab => ?_)
          rw [SimpleGraph.Walk.edges_cons] at hab
          rcases List.mem_cons.mp hab with h1 | h1
          · exfalso
            rcases Sym2.eq_iff.mp h1 with ⟨h2, _⟩ | ⟨_, h2⟩
            · exact hsm' (h2 ▸ ha)
            · exact hsm' (h2 ▸ hb)
          · exact h1
        have := ih hp (w :: m'') hnd' hch'' rfl hperm'
        rw [this, SimpleGraph.Walk.support_cons]

variable [Fintype V]

/-- **General certificate for mo-251558.** Let `P` be an `s`-`t` path of `G` such that every edge
of `G` off `P` joins a vertex of `P` to a vertex outside `P`. Let `H` be a subgraph of `G`
containing the edges of `P`, and let `W` be a set of vertices of `P` that satisfies the degree
conditions of the parity lemma. If every `s`-`t` path of `H` through `W` passes through all the
vertices of `P` (no vertex of `P` can be skipped), then `G` has a longer `s`-`t` path. -/
theorem longer_path_of_certificate (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (hPH : ∀ e ∈ P.edges, e ∈ H.edgeSet)
    (W : Finset V) (hWP : ∀ w ∈ W, w ∈ P.support)
    (h1 : ∀ v, v ≠ s → v ≠ t → (v ∈ W ↔ Odd (H.degree v)))
    (ht : t ∈ W ↔ Even (H.degree t)) (hne : ∃ w ∈ W, w ≠ s)
    (hkey : ∀ l : List V, IsP H s W l → l.head? = some t → ∀ v ∈ P.support, v ∈ l) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  classical
  have hE := even_card_paths H s W t h1 ht hne
  -- the path `P` itself, stored from `t` to `s`
  have hsymm : ∀ a b, H.Adj b a → H.Adj a b := fun a b h => h.symm
  have hPchain : P.support.IsChain H.Adj := by
    have := (P.transfer H hPH).isChain_adj_support
    rwa [SimpleGraph.Walk.support_transfer] at this
  have hlP : P.support.reverse ∈ (Pset H s W).filter (fun l => l.head? = some t) := by
    rw [Finset.mem_filter, mem_Pset]
    refine ⟨⟨List.nodup_reverse.mpr hP.support_nodup, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hPchain.imp (fun a b h => h.symm)
    · rw [List.getLast?_reverse, SimpleGraph.Walk.support_eq_cons]
      rfl
    · intro w hw
      exact List.mem_reverse.mpr (hWP w hw)
    · rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp), P.getLast_support]
  have hcard : 1 < ((Pset H s W).filter (fun l => l.head? = some t)).card := by
    have hpos := Finset.card_pos.mpr ⟨_, hlP⟩
    rcases hE with ⟨c, hc⟩
    omega
  obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne hcard P.support.reverse
  rw [Finset.mem_filter, mem_Pset] at hl
  obtain ⟨⟨hnd, hch, hlast, hWl⟩, hhead⟩ := hl
  have hmchainH : l.reverse.IsChain H.Adj := by
    rw [List.isChain_reverse]
    exact hch.imp (fun a b h => h.symm)
  have hmchain : l.reverse.IsChain G.Adj := hmchainH.imp (fun a b h => hHG h)
  obtain ⟨Q, hQ⟩ := exists_walk G l.reverse s t hmchain
    (by rw [List.head?_reverse]; exact hlast) (by rw [List.getLast?_reverse]; exact hhead)
  have hQpath : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ]
    exact List.nodup_reverse.mpr hnd
  refine ⟨Q, hQpath, ?_⟩
  have hsub : P.support ⊆ l.reverse := fun w hw =>
    List.mem_reverse.mpr (hkey l ⟨hnd, hch, hlast, hWl⟩ hhead w hw)
  have hsp : List.Subperm P.support l.reverse := List.subperm_of_subset hP.support_nodup hsub
  have hlen := hsp.length_le
  have hQlen : l.reverse.length = Q.length + 1 := by rw [← hQ, SimpleGraph.Walk.length_support]
  have hPlen := P.length_support
  by_contra hnot
  have hle : l.reverse.length ≤ P.support.length := by omega
  have hperm : P.support.Perm l.reverse := hsp.perm_of_length_le hle
  have hmem : ∀ a ∈ l.reverse, a ∈ P.support := fun a ha => hperm.mem_iff.mpr ha
  have hchP : l.reverse.IsChain (fun a b => s(a, b) ∈ P.edges) := by
    refine chain_imp_mem l.reverse hmchainH (fun a ha b hb hab => ?_)
    by_contra hnotin
    have h1 := hbip a b (hHG hab) hnotin
    exact (h1.mp (hmem a ha)) (hmem b hb)
  have huniq := path_unique P hP l.reverse (List.nodup_reverse.mpr hnd) hchP
    (by rw [List.head?_reverse]; exact hlast) hperm.symm
  apply hne
  rw [← huniq, List.reverse_reverse]

end Bridge

section TJoin

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Toggle the edge `ab` in `H`. -/
def toggle (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := (H.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ (¬ H.Adj x y ∧ s(x, y) = s(a, b) ∧ a ≠ b)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr ⟨fun h => h1 h.symm, by rwa [Sym2.eq_swap], h3⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · exact H.irrefl h1
    · rcases Sym2.eq_iff.mp h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h3 (h4.symm.trans h5)
      · exact h3 (h5.symm.trans h4)⟩

omit [Fintype V] [DecidableEq V] in
theorem toggle_comm (H : SimpleGraph V) (a b : V) : toggle H a b = toggle H b a := by
  ext x y
  simp only [toggle]
  rw [Sym2.eq_swap (a := a) (b := b)]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3.symm⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3.symm⟩

theorem z2_a (x : ZMod 2) : x + 1 + 1 = x := by
  revert x
  decide

theorem z2_b (x y z w : ZMod 2) : x + y + z + z + w = x + y + w := by
  revert x y z w
  decide

open Classical in
/-- Toggling the edge `ab` changes the parity of the degree exactly at `a`. -/
theorem toggle_degree_left (H : SimpleGraph V) (a b : V) (hab : a ≠ b) :
    ((toggle H a b).degree a : ZMod 2) = (H.degree a : ZMod 2) + 1 := by
  have hmem : ∀ y, (toggle H a b).Adj a y ↔ (H.Adj a y ∧ y ≠ b) ∨ (¬ H.Adj a y ∧ y = b) := by
    intro y
    change ((H.Adj a y ∧ s(a, y) ≠ s(a, b)) ∨ (¬ H.Adj a y ∧ s(a, y) = s(a, b) ∧ a ≠ b)) ↔ _
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl ⟨h1, fun e => h2 (by rw [e])⟩
      · exact Or.inr ⟨h1, Sym2.congr_right.mp h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, fun e => h2 (Sym2.congr_right.mp e)⟩
      · exact Or.inr ⟨h1, by rw [h2], hab⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h : H.Adj a b
  · have hset : (toggle H a b).neighborFinset a = (H.neighborFinset a).erase b := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, hmem, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2, h1⟩
        · exact absurd (h2 ▸ h) h1
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h2, h1⟩
    have hb : b ∈ H.neighborFinset a := (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    have hc : ((H.neighborFinset a).erase b).card + 1 = (H.neighborFinset a).card := by
      rw [Finset.card_erase_of_mem hb]
      have : 0 < (H.neighborFinset a).card := Finset.card_pos.mpr ⟨b, hb⟩
      omega
    rw [hset, ← hc]
    push_cast
    rw [z2_a]
  · have hset : (toggle H a b).neighborFinset a = insert b (H.neighborFinset a) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, hmem, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (h1 | h1)
        · exact Or.inr ⟨fun h2 => h (h1 ▸ h2), h1⟩
        · exact Or.inl ⟨h1, fun h2 => h (h2 ▸ h1)⟩
    have hb : b ∉ H.neighborFinset a := fun hb => h ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    rw [hset, Finset.card_insert_of_notMem hb]
    push_cast
    rfl

open Classical in
/-- Toggling the edge `ab` changes the parity of the degree exactly at `a` and at `b`. -/
theorem toggle_degree (H : SimpleGraph V) (a b : V) (hab : a ≠ b) (v : V) :
    ((toggle H a b).degree v : ZMod 2)
      = (H.degree v : ZMod 2) + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    rw [if_pos rfl, if_neg hab, add_zero]
    exact toggle_degree_left H v b hab
  · by_cases hvb : v = b
    · subst hvb
      rw [if_neg hva, if_pos rfl, add_zero, toggle_comm]
      exact toggle_degree_left H v a (Ne.symm hab)
    · rw [if_neg hva, if_neg hvb, add_zero, add_zero]
      have hset : (toggle H a b).neighborFinset v = H.neighborFinset v := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        simp only [toggle]
        have hne : s(v, y) ≠ s(a, b) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hva h1
          · exact hvb h1
        constructor
        · rintro (h | ⟨_, h2, _⟩)
          · exact h.1
          · exact absurd h2 hne
        · intro h
          exact Or.inl ⟨h, hne⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hset]

omit [Fintype V] [DecidableEq V] in
theorem toggle_le (G H : SimpleGraph V) (a b : V) (hH : H ≤ G) (hab : G.Adj a b) :
    toggle H a b ≤ G := by
  intro x y h
  rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩
  · exact hH h1
  · rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]
      exact hab
    · rw [h3, h4]
      exact hab.symm

open Classical in
/-- Along a walk of `B` the parities can be flipped at its two ends, keeping a set `E` of edges
that are not edges of `B`. -/
theorem flip_walk (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) :
    ∀ {a b : V} (_ : B.Walk a b) (H : SimpleGraph V), H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
        ∀ v, (H'.degree v : ZMod 2)
          = (H.degree v : ZMod 2) + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  intro a b w
  induction w with
  | @nil a =>
    intro H hH hE
    refine ⟨H, hH, hE, fun v => ?_⟩
    by_cases h : v = a
    · rw [if_pos h, z2_a]
    · rw [if_neg h, add_zero, add_zero]
  | @cons a u b h w ih =>
    intro H hH hE
    have hau : a ≠ u := B.ne_of_adj h
    obtain ⟨H', h1, h2, h3⟩ := ih (toggle H a u) (toggle_le G H a u hH (hBG h)) (by
      intro e he
      have hne : e ≠ s(a, u) := fun h' => hBE a u h (h' ▸ he)
      have hin := hE e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hin ⊢
        exact Or.inl ⟨hin, hne⟩)
    refine ⟨H', h1, h2, fun v => ?_⟩
    rw [h3 v, toggle_degree H a u hau v]
    exact z2_b _ _ _ _

open Classical in
/-- The graph formed by the edges of a trail has odd degree exactly at its two ends. -/
theorem trail_graph (G : SimpleGraph V) : ∀ {a b : V} (w : G.Walk a b), w.IsTrail →
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ e, e ∈ H.edgeSet ↔ e ∈ w.edges) ∧
      ∀ v, (H.degree v : ZMod 2) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  intro a b w
  induction w with
  | @nil a =>
    intro _
    refine ⟨⊥, bot_le, fun e => by simp, fun v => ?_⟩
    by_cases h : v = a
    · rw [if_pos h]
      simp [two_zero]
    · rw [if_neg h]
      simp
  | @cons a u b h w ih =>
    intro hw
    rw [SimpleGraph.Walk.isTrail_cons] at hw
    obtain ⟨H, h1, h2, h3⟩ := ih hw.1
    have hau : a ≠ u := G.ne_of_adj h
    have hnot : ¬ H.Adj a u := fun h' => hw.2 ((h2 s(a, u)).mp h')
    refine ⟨toggle H a u, toggle_le G H a u h1 h, fun e => ?_, fun v => ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet]
        constructor
        · rintro (⟨h4, _⟩ | ⟨_, h5, _⟩)
          · exact Or.inr ((h2 s(x, y)).mp h4)
          · exact Or.inl h5
        · rintro (h4 | h4)
          · refine Or.inr ⟨fun h5 => ?_, h4, hau⟩
            exact hw.2 (h4 ▸ (h2 s(x, y)).mp h5)
          · exact Or.inl ⟨(h2 s(x, y)).mpr h4, fun h5 => hw.2 (h5 ▸ h4)⟩
    · rw [toggle_degree H a u hau v, h3 v]
      have : ∀ x y z : ZMod 2, y + z + x + y = x + z := by decide
      exact this _ _ _

open Classical in
/-- Two free vertices: parities can be flipped on a set `T` as soon as every component of `B`
that contains neither `s` nor `t` meets `T` in an even number of vertices (the parities of `s`
and `t` are not controlled). -/
theorem flip_set2 (G B : SimpleGraph V) (hBG : B ≤ G) (E : Set (Sym2 V))
    (hBE : ∀ x y, B.Adj x y → s(x, y) ∉ E) (s t : V) :
    ∀ (k : ℕ) (T : Finset V), T.card = k →
      (∀ x, ¬ B.Reachable x s → ¬ B.Reachable x t →
        Even (T.filter (fun y => B.Reachable x y)).card) →
      ∀ H : SimpleGraph V, H ≤ G → (∀ e ∈ E, e ∈ H.edgeSet) →
        ∃ H' : SimpleGraph V, H' ≤ G ∧ (∀ e ∈ E, e ∈ H'.edgeSet) ∧
          ∀ v, v ≠ s → v ≠ t →
            (H'.degree v : ZMod 2) = (H.degree v : ZMod 2) + (if v ∈ T then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hpar H hH hE
    by_cases hTe : T = ∅
    · subst hTe
      exact ⟨H, hH, hE, fun v _ _ => by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
      by_cases hxb : ∃ c, (c = s ∨ c = t) ∧ B.Reachable x c
      · obtain ⟨c, hc, ⟨w⟩⟩ := hxb
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hcard : (T.erase x).card < k := by
          rw [Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih (T.erase x).card hcard (T.erase x) rfl
          (fun z hz hz' => by
            have hfe : (T.erase x).filter (fun y => B.Reachable z y)
                = T.filter (fun y => B.Reachable z y) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, h⟩, h'⟩
                exact ⟨h, h'⟩
              · rintro ⟨h, h'⟩
                refine ⟨⟨?_, h⟩, h'⟩
                intro hyx
                rcases hc with hc | hc
                · exact hz (hc ▸ (hyx ▸ h').trans ⟨w⟩)
                · exact hz' (hc ▸ (hyx ▸ h').trans ⟨w⟩)
            rw [hfe]
            exact hpar z hz hz')
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv hv' => ?_⟩
        have hvc : v ≠ c := by
          rcases hc with hc | hc
          · exact hc ▸ hv
          · exact hc ▸ hv'
        rw [h6 v hv hv', h3 v, if_neg hvc, add_zero]
        by_cases hvx : v = x
        · subst hvx
          simp [hx]
        · simp [hvx, Finset.mem_erase]
      · have hxs : ¬ B.Reachable x s := fun h => hxb ⟨s, Or.inl rfl, h⟩
        have hxt : ¬ B.Reachable x t := fun h => hxb ⟨t, Or.inr rfl, h⟩
        have hev := hpar x hxs hxt
        have hxF : x ∈ T.filter (fun y => B.Reachable x y) :=
          Finset.mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩
        have h2le : 1 < (T.filter (fun y => B.Reachable x y)).card := by
          have := Finset.card_pos.mpr ⟨x, hxF⟩
          rcases hev with ⟨c, hc⟩
          omega
        obtain ⟨y, hyF, hyx⟩ := Finset.exists_mem_ne h2le x
        obtain ⟨hyT, hxy⟩ := Finset.mem_filter.mp hyF
        obtain ⟨w⟩ := hxy
        obtain ⟨H1, h1, h2, h3⟩ := flip_walk G B hBG E hBE w H hH hE
        have hyT' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hyx, hyT⟩
        have hcard : ((T.erase x).erase y).card < k := by
          rw [Finset.card_erase_of_mem hyT', Finset.card_erase_of_mem hx, hT]
          omega
        obtain ⟨H2, h4, h5, h6⟩ := ih _ hcard ((T.erase x).erase y) rfl
          (fun z hz hz' => by
            by_cases hzx : B.Reachable z x
            · have hzy : B.Reachable z y := hzx.trans ⟨w⟩
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = ((T.filter (fun u => B.Reachable z u)).erase x).erase y := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                tauto
              have hxm : x ∈ T.filter (fun u => B.Reachable z u) :=
                Finset.mem_filter.mpr ⟨hx, hzx⟩
              have hym : y ∈ (T.filter (fun u => B.Reachable z u)).erase x :=
                Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyT, hzy⟩⟩
              have hpos := Finset.card_pos.mpr ⟨y, hym⟩
              rw [Finset.card_erase_of_mem hxm] at hpos
              rw [hfe, Finset.card_erase_of_mem hym, Finset.card_erase_of_mem hxm]
              rcases hpar z hz hz' with ⟨c, hc⟩
              exact ⟨c - 1, by omega⟩
            · have hzy : ¬ B.Reachable z y := fun h => hzx (h.trans ⟨w.reverse⟩)
              have hfe : ((T.erase x).erase y).filter (fun u => B.Reachable z u)
                  = T.filter (fun u => B.Reachable z u) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, _, h⟩, h'⟩
                  exact ⟨h, h'⟩
                · rintro ⟨h, h'⟩
                  exact ⟨⟨fun e => hzy (e ▸ h'), fun e => hzx (e ▸ h'), h⟩, h'⟩
              rw [hfe]
              exact hpar z hz hz')
          H1 h1 h2
        refine ⟨H2, h4, h5, fun v hv hv' => ?_⟩
        rw [h6 v hv hv', h3 v]
        by_cases hvx : v = x
        · subst hvx
          have hvy : v ≠ y := fun e => hyx e.symm
          simp [hx, hvy]
        · by_cases hvy : v = y
          · subst hvy
            simp [hyT, hvx]
          · simp [hvx, hvy, Finset.mem_erase]

open Classical in
/-- **mo-251558 under the sharp parity condition.** Let `P` be an `s`-`t` path of `G` with an
interior vertex, such that every edge of `G` off `P` joins a vertex of `P` to a vertex outside
`P`, and let `B` be `G` minus the edges of `P`. If every connected component of `B` that contains
neither `s` nor `t` contains an even number of vertices of `P`, then `G` has a longer `s`-`t`
path. -/
theorem longer_path_of_component_parity2 (G : SimpleGraph V) (s t : V) (P : G.Walk s t)
    (hP : P.IsPath) (hint : ∃ v ∈ P.support, v ≠ s ∧ v ≠ t)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hpar : ∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t →
      Even (((P.support.toFinset.erase s).erase t).filter
        (fun y => (G.deleteEdges {e | e ∈ P.edges}).Reachable x y)).card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  obtain ⟨H0, h1, h2, h3⟩ := trail_graph G P hP.isTrail
  have key := flip_set2 G (G.deleteEdges {e | e ∈ P.edges})
    (SimpleGraph.deleteEdges_le _) {e | e ∈ P.edges}
    (fun x y hxy => ((SimpleGraph.deleteEdges_adj).mp hxy).2) s t
    ((P.support.toFinset.erase s).erase t).card ((P.support.toFinset.erase s).erase t) rfl
  obtain ⟨H, h4, h5, h6⟩ := key (by
    intro x hx hx'
    convert hpar x hx hx') H0 h1 (fun e he => (h2 e).mpr he)
  have hdeg : ∀ v, v ≠ s → v ≠ t → (v ∈ P.support ↔ Odd (H.degree v)) := by
    intro v hvs hvt
    have := h6 v hvs hvt
    rw [h3 v, if_neg hvs, if_neg hvt] at this
    by_cases hv : v ∈ P.support
    · rw [if_pos (Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr ⟨hvs, List.mem_toFinset.mpr hv⟩⟩)]
        at this
      refine iff_of_true hv ?_
      rw [← ZMod.natCast_eq_one_iff_odd, this]
      simp
    · rw [if_neg (fun h => hv (List.mem_toFinset.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))] at this
      refine iff_of_false hv ?_
      rw [Nat.not_odd_iff_even, ← ZMod.natCast_eq_zero_iff_even, this]
      simp
  obtain ⟨v0, hv0, hv0s, hv0t⟩ := hint
  by_cases htev : Even (H.degree t)
  · refine longer_path_of_certificate G s t P hP hbip H h4 (fun e he => h5 e he)
      P.support.toFinset (fun w hw => List.mem_toFinset.mp hw) ?_ ?_ ?_ ?_
    · intro v hvs hvt
      rw [List.mem_toFinset]
      exact hdeg v hvs hvt
    · exact iff_of_true (List.mem_toFinset.mpr P.end_mem_support) htev
    · exact ⟨v0, List.mem_toFinset.mpr hv0, hv0s⟩
    · intro l hl _ v hv
      exact hl.2.2.2 v (List.mem_toFinset.mpr hv)
  · refine longer_path_of_certificate G s t P hP hbip H h4 (fun e he => h5 e he)
      (P.support.toFinset.erase t) (fun w hw => List.mem_toFinset.mp (Finset.mem_of_mem_erase hw))
      ?_ ?_ ?_ ?_
    · intro v hvs hvt
      rw [Finset.mem_erase, List.mem_toFinset]
      constructor
      · exact fun h => (hdeg v hvs hvt).mp h.2
      · exact fun h => ⟨hvt, (hdeg v hvs hvt).mpr h⟩
    · exact iff_of_false (Finset.notMem_erase t _) htev
    · exact ⟨v0, Finset.mem_erase.mpr ⟨hv0t, List.mem_toFinset.mpr hv0⟩, hv0s⟩
    · intro l hl hhead v hv
      by_cases hvt : v = t
      · rw [hvt]
        exact mem_of_head hhead
      · exact hl.2.2.2 v (Finset.mem_erase.mpr ⟨hvt, List.mem_toFinset.mpr hv⟩)

open Classical in
/-- **mo-251558 in its own shape, with one extra hypothesis.** The hypotheses of the problem
(minimum degree 3, a path `P`, every edge off `P` joins `P` to its complement; connectedness of
`G` is not needed) together with: every connected component of `G` minus the edges of `P` that
contains neither `s` nor `t` contains an even number of vertices of `P`. -/
theorem mo251558_of_component_parity (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t) (hdeg : G.minDegree = 3) (hP : P.IsPath)
    (hbip : ∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support))
    (hpar : ∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t →
      Even (((P.support.toFinset.erase s).erase t).filter
        (fun y => (G.deleteEdges {e | e ∈ P.edges}).Reachable x y)).card) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  refine longer_path_of_component_parity2 G s t P hP ?_ hbip (by
    intro x hx hx'
    convert hpar x hx hx')
  by_contra hno
  have hsupp : ∀ v ∈ P.support, v = s ∨ v = t := by
    intro v hv
    by_contra h
    push_neg at h
    exact hno ⟨v, hv, h.1, h.2⟩
  have h3 : ∀ v, 3 ≤ G.degree v := fun v => hdeg ▸ G.minDegree_le_degree v
  obtain ⟨w, hw, hwt⟩ : ∃ w, G.Adj s w ∧ w ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset s ⊆ {t} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_singleton]
      exact hcon w hw
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at hle
    have := h3 s
    omega
  have hws : w ≠ s := (G.ne_of_adj hw).symm
  have hwP : w ∉ P.support := by
    intro h
    rcases hsupp w h with h | h
    · exact hws h
    · exact hwt h
  have hsub : G.neighborFinset w ⊆ {s, t} := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hnot : s(w, x) ∉ P.edges := fun he => hwP (P.fst_mem_support_of_mem_edges he)
    have hx' : x ∈ P.support := by
      by_contra hxn
      exact hwP ((hbip w x hx hnot).mpr hxn)
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hsupp x hx'
  have hle := Finset.card_le_card hsub
  have h2 : ({s, t} : Finset V).card ≤ 2 := Finset.card_le_two
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have := h3 w
  omega

end TJoin

end OMA.Lollipop

theorem OMA.solution : OMA.R_mo_251558_R1.H1 := by
  intro V _ _ G _ s t P _ hdeg hP hbip hpar
  classical
  refine OMA.Lollipop.mo251558_of_component_parity V G s t P hdeg hP hbip ?_
  intro x hx hx'
  have h := hpar x hx hx'
  have hset : {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y} =
      ((((P.support.toFinset.erase s).erase t).filter
        (fun y => (G.deleteEdges {e | e ∈ P.edges}).Reachable x y) : Finset V) : Set V) := by
    ext y
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨hy, hr⟩
      refine ⟨⟨?_, ?_, hy⟩, hr⟩
      · rintro rfl
        exact hx' hr
      · rintro rfl
        exact hx hr
    · rintro ⟨⟨_, _, hy⟩, hr⟩
      exact ⟨hy, hr⟩
  rw [hset, Set.ncard_coe_finset] at h
  convert h
