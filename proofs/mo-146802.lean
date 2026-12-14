import OMAStatements.S_mo_146802

-- Problem: mo-146802
-- Credit: @apullin

namespace OMA.MeanderRenewal

noncomputable section

open OMA.S_mo_146802
open scoped BigOperators
open List

def lOff (l : Option Bool) (b : Bool) : ℕ := if l = some b then 1 else 0

def rOff (r : Option Bool) (b : Bool) : ℕ := if r = some (!b) then 0 else 1

@[simp] theorem lOff_none (b : Bool) : lOff none b = 0 := rfl

@[simp] theorem rOff_none (b : Bool) : rOff none b = 1 := by
  simp [rOff]

@[simp] theorem rOff_some (p b : Bool) : rOff (some p) b = lOff (some p) b := by
  cases p <;> cases b <;> decide

theorem lOff_le (l : Option Bool) (b : Bool) : lOff l b ≤ 1 := by
  simp only [lOff]; split <;> omega

theorem rOff_le (l : Option Bool) (b : Bool) : rOff l b ≤ 1 := by
  simp only [rOff]; split <;> omega

theorem lOff_add (l : Option Bool) :
    lOff l true + lOff l false = if l.isSome then 1 else 0 := by
  cases l with
  | none => decide
  | some p => cases p <;> decide

theorem rOff_add (r : Option Bool) :
    rOff r true + rOff r false = if r.isSome then 1 else 2 := by
  cases r with
  | none => decide
  | some p => cases p <;> decide

structure Strip (l r : Option Bool) (d : ℕ) where
  row : Bool → List ℕ
  pos : ∀ b k, k ∈ row b → 0 < k
  len : ∀ b, lOff l b + (row b).sum = d + rOff r b

theorem Strip.ext {l r d} {x y : Strip l r d} (h : x.row = y.row) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance {l r d} : Finite (Strip l r d) := by
  let f (x : Strip l r d) (b : Bool) : Composition (d + rOff r b - lOff l b) :=
    ⟨x.row b, fun h ↦ x.pos b _ h, by have := x.len b; omega⟩
  refine Finite.of_injective f ?_
  intro x y h
  exact Strip.ext (funext fun b ↦ congrArg Composition.blocks (congrFun h b))

def cuts (s : ℕ) : List ℕ → List ℕ
  | [] => [s]
  | k :: t => s :: cuts (s+k) t

theorem mem_cuts {s a k} :
    k ∈ cuts s a ↔ ∃ p q : List ℕ, a = p ++ q ∧ s + p.sum = k := by
  induction a generalizing s with
  | nil =>
    simp [cuts, eq_comm]
  | cons j t ih =>
    simp only [cuts, mem_cons, ih]
    constructor
    · rintro (rfl | ⟨p, q, h, e⟩)
      · exact ⟨[], j :: t, rfl, by simp⟩
      · exact ⟨j :: p, q, by simp [h], by simpa [Nat.add_assoc] using e⟩
    · rintro ⟨p, q, h, e⟩
      cases p with
      | nil => exact Or.inl (by simpa [eq_comm] using e)
      | cons i p =>
        simp only [cons_append, cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact Or.inr ⟨p, q, h, by simpa [Nat.add_assoc] using e⟩

theorem cuts_bounds {s a k} (h : k ∈ cuts s a) : s ≤ k ∧ k ≤ s + a.sum := by
  obtain ⟨p, q, rfl, rfl⟩ := mem_cuts.mp h
  simp only [List.sum_append]
  omega

@[simp] theorem cuts_start (s a) : s ∈ cuts s a :=
  mem_cuts.mpr ⟨[], a, rfl, by simp⟩

@[simp] theorem cuts_end (s a) : s + a.sum ∈ cuts s a :=
  mem_cuts.mpr ⟨a, [], by simp, rfl⟩

theorem cuts_append_mem {s a b k} :
    k ∈ cuts s (a ++ b) ↔ k ∈ cuts s a ∨ k ∈ cuts (s + a.sum) b := by
  induction a generalizing s with
  | nil =>
    simp only [nil_append, cuts, List.mem_singleton, sum_nil, Nat.add_zero]
    exact ⟨Or.inr, fun h ↦ h.elim (fun e ↦ e ▸ cuts_start s b) id⟩
  | cons j a ih =>
    simp [cuts, ih, Nat.add_assoc, or_assoc]

theorem cuts_translate {s a k t} :
    k ∈ cuts (s+t) a ↔ ∃ j, j ∈ cuts s a ∧ k = t+j := by
  simp only [mem_cuts]
  constructor
  · rintro ⟨p, q, h, e⟩
    exact ⟨s+p.sum, ⟨p,q,h,rfl⟩, by omega⟩
  · rintro ⟨j, ⟨p,q,h,e⟩, rfl⟩
    exact ⟨p,q,h,by omega⟩

theorem cuts_sorted {s a} (hp : ∀ n ∈ a, 0 < n) : (cuts s a).Pairwise (· < ·) := by
  induction a generalizing s with
  | nil => simp [cuts]
  | cons j a ih =>
    simp only [cuts, pairwise_cons]
    exact ⟨fun k hk ↦ by have := (cuts_bounds hk).1; have := hp j (by simp); omega,
      ih (fun n hn ↦ hp n (by simp [hn]))⟩

theorem cuts_inj {s a b} (h : cuts s a = cuts s b) : a = b := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [cuts, show ∀ k t, cuts k t ≠ [] from by
      intro k t; cases t <;> simp [cuts]]
  | cons x a ih =>
    cases b with
    | nil =>
      have hn : ∀ k t, cuts k t ≠ [] := by intro k t; cases t <;> simp [cuts]
      exfalso
      exact hn _ _ (List.cons.inj h).2
    | cons y b =>
      have h' := (List.cons.inj h).2
      have hh : s+x = s+y := by
        cases a <;> cases b <;> exact (List.cons.inj h').1
      have : x = y := by omega
      subst y
      exact congrArg (List.cons x) (ih h')

theorem arcs_append (s : ℕ) (a b : List ℕ) :
    arcs (a ++ b) s = arcs a s ++ arcs b (s + a.sum) := by
  induction a generalizing s with
  | nil => simp [arcs]
  | cons j a ih => simp [arcs, ih, Nat.add_assoc, List.append_assoc]

def shift (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (t + e.1, t + e.2)

theorem arcs_shift (t s : ℕ) (a : List ℕ) :
    arcs a (t+s) = (arcs a s).map (shift t) := by
  induction a generalizing s with
  | nil => rfl
  | cons j a ih =>
    simp only [arcs, List.map_append, List.map_map, Nat.add_assoc, ih]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply, shift, Prod.mk.injEq, true_and]
    omega

theorem arcs_bounds {a s u v} (h : (u,v) ∈ arcs a s) :
    s ≤ u ∧ u < v ∧ v < s + a.sum := by
  induction a generalizing s with
  | nil => simp [arcs] at h
  | cons j a ih =>
    simp only [arcs, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, hi, he⟩ | h
    · injection he with hu hv
      simp only [List.sum_cons]; omega
    · have := ih h
      simp only [List.sum_cons]; omega

def oddParts (a : List ℕ) : ℕ := (a.map (· % 2)).sum

theorem arcs_len (s : ℕ) (a : List ℕ) :
    2 * (arcs a s).length + oddParts a = a.sum := by
  induction a generalizing s with
  | nil => rfl
  | cons j a ih =>
    simp only [arcs, oddParts, List.length_append, List.length_map, List.length_range,
      List.map_cons, List.sum_cons]
    have h := ih (s+j)
    unfold oddParts at h
    omega

def edge (e : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u,v) ∈ e ∨ (v,u) ∈ e

abbrev walk (e : List (ℕ × ℕ)) := Relation.ReflTransGen (edge e)

instance (e : List (ℕ × ℕ)) : Std.Symm (edge e) := ⟨fun _ _ h ↦ h.symm⟩

theorem walk_symm {e u v} (h : walk e u v) : walk e v u :=
  symm h

def connected (e : List (ℕ × ℕ)) (d : ℕ) : Prop := ∀ u v, u ≤ d → v ≤ d → walk e u v

namespace Strip

variable {l r : Option Bool} {d : ℕ}

def edges (x : Strip l r d) := arcs (x.row true) (lOff l true) ++ arcs (x.row false) (lOff l false)

def good (x : Strip l r d) : Prop := connected x.edges d ∧ x.edges.length = d

def atCut (x : Strip l r d) (b : Bool) (k : ℕ) : Prop := k ∈ cuts (lOff l b) (x.row b)

def portal (x : Strip l r d) (k : ℕ) (p : Bool) : Prop :=
  ∀ b, x.atCut b (k + lOff (some p) b)

def noPortal (x : Strip l r d) : Prop := ∀ k, 0 < k → k < d → ∀ p, ¬x.portal k p

theorem cut_bounds {x : Strip l r d} {b k} (h : x.atCut b k) :
    lOff l b ≤ k ∧ k ≤ d + rOff r b := by
  have hh := cuts_bounds h
  rwa [x.len b] at hh

theorem cut_first (x : Strip l r d) (b : Bool) : x.atCut b (lOff l b) :=
  cuts_start _ _

theorem cut_last (x : Strip l r d) (b : Bool) : x.atCut b (d + rOff r b) := by
  unfold atCut
  rw [← x.len b]
  exact cuts_end _ _

theorem edge_bounds {x : Strip l r d} {u v} (h : edge x.edges u v) : u ≤ d ∧ v ≤ d := by
  have aux : ∀ {u v}, (u,v) ∈ x.edges → u ≤ d ∧ v ≤ d := by
    intro u v h
    simp only [edges, List.mem_append] at h
    rcases h with h | h
    · have := arcs_bounds h
      have := x.len true
      have := rOff_le r true
      omega
    · have := arcs_bounds h
      have := x.len false
      have := rOff_le r false
      omega
  exact h.elim aux (fun h ↦ (aux h).symm)

theorem edge_ne {x : Strip l r d} {u v} (h : edge x.edges u v) : u ≠ v := by
  rintro rfl
  rcases h with h | h <;>
    simp only [edges, List.mem_append] at h <;>
    rcases h with h | h <;>
    exact (arcs_bounds h).2.1.false

theorem odd_balance (x : Strip l r d) :
    2 * x.edges.length + (oddParts (x.row true) + oddParts (x.row false)) =
      2 * d + (if r.isSome then 1 else 2) - (if l.isSome then 1 else 0) := by
  have h₁ := arcs_len (lOff l true) (x.row true)
  have h₂ := arcs_len (lOff l false) (x.row false)
  have hl := lOff_add l
  have hr := rOff_add r
  have ht := x.len true
  have hb := x.len false
  simp only [edges, List.length_append]
  omega

theorem odd_le {x : Strip l r d} (h : x.good) :
    oddParts (x.row true) + oddParts (x.row false) ≤ 2 := by
  have he := h.2
  have hb := x.odd_balance
  split at hb <;> split at hb <;> omega

theorem edges_le (x : Strip l r d) (h : l.isSome ∨ r.isSome) : x.edges.length ≤ d := by
  have he := x.odd_balance
  rcases h with h|h <;> simp only [h, if_true] at he <;> split at he <;> omega

end Strip


theorem edge_append {e f u v} :
    edge (e ++ f) u v ↔ edge e u v ∨ edge f u v := by
  simp only [edge, List.mem_append]
  tauto

theorem edge_map {e t u v} :
    edge (e.map (shift t)) u v ↔ ∃ a b, edge e a b ∧ u = t+a ∧ v = t+b := by
  simp only [edge, List.mem_map]
  constructor
  · rintro (⟨⟨a,b⟩, h, e⟩ | ⟨⟨a,b⟩, h, e⟩)
    · obtain ⟨hu,hv⟩ := Prod.mk.inj e
      exact ⟨a,b,Or.inl h,hu.symm,hv.symm⟩
    · obtain ⟨hv,hu⟩ := Prod.mk.inj e
      exact ⟨b,a,Or.inr h,hu.symm,hv.symm⟩
  · rintro ⟨a,b,(h|h),rfl,rfl⟩
    · exact Or.inl ⟨(a,b),h,rfl⟩
    · exact Or.inr ⟨(b,a),h,rfl⟩

namespace Strip

variable {l r : Option Bool} {d k : ℕ} {p : Bool}

def glue (x : Strip l (some p) d) (y : Strip (some p) r k) : Strip l r (d+k) where
  row b := x.row b ++ y.row b
  pos b n h := (List.mem_append.mp h).elim (x.pos b n) (y.pos b n)
  len b := by
    simp only [List.sum_append]
    have hx := x.len b
    have hy := y.len b
    simp only [rOff_some] at hx
    omega

theorem glue_edge {x : Strip l (some p) d} {y : Strip (some p) r k} {u v} :
    edge (x.glue y).edges u v ↔ edge x.edges u v ∨
      ∃ a b, edge y.edges a b ∧ u = d+a ∧ v = d+b := by
  rw [← edge_map, ← edge_append]
  show edge _ u v ↔ _
  simp only [edges, glue, arcs_append, x.len, rOff_some]
  simp only [arcs_shift, List.map_append, edge_append]
  tauto

theorem glue_length {x : Strip l (some p) d} {y : Strip (some p) r k} :
    (x.glue y).edges.length = x.edges.length + y.edges.length := by
  simp only [edges, glue, arcs_append, x.len, rOff_some, arcs_shift,
    List.length_append, List.length_map]
  omega

theorem glue_good {x : Strip l (some p) d} {y : Strip (some p) r k} :
    (x.glue y).good ↔ x.good ∧ y.good := by
  constructor
  · intro h
    have hx (u v) (hu : u ≤ d) (hv : v ≤ d) : walk x.edges u v := by
      have hw := h.1 u v (by omega) (by omega)
      have hm := hw.lift' (fun w ↦ min w d) (p := edge x.edges) (by
        intro a b he
        rcases glue_edge.mp he with e | ⟨a',b',e,rfl,rfl⟩
        · obtain ⟨ha,hb⟩ := edge_bounds e
          simpa [Function.onFun, min_eq_left ha, min_eq_left hb] using
            Relation.ReflTransGen.single e
        · simp only [Function.onFun, min_eq_right (Nat.le_add_right d a'),
            min_eq_right (Nat.le_add_right d b')]
          rfl)
      simpa [Function.onFun, min_eq_left hu, min_eq_left hv] using hm
    have hy (u v) (hu : u ≤ k) (hv : v ≤ k) : walk y.edges u v := by
      have hw := h.1 (d+u) (d+v) (by omega) (by omega)
      have hm := hw.lift' (fun w ↦ w-d) (p := edge y.edges) (by
        intro a b he
        rcases glue_edge.mp he with e | ⟨a',b',e,rfl,rfl⟩
        · obtain ⟨ha,hb⟩ := edge_bounds e
          simp only [Function.onFun, Nat.sub_eq_zero_of_le ha, Nat.sub_eq_zero_of_le hb]
          rfl
        · simpa [Function.onFun] using Relation.ReflTransGen.single e)
      simpa [Function.onFun] using hm
    have hl := h.2
    rw [glue_length] at hl
    have hx' := x.edges_le (by simp)
    have hy' := y.edges_le (by simp)
    exact ⟨⟨hx, by omega⟩,⟨hy, by omega⟩⟩
  · rintro ⟨hx,hy⟩
    refine ⟨?_, by rw [glue_length, hx.2, hy.2]⟩
    have toMiddle (u : ℕ) (hu : u ≤ d+k) : walk (x.glue y).edges u d := by
      by_cases h : u ≤ d
      · exact Relation.ReflTransGen.mono (fun _ _ e ↦ glue_edge.mpr (Or.inl e)) _ _
          (hx.1 u d h le_rfl)
      · have he : u = d + (u - d) := by omega
        conv_lhs => rw [he]
        have hh := (hy.1 (u-d) 0 (by omega) (by omega)).lift (d+·)
          (p := edge (x.glue y).edges) (fun a b e ↦ glue_edge.mpr (Or.inr ⟨a,b,e,rfl,rfl⟩))
        simpa [Function.onFun] using hh
    intro u v hu hv
    exact (toMiddle u hu).trans (walk_symm (toMiddle v hv))

theorem glue_cut {x : Strip l (some p) d} {y : Strip (some p) r k} {b j} :
    (x.glue y).atCut b j ↔ x.atCut b j ∨ ∃ i, y.atCut b i ∧ j = d + i := by
  simp [atCut, glue, cuts_append_mem, x.len, Nat.add_comm d, cuts_translate]

theorem glue_portal_lt {x : Strip l (some p) d} {y : Strip (some p) r k} {j q}
    (h : j < d) : (x.glue y).portal j q ↔ x.portal j q := by
  constructor
  · intro hp b
    rcases glue_cut.mp (hp b) with a | ⟨i,a,hi⟩
    · exact a
    · have hq := lOff_le (some q) b
      have h' := (cut_bounds a).1
      have heq : j + lOff (some q) b = d + rOff (some p) b := by
        rw [rOff_some]; omega
      rw [heq]
      exact x.cut_last b
  · exact fun hx b ↦ glue_cut.mpr (Or.inl (hx b))

theorem glue_portal_gt {x : Strip l (some p) d} {y : Strip (some p) r k} {j q}
    (h : d < j) : (x.glue y).portal j q ↔ y.portal (j-d) q := by
  constructor
  · intro hp b
    rcases glue_cut.mp (hp b) with a | ⟨i,a,hi⟩
    · have ha := (cut_bounds a).2
      have hb := lOff_le (some p) b
      rw [rOff_some] at ha
      have he : j-d + lOff (some q) b = lOff (some p) b := by omega
      rw [he]
      exact y.cut_first b
    · have : j-d + lOff (some q) b = i := by omega
      rw [this]
      exact a
  · intro h b
    exact glue_cut.mpr (Or.inr ⟨j-d + lOff (some q) b, h b, by omega⟩)

theorem glue_portal_middle (x : Strip l (some p) d) (y : Strip (some p) r k) :
    (x.glue y).portal d p := fun b ↦ glue_cut.mpr (Or.inr ⟨_,y.cut_first b,rfl⟩)

theorem no_common_cut {x : Strip l r d} (h : x.good) {j : ℕ} (hj : 0 < j)
    (hd : j ≤ d) : ¬(x.atCut true j ∧ x.atCut false j) := by
  rintro ⟨ht,hb⟩
  have preserve {u v : ℕ} (e : edge x.edges u v) (hu : u < j) : v < j := by
    have aux (b : Bool) (hc : x.atCut b j)
        (he : (u,v) ∈ arcs (x.row b) (lOff l b) ∨
          (v,u) ∈ arcs (x.row b) (lOff l b)) : v < j := by
      obtain ⟨a,b',heq,hj'⟩ := mem_cuts.mp hc
      rw [heq, arcs_append, hj'] at he
      simp only [List.mem_append] at he
      rcases he with (he|he)|(he|he) <;> have := arcs_bounds he <;> omega
    simp only [edge, edges, List.mem_append] at e
    rcases e with (e|e)|(e|e)
    · exact aux true ht (Or.inl e)
    · exact aux false hb (Or.inl e)
    · exact aux true ht (Or.inr e)
    · exact aux false hb (Or.inr e)
  have hw := h.1 0 j (by omega) hd
  have inv {u v : ℕ} (w : walk x.edges u v) (hu : u < j) : v < j := by
    induction w with
    | refl => exact hu
    | tail _ e ih => exact preserve e ih
  exact (lt_irrefl _ (inv hw hj))

theorem portal_unique {x : Strip l r d} (h : x.good) {j p q} (hj : 0 < j) (hd : j ≤ d)
    (hp : x.portal j p) (hq : x.portal j q) : p = q := by
  cases p <;> cases q <;> try rfl
  · exact (x.no_common_cut h hj hd ⟨by simpa [lOff] using hp true,
                                     by simpa [lOff] using hq false⟩).elim
  · exact (x.no_common_cut h hj hd ⟨by simpa [lOff] using hq true,
                                     by simpa [lOff] using hp false⟩).elim

end Strip


theorem split_rows {a b a' b' : List ℕ}
    (hp : ∀ j ∈ a, 0 < j) (hq : ∀ j ∈ a', 0 < j)
    (h : a ++ b = a' ++ b') (hs : a.sum = a'.sum) : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa using h
    | cons j a' =>
      have := hq j (by simp)
      simp only [List.sum_cons, List.sum_nil] at hs
      omega
  | cons j a ih =>
    cases a' with
    | nil =>
      have := hp j (by simp)
      simp only [List.sum_cons, List.sum_nil] at hs
      omega
    | cons j' a' =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      subst j'
      simp only [List.sum_cons] at hs
      obtain ⟨rfl, rfl⟩ := ih (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi))
        (fun i hi ↦ hq i (List.mem_cons_of_mem _ hi)) ht (by omega)
      exact ⟨rfl, rfl⟩

namespace Strip

variable {l r : Option Bool} {d j : ℕ} {p : Bool}

def resize {d' : ℕ} (h : d = d') (x : Strip l r d) : Strip l r d' :=
  ⟨x.row, x.pos, fun b ↦ h ▸ x.len b⟩

@[simp] theorem resize_row {d' : ℕ} (h : d = d') (x : Strip l r d) (b : Bool) :
    (x.resize h).row b = x.row b := rfl

theorem resize_good {d' : ℕ} (h : d = d') (x : Strip l r d) : (x.resize h).good ↔ x.good := by
  subst d'
  rfl

theorem resize_portal {d' : ℕ} (h : d = d') (x : Strip l r d) :
    (x.resize h).portal j p ↔ x.portal j p := Iff.rfl

def glueAt (h : j ≤ d) (x : Strip l (some p) j) (y : Strip (some p) r (d-j)) :
    Strip l r d :=
  (x.glue y).resize (by omega)

@[simp] theorem glueAt_row (h : j ≤ d) (x : Strip l (some p) j)
    (y : Strip (some p) r (d-j)) (b : Bool) :
    (glueAt h x y).row b = x.row b ++ y.row b := rfl

theorem glueAt_good (h : j ≤ d) (x : Strip l (some p) j) (y : Strip (some p) r (d-j)) :
    (glueAt h x y).good ↔ x.good ∧ y.good :=
  (resize_good _ _).trans glue_good

theorem glueAt_middle (h : j ≤ d) (x : Strip l (some p) j) (y : Strip (some p) r (d-j)) :
    (glueAt h x y).portal j p :=
  (resize_portal _ _).mpr (glue_portal_middle x y)

theorem glueAt_lt (h : j ≤ d) (x : Strip l (some p) j) (y : Strip (some p) r (d-j))
    {i q} (hi : i < j) : (glueAt h x y).portal i q ↔ x.portal i q :=
  (resize_portal _ _).trans (glue_portal_lt hi)

theorem glueAt_inj (h : j ≤ d) {x x' : Strip l (some p) j}
    {y y' : Strip (some p) r (d-j)} (e : glueAt h x y = glueAt h x' y') :
    x = x' ∧ y = y' := by
  have ex (b : Bool) := split_rows (x.pos b) (x'.pos b) (congrArg (fun w ↦ w.row b) e)
    (by have := x.len b; have := x'.len b; omega)
  exact ⟨Strip.ext (funext fun b ↦ (ex b).1), Strip.ext (funext fun b ↦ (ex b).2)⟩

theorem exists_split (z : Strip l r d) (h : j ≤ d) (hz : z.portal j p) :
    ∃ (x : Strip l (some p) j) (y : Strip (some p) r (d-j)), glueAt h x y = z := by
  choose a b hab ha using fun c ↦ mem_cuts.mp (hz c)
  have hx (c : Bool) : lOff l c + (a c).sum = j + rOff (some p) c := by
    simpa [atCut, rOff_some] using ha c
  have hy (c : Bool) : lOff (some p) c + (b c).sum = d-j + rOff r c := by
    have e := z.len c
    rw [hab c, List.sum_append] at e
    have := ha c
    omega
  exact ⟨⟨a, fun c i hi ↦ z.pos c i (by rw [hab c]; simp [hi]), hx⟩,
    ⟨b, fun c i hi ↦ z.pos c i (by rw [hab c]; simp [hi]), hy⟩,
    Strip.ext (funext fun c ↦ (hab c).symm)⟩

def flip (x : Strip l r d) : Strip (l.map not) (r.map not) d where
  row b := x.row (!b)
  pos b := x.pos (!b)
  len b := by
    have a : lOff (l.map not) b = lOff l (!b) := by cases l <;> cases b <;> simp [lOff]
    have b' : rOff (r.map not) b = rOff r (!b) := by cases r <;> cases b <;> simp [rOff]
    rw [a,b']
    exact x.len (!b)

theorem flip_cut (x : Strip l r d) (b : Bool) (j : ℕ) :
    x.flip.atCut b j ↔ x.atCut (!b) j := by
  have h : lOff (l.map not) b = lOff l (!b) := by cases l <;> cases b <;> simp [lOff]
  simp [atCut, flip, h]

theorem flip_portal (x : Strip l r d) (j : ℕ) (p : Bool) :
    x.flip.portal j p ↔ x.portal j (!p) := by
  simp only [portal, flip_cut]
  constructor <;> intro h b <;> cases b <;> cases p <;> first | exact h true | exact h false

theorem flip_good (x : Strip l r d) : x.flip.good ↔ x.good := by
  have h : lOff (l.map not) true = lOff l false ∧ lOff (l.map not) false = lOff l true := by
    cases l with
    | none => decide
    | some p => cases p <;> decide
  simp only [good, edges, flip, h.1, h.2, Bool.not_true, Bool.not_false]
  have he {u v} : edge (arcs (x.row false) (lOff l false) ++ arcs (x.row true) (lOff l true)) u v ↔
      edge x.edges u v := by
    simp only [edges, edge_append, or_comm]
  have hrel := funext fun u ↦ funext fun v ↦ propext (@he u v)
  have hl : (arcs (x.row false) (lOff l false) ++ arcs (x.row true) (lOff l true)).length =
      x.edges.length := by simp [edges, Nat.add_comm]
  rw [show connected _ d = connected x.edges d from by unfold connected walk; rw [hrel], hl]
  rfl

theorem flip_noPortal (x : Strip l r d) : x.flip.noPortal ↔ x.noPortal := by
  unfold noPortal
  simp only [flip_portal]
  exact ⟨fun h i hi hd p ↦ by cases p <;> first | exact h i hi hd false | exact h i hi hd true,
    fun h i hi hd p ↦ h i hi hd (!p)⟩

end Strip

abbrev GoodStrip (l r : Option Bool) (d : ℕ) := {x : Strip l r d // x.good}
abbrev Atom (l r : Option Bool) (d : ℕ) := {x : Strip l r d // x.good ∧ x.noPortal}
abbrev Interior (d : ℕ) := ↥(Finset.Ioo (0 : ℕ) d)
abbrev Split (l r : Option Bool) (d : ℕ) :=
  Σ j : Interior d, Σ p : Bool, Atom l (some p) j × GoodStrip (some p) r (d-j)

def combine {l r d} : Atom l r d ⊕ Split l r d → GoodStrip l r d
  | .inl x => ⟨x, x.property.1⟩
  | .inr ⟨j,_p,x,y⟩ =>
    have h := Finset.mem_Ioo.mp j.property
    ⟨Strip.glueAt (d := d) h.2.le x.val y.val,
      (Strip.glueAt_good h.2.le x.val y.val).mpr ⟨x.property.1,y.property⟩⟩

theorem combine_bijective (l r : Option Bool) (d : ℕ) :
    Function.Bijective (@combine l r d) := by
  constructor
  · intro z z' h
    cases z with
    | inl z =>
      cases z' with
      | inl z' => exact congrArg Sum.inl (Subtype.ext (congrArg (fun v : GoodStrip l r d ↦ v.val) h))
      | inr z' =>
        obtain ⟨j,p,x,y⟩ := z'
        have hj := Finset.mem_Ioo.mp j.property
        have h' : z.val = Strip.glueAt hj.2.le x.val y.val := congrArg Subtype.val h
        exact (z.property.2 j hj.1 hj.2 p (h' ▸ Strip.glueAt_middle hj.2.le x.val y.val)).elim
    | inr z =>
      obtain ⟨j,p,x,y⟩ := z
      have hj := Finset.mem_Ioo.mp j.property
      cases z' with
      | inl z' =>
        have h' : Strip.glueAt hj.2.le x.val y.val = z'.val := congrArg Subtype.val h
        exact (z'.property.2 j hj.1 hj.2 p (h' ▸ Strip.glueAt_middle hj.2.le x.val y.val)).elim
      | inr z' =>
        obtain ⟨j',p',x',y'⟩ := z'
        have hj' := Finset.mem_Ioo.mp j'.property
        have h' : Strip.glueAt hj.2.le x.val y.val = Strip.glueAt hj'.2.le x'.val y'.val :=
          congrArg Subtype.val h
        have hjj : j.val = j'.val := by
          rcases lt_trichotomy j.val j'.val with hlt | he | hlt
          · have hp := Strip.glueAt_middle hj.2.le x.val y.val
            have hp' := (Strip.glueAt_lt hj'.2.le x'.val y'.val hlt).mp (h' ▸ hp)
            exact (x'.property.2 j hj.1 hlt p hp').elim
          · exact he
          · have hp := Strip.glueAt_middle hj'.2.le x'.val y'.val
            have hp' := (Strip.glueAt_lt hj.2.le x.val y.val hlt).mp (h' ▸ hp)
            exact (x.property.2 j' hj'.1 hlt p' hp').elim
        have he : j = j' := Subtype.ext hjj
        subst j'
        have hm' : (Strip.glueAt hj.2.le x.val y.val).portal j p' := by
          rw [h']
          exact Strip.glueAt_middle hj.2.le x'.val y'.val
        have hp : p = p' := Strip.portal_unique
          ((Strip.glueAt_good hj.2.le x.val y.val).mpr ⟨x.property.1,y.property⟩)
          hj.1 hj.2.le (Strip.glueAt_middle hj.2.le x.val y.val) hm'
        subst p'
        obtain ⟨hx,hy⟩ := Strip.glueAt_inj hj.2.le h'
        have ex : x = x' := Subtype.ext hx
        have ey : y = y' := Subtype.ext hy
        subst x'
        subst y'
        rfl
  · classical
    rintro ⟨z,hz⟩
    by_cases hp : z.noPortal
    · exact ⟨.inl ⟨z,hz,hp⟩, rfl⟩
    · have he : ∃ j, 0 < j ∧ j < d ∧ ∃ p, z.portal j p := by
        simpa only [Strip.noPortal, not_forall, not_not, exists_prop] using hp
      let j := Nat.find he
      obtain ⟨hj,hd,_p,hp'⟩ := Nat.find_spec he
      obtain ⟨x,y,hr⟩ := z.exists_split hd.le hp'
      have hg := (Strip.glueAt_good hd.le x y).mp (show (Strip.glueAt hd.le x y).good by rwa [hr])
      have hn : x.noPortal := by
        intro i hi hj' q hq
        exact Nat.find_min he hj' ⟨hi, hj'.trans hd, q,
          hr ▸ (Strip.glueAt_lt hd.le x y hj').mpr hq⟩
      exact ⟨.inr ⟨⟨j, Finset.mem_Ioo.mpr ⟨hj,hd⟩⟩,_p,⟨x,hg.1,hn⟩,⟨y,hg.2⟩⟩,
        Subtype.ext hr⟩

noncomputable def combineEquiv (l r : Option Bool) (d : ℕ) : Atom l r d ⊕ Split l r d ≃ GoodStrip l r d :=
  Equiv.ofBijective combine (combine_bijective l r d)


def atomCount (l r : Option Bool) (d : ℕ) : ℕ := Nat.card (Atom l r d)

def stripCount (l r : Option Bool) (d : ℕ) : ℕ := Nat.card (GoodStrip l r d)

theorem stripCount_eq {l r d} :
    stripCount l r d = atomCount l r d +
      ∑ j ∈ Finset.Ioo 0 d, ∑ p : Bool, atomCount l (some p) j * stripCount (some p) r (d-j) := by
  classical
  unfold stripCount atomCount
  rw [← Nat.card_congr (combineEquiv l r d), Nat.card_sum, Nat.card_sigma]
  congr 1
  simp_rw [Nat.card_sigma, Nat.card_prod]
  exact Finset.sum_coe_sort (Finset.Ioo 0 d)
    (fun j ↦ ∑ p : Bool, Nat.card (Atom l (some p) j) * Nat.card (GoodStrip (some p) r (d-j)))

theorem flipAtoms_le (l r : Option Bool) (d : ℕ) :
    atomCount l r d ≤ atomCount (l.map not) (r.map not) d := by
  let f (x : Atom l r d) : Atom (l.map not) (r.map not) d :=
    ⟨x.val.flip, x.val.flip_good.mpr x.property.1, x.val.flip_noPortal.mpr x.property.2⟩
  apply Nat.card_le_card_of_injective f
  intro x y h
  apply Subtype.ext
  apply Strip.ext
  funext b
  have he := congrArg (fun w : Atom (l.map not) (r.map not) d ↦ w.val.row (!b)) h
  simpa [f, Strip.flip] using he

theorem flipGood_le (l r : Option Bool) (d : ℕ) :
    stripCount l r d ≤ stripCount (l.map not) (r.map not) d := by
  let f (x : GoodStrip l r d) : GoodStrip (l.map not) (r.map not) d :=
    ⟨x.val.flip, x.val.flip_good.mpr x.property⟩
  apply Nat.card_le_card_of_injective f
  intro x y h
  apply Subtype.ext
  apply Strip.ext
  funext b
  have he := congrArg (fun w : GoodStrip (l.map not) (r.map not) d ↦ w.val.row (!b)) h
  simpa [f, Strip.flip] using he

def base (d : ℕ) (a b : Composition (d+1)) : Strip none none d where
  row c := if c then a.blocks else b.blocks
  pos c _ := by cases c <;> intro h <;> exact Composition.blocks_pos _ h
  len c := by cases c <;> simp

theorem base_good {d} (a b : Composition (d+1)) :
    (base d a b).good ↔ Good a b := by
  have ha (u v : Fin (d+1)) :
      (meanderGraph a b).Adj u v ↔ edge (base d a b).edges u.val v.val := by
    simp only [meanderGraph, SimpleGraph.fromRel_adj]
    change _ ∧ edge (base d a b).edges u.val v.val ↔ _
    exact and_iff_right_of_imp (fun h he ↦ Strip.edge_ne h (congrArg Fin.val he))
  have hb (u v : Fin (d+1)) :
      (meanderGraph a b).Reachable u v ↔ walk (base d a b).edges u.val v.val := by
    rw [SimpleGraph.reachable_eq_reflTransGen]
    constructor
    · exact Relation.ReflTransGen.lift Fin.val (fun u v e ↦ (ha u v).mp e) u v
    · intro h
      let clip (i : ℕ) : Fin (d+1) := ⟨min i d, by omega⟩
      have hc : ∀ {i} (hi : i ≤ d), (clip i).val = i := fun hi ↦ min_eq_left hi
      have h' := Relation.ReflTransGen.lift clip (fun i j e ↦ by
        apply (ha (clip i) (clip j)).mpr
        obtain ⟨hi,hj⟩ := Strip.edge_bounds e
        rwa [hc hi, hc hj]) _ _ h
      simp only [Function.onFun] at h'
      rwa [show clip u.val = u from Fin.ext (hc (by omega)),
        show clip v.val = v from Fin.ext (hc (by omega))] at h'
  change (connected _ d ∧ (allArcs a b).length = d) ↔
    ((meanderGraph a b).Connected ∧ (allArcs a b).length = d+1-1)
  rw [Nat.add_sub_cancel]
  refine and_congr_left fun _ ↦ ⟨?_,?_⟩
  · intro hg
    refine ⟨fun u v ↦ (hb u v).mpr (hg _ _ (by omega) (by omega))⟩
  · intro hg u v hu hv
    exact (hb ⟨u, by omega⟩ ⟨v, by omega⟩).mp (hg.preconnected _ _)

theorem stripCount_base (d : ℕ) : stripCount none none d = goodCount (d+1) := by
  unfold stripCount goodCount
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun p : {p : Composition (d+1) × Composition (d+1) // Good p.1 p.2} ↦
    (⟨base d p.val.1 p.val.2, (base_good _ _).mpr p.property⟩ : GoodStrip none none d)) ?_
  constructor
  · intro x y h
    apply Subtype.ext
    apply Prod.ext <;> apply Composition.ext
    · exact congrArg (fun w : GoodStrip none none d ↦ w.val.row true) h
    · exact congrArg (fun w : GoodStrip none none d ↦ w.val.row false) h
  · intro x
    let comp (p : Bool) : Composition (d+1) :=
      ⟨x.val.row p, fun h ↦ x.val.pos p _ h, by simpa using x.val.len p⟩
    have h : base d (comp true) (comp false) = x.val :=
      Strip.ext (funext fun b ↦ by cases b <;> rfl)
    exact ⟨⟨(comp true, comp false), (base_good _ _).mp (h.symm ▸ x.property)⟩, Subtype.ext h⟩

def nonzero (a : ℕ → ℕ) (d : ℕ) : ℕ := if d = 0 then 0 else a d

def tile (d : ℕ) : ℕ := nonzero (fun n ↦ ∑ p : Bool, atomCount (some true) (some p) n) d
def tail (d : ℕ) : ℕ := nonzero (atomCount (some true) none) d
def head (d : ℕ) : ℕ := nonzero (atomCount none (some true)) d
def bare (d : ℕ) : ℕ := atomCount none none d
def rest (d : ℕ) : ℕ := nonzero (stripCount (some true) none) d

theorem stripCount_flip (d : ℕ) : stripCount (some false) none d = stripCount (some true) none d :=
  le_antisymm (flipGood_le (some false) none d) (flipGood_le (some true) none d)

theorem atomCount_flip (d : ℕ) : atomCount none (some false) d = atomCount none (some true) d :=
  le_antisymm (flipAtoms_le none (some false) d) (flipAtoms_le none (some true) d)

theorem sum_extend {R : Type*} [NonUnitalNonAssocSemiring R] {a b : ℕ → R}
    (ha : a 0 = 0) (hb : b 0 = 0) (d : ℕ) :
    ∑ j ∈ Finset.Ioo 0 d, a j * b (d-j) = ∑ j ∈ Finset.range (d+1), a j * b (d-j) := by
  apply Finset.sum_subset
  · intro j hj
    have := Finset.mem_Ioo.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj hn
    have := Finset.mem_range.mp hj
    have h : j = 0 ∨ j = d := by
      simp only [Finset.mem_Ioo] at hn
      omega
    rcases h with rfl | rfl <;> simp [ha,hb]

theorem rest_rec (d : ℕ) :
    rest d = tail d + ∑ j ∈ Finset.range (d+1), tile j * rest (d-j) := by
  rw [← sum_extend (show tile 0 = 0 from rfl) (show rest 0 = 0 from rfl)]
  by_cases h : d = 0
  · subst d
    simp [rest, tail, nonzero]
  simp only [rest, tail, nonzero, h, if_false]
  rw [stripCount_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h' := Finset.mem_Ioo.mp hj
  simp only [tile, nonzero, show j ≠ 0 by omega, show d-j ≠ 0 by omega, if_false,
    Fintype.sum_bool, stripCount_flip, add_mul]

theorem full_rec (d : ℕ) :
    goodCount (d+1) = bare d + 2 * ∑ j ∈ Finset.range (d+1), head j * rest (d-j) := by
  rw [← sum_extend (show head 0 = 0 from rfl) (show rest 0 = 0 from rfl)]
  rw [← stripCount_base, stripCount_eq, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h' := Finset.mem_Ioo.mp hj
  simp only [head, rest, nonzero, show j ≠ 0 by omega, show d-j ≠ 0 by omega, if_false,
    Fintype.sum_bool, stripCount_flip, atomCount_flip, two_mul]


def oddEnds (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: t => if j % 2 = 1 then (s+j) :: oddEnds (s+j) t else oddEnds (s+j) t

theorem oddEnds_length (s : ℕ) (a : List ℕ) : (oddEnds s a).length = oddParts a := by
  induction a generalizing s with
  | nil => rfl
  | cons j a ih =>
    simp only [oddEnds, oddParts, List.map_cons, List.sum_cons]
    have h := ih (s+j)
    unfold oddParts at h
    split
    · rw [List.length_cons]; omega
    · omega

theorem oddEnds_bounds {s a k} (h : k ∈ oddEnds s a) : s < k ∧ k ≤ s+a.sum := by
  induction a generalizing s with
  | nil => simp [oddEnds] at h
  | cons j a ih =>
    simp only [oddEnds] at h
    split at h
    next hodd =>
      rcases List.mem_cons.mp h with rfl | h
      · simp only [List.sum_cons]; omega
      · have := ih h; simp only [List.sum_cons]; omega
    next =>
      have := ih h; simp only [List.sum_cons]; omega

theorem countP_step {a : List ℕ} {k : ℕ} (h : k+1 ∉ a) :
    a.countP (fun j ↦ decide (j ≤ k+1)) = a.countP (fun j ↦ decide (j ≤ k)) := by
  apply List.countP_congr
  intro j hj
  have hn : j ≠ k+1 := fun e ↦ h (e ▸ hj)
  simp only [decide_eq_true_eq]
  omega

theorem parity_at_cut {s a k} (h : k ∈ cuts s a) :
    k % 2 = (s + (oddEnds s a).countP (fun j ↦ decide (j ≤ k))) % 2 := by
  have aux {s : ℕ} {a : List ℕ} (h : ∀ j ∈ a, s < j) : a.countP (fun j ↦ decide (j ≤ s)) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj
    simp only [decide_eq_true_eq]
    exact not_le_of_gt (h j hj)
  induction a generalizing s with
  | nil =>
    have hk : k = s := by simpa [cuts] using h
    subst k
    simp [oddEnds]
  | cons j a ih =>
    simp only [cuts, List.mem_cons] at h
    rcases h with rfl | h
    · have e := aux (s := k) (fun _ h ↦ (oddEnds_bounds (a := j :: a) h).1)
      rw [e, Nat.add_zero]
    · have hk := (cuts_bounds h).1
      have he := ih h
      simp only [oddEnds]
      split
      next hodd =>
        rw [List.countP_cons, if_pos (decide_eq_true hk)]
        omega
      next hodd => omega

namespace Strip

variable {l r : Option Bool} {d : ℕ}

def odds (x : Strip l r d) (b : Bool) := oddEnds (lOff l b) (x.row b)

theorem odds_length (x : Strip l r d) (h : x.good) (b : Bool) : (x.odds b).length ≤ 2 := by
  have he := oddEnds_length (lOff l b) (x.row b)
  have hh := x.odd_le h
  cases b <;> unfold odds <;> omega

theorem odds_bound {x : Strip l r d} {b k} (h : k ∈ x.odds b) : k < d+2 := by
  have := (oddEnds_bounds h).2
  have := x.len b
  have := rOff_le r b
  omega

def marks (x : Strip l r d) (b : Bool) (i : Fin 2) : Option (Fin (d+2)) :=
  if h : (i : ℕ) < (x.odds b).length then
    some ⟨(x.odds b)[i.val], odds_bound (getElem_mem h)⟩
  else none

theorem marks_get (x : Strip l r d) (b : Bool) (i : Fin 2) :
    (x.marks b i).map Fin.val = (x.odds b)[i.val]? := by
  unfold marks
  split
  · rw [List.getElem?_eq_getElem ‹_›]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl

def cellN (d : ℕ) : ℕ := (d+3)/2

def bit (b : Bool) : ℕ := if b then 1 else 0

instance (x : Strip l r d) (b : Bool) (k : ℕ) : Decidable (x.atCut b k) :=
  inferInstanceAs (Decidable (k ∈ cuts (lOff l b) (x.row b)))

def bits (x : Strip l r d) (i : ℕ) : Bool → Bool → Bool :=
  fun b c ↦ decide (x.atCut b (2*i+bit c))

def hasCell (x : Strip l r d) (i : ℕ) (b : Bool) : Bool :=
  x.bits i b false || x.bits i b true

theorem hasCell_iff {x : Strip l r d} {i b} :
    x.hasCell i b = true ↔ ∃ c, x.atCut b (2*i+bit c) := by
  simp [hasCell, bits, Bool.exists_bool]

def tag (x : Strip l r d) (i : ℕ) : Option Bool :=
  if x.hasCell i true then some true else if x.hasCell i false then some false else none

theorem cell_disjoint {x : Strip l r d} (hx : x.good) (hn : x.noPortal) {i : ℕ}
    (hi : 0 < i) (hd : 2*i+1 ≤ d) :
    ¬(x.hasCell i true = true ∧ x.hasCell i false = true) := by
  rintro ⟨h₁,h₂⟩
  obtain ⟨a,ha⟩ := hasCell_iff.mp h₁
  obtain ⟨b,hb⟩ := hasCell_iff.mp h₂
  cases a <;> cases b
  · exact x.no_common_cut (j := 2*i) hx (by omega) (by omega) ⟨by simpa [bit] using ha, by simpa [bit] using hb⟩
  · apply hn (2*i) (by omega) (by omega) false
    intro b
    cases b
    · exact hb
    · exact ha
  · apply hn (2*i) (by omega) (by omega) true
    intro b
    cases b
    · exact hb
    · exact ha
  · exact x.no_common_cut hx (by omega) hd ⟨ha,hb⟩

theorem tag_eq {x : Strip l r d} {i : ℕ}
    (h : ¬(x.hasCell i true = true ∧ x.hasCell i false = true)) (b : Bool) :
    x.hasCell i b = true ↔ x.tag i = some b := by
  cases eh : x.hasCell i true <;> cases ef : x.hasCell i false <;>
    cases b <;> simp_all [tag]

def markCell (m : Option (Fin (d+2))) : ℕ := ((m.map Fin.val).getD 0) / 2

abbrev AtomCode (d : ℕ) :=
  (Bool → Fin 2 → Option (Fin (d+2))) ×
  ((Bool → Bool → Bool) × (Bool → Bool → Bool) × (Bool → Fin 2 → Bool → Bool → Bool)) ×
  (Fin (cellN d) → Option Bool)

def encode (x : Strip l r d) : AtomCode d :=
  (x.marks, (x.bits 0, x.bits (cellN d - 1), fun b j ↦ x.bits (markCell (x.marks b j))),
    fun i ↦ x.tag i)

theorem encode_inj {x y : Strip l r d} (hx : x.good) (hy : y.good)
    (hnx : x.noPortal) (hny : y.noPortal) (he : x.encode = y.encode) : x = y := by
  have hm : x.marks = y.marks := congrArg Prod.fst he
  have ho (b : Bool) : x.odds b = y.odds b := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < 2
    · have he' := congrFun (congrFun hm b) (⟨i,h⟩ : Fin 2)
      have hmap := congrArg (Option.map Fin.val) he'
      rwa [marks_get, marks_get] at hmap
    · rw [List.getElem?_eq_none (by have := x.odds_length hx b; omega),
        List.getElem?_eq_none (by have := y.odds_length hy b; omega)]
  have hm0 : x.bits 0 = y.bits 0 := congrArg (fun z : AtomCode d ↦ z.2.1.1) he
  have hml : x.bits (cellN d - 1) = y.bits (cellN d - 1) :=
    congrArg (fun z : AtomCode d ↦ z.2.1.2.1) he
  have hmx (b : Bool) (j : Fin 2) :
      x.bits (markCell (x.marks b j)) = y.bits (markCell (x.marks b j)) := by
    have h := congrArg (fun z : AtomCode d ↦ z.2.1.2.2 b j) he
    change x.bits (markCell (x.marks b j)) = y.bits (markCell (y.marks b j)) at h
    rwa [← hm] at h
  have hb (i : Fin (cellN d)) : x.bits i = y.bits i := by
    by_cases h₀ : i.val = 0
    · simpa only [h₀] using hm0
    by_cases hl : i.val = cellN d - 1
    · simpa only [hl] using hml
    by_cases hm' : ∃ b j, i.val = markCell (x.marks b j)
    · obtain ⟨b,j,h⟩ := hm'
      simpa only [h] using hmx b j
    have hi : 0 < i.val := by omega
    have hlim : 2*i.val + 1 ≤ d := by
      have hh := i.isLt
      unfold cellN at hh hl
      omega
    have hne (b : Bool) : 2*i.val + 1 ∉ x.odds b := by
      intro hmem
      obtain ⟨j,hj,he'⟩ := List.mem_iff_getElem.mp hmem
      have hj₂ : j < 2 := by have := x.odds_length hx b; omega
      rw [← Option.some.injEq, ← List.getElem?_eq_getElem hj, ← marks_get x b ⟨j,hj₂⟩] at he'
      exact hm' ⟨b,⟨j,hj₂⟩,by unfold markCell; rw [he']; simp; omega⟩
    have htag : x.tag i = y.tag i := congrArg (fun z : AtomCode d ↦ z.2.2 i) he
    have hhas (b : Bool) : x.hasCell i b = true ↔ y.hasCell i b = true := by
      rw [tag_eq (cell_disjoint hx hnx hi hlim), tag_eq (cell_disjoint hy hny hi hlim), htag]
    have hp (b c : Bool) :
        (x.odds b).countP (fun j ↦ decide (j ≤ 2*i.val+bit c)) =
          (x.odds b).countP (fun j ↦ decide (j ≤ 2*i.val)) := by
      cases c
      · rfl
      · exact countP_step (hne b)
    funext b c
    apply Bool.eq_iff_iff.mpr
    simp only [bits, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨c',hc'⟩ := hasCell_iff.mp ((hhas b).mp (hasCell_iff.mpr ⟨c,h⟩))
      have hh := parity_at_cut h
      have hh' := parity_at_cut hc'
      change _ = (lOff l b + (x.odds b).countP _) % 2 at hh
      change _ = (lOff l b + (y.odds b).countP _) % 2 at hh'
      rw [← ho b, hp b c'] at hh'
      rw [hp b c] at hh
      have hcc : c = c' := by cases c <;> cases c' <;> simp [bit] at hh hh' ⊢ <;> omega
      simpa [hcc] using hc'
    · intro h
      obtain ⟨c',hc'⟩ := hasCell_iff.mp ((hhas b).mpr (hasCell_iff.mpr ⟨c,h⟩))
      have hh := parity_at_cut h
      have hh' := parity_at_cut hc'
      change _ = (lOff l b + (y.odds b).countP _) % 2 at hh
      change _ = (lOff l b + (x.odds b).countP _) % 2 at hh'
      rw [← ho b, hp b c] at hh
      rw [hp b c'] at hh'
      have hcc : c = c' := by cases c <;> cases c' <;> simp [bit] at hh hh' ⊢ <;> omega
      simpa [hcc] using hc'
  apply Strip.ext
  funext b
  apply cuts_inj (s := lOff l b)
  apply (cuts_sorted (x.pos b)).eq_of_mem_iff (cuts_sorted (y.pos b))
  intro j
  change x.atCut b j ↔ y.atCut b j
  by_cases hj : j < d+2
  · have hm : j/2 < cellN d := by unfold cellN; omega
    have i := hb ⟨j/2,hm⟩
    let c := decide (j % 2 = 1)
    have hcoord : 2*(j/2)+bit c = j := by
      by_cases he : j % 2 = 1 <;> simp [c,bit,he] <;> omega
    have hf := congrFun (congrFun i b) c
    simpa [bits, hcoord] using (Bool.eq_iff_iff.mp hf)
  · have hlim := rOff_le r b
    exact ⟨fun h ↦ by have := (cut_bounds h).2; omega,
           fun h ↦ by have := (cut_bounds h).2; omega⟩

end Strip

theorem atomBound (l r : Option Bool) (d : ℕ) :
    atomCount l r d ≤ (d+3)^4 * 16^6 * 3^(Strip.cellN d) := by
  classical
  have h := Nat.card_le_card_of_injective (fun x : Atom l r d ↦ x.val.encode)
    (fun x y h ↦ Subtype.ext (Strip.encode_inj x.property.1 y.property.1
      x.property.2 y.property.2 h))
  have he : Nat.card (Strip.AtomCode d) = (d+3)^4 * 16^6 * 3^(Strip.cellN d) := by
    rw [Nat.card_eq_fintype_card]
    unfold Strip.AtomCode
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
    have : d + 2 + 1 = d + 3 := by omega
    rw [this]
    ring
  exact he ▸ h

-- These certificates check explicit paths and cut coordinates for a finite subset of the tiles.
structure Cert where
  a : List ℕ
  b : List ℕ
  visit : List ℕ

def Cert.row (c : Cert) (p : Bool) : List ℕ := if p then c.a else c.b

def Cert.edges (l : Option Bool) (c : Cert) :=
  arcs c.a (lOff l true) ++ arcs c.b (lOff l false)

instance (e : List (ℕ × ℕ)) (u v : ℕ) : Decidable (edge e u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ e ∨ (v,u) ∈ e))

def Cert.valid (c : Cert) (l r : Option Bool) (d : ℕ) : Prop :=
  (∀ b : Bool, ∀ k ∈ c.row b, 0 < k) ∧
  (∀ b : Bool, lOff l b + (c.row b).sum = d + rOff r b) ∧
  c.visit.IsChain (edge (c.edges l)) ∧
  (∀ i : Fin (d+1), i.val ∈ c.visit) ∧
  (c.edges l).length = d ∧
  ∀ i : Fin d, 0 < i.val → ∀ p : Bool,
    ¬∀ b : Bool, i.val + lOff (some p) b ∈ cuts (lOff l b) (c.row b)

instance (c : Cert) (l r : Option Bool) (d : ℕ) : Decidable (c.valid l r d) := by
  unfold Cert.valid
  infer_instance

theorem walk_of_chain {e : List (ℕ × ℕ)} {xs : List ℕ} (h : xs.IsChain (edge e))
    {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) : walk e a b := by
  cases xs with
  | nil => simp at ha
  | cons j xs =>
    have hh := h.induction (walk e j) (j :: xs) (fun {_ _} e w ↦ w.tail e) (fun _ ↦ .refl)
    exact (walk_symm (hh a ha)).trans (hh b hb)

def Cert.atom {l r : Option Bool} {d : ℕ} (c : Cert) (h : c.valid l r d) : Atom l r d := by
  let x : Strip l r d := ⟨c.row,h.1,h.2.1⟩
  have hw := h.2.2.1
  have hv := h.2.2.2.1
  have he := h.2.2.2.2.1
  have hn := h.2.2.2.2.2
  refine ⟨x, ⟨?_,he⟩, ?_⟩
  · intro u v hu hv'
    exact walk_of_chain hw (hv ⟨u, by omega⟩) (hv ⟨v, by omega⟩)
  · intro i hi hd p
    exact hn ⟨i,hd⟩ hi p

def Cert.pair (c : Cert) := (c.a,c.b)

theorem cert_card {l r d} (cs : List Cert) (h : ∀ c ∈ cs, c.valid l r d)
    (hn : (cs.map Cert.pair).Nodup) : cs.length ≤ atomCount l r d := by
  classical
  let f (c : {c // c ∈ cs}) := c.val.atom (h c.val c.property)
  let xs := cs.attach.map f
  have hm : xs.map (fun a : Atom l r d ↦ (a.val.row true,a.val.row false)) = cs.map Cert.pair := by
    unfold xs
    rw [List.map_map]
    change (cs.attach.map fun c ↦ c.val.pair) = cs.map Cert.pair
    exact List.attach_map_val
  have hh := List.Nodup.of_map _ (hm.symm ▸ hn)
  let := Fintype.ofFinite (Atom l r d)
  have le := List.Nodup.length_le_card hh
  rw [← Nat.card_eq_fintype_card] at le
  simpa [xs, atomCount] using le

def certificates : ℕ → Bool → List Cert
  | 1, false => [
      ⟨[], [2], [0,1]⟩
    ]
  | 4, true => [
      ⟨[4], [4], [0,3,2,1,4]⟩
    ]
  | 6, true => [
      ⟨[2,4], [6], [0,5,4,1,2,3,6]⟩,
      ⟨[6], [4,2], [0,3,4,5,2,1,6]⟩,
      ⟨[6], [6], [0,5,2,3,4,1,6]⟩
    ]
  | 8, true => [
      ⟨[2,6], [6,2], [0,5,6,7,4,1,2,3,8]⟩,
      ⟨[4,4], [8], [0,7,6,1,4,3,2,5,8]⟩,
      ⟨[8], [4,4], [0,3,6,5,4,7,2,1,8]⟩,
      ⟨[8], [8], [0,7,2,5,4,3,6,1,8]⟩
    ]
  | 9, false => [
      ⟨[8], [4,6], [0,3,6,7,2,1,8,5,4,9]⟩,
      ⟨[8], [6,4], [0,5,4,1,8,7,2,3,6,9]⟩
    ]
  | 10, true => [
      ⟨[2,8], [6,4], [0,5,8,7,6,9,4,1,2,3,10]⟩,
      ⟨[2,8], [8,2], [0,7,6,1,2,5,8,9,4,3,10]⟩,
      ⟨[2,8], [10], [0,9,4,5,8,1,2,7,6,3,10]⟩,
      ⟨[4,2,4], [10], [0,9,8,1,4,5,6,3,2,7,10]⟩,
      ⟨[4,6], [8,2], [0,7,8,9,6,1,4,3,2,5,10]⟩,
      ⟨[4,6], [10], [0,9,6,3,2,7,8,1,4,5,10]⟩,
      ⟨[6,4], [4,6], [0,3,4,9,8,5,2,1,6,7,10]⟩,
      ⟨[6,4], [10], [0,9,8,1,6,3,4,5,2,7,10]⟩,
      ⟨[10], [4,2,4], [0,3,8,7,4,5,6,9,2,1,10]⟩,
      ⟨[10], [4,6], [0,3,8,5,6,7,4,9,2,1,10]⟩,
      ⟨[10], [6,4], [0,5,6,9,2,3,8,7,4,1,10]⟩,
      ⟨[10], [8,2], [0,7,4,3,8,9,2,5,6,1,10]⟩,
      ⟨[10], [10], [0,9,2,7,4,5,6,3,8,1,10]⟩
    ]
  | 11, false => [
      ⟨[2,8], [6,6], [0,5,8,9,4,1,2,3,10,7,6,11]⟩,
      ⟨[8,2], [6,6], [0,5,4,1,8,9,10,7,2,3,6,11]⟩,
      ⟨[10], [4,2,6], [0,3,8,9,2,1,10,7,4,5,6,11]⟩,
      ⟨[10], [6,2,4], [0,5,6,7,4,1,10,9,2,3,8,11]⟩
    ]
  | 12, true => [
      ⟨[2,2,8], [10,2], [0,9,8,1,2,7,10,11,6,3,4,5,12]⟩,
      ⟨[2,6,4], [6,6], [0,5,6,11,10,7,4,1,2,3,8,9,12]⟩,
      ⟨[2,10], [6,2,4], [0,5,10,9,6,7,8,11,4,1,2,3,12]⟩,
      ⟨[2,10], [6,6], [0,5,10,7,8,9,6,11,4,1,2,3,12]⟩,
      ⟨[2,10], [8,2,2], [0,7,8,9,6,1,2,5,10,11,4,3,12]⟩,
      ⟨[4,2,6], [10,2], [0,9,10,11,8,1,4,5,6,3,2,7,12]⟩,
      ⟨[4,4,4], [12], [0,11,10,1,4,7,6,5,8,3,2,9,12]⟩,
      ⟨[4,8], [8,4], [0,7,10,9,8,11,6,1,4,3,2,5,12]⟩,
      ⟨[6,6], [4,6,2], [0,3,4,9,10,11,8,5,2,1,6,7,12]⟩,
      ⟨[6,6], [10,2], [0,9,10,11,8,1,6,3,4,5,2,7,12]⟩,
      ⟨[8,4], [12], [0,11,10,1,8,3,6,5,4,7,2,9,12]⟩,
      ⟨[12], [4,4,4], [0,3,10,9,4,7,6,5,8,11,2,1,12]⟩,
      ⟨[12], [4,8], [0,3,10,5,8,7,6,9,4,11,2,1,12]⟩,
      ⟨[12], [12], [0,11,2,9,4,7,6,5,8,3,10,1,12]⟩
    ]
  | 13, false => [
      ⟨[2,10], [6,2,6], [0,5,10,11,4,1,2,3,12,9,6,7,8,13]⟩,
      ⟨[4,8], [8,6], [0,7,10,11,6,1,4,3,2,5,12,9,8,13]⟩,
      ⟨[4,8], [10,4], [0,9,8,1,4,5,12,11,6,3,2,7,10,13]⟩,
      ⟨[8,4], [4,10], [0,3,6,11,10,7,2,1,8,9,12,5,4,13]⟩,
      ⟨[8,4], [6,8], [0,5,4,1,8,11,10,9,12,7,2,3,6,13]⟩,
      ⟨[10,2], [6,2,6], [0,5,6,7,4,1,10,11,12,9,2,3,8,13]⟩,
      ⟨[12], [4,2,8], [0,3,10,9,4,5,8,11,2,1,12,7,6,13]⟩,
      ⟨[12], [4,4,6], [0,3,10,11,2,1,12,9,4,7,6,5,8,13]⟩,
      ⟨[12], [4,10], [0,3,10,7,6,11,2,1,12,5,8,9,4,13]⟩,
      ⟨[12], [6,4,4], [0,5,8,7,6,9,4,1,12,11,2,3,10,13]⟩,
      ⟨[12], [6,8], [0,5,8,11,2,3,10,9,4,1,12,7,6,13]⟩,
      ⟨[12], [8,2,4], [0,7,6,1,12,11,2,5,8,9,4,3,10,13]⟩,
      ⟨[12], [8,6], [0,7,6,1,12,9,4,3,10,11,2,5,8,13]⟩,
      ⟨[12], [10,4], [0,9,4,5,8,1,12,11,2,7,6,3,10,13]⟩
    ]
  | 14, true => [
      ⟨[2,2,10], [10,2,2], [0,9,10,11,8,1,2,7,12,13,6,3,4,5,14]⟩,
      ⟨[2,4,8], [12,2], [0,11,10,1,2,9,12,13,8,3,6,5,4,7,14]⟩,
      ⟨[2,4,8], [14], [0,13,8,5,4,9,12,1,2,11,10,3,6,7,14]⟩,
      ⟨[2,6,6], [6,6,2], [0,5,6,11,12,13,10,7,4,1,2,3,8,9,14]⟩,
      ⟨[2,8,4], [8,6], [0,7,6,1,2,5,8,13,12,9,4,3,10,11,14]⟩,
      ⟨[2,12], [6,4,4], [0,5,12,11,6,9,8,7,10,13,4,1,2,3,14]⟩,
      ⟨[2,12], [6,8], [0,5,12,7,10,9,8,11,6,13,4,1,2,3,14]⟩,
      ⟨[2,12], [8,4,2], [0,7,10,9,8,11,6,1,2,5,12,13,4,3,14]⟩,
      ⟨[2,12], [8,6], [0,7,10,11,6,1,2,5,12,9,8,13,4,3,14]⟩,
      ⟨[2,12], [10,4], [0,9,8,1,2,7,10,13,4,5,12,11,6,3,14]⟩,
      ⟨[2,12], [12,2], [0,11,6,5,12,13,4,7,10,1,2,9,8,3,14]⟩,
      ⟨[2,12], [14], [0,13,4,9,8,5,12,1,2,11,6,7,10,3,14]⟩,
      ⟨[4,2,4,4], [14], [0,13,12,1,4,9,8,5,6,7,10,3,2,11,14]⟩,
      ⟨[4,2,8], [10,4], [0,9,12,11,10,13,8,1,4,5,6,3,2,7,14]⟩,
      ⟨[4,4,6], [12,2], [0,11,12,13,10,1,4,7,6,5,8,3,2,9,14]⟩,
      ⟨[4,6,4], [8,6], [0,7,8,13,12,9,6,1,4,3,2,5,10,11,14]⟩,
      ⟨[4,6,4], [14], [0,13,12,1,4,9,6,7,8,5,10,3,2,11,14]⟩,
      ⟨[4,10], [8,2,4], [0,7,12,11,8,9,10,13,6,1,4,3,2,5,14]⟩,
      ⟨[4,10], [8,6], [0,7,12,9,10,11,8,13,6,1,4,3,2,5,14]⟩,
      ⟨[4,10], [10,4], [0,9,10,13,6,3,2,7,12,11,8,1,4,5,14]⟩,
      ⟨[4,10], [12,2], [0,11,8,3,2,9,10,1,4,7,12,13,6,5,14]⟩,
      ⟨[4,10], [14], [0,13,6,7,12,1,4,9,10,3,2,11,8,5,14]⟩,
      ⟨[6,4,4], [14], [0,13,12,1,6,7,10,3,4,9,8,5,2,11,14]⟩,
      ⟨[6,8], [4,6,4], [0,3,4,9,12,11,10,13,8,5,2,1,6,7,14]⟩,
      ⟨[6,8], [4,8,2], [0,3,4,11,10,5,2,1,6,9,12,13,8,7,14]⟩,
      ⟨[6,8], [4,10], [0,3,4,13,8,9,12,5,2,1,6,11,10,7,14]⟩,
      ⟨[6,8], [10,4], [0,9,12,11,10,13,8,1,6,3,4,5,2,7,14]⟩,
      ⟨[6,8], [12,2], [0,11,10,1,6,5,2,9,12,13,8,3,4,7,14]⟩,
      ⟨[6,8], [14], [0,13,8,5,2,11,10,3,4,9,12,1,6,7,14]⟩,
      ⟨[8,2,4], [14], [0,13,12,1,8,5,4,9,10,3,6,7,2,11,14]⟩,
      ⟨[8,6], [4,10], [0,3,6,11,12,5,4,13,10,7,2,1,8,9,14]⟩,
      ⟨[8,6], [6,8], [0,5,4,1,8,11,12,7,2,3,6,13,10,9,14]⟩,
      ⟨[8,6], [12,2], [0,11,12,13,10,1,8,3,6,5,4,7,2,9,14]⟩,
      ⟨[8,6], [14], [0,13,10,3,6,7,2,11,12,1,8,5,4,9,14]⟩,
      ⟨[10,4], [4,10], [0,3,8,9,2,1,10,7,4,13,12,5,6,11,14]⟩,
      ⟨[10,4], [6,8], [0,5,6,13,12,7,4,1,10,9,2,3,8,11,14]⟩,
      ⟨[10,4], [8,6], [0,7,4,3,8,13,12,9,2,5,6,1,10,11,14]⟩,
      ⟨[10,4], [14], [0,13,12,1,10,3,8,5,6,7,4,9,2,11,14]⟩,
      ⟨[14], [4,2,8], [0,3,12,7,8,11,4,5,10,9,6,13,2,1,14]⟩,
      ⟨[14], [4,4,2,4], [0,3,12,11,4,7,8,9,6,5,10,13,2,1,14]⟩,
      ⟨[14], [4,4,6], [0,3,12,9,6,5,10,11,4,7,8,13,2,1,14]⟩,
      ⟨[14], [4,6,4], [0,3,12,11,4,9,6,7,8,5,10,13,2,1,14]⟩,
      ⟨[14], [4,10], [0,3,12,5,10,7,8,9,6,11,4,13,2,1,14]⟩,
      ⟨[14], [6,8], [0,5,10,9,6,13,2,3,12,7,8,11,4,1,14]⟩,
      ⟨[14], [8,4,2], [0,7,8,11,4,3,12,13,2,5,10,9,6,1,14]⟩,
      ⟨[14], [8,6], [0,7,8,13,2,5,10,11,4,3,12,9,6,1,14]⟩,
      ⟨[14], [10,4], [0,9,6,3,12,11,4,5,10,13,2,7,8,1,14]⟩,
      ⟨[14], [12,2], [0,11,4,7,8,3,12,13,2,9,6,5,10,1,14]⟩,
      ⟨[14], [14], [0,13,2,11,4,9,6,7,8,5,10,3,12,1,14]⟩
    ]
  | 15, false => [
      ⟨[2,8,4], [6,10], [0,5,8,13,12,9,4,1,2,3,10,11,14,7,6,15]⟩,
      ⟨[2,12], [6,2,8], [0,5,12,11,6,7,10,13,4,1,2,3,14,9,8,15]⟩,
      ⟨[2,12], [6,4,6], [0,5,12,13,4,1,2,3,14,11,6,9,8,7,10,15]⟩,
      ⟨[2,12], [6,10], [0,5,12,9,8,13,4,1,2,3,14,7,10,11,6,15]⟩,
      ⟨[2,12], [10,2,4], [0,9,8,1,2,7,10,11,6,3,14,13,4,5,12,15]⟩,
      ⟨[4,2,8], [10,6], [0,9,12,13,8,1,4,5,6,3,2,7,14,11,10,15]⟩,
      ⟨[4,8,2], [10,6], [0,9,8,1,4,5,12,13,14,11,6,3,2,7,10,15]⟩,
      ⟨[4,10], [8,2,6], [0,7,12,13,6,1,4,3,2,5,14,11,8,9,10,15]⟩,
      ⟨[4,10], [10,2,4], [0,9,10,11,8,1,4,5,14,13,6,3,2,7,12,15]⟩,
      ⟨[6,8], [4,6,6], [0,3,4,9,12,13,8,5,2,1,6,7,14,11,10,15]⟩,
      ⟨[6,8], [10,6], [0,9,12,13,8,1,6,3,4,5,2,7,14,11,10,15]⟩,
      ⟨[8,2,4], [6,10], [0,5,4,1,8,13,12,9,10,11,14,7,2,3,6,15]⟩,
      ⟨[8,6], [6,6,4], [0,5,4,1,8,9,14,13,10,7,2,3,6,11,12,15]⟩,
      ⟨[8,6], [6,10], [0,5,4,1,8,13,10,11,12,9,14,7,2,3,6,15]⟩,
      ⟨[10,4], [4,2,10], [0,3,8,13,12,9,2,1,10,11,14,7,4,5,6,15]⟩,
      ⟨[10,4], [6,2,8], [0,5,6,7,4,1,10,13,12,11,14,9,2,3,8,15]⟩,
      ⟨[12,2], [4,2,10], [0,3,10,11,2,1,12,9,4,5,8,13,14,7,6,15]⟩,
      ⟨[12,2], [6,4,6], [0,5,8,7,6,9,4,1,12,13,14,11,2,3,10,15]⟩,
      ⟨[12,2], [8,2,6], [0,7,6,1,12,13,14,11,2,5,8,9,4,3,10,15]⟩,
      ⟨[12,2], [10,6], [0,9,4,5,8,1,12,13,14,11,2,7,6,3,10,15]⟩,
      ⟨[14], [4,2,2,8], [0,3,12,11,4,5,10,13,2,1,14,9,6,7,8,15]⟩,
      ⟨[14], [4,4,2,6], [0,3,12,13,2,1,14,11,4,7,8,9,6,5,10,15]⟩,
      ⟨[14], [4,6,6], [0,3,12,13,2,1,14,11,4,9,6,7,8,5,10,15]⟩,
      ⟨[14], [6,2,4,4], [0,5,10,9,6,7,8,11,4,1,14,13,2,3,12,15]⟩,
      ⟨[14], [6,2,8], [0,5,10,13,2,3,12,11,4,1,14,9,6,7,8,15]⟩,
      ⟨[14], [6,6,4], [0,5,10,7,8,9,6,11,4,1,14,13,2,3,12,15]⟩,
      ⟨[14], [6,10], [0,5,10,11,4,1,14,7,8,13,2,3,12,9,6,15]⟩,
      ⟨[14], [8,2,2,4], [0,7,8,9,6,1,14,13,2,5,10,11,4,3,12,15]⟩,
      ⟨[14], [8,2,6], [0,7,8,9,6,1,14,11,4,3,12,13,2,5,10,15]⟩,
      ⟨[14], [10,6], [0,9,6,3,12,13,2,7,8,1,14,11,4,5,10,15]⟩
    ]
  | 16, true => [
      ⟨[2,2,8,4], [10,6], [0,9,8,1,2,7,10,15,14,11,6,3,4,5,12,13,16]⟩,
      ⟨[2,2,12], [10,4,2], [0,9,12,11,10,13,8,1,2,7,14,15,6,3,4,5,16]⟩,
      ⟨[2,2,12], [10,6], [0,9,12,13,8,1,2,7,14,11,10,15,6,3,4,5,16]⟩,
      ⟨[2,2,12], [12,2,2], [0,11,10,1,2,9,12,13,8,3,4,7,14,15,6,5,16]⟩,
      ⟨[2,4,2,8], [14,2], [0,13,12,1,2,11,14,15,10,3,6,7,8,5,4,9,16]⟩,
      ⟨[2,4,10], [12,2,2], [0,11,12,13,10,1,2,9,14,15,8,3,6,5,4,7,16]⟩,
      ⟨[2,6,8], [6,6,4], [0,5,6,11,14,13,12,15,10,7,4,1,2,3,8,9,16]⟩,
      ⟨[2,6,8], [6,8,2], [0,5,6,13,12,7,4,1,2,3,8,11,14,15,10,9,16]⟩,
      ⟨[2,6,8], [6,10], [0,5,6,15,10,11,14,7,4,1,2,3,8,13,12,9,16]⟩,
      ⟨[2,6,8], [14,2], [0,13,12,1,2,11,14,15,10,3,8,5,6,7,4,9,16]⟩,
      ⟨[2,8,6], [6,10], [0,5,8,13,14,7,6,15,12,9,4,1,2,3,10,11,16]⟩,
      ⟨[2,8,6], [8,6,2], [0,7,6,1,2,5,8,13,14,15,12,9,4,3,10,11,16]⟩,
      ⟨[2,10,4], [6,10], [0,5,10,11,4,1,2,3,12,9,6,15,14,7,8,13,16]⟩,
      ⟨[2,10,4], [8,2,6], [0,7,8,9,6,1,2,5,10,15,14,11,4,3,12,13,16]⟩,
      ⟨[2,14], [6,2,8], [0,5,14,9,10,13,6,7,12,11,8,15,4,1,2,3,16]⟩,
      ⟨[2,14], [6,4,2,4], [0,5,14,13,6,9,10,11,8,7,12,15,4,1,2,3,16]⟩,
      ⟨[2,14], [6,4,6], [0,5,14,11,8,7,12,13,6,9,10,15,4,1,2,3,16]⟩,
      ⟨[2,14], [6,6,4], [0,5,14,13,6,11,8,9,10,7,12,15,4,1,2,3,16]⟩,
      ⟨[2,14], [6,10], [0,5,14,7,12,9,10,11,8,13,6,15,4,1,2,3,16]⟩,
      ⟨[2,14], [8,2,4,2], [0,7,12,11,8,9,10,13,6,1,2,5,14,15,4,3,16]⟩,
      ⟨[2,14], [8,2,6], [0,7,12,13,6,1,2,5,14,11,8,9,10,15,4,3,16]⟩,
      ⟨[2,14], [8,6,2], [0,7,12,9,10,11,8,13,6,1,2,5,14,15,4,3,16]⟩,
      ⟨[2,14], [10,2,4], [0,9,10,11,8,1,2,7,12,15,4,5,14,13,6,3,16]⟩,
      ⟨[2,14], [10,6], [0,9,10,15,4,5,14,11,8,1,2,7,12,13,6,3,16]⟩,
      ⟨[2,14], [14,2], [0,13,6,7,12,1,2,11,8,5,14,15,4,9,10,3,16]⟩,
      ⟨[4,2,4,6], [14,2], [0,13,14,15,12,1,4,9,8,5,6,7,10,3,2,11,16]⟩,
      ⟨[4,2,6,4], [10,6], [0,9,10,15,14,11,8,1,4,5,6,3,2,7,12,13,16]⟩,
      ⟨[4,2,10], [10,2,4], [0,9,14,13,10,11,12,15,8,1,4,5,6,3,2,7,16]⟩,
      ⟨[4,2,10], [10,6], [0,9,14,11,12,13,10,15,8,1,4,5,6,3,2,7,16]⟩,
      ⟨[4,2,10], [14,2], [0,13,10,3,2,11,12,1,4,9,14,15,8,5,6,7,16]⟩,
      ⟨[4,4,4,4], [16], [0,15,14,1,4,11,10,5,8,7,6,9,12,3,2,13,16]⟩,
      ⟨[4,4,8], [12,4], [0,11,14,13,12,15,10,1,4,7,6,5,8,3,2,9,16]⟩,
      ⟨[4,6,6], [8,6,2], [0,7,8,13,14,15,12,9,6,1,4,3,2,5,10,11,16]⟩,
      ⟨[4,6,6], [14,2], [0,13,14,15,12,1,4,9,6,7,8,5,10,3,2,11,16]⟩,
      ⟨[4,8,4], [16], [0,15,14,1,4,11,6,9,8,7,10,5,12,3,2,13,16]⟩,
      ⟨[4,12], [8,4,4], [0,7,14,13,8,11,10,9,12,15,6,1,4,3,2,5,16]⟩,
      ⟨[4,12], [8,8], [0,7,14,9,12,11,10,13,8,15,6,1,4,3,2,5,16]⟩,
      ⟨[4,12], [12,4], [0,11,10,1,4,7,14,13,8,3,2,9,12,15,6,5,16]⟩,
      ⟨[4,12], [16], [0,15,6,9,12,3,2,13,8,7,14,1,4,11,10,5,16]⟩,
      ⟨[6,2,8], [4,10,2], [0,3,4,13,12,5,2,1,6,11,14,15,10,7,8,9,16]⟩,
      ⟨[6,2,8], [14,2], [0,13,12,1,6,7,8,5,2,11,14,15,10,3,4,9,16]⟩,
      ⟨[6,4,6], [14,2], [0,13,14,15,12,1,6,7,10,3,4,9,8,5,2,11,16]⟩,
      ⟨[6,6,4], [4,6,6], [0,3,4,9,10,15,14,11,8,5,2,1,6,7,12,13,16]⟩,
      ⟨[6,6,4], [10,6], [0,9,10,15,14,11,8,1,6,3,4,5,2,7,12,13,16]⟩,
      ⟨[6,10], [4,6,2,4], [0,3,4,9,14,13,10,11,12,15,8,5,2,1,6,7,16]⟩,
      ⟨[6,10], [4,6,6], [0,3,4,9,14,11,12,13,10,15,8,5,2,1,6,7,16]⟩,
      ⟨[6,10], [4,8,2,2], [0,3,4,11,12,13,10,5,2,1,6,9,14,15,8,7,16]⟩,
      ⟨[6,10], [10,2,4], [0,9,14,13,10,11,12,15,8,1,6,3,4,5,2,7,16]⟩,
      ⟨[6,10], [10,6], [0,9,14,11,12,13,10,15,8,1,6,3,4,5,2,7,16]⟩,
      ⟨[6,10], [12,2,2], [0,11,12,13,10,1,6,5,2,9,14,15,8,3,4,7,16]⟩,
      ⟨[6,10], [14,2], [0,13,10,3,4,9,14,15,8,5,2,11,12,1,6,7,16]⟩,
      ⟨[8,2,6], [6,10], [0,5,4,1,8,13,14,7,2,3,6,15,12,9,10,11,16]⟩,
      ⟨[8,2,6], [14,2], [0,13,14,15,12,1,8,5,4,9,10,3,6,7,2,11,16]⟩,
      ⟨[8,8], [4,12], [0,3,6,13,12,7,2,1,8,11,14,5,4,15,10,9,16]⟩,
      ⟨[8,8], [12,4], [0,11,14,13,12,15,10,1,8,3,6,5,4,7,2,9,16]⟩,
      ⟨[8,8], [16], [0,15,10,5,4,11,14,1,8,7,2,13,12,3,6,9,16]⟩,
      ⟨[10,2,4], [6,10], [0,5,6,15,14,7,4,1,10,11,12,9,2,3,8,13,16]⟩,
      ⟨[10,6], [4,2,10], [0,3,8,13,14,7,4,5,6,15,12,9,2,1,10,11,16]⟩,
      ⟨[10,6], [4,10,2], [0,3,8,9,2,1,10,7,4,13,14,15,12,5,6,11,16]⟩,
      ⟨[10,6], [6,2,8], [0,5,6,7,4,1,10,13,14,9,2,3,8,15,12,11,16]⟩,
      ⟨[10,6], [6,8,2], [0,5,6,13,14,15,12,7,4,1,10,9,2,3,8,11,16]⟩,
      ⟨[10,6], [6,10], [0,5,6,15,12,9,2,3,8,13,14,7,4,1,10,11,16]⟩,
      ⟨[10,6], [8,6,2], [0,7,4,3,8,13,14,15,12,9,2,5,6,1,10,11,16]⟩,
      ⟨[10,6], [14,2], [0,13,14,15,12,1,10,3,8,5,6,7,4,9,2,11,16]⟩,
      ⟨[12,4], [4,12], [0,3,10,9,4,15,14,5,8,11,2,1,12,7,6,13,16]⟩,
      ⟨[12,4], [8,8], [0,7,6,1,12,11,2,5,8,15,14,9,4,3,10,13,16]⟩,
      ⟨[12,4], [16], [0,15,14,1,12,3,10,5,8,7,6,9,4,11,2,13,16]⟩,
      ⟨[16], [4,4,4,4], [0,3,14,13,4,7,10,9,8,11,6,5,12,15,2,1,16]⟩,
      ⟨[16], [4,8,4], [0,3,14,13,4,11,6,9,8,7,10,5,12,15,2,1,16]⟩,
      ⟨[16], [4,12], [0,3,14,5,12,7,10,9,8,11,6,13,4,15,2,1,16]⟩,
      ⟨[16], [8,8], [0,7,10,13,4,3,14,9,8,15,2,5,12,11,6,1,16]⟩,
      ⟨[16], [12,4], [0,11,6,5,12,15,2,9,8,3,14,13,4,7,10,1,16]⟩,
      ⟨[16], [16], [0,15,2,13,4,11,6,9,8,7,10,5,12,3,14,1,16]⟩
    ]
  | 17, false => [
      ⟨[2,6,8], [6,6,6], [0,5,6,11,14,15,10,7,4,1,2,3,8,9,16,13,12,17]⟩,
      ⟨[2,10,4], [6,2,10], [0,5,10,15,14,11,4,1,2,3,12,13,16,9,6,7,8,17]⟩,
      ⟨[2,12,2], [6,2,10], [0,5,12,13,4,1,2,3,14,11,6,7,10,15,16,9,8,17]⟩,
      ⟨[2,12,2], [10,2,6], [0,9,8,1,2,7,10,11,6,3,14,15,16,13,4,5,12,17]⟩,
      ⟨[2,14], [6,2,2,8], [0,5,14,13,6,7,12,15,4,1,2,3,16,11,8,9,10,17]⟩,
      ⟨[2,14], [6,4,2,6], [0,5,14,15,4,1,2,3,16,13,6,9,10,11,8,7,12,17]⟩,
      ⟨[2,14], [6,6,6], [0,5,14,15,4,1,2,3,16,13,6,11,8,9,10,7,12,17]⟩,
      ⟨[2,14], [10,2,2,4], [0,9,10,11,8,1,2,7,12,13,6,3,16,15,4,5,14,17]⟩,
      ⟨[4,2,10], [10,2,6], [0,9,14,15,8,1,4,5,6,3,2,7,16,13,10,11,12,17]⟩,
      ⟨[4,4,8], [12,6], [0,11,14,15,10,1,4,7,6,5,8,3,2,9,16,13,12,17]⟩,
      ⟨[4,8,4], [8,10], [0,7,10,15,14,11,6,1,4,3,2,5,12,13,16,9,8,17]⟩,
      ⟨[4,8,4], [10,8], [0,9,8,1,4,5,12,15,14,13,16,11,6,3,2,7,10,17]⟩,
      ⟨[4,10,2], [10,2,6], [0,9,10,11,8,1,4,5,14,15,16,13,6,3,2,7,12,17]⟩,
      ⟨[4,12], [8,2,8], [0,7,14,13,8,9,12,15,6,1,4,3,2,5,16,11,10,17]⟩,
      ⟨[4,12], [8,4,6], [0,7,14,15,6,1,4,3,2,5,16,13,8,11,10,9,12,17]⟩,
      ⟨[4,12], [8,10], [0,7,14,11,10,15,6,1,4,3,2,5,16,9,12,13,8,17]⟩,
      ⟨[4,12], [10,4,4], [0,9,12,11,10,13,8,1,4,5,16,15,6,3,2,7,14,17]⟩,
      ⟨[4,12], [10,8], [0,9,12,15,6,3,2,7,14,13,8,1,4,5,16,11,10,17]⟩,
      ⟨[4,12], [12,6], [0,11,10,1,4,7,14,15,6,5,16,13,8,3,2,9,12,17]⟩,
      ⟨[6,10], [4,6,2,6], [0,3,4,9,14,15,8,5,2,1,6,7,16,13,10,11,12,17]⟩,
      ⟨[6,10], [10,2,6], [0,9,14,15,8,1,6,3,4,5,2,7,16,13,10,11,12,17]⟩,
      ⟨[8,4,4], [6,12], [0,5,4,1,8,15,14,9,12,11,10,13,16,7,2,3,6,17]⟩,
      ⟨[8,6,2], [6,6,6], [0,5,4,1,8,9,14,15,16,13,10,7,2,3,6,11,12,17]⟩,
      ⟨[8,8], [4,14], [0,3,6,15,10,11,14,7,2,1,8,13,12,9,16,5,4,17]⟩,
      ⟨[8,8], [6,12], [0,5,4,1,8,15,10,13,12,11,14,9,16,7,2,3,6,17]⟩,
      ⟨[8,8], [12,6], [0,11,14,15,10,1,8,3,6,5,4,7,2,9,16,13,12,17]⟩,
      ⟨[8,8], [14,4], [0,13,12,1,8,5,4,9,16,15,10,3,6,7,2,11,14,17]⟩,
      ⟨[10,2,4], [6,2,10], [0,5,6,7,4,1,10,15,14,11,12,13,16,9,2,3,8,17]⟩,
      ⟨[10,6], [6,2,6,4], [0,5,6,7,4,1,10,11,16,15,12,9,2,3,8,13,14,17]⟩,
      ⟨[10,6], [6,2,10], [0,5,6,7,4,1,10,15,12,13,14,11,16,9,2,3,8,17]⟩,
      ⟨[12,4], [4,4,10], [0,3,10,15,14,11,2,1,12,13,16,9,4,7,6,5,8,17]⟩,
      ⟨[12,4], [6,4,8], [0,5,8,7,6,9,4,1,12,15,14,13,16,11,2,3,10,17]⟩,
      ⟨[12,4], [6,12], [0,5,8,15,14,9,4,1,12,11,2,3,10,13,16,7,6,17]⟩,
      ⟨[12,4], [8,2,8], [0,7,6,1,12,15,14,13,16,11,2,5,8,9,4,3,10,17]⟩,
      ⟨[12,4], [8,10], [0,7,6,1,12,13,16,9,4,3,10,15,14,11,2,5,8,17]⟩,
      ⟨[12,4], [10,8], [0,9,4,5,8,1,12,15,14,13,16,11,2,7,6,3,10,17]⟩,
      ⟨[14,2], [4,2,2,10], [0,3,12,13,2,1,14,11,4,5,10,15,16,9,6,7,8,17]⟩,
      ⟨[14,2], [6,2,4,6], [0,5,10,9,6,7,8,11,4,1,14,15,16,13,2,3,12,17]⟩,
      ⟨[14,2], [6,6,6], [0,5,10,7,8,9,6,11,4,1,14,15,16,13,2,3,12,17]⟩,
      ⟨[14,2], [8,2,2,6], [0,7,8,9,6,1,14,15,16,13,2,5,10,11,4,3,12,17]⟩,
      ⟨[16], [4,2,4,8], [0,3,14,13,4,5,12,15,2,1,16,11,6,9,8,7,10,17]⟩,
      ⟨[16], [4,2,12], [0,3,14,9,8,15,2,1,16,7,10,13,4,5,12,11,6,17]⟩,
      ⟨[16], [4,4,4,6], [0,3,14,15,2,1,16,13,4,7,10,9,8,11,6,5,12,17]⟩,
      ⟨[16], [4,4,10], [0,3,14,11,6,5,12,13,4,7,10,15,2,1,16,9,8,17]⟩,
      ⟨[16], [4,6,8], [0,3,14,13,4,9,8,5,12,15,2,1,16,11,6,7,10,17]⟩,
      ⟨[16], [4,8,6], [0,3,14,15,2,1,16,13,4,11,6,9,8,7,10,5,12,17]⟩,
      ⟨[16], [4,14], [0,3,14,7,10,11,6,15,2,1,16,5,12,9,8,13,4,17]⟩,
      ⟨[16], [6,4,4,4], [0,5,12,11,6,9,8,7,10,13,4,1,16,15,2,3,14,17]⟩,
      ⟨[16], [6,4,8], [0,5,12,15,2,3,14,13,4,1,16,11,6,9,8,7,10,17]⟩,
      ⟨[16], [6,8,4], [0,5,12,7,10,9,8,11,6,13,4,1,16,15,2,3,14,17]⟩,
      ⟨[16], [8,4,2,4], [0,7,10,9,8,11,6,1,16,15,2,5,12,13,4,3,14,17]⟩,
      ⟨[16], [8,4,6], [0,7,10,9,8,11,6,1,16,13,4,3,14,15,2,5,12,17]⟩,
      ⟨[16], [8,6,4], [0,7,10,11,6,1,16,15,2,5,12,9,8,13,4,3,14,17]⟩,
      ⟨[16], [8,10], [0,7,10,15,2,5,12,13,4,3,14,11,6,1,16,9,8,17]⟩,
      ⟨[16], [10,4,4], [0,9,8,1,16,15,2,7,10,13,4,5,12,11,6,3,14,17]⟩,
      ⟨[16], [10,8], [0,9,8,1,16,11,6,3,14,13,4,5,12,15,2,7,10,17]⟩,
      ⟨[16], [12,2,4], [0,11,6,5,12,13,4,7,10,1,16,15,2,9,8,3,14,17]⟩,
      ⟨[16], [14,4], [0,13,4,9,8,5,12,1,16,15,2,11,6,7,10,3,14,17]⟩
    ]
  | _, _ => []

def certCoeff : List ℕ := [0,1,0,0,1,0,3,0,4,2,13,4,14,14,49,30,73,58]

def certLower (d : ℕ) := certCoeff[d]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert_valid (d : Fin 18) (p : Bool) :
    (∀ c ∈ certificates d p, c.valid (some true) (some p) d) ∧
      ((certificates d p).map Cert.pair).Nodup := by
  have h : ∀ (d : Fin 18) (p : Bool), (∀ c ∈ certificates d p, c.valid (some true) (some p) d) ∧
        ((certificates d p).map Cert.pair).Nodup := by
    decide +kernel
  exact h d p

set_option maxRecDepth 10000 in
theorem cert_lengths (d : Fin 18) :
    (certificates d true).length + (certificates d false).length = certLower d := by
  have h : ∀ d : Fin 18,
      (certificates d true).length + (certificates d false).length = certLower d := by
    decide +kernel
  exact h d

theorem cert_lower (d : ℕ) (h : d < 18) : certLower d ≤ tile d := by
  by_cases hd : d = 0
  · subst d
    decide
  let i : Fin 18 := ⟨d,h⟩
  have hl := cert_lengths i
  have h₁ := cert_card (certificates i true) (cert_valid i true).1 (cert_valid i true).2
  have h₂ := cert_card (certificates i false) (cert_valid i false).1 (cert_valid i false).2
  simp only [tile, nonzero, hd, if_false, Fintype.sum_bool]
  calc
    certLower d = (certificates i true).length + (certificates i false).length := hl.symm
    _ ≤ _ := Nat.add_le_add h₁ h₂

theorem tile_one : 0 < tile 1 := (show 0 < certLower 1 by decide).trans_le (cert_lower 1 (by decide))

theorem head_one : 0 < head 1 := by
  change 0 < Nat.card (Atom none (some true) 1)
  let : Nonempty (Atom none (some true) 1) := ⟨(⟨[2],[1],[0,1]⟩ : Cert).atom (by decide +kernel)⟩
  exact Nat.card_pos

theorem tail_one : 0 < tail 1 := by
  change 0 < Nat.card (Atom (some true) none 1)
  let : Nonempty (Atom (some true) none 1) := ⟨(⟨[1],[2],[0,1]⟩ : Cert).atom (by decide +kernel)⟩
  exact Nat.card_pos

def q : ℝ := 577/1000

set_option maxRecDepth 10000 in
theorem cert_mass : 1 < ∑ d ∈ Finset.range 18, (certLower d : ℝ) * q^d := by
  norm_num [Finset.sum_range_succ, certLower, certCoeff, q]

open Filter
open scoped Topology BigOperators

def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * b ij.2

theorem conv_range (a b : ℕ → ℝ) (n : ℕ) :
    conv a b n = ∑ k ∈ Finset.range (n+1), a k * b (n-k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j) n

def past (f : ℕ → ℝ) (n k : ℕ) : ℝ := if k ≤ n then f (n-k) else 0

theorem past_bound {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖f n‖ ≤ B) (n k : ℕ) :
    ‖past f n k‖ ≤ B := by
  unfold past
  split <;> simp_all

theorem conv_tsum (a b : ℕ → ℝ) (n : ℕ) :
    conv a b n = ∑' k, a k * past b n k := by
  rw [conv_range, tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [past, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  · intro k hk
    have h : ¬ k ≤ n := by simp only [Finset.mem_range] at hk; omega
    simp [past, h]

theorem shift_atTop {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) (k : ℕ) :
    Tendsto (fun n ↦ w n-k) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [(tendsto_atTop.mp hw) (b+k)] with n hn
  omega

theorem past_limit {f : ℕ → ℝ} {w : ℕ → ℕ} {C : ℝ} {k : ℕ}
    (hw : Tendsto w atTop atTop) (hf : Tendsto (fun n ↦ f (w n-k)) atTop (𝓝 C)) :
    Tendsto (fun n ↦ past f (w n) k) atTop (𝓝 C) := by
  apply hf.congr'
  filter_upwards [(tendsto_atTop.mp hw) k] with n hn
  simp [past, hn]

theorem conv_limit {p f : ℕ → ℝ} {w : ℕ → ℕ} {B C : ℝ}
    (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k) (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B)
    (hw : Tendsto w atTop atTop) (hlim : ∀ k, Tendsto (fun n ↦ f (w n-k)) atTop (𝓝 C)) :
    Tendsto (fun n ↦ conv p f (w n)) atTop (𝓝 ((∑' k, p k) * C)) := by
  simp only [conv_tsum]
  rw [← hp.tsum_mul_right]
  apply tendsto_tsum_of_dominated_convergence (hp.mul_right B)
  · intro k
    exact (past_limit hw (hlim k)).const_mul (p k)
  · exact Eventually.of_forall fun n k ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hp₀ k)]
      exact mul_le_mul_of_nonneg_left (past_bound hB hf _ _) (hp₀ k)

theorem summable_past_mul {p f : ℕ → ℝ} {B : ℝ} (hp : Summable p)
    (hp₀ : ∀ k, 0 ≤ p k) (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) (n : ℕ) :
    Summable (fun k ↦ p k * past f n k) := by
  apply (hp.mul_right B).of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_of_nonneg (hp₀ k)]
  exact mul_le_mul_of_nonneg_left (past_bound hB hf _ _) (hp₀ k)

theorem upper_bound_under {f : ℕ → ℝ} {B : ℝ} (h : ∀ n, ‖f n‖ ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop f :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (le_abs_self _).trans (h n))

theorem lower_bound_under {f : ℕ → ℝ} {B : ℝ} (h : ∀ n, ‖f n‖ ≤ B) :
    IsBoundedUnder (· ≥ ·) atTop f :=
  isBoundedUnder_of_eventually_ge (a := -B) (Eventually.of_forall fun n ↦ (abs_le.mp (h n)).1)

-- A subsequence at the limsup forces every fixed backward shift to attain the same limit.
theorem extreme_shifts {p e f : ℕ → ℝ}
    (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k) (hmass : ∑' k, p k = 1)
    (hp₁ : 0 < p 1) (he : Tendsto e atTop (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖f n‖ ≤ B) (hrec : ∀ n, f n = e n + conv p f n)
    {w : ℕ → ℕ} (hw : Tendsto w atTop atTop)
    (hlim : Tendsto (fun n ↦ f (w n)) atTop (𝓝 (limsup f atTop))) :
    ∀ j, Tendsto (fun n ↦ f (w n-j)) atTop (𝓝 (limsup f atTop)) := by
  let M := limsup f atTop
  have hu := upper_bound_under hf
  have hmax (n k : ℕ) : 0 ≤ max (past f n k - M) 0 ∧ max (past f n k - M) 0 ≤ B + |M| := by
    have h := (abs_le.mp (past_bound hB hf n k)).2
    exact ⟨le_max_right _ _, max_le (by linarith [neg_le_abs M]) (by positivity)⟩
  have hsumm (n : ℕ) : Summable (fun k ↦ p k * max (past f n k - M) 0) :=
    (hp.mul_right (B+|M|)).of_norm_bounded (fun k ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hp₀ k) (hmax n k).1)]
      exact mul_le_mul_of_nonneg_left (hmax n k).2 (hp₀ k))
  let err n := ∑' k, p k * max (past f n k - M) 0
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hpoint (k : ℕ) : Tendsto (fun n ↦ max (past f n k - M) 0) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall (fun n ↦ hb.trans_le (le_max_right _ _)),
        fun b hb ↦ ?_⟩
      have h₁ := eventually_lt_of_limsup_lt (show limsup f atTop < M+b by dsimp [M]; linarith) hu
      filter_upwards [(shift_atTop tendsto_id k).eventually h₁, eventually_ge_atTop k] with n h₁ hk
      rw [past, if_pos hk]
      exact max_lt (by change f (n-k) < M+b at h₁; linarith) hb
    have h := tendsto_tsum_of_dominated_convergence (hp.mul_right (B+|M|))
      (g := fun _ ↦ 0) (f := fun n k ↦ p k * max (past f n k - M) 0)
      (fun k ↦ by simpa using (hpoint k).const_mul (p k))
      (Eventually.of_forall fun n k ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hp₀ k) (hmax n k).1)]
        exact mul_le_mul_of_nonneg_left (hmax n k).2 (hp₀ k))
    simpa [err] using h
  have ineq (n : ℕ) (hn : 1 ≤ n) :
      p 1 * (M - f (n-1)) ≤ M - f n + e n + err n := by
    let u k := if k = (1 : ℕ) then p 1 * (f (n-1)-M) else 0
    have hu' : Summable u := (hasSum_ite_eq 1 _).summable
    have hut : ∑' k, u k = p 1 * (f (n-1)-M) := tsum_ite_eq 1 _
    have hle : conv p f n ≤ M + p 1 * (f (n-1)-M) + err n := by
      rw [conv_tsum, ← hut, ← show (∑' k, p k * M) = M by rw [hp.tsum_mul_right, hmass, one_mul],
        ← (hp.mul_right M).tsum_add hu', ← ((hp.mul_right M).add hu').tsum_add (hsumm n)]
      apply (summable_past_mul hp hp₀ hB hf n).tsum_le_tsum _ (((hp.mul_right M).add hu').add (hsumm n))
      intro k
      by_cases hk : k = 1
      · subst k
        simp only [u, if_true, past, hn]
        nlinarith [mul_nonneg (hp₀ 1) (le_max_right (f (n-1) - M) 0)]
      · simp only [u, hk, if_false, add_zero]
        have h := mul_le_mul_of_nonneg_left (le_max_left (past f n k - M) 0) (hp₀ k)
        linarith
    have hh := hrec n
    linarith
  intro j
  induction j with
  | zero => simpa using hlim
  | succ j ih =>
    have hj := shift_atTop hw j
    have hj' := shift_atTop hw (j+1)
    have hT : Tendsto (fun n ↦ M - f (w n-j) + e (w n-j) + err (w n-j)) atTop (𝓝 0) := by
      have hM : Tendsto (fun _ : ℕ ↦ M) atTop (𝓝 M) := tendsto_const_nhds
      have ih' : Tendsto (fun n ↦ f (w n-j)) atTop (𝓝 M) := ih
      simpa using ((hM.sub ih').add (he.comp hj)).add (hErr.comp hj)
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have hpos : 0 < p 1 * (M-a) := mul_pos hp₁ (sub_pos.mpr ha)
      filter_upwards [hT.eventually_lt_const hpos, (tendsto_atTop.mp hj) 1] with n h hn
      have hh := ineq (w n-j) hn
      rw [Nat.sub_sub] at hh
      nlinarith
    · exact hj'.eventually (eventually_lt_of_limsup_lt ha hu)

theorem extreme_balance {p e f q : ℕ → ℝ} {B A : ℝ}
    (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k) (hmass : ∑' k, p k = 1)
    (hp₁ : 0 < p 1) (he : Tendsto e atTop (𝓝 0)) (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B)
    (hrec : ∀ n, f n = e n + conv p f n)
    (hq : Summable q) (hq₀ : ∀ k, 0 ≤ q k)
    (hconst : Tendsto (conv q f) atTop (𝓝 A)) :
    (∑' k, q k) * limsup f atTop = A := by
  obtain ⟨w,hw₁,hw₂⟩ := exists_seq_tendsto_limsup (u := f)
    (lower_bound_under hf).isCoboundedUnder_le (upper_bound_under hf)
  exact tendsto_nhds_unique
    (conv_limit hq hq₀ hB hf hw₂ (extreme_shifts hp hp₀ hmass hp₁ he hB hf hrec hw₂ hw₁))
    (hconst.comp hw₂)

theorem conv_neg (p f : ℕ → ℝ) :
    conv p (fun n ↦ -f n) = fun n ↦ -conv p f n := by
  funext n
  simp [conv, Finset.sum_neg_distrib]

theorem renewal_limit_core {p e f q : ℕ → ℝ} {B A : ℝ}
    (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k) (hmass : ∑' k, p k = 1)
    (hp₁ : 0 < p 1) (he : Tendsto e atTop (𝓝 0)) (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B)
    (hrec : ∀ n, f n = e n + conv p f n)
    (hq : Summable q) (hq₀ : ∀ k, 0 ≤ q k) (hQ : 0 < ∑' k, q k)
    (hconst : Tendsto (conv q f) atTop (𝓝 A)) :
    Tendsto f atTop (𝓝 (A / ∑' k, q k)) := by
  have hsup := extreme_balance hp hp₀ hmass hp₁ he hB hf hrec hq hq₀ hconst
  have hsup' : limsup f atTop = A / ∑' k, q k :=
    (eq_div_iff hQ.ne').mpr (by rwa [mul_comm])
  have hneg : ∀ n, ‖-f n‖ ≤ B := by simpa using hf
  have hrec' n : -f n = -e n + conv p (fun n ↦ -f n) n := by rw [conv_neg, hrec n]; ring
  have hn : Tendsto (conv q (fun n ↦ -f n)) atTop (𝓝 (-A)) := by
    rw [conv_neg]
    exact hconst.neg
  have hnegSup := extreme_balance hp hp₀ hmass hp₁ (by simpa using he.neg) hB hneg hrec' hq hq₀ hn
  have hnegSup' : limsup (fun n ↦ -f n) atTop = -(A / ∑' k, q k) := by
    rw [← neg_div]
    exact (eq_div_iff hQ.ne').mpr (by rwa [mul_comm])
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hh := eventually_lt_of_limsup_lt
      (by rw [hnegSup']; linarith : limsup (fun n ↦ -f n) atTop < -a) (upper_bound_under hneg)
    exact hh.mono fun n hn ↦ by linarith
  · exact eventually_lt_of_limsup_lt (hsup' ▸ ha) (upper_bound_under hf)

def massTail (p : ℕ → ℝ) (n : ℕ) := ∑' k, p (k+(n+1))

theorem massTail_nonneg {p : ℕ → ℝ} (h : ∀ n, 0 ≤ p n) (n : ℕ) : 0 ≤ massTail p n :=
  tsum_nonneg (fun _ ↦ h _)

theorem conv_ones (p : ℕ → ℝ) (n : ℕ) :
    conv p (fun _ ↦ 1) n = ∑ k ∈ Finset.range (n+1), p k := by
  simp [conv_range]

theorem massTail_eq {p : ℕ → ℝ} (hp : Summable p) (hmass : ∑' k, p k = 1) (n : ℕ) :
    massTail p n = 1 - conv p (fun _ ↦ 1) n := by
  have h := hp.sum_add_tsum_nat_add (n+1)
  rw [hmass, ← conv_ones, ← massTail] at h
  linarith

theorem massTail_summable {p : ℕ → ℝ} {C ρ : ℝ}
    (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hbound : ∀ k, p k ≤ C * ρ^k) :
    Summable (massTail p) := by
  have hg := summable_geometric_of_lt_one hρ hρ'
  refine ((hg.mul_left (C * ρ * (1-ρ)⁻¹)).of_nonneg_of_le (massTail_nonneg hp₀) fun n ↦ ?_)
  have hps := (summable_nat_add_iff (n+1)).mpr hp
  have ht (k : ℕ) : p (k+(n+1)) ≤ (C * ρ^(n+1)) * ρ^k := by
    calc
      _ ≤ C * ρ^(k+(n+1)) := hbound _
      _ = _ := by rw [pow_add]; ring
  calc
    massTail p n ≤ ∑' k, (C * ρ^(n+1)) * ρ^k :=
      hps.tsum_le_tsum ht (hg.mul_left _)
    _ = (C * ρ * (1-ρ)⁻¹) * ρ^n := by
      rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hρ hρ', pow_succ]
      ring

theorem series_conv (p f : ℕ → ℝ) :
    PowerSeries.mk (conv p f) = PowerSeries.mk p * PowerSeries.mk f := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, conv]

theorem renewal_identity {p e f : ℕ → ℝ} (hp : Summable p)
    (hmass : ∑' k, p k = 1) (hrec : ∀ n, f n = e n + conv p f n) (n : ℕ) :
    conv (massTail p) f n = ∑ k ∈ Finset.range (n+1), e k := by
  let o : ℕ → ℝ := fun _ ↦ 1
  have he : PowerSeries.mk e = PowerSeries.mk f - PowerSeries.mk p * PowerSeries.mk f := by
    ext n
    simp only [← series_conv, map_sub, PowerSeries.coeff_mk]
    have h := hrec n
    linarith
  have hh : PowerSeries.mk (massTail p) = PowerSeries.mk o - PowerSeries.mk p * PowerSeries.mk o := by
    ext n
    simp only [← series_conv, map_sub, PowerSeries.coeff_mk]
    exact massTail_eq hp hmass n
  have hprod : PowerSeries.mk (massTail p) * PowerSeries.mk f = PowerSeries.mk e * PowerSeries.mk o := by
    rw [hh, he]
    ring
  have h := congrArg (PowerSeries.coeff n) hprod
  simpa only [← series_conv, PowerSeries.coeff_mk, o, conv_ones] using h

-- Discrete renewal with summable forcing and an exponentially summable kernel.
theorem renewal_limit {p e f : ℕ → ℝ} (hp : Summable p) (hp₀ : ∀ k, 0 ≤ p k)
    (hmass : ∑' k, p k = 1) (hp_zero : p 0 = 0) (hp₁ : 0 < p 1)
    (hqs : Summable (massTail p)) (he : Summable e) (he₀ : ∀ k, 0 ≤ e k) (he₁ : 0 < e 1)
    (hf₀ : ∀ k, 0 ≤ f k) (hrec : ∀ n, f n = e n + conv p f n) :
    ∃ C B, 0 < C ∧ 0 ≤ B ∧ (∀ n, ‖f n‖ ≤ B) ∧ Tendsto f atTop (𝓝 C) := by
  let B := ∑' k, e k
  let μ := ∑' k, massTail p k
  have hq₀ : massTail p 0 = 1 := by
    simp [massTail_eq hp hmass, conv_ones, hp_zero]
  have hposB : 0 < B := he₁.trans_le (he.le_tsum 1 (fun j _ ↦ he₀ j))
  have hposμ : 0 < μ := by
    have hh := hqs.le_tsum 0 (fun j _ ↦ massTail_nonneg hp₀ j)
    rw [hq₀] at hh
    exact zero_lt_one.trans_le hh
  have hbound (n : ℕ) : ‖f n‖ ≤ B := by
    rw [Real.norm_of_nonneg (hf₀ n)]
    calc
      f n = massTail p 0 * f (n-0) := by rw [hq₀, Nat.sub_zero, one_mul]
      _ ≤ conv (massTail p) f n := by
        rw [conv_range]
        exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (massTail_nonneg hp₀ k) (hf₀ _))
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      _ ≤ B := by
        rw [renewal_identity hp hmass hrec]
        exact he.sum_le_tsum _ (fun k _ ↦ he₀ k)
  have hl : Tendsto (conv (massTail p) f) atTop (𝓝 B) := by
    have h := he.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [show conv (massTail p) f = (fun n ↦ ∑ k ∈ Finset.range (n+1), e k) by
      funext n; exact renewal_identity hp hmass hrec n]
    exact h
  exact ⟨B / μ, B, div_pos hposB hposμ, hposB.le, hbound,
    renewal_limit_core hp hp₀ hmass hp₁ he.tendsto_atTop_zero hposB.le hbound hrec
      hqs (massTail_nonneg hp₀) hposμ hl⟩


def u : ℝ := 1733/1000

def growthBound (n : ℕ) : ℝ := ((n : ℝ)+3)^4 * 16^6 * u^(n+3)

theorem growthBound_nonneg (n : ℕ) : 0 ≤ growthBound n := by unfold growthBound u; positivity

theorem atomBound_real (l r : Option Bool) (n : ℕ) :
    (atomCount l r n : ℝ) ≤ growthBound n := by
  have h₁ : (1 : ℝ) ≤ u := by norm_num [u]
  have h₃ : (3 : ℝ) ≤ u^2 := by norm_num [u]
  have ht : (3 : ℝ)^(Strip.cellN n) ≤ u^(n+3) := calc
    _ ≤ (u^2)^(Strip.cellN n) := pow_le_pow_left₀ (by norm_num) h₃ _
    _ = u^(2 * Strip.cellN n) := (pow_mul u _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold Strip.cellN; omega)
  calc
    (atomCount l r n : ℝ) ≤ ((n : ℝ)+3)^4 * 16^6 * (3 : ℝ)^(Strip.cellN n) := by
      exact_mod_cast atomBound l r n
    _ ≤ growthBound n := mul_le_mul_of_nonneg_left ht (by positivity)

theorem summable_growth : Summable (fun n ↦ growthBound n * q^n) := by
  let b := u*q
  have bpos : 0 < b := by norm_num [b,u,q]
  have bsmall : ‖b‖ < 1 := by norm_num [b,u,q,Real.norm_eq_abs]
  have hs := summable_pow_mul_geometric_of_norm_lt_one 4 bsmall
  have ht := (summable_nat_add_iff (f := fun n ↦ (n : ℝ)^4 * b^n) 3).mpr hs
  have h := ht.mul_left (16^6 * u^3 / b^3)
  refine h.congr ?_
  intro n
  simp only [growthBound, Nat.cast_add, Nat.cast_ofNat, pow_add]
  calc
    _ = (16^6 * u^3) * (((n : ℝ)+3)^4 * b^n) := by
      field_simp [bpos.ne']
      <;> ring
    _ = _ := by simp only [b, mul_pow]; ring

def weight (a : ℕ → ℕ) (r : ℝ) (n : ℕ) : ℝ := (a n : ℝ) * r^n

theorem weight_nonneg (a : ℕ → ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ weight a r n := by
  unfold weight
  positivity

theorem weight_mono (a : ℕ → ℕ) {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (n : ℕ) :
    weight a r n ≤ weight a t n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr ht n) (Nat.cast_nonneg _)

theorem weight_summable {a : ℕ → ℕ} {B r : ℝ}
    (h : ∀ n, (a n : ℝ) ≤ B * growthBound n) (hr : 0 ≤ r) (hq : r ≤ q) :
    Summable (weight a r) := by
  apply (summable_growth.mul_left B).of_nonneg_of_le (weight_nonneg a hr)
  intro n
  refine (weight_mono a hr hq n).trans ?_
  unfold weight
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg (by norm_num [q]) _)

theorem bare_bound (n : ℕ) : (bare n : ℝ) ≤ growthBound n :=
  atomBound_real none none n

theorem nonzero_bound (l r : Option Bool) (n : ℕ) :
    (nonzero (atomCount l r) n : ℝ) ≤ growthBound n := by
  cases n with
  | zero => simpa [nonzero] using growthBound_nonneg 0
  | succ n => exact atomBound_real l r (n+1)

theorem tile_bound (n : ℕ) : (tile n : ℝ) ≤ 2 * growthBound n := by
  by_cases h : n = 0
  · subst n
    simpa [tile,nonzero] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (growthBound_nonneg 0))
  simp only [tile, nonzero, h, if_false, Fintype.sum_bool, Nat.cast_add, two_mul]
  exact add_le_add (atomBound_real _ _ _) (atomBound_real _ _ _)

theorem tile_summable {r : ℝ} (hr : 0 ≤ r) (hq : r ≤ q) : Summable (weight tile r) :=
  weight_summable tile_bound hr hq

theorem root_exists : ∃ r : ℝ, 0 < r ∧ r < q ∧ ∑' k, weight tile r k = 1 := by
  have hq : 0 < q := by norm_num [q]
  let F (x : ℝ) := ∑' k, weight tile x k
  have ht := tile_summable hq.le le_rfl
  have hF : ContinuousOn F (Set.Icc 0 q) := by
    refine continuousOn_tsum (f := fun n x ↦ weight tile x n) ?_ ht ?_
    · intro n
      unfold weight
      fun_prop
    · intro n x hx
      rw [Real.norm_of_nonneg (weight_nonneg tile hx.1 n)]
      exact weight_mono tile hx.1 hx.2 n
  have h0 : F 0 = 0 := by
    have h (n : ℕ) : weight tile 0 n = 0 := by
      cases n with
      | zero => simp [weight, tile, nonzero]
      | succ n => simp [weight]
    simp [F, h]
  have h1 : 1 < F q := calc
    1 < ∑ d ∈ Finset.range 18, (certLower d : ℝ) * q^d := cert_mass
    _ ≤ ∑ d ∈ Finset.range 18, weight tile q d := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le _)
      exact_mod_cast cert_lower d (Finset.mem_range.mp hd)
    _ ≤ F q := ht.sum_le_tsum _ (fun n _ ↦ weight_nonneg tile hq.le n)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hq.le hF (show 1 ∈ Set.Icc (F 0) (F q) by
    rw [h0]; exact ⟨zero_le_one,h1.le⟩)
  have hr₀ : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with e | e
    · rw [← e, h0] at he; norm_num at he
    · exact e
  have hr₁ : r < q := by
    rcases eq_or_lt_of_le hr.2 with e | e
    · rw [e] at he; rw [he] at h1; exact (lt_irrefl _ h1).elim
    · exact e
  exact ⟨r,hr₀,hr₁,he⟩

theorem conv_weight (a b : ℕ → ℕ) (r : ℝ) (n : ℕ) :
    conv (weight a r) (weight b r) n =
      (↑(∑ j ∈ Finset.range (n+1), a j * b (n-j)) : ℝ) * r^n := by
  rw [conv_range, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j + (n-j) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [weight, Nat.cast_mul]
  calc
    _ = ((a j : ℝ) * b (n-j)) * (r^j * r^(n-j)) := by ring
    _ = _ := by rw [← pow_add, hj']

theorem rest_weight_rec (r : ℝ) (n : ℕ) :
    weight rest r n = weight tail r n + conv (weight tile r) (weight rest r) n := by
  rw [conv_weight]
  simp only [weight, rest_rec n, Nat.cast_add]
  ring

theorem full_weight_rec (r : ℝ) (n : ℕ) :
    weight (fun d ↦ goodCount (d+1)) r n =
      weight bare r n + 2 * conv (weight head r) (weight rest r) n := by
  rw [conv_weight]
  simp only [weight, full_rec n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem goodCount_scaled :
    ∃ r C : ℝ, 0 < r ∧ r < q ∧ 0 < C ∧
      Tendsto (weight (fun n ↦ goodCount (n+1)) r) atTop (𝓝 C) := by
  obtain ⟨r,hr,hrq,hmass⟩ := root_exists
  have hq : 0 < q := by norm_num [q]
  let p := weight tile r
  have hp := tile_summable hr.le hrq.le
  have hp₀ := weight_nonneg tile hr.le
  have hpOne : 0 < p 1 := by
    have h : (0 : ℝ) < tile 1 := by exact_mod_cast tile_one
    simpa [p, weight] using mul_pos h hr
  have hpZero : p 0 = 0 := by simp [p,weight,tile,nonzero]
  have hps : Summable (massTail p) := by
    let S := ∑' k, weight tile q k
    have hsq := tile_summable hq.le le_rfl
    have hS (n : ℕ) : weight tile q n ≤ S :=
      hsq.le_tsum n (fun j _ ↦ weight_nonneg tile hq.le j)
    have hρ : 0 ≤ r/q := div_nonneg hr.le hq.le
    have hρ' : r/q < 1 := (div_lt_one hq).2 hrq
    apply massTail_summable hp hp₀ hρ hρ' (C := S)
    intro n
    calc
      p n = weight tile q n * (r/q)^n := by
        simp only [p, weight, div_pow]
        field_simp
      _ ≤ S * (r/q)^n := mul_le_mul_of_nonneg_right (hS n) (pow_nonneg hρ _)
  have ht := weight_summable (B := 1) (a := tail)
    (fun n ↦ by simpa [tail] using nonzero_bound (some true) none n) hr.le hrq.le
  have htOne : 0 < weight tail r 1 := by
    have h : (0 : ℝ) < tail 1 := by exact_mod_cast tail_one
    simpa [weight] using mul_pos h hr
  obtain ⟨A,B,hA,hB,hbound,hlim⟩ := renewal_limit hp hp₀ hmass hpZero hpOne hps ht
    (weight_nonneg tail hr.le) htOne (weight_nonneg rest hr.le) (rest_weight_rec r)
  have hh := weight_summable (B := 1) (a := head)
    (fun n ↦ by simpa [head] using nonzero_bound none (some true) n) hr.le hrq.le
  have hhOne : 0 < weight head r 1 := by
    have h : (0 : ℝ) < head 1 := by exact_mod_cast head_one
    simpa [weight] using mul_pos h hr
  have hhMass : 0 < ∑' k, weight head r k :=
    hhOne.trans_le (hh.le_tsum 1 (fun j _ ↦ weight_nonneg head hr.le j))
  have hconv := conv_limit hh (weight_nonneg head hr.le) hB hbound
    (show Tendsto (fun n : ℕ ↦ n) atTop atTop from tendsto_id)
    (fun j ↦ hlim.comp (shift_atTop tendsto_id j))
  have hz := (weight_summable (B := 1) (a := bare)
    (fun n ↦ by simpa using bare_bound n) hr.le hrq.le).tendsto_atTop_zero
  refine ⟨r, 2 * ((∑' k, weight head r k) * A), hr, hrq, by positivity, ?_⟩
  change Tendsto (fun n ↦ weight (fun n ↦ goodCount (n+1)) r n) atTop _
  simp only [full_weight_rec]
  simpa only [zero_add] using hz.add (hconv.const_mul (2 : ℝ))

theorem goodCount_ratio :
    ∃ L : ℝ, 1 < L ∧ Tendsto (fun n : ℕ ↦ (goodCount (n+1) : ℝ) / goodCount n)
      atTop (𝓝 L) := by
  obtain ⟨r,C,hr,hrq,hC,hlim⟩ := goodCount_scaled
  let g := weight (fun n ↦ goodCount (n+1)) r
  have hg : Tendsto g atTop (𝓝 C) := hlim
  have hquot := ((hg.comp (tendsto_add_atTop_nat 1)).div hg hC.ne').div_const r
  have hshift : Tendsto (fun n : ℕ ↦ (goodCount (n+1+1) : ℝ) / goodCount (n+1))
      atTop (𝓝 (1/r)) := by
    rw [div_self hC.ne'] at hquot
    apply hquot.congr'
    filter_upwards [(tendsto_order.1 hg).1 0 hC] with n hn
    have hne : (goodCount (n+1) : ℝ) ≠ 0 := by
      intro he
      simp [g, weight, he] at hn
    dsimp [g, weight, Function.comp_def]
    rw [pow_succ]
    field_simp [hr.ne', hne]
  refine ⟨1/r, (lt_div_iff₀ hr).mpr (by
    rw [one_mul]; exact hrq.trans (by norm_num [q])), ?_⟩
  apply (hshift.comp (shift_atTop tendsto_id 1)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp [Nat.sub_add_cancel hn]


end

end OMA.MeanderRenewal

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_146802.main := by
  exact OMA.MeanderRenewal.goodCount_ratio
