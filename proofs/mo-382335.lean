import OMAStatements.S_mo_382335
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Crux: ∀ (n : Nat) (edges : List (Nat × Nat)), isValidGraph n edges →
--   ∀ (x y : Nat → Int), spinorIGHom n edges x y = permIGHom n edges x y.

open OMA.S_mo_382335

namespace OMA
namespace GraphProof

private theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem prod_mul {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun a => f a * g a)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl

private theorem prod_const {α : Type} (l : List α) (c : Int) :
    (l.map (fun _ => c)).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ']

private theorem sum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Int) :
    (l.map fun a => (m.map (f a)).sum).sum =
    (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons b m ih => simpa using ih
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

private def addRow {α : Type} (t : Nat → α) (v : Nat) (p : α) : Nat → α :=
  fun u => if u = v then p else t u

private def choices {α : Type} (D : Nat → List α) (vs : List Nat) : List (List α) :=
  vs.foldr (fun v acc => (D v).flatMap fun p => acc.map (p :: ·)) [[]]

private def tables {α : Type} (D : Nat → List α) (d : Nat → α) :
    List Nat → List (Nat → α)
  | [] => [d]
  | v :: vs => (D v).flatMap fun p => (tables D d vs).map fun t => addRow t v p

private def tableOf {α : Type} (d : Nat → α) : List Nat → List α → Nat → α
  | v :: vs, p :: ps => addRow (tableOf d vs ps) v p
  | _, _ => d

private theorem tables_eq {α : Type} (D : Nat → List α) (d : Nat → α) (vs : List Nat) :
    tables D d vs = (choices D vs).map (tableOf d vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [tables, choices, ih, List.map_flatMap, List.map_map, tableOf, Function.comp_def]

private theorem tables_congr {α β : Type} (D : Nat → List α) (R : Nat → α → β)
    (d : Nat → α) (vs : List Nat) :
    tables (fun v => (D v).map (R v)) (fun v => R v (d v)) vs =
      (tables D d vs).map (fun t v => R v (t v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [tables, List.map_flatMap, List.flatMap_map, ih, List.map_map]
    congr 1
    funext p
    congr 1
    funext t u
    simp only [Function.comp_apply, addRow]
    split <;> simp_all

private theorem tableOf_range' {α : Type} (d : Nat → α) (D : Nat → List α)
    (ps : List α) (s k : Nat) (hp : ps ∈ choices D (List.range' s k))
    (i : Nat) (hi : i < k) :
    tableOf d (List.range' s k) ps (s + i) = ps.getD i (d (s+i)) := by
  induction k generalizing s ps i with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ] at hp ⊢
    simp only [choices, List.foldr_cons, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨p, _, qs, hqs, rfl⟩ := hp
    change qs ∈ choices D (List.range' (s+1) k) at hqs
    cases i with
    | zero => simp [tableOf, addRow]
    | succ i =>
      simp only [tableOf, addRow, List.getD_cons_succ]
      rw [if_neg (by omega : s + (i+1) ≠ s)]
      simpa only [show s + (i+1) = s+1+i by omega] using
        ih qs (s+1) hqs i (by omega)

private theorem expand_tables {α : Type} (D : Nat → List α) (d : Nat → α)
    (W : Nat → α → Int) (vs : List Nat) (h : vs.Nodup) :
    ((tables D d vs).map (fun t => (vs.map fun v => W v (t v)).prod)).sum =
      (vs.map fun v => ((D v).map (W v)).sum).prod := by
  induction vs with
  | nil => simp [tables]
  | cons v vs ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp h
    simp only [tables, sum_flat, List.map_map, Function.comp_apply, List.map_cons, List.prod_cons]
    have hterm (p : α) (t : Nat → α) :
        W v (addRow t v p v) * (vs.map fun u => W u (addRow t v p u)).prod =
          W v p * (vs.map fun u => W u (t u)).prod := by
      rw [show (vs.map fun u => W u (addRow t v p u)) =
          (vs.map fun u => W u (t u)) from
        List.map_congr_left fun u hu => by rw [addRow, if_neg (show u ≠ v from fun he => hv (he ▸ hu))]]
      simp [addRow]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [← ih hs, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    exact hterm p t

private theorem insert_eq {α : Type} (x : α) (l : List α) :
    insertEverywhere x l = List.permutations'Aux x l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [insertEverywhere, List.permutations'Aux, ih]

private theorem perms_eq {α : Type} (l : List α) : perms l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [perms, List.permutations', ih, show insertEverywhere a = List.permutations'Aux a from
      funext (insert_eq a)]

private theorem lookup_absent (l p : List Nat) (j : Nat) (h : j ∉ l) :
    lookupAssoc (l.zip p) j = j := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      simp only [List.mem_cons, not_or] at h
      simp [lookupAssoc, Ne.symm h.1, ih p h.2]

private theorem lookup_zip_map (l : List Nat) (f : Nat → Nat) (j : Nat) (h : j ∈ l) :
    lookupAssoc (l.zip (l.map f)) j = f j := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = j
    · simp [lookupAssoc, e]
    · simp [lookupAssoc, e, ih (by simpa [Ne.symm e] using h)]

private theorem map_lookup_zip (l p : List Nat) (h : l.Nodup) (hl : p.length = l.length) :
    l.map (lookupAssoc (l.zip p)) = p := by
  induction l generalizing p with
  | nil => cases p <;> simp_all
  | cons a l ih =>
    cases p with
    | nil => simp at hl
    | cons b p =>
      obtain ⟨ha, hd⟩ := List.nodup_cons.mp h
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.zip_cons_cons, List.map_cons, lookupAssoc, beq_self_eq_true, if_true]
      congr 1
      calc
        _ = l.map (lookupAssoc (l.zip p)) := by
          apply List.map_congr_left
          intro j hj
          simp only [beq_iff_eq, if_neg (show a ≠ j from fun he => ha (he.symm ▸ hj))]
        _ = p := ih p hd hl

private def darts (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.flatMap fun e => [e, e.swap]

private theorem darts_cons (e : Nat × Nat) (E : List (Nat × Nat)) :
    darts (e :: E) = e :: e.swap :: darts E := rfl

private theorem dart_mem (E : List (Nat × Nat)) (i j : Nat) :
    (i,j) ∈ darts E ↔ (i,j) ∈ E ∨ (j,i) ∈ E := by
  simp only [darts, List.mem_flatMap, Prod.exists, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨a,b,hm,he | he⟩
    · obtain ⟨rfl,rfl⟩ := he; exact Or.inl hm
    · obtain ⟨rfl,rfl⟩ := he; exact Or.inr hm
  · rintro (h|h)
    · exact ⟨i,j,h,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨j,i,h,Or.inr ⟨rfl,rfl⟩⟩

private theorem darts_nodup (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E) :
    (darts E).Nodup := by
  induction E with
  | nil => simp [darts]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    have hn : (i,j) ∈ (i,j) :: E := by simp
    have hh : isValidGraph n E :=
      ⟨(List.nodup_cons.mp h.1).2,
        fun a ha => h.2.1 a (by simp [ha]),
        fun a ha hb => h.2.2 a (by simp [ha]) (by simp [hb])⟩
    have f := (List.nodup_cons.mp h.1).1
    have g : (j,i) ∉ E := fun hb => h.2.2 (i,j) hn (by simp [hb])
    have hg := (h.2.1 (i,j) hn).2.2
    have hd := ih hh
    simp only [darts_cons, Prod.swap_prod_mk, List.nodup_cons, List.mem_cons, dart_mem, not_or]
    exact ⟨⟨fun he => hg (congrArg Prod.fst he), f, g⟩, ⟨g, f⟩, hd⟩

private theorem neighbors_eq (E : List (Nat × Nat)) (v : Nat) (h : ∀ e ∈ E, e.1 ≠ e.2) :
    neighbors E v = ((darts E).filter (fun e => e.1 == v)).map Prod.snd := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    have hn : i ≠ j := h (i,j) (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact (hn (hi.trans hj.symm)).elim
    all_goals
      simp only [neighbors, List.filterMap_cons, Prod.fst, Prod.snd, beq_iff_eq] at ht ⊢
      simp [darts_cons, hi, hj, ht]

private theorem neighbors_mem (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (v j : Nat) :
    j ∈ neighbors E v ↔ (v,j) ∈ E ∨ (j,v) ∈ E := by
  rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2), ← dart_mem]
  simp [List.mem_map, Prod.exists, and_assoc, and_left_comm, and_comm]

private theorem neighbors_nodup (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (v : Nat) : (neighbors E v).Nodup := by
  rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2)]
  refine List.Nodup.map_on ?_ ((darts_nodup n E h).filter _)
  intro a ha b hb he
  have hav : a.1 = v := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have hbv : b.1 = v := beq_iff_eq.mp (List.mem_filter.mp hb).2
  exact Prod.ext (hav.trans hbv.symm) he

private theorem prod_single (vs : List Nat) (v : Nat) (c : Int)
    (h : vs.Nodup) (hv : v ∈ vs) :
    (vs.map fun u => if v = u then c else 1).prod = c := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [List.map_cons, List.prod_cons, if_pos rfl]
      suffices (vs.map fun u => if v = u then c else 1).prod = 1 by simp [this]
      apply List.prod_eq_one
      rintro _ hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact if_neg (show v ≠ u from fun he => ha (he.symm ▸ hu))
    · simp only [List.map_cons, List.prod_cons, if_neg (show v ≠ a from fun he => ha (he ▸ hv)),
        one_mul, ih hs hv]

private theorem prod_fibers (vs : List Nat) (D : List (Nat × Nat)) (f : Nat × Nat → Int)
    (h : vs.Nodup) (hm : ∀ e ∈ D, e.1 ∈ vs) :
    (vs.map (fun v => ((D.filter fun e => e.1 == v).map f).prod)).prod =
      (D.map f).prod := by
  induction D with
  | nil => simp
  | cons e D ih =>
    have he := hm e (by simp)
    have ht := ih (fun e he => hm e (by simp [he]))
    have hrow (v : Nat) :
        (((e :: D).filter fun e => e.1 == v).map f).prod =
        (if e.1 = v then f e else 1) * ((D.filter fun e => e.1 == v).map f).prod := by
      by_cases hh : e.1 = v <;> simp [hh]
    simp only [hrow, prod_mul, prod_single vs e.1 (f e) h he, ht, List.map_cons, List.prod_cons]

private theorem prod_darts (E : List (Nat × Nat)) (f : Nat × Nat → Int) :
    ((darts E).map f).prod = (E.map fun e => f e * f e.swap).prod := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [darts_cons, ih, mul_assoc]

private theorem prod_neighbors (n : Nat) (E : List (Nat × Nat)) (F : Nat → Nat → Int)
    (h : isValidGraph n E) :
    ((List.range n).map (fun v => ((neighbors E v).map (F v)).prod)).prod =
      (E.map fun e => F e.1 e.2 * F e.2 e.1).prod := by
  change _ = (E.map fun e => F e.1 e.2 * F e.swap.1 e.swap.2).prod
  rw [← prod_darts E (fun e => F e.1 e.2), ← prod_fibers (List.range n) _
    (fun e => F e.1 e.2) List.nodup_range]
  · congr 1
    apply List.map_congr_left
    intro v _
    rw [neighbors_eq E v (fun e he => (h.2.1 e he).2.2), List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    have hh : e.1 = v := beq_iff_eq.mp (List.mem_filter.mp he).2
    simp [Function.comp_def, hh]
  · rintro ⟨i,j⟩ hm
    rw [dart_mem] at hm
    exact List.mem_range.mpr (hm.elim (fun hm => (h.2.1 _ hm).1)
      (fun hm => (h.2.1 _ hm).2.1))

private def rowChoices (E : List (Nat × Nat)) (v : Nat) : List (Nat → Nat) :=
  (perms (neighbors E v)).map fun p => lookupAssoc ((neighbors E v).zip p)

private def bracket (x y : Nat → Int) (a b : Nat) : Int :=
  x a * y b - y a * x b

private def weight (x y : Nat → Int) (t : Nat → Nat → Nat) (e : Nat × Nat) : Int :=
  bracket x y (t e.1 e.2) (t e.2 e.1)

private def tableSum (vs : List Nat) (E : List (Nat × Nat)) (x y : Nat → Int) : Int :=
  ((tables (rowChoices E) (fun _ => id) vs).map fun t => (E.map (weight x y t)).prod).sum

private theorem vertex_expand (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) (A : Nat → Nat → Bool) (v : Nat) :
    vertexTensorHom E x y A v =
      ((rowChoices E v).map fun t =>
        ((neighbors E v).map fun u => spinorHom x y (t u) (A v u)).prod).sum := by
  unfold vertexTensorHom rowChoices
  simp only [List.map_map, Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' := List.mem_permutations'.mp (perms_eq _ ▸ hp)
  have hr := map_lookup_zip _ p (neighbors_nodup n E h v) hp'.length_eq
  congr 1
  conv_lhs => rw [← hr]
  have hzip (l : List Nat) (f : Nat → Nat) :
      (l.zip (l.map f)).map (fun jp => spinorHom x y jp.2 (A v jp.1)) =
      l.map (fun u => spinorHom x y (f u) (A v u)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  exact hzip _ _

private def overrideBits (A : Nat → Nat → Bool) (i j : Nat) (ab : Bool × Bool) :
    Nat → Nat → Bool :=
  fun u v =>
    if u == i && v == j then ab.1
    else if u == j && v == i then ab.2
    else A u v

private def edgeWeight (x y : Nat → Int) (t : Nat → Nat → Nat)
    (A : Nat → Nat → Bool) (e : Nat × Nat) : Int :=
  omegaForm (A e.1 e.2) (A e.2 e.1) *
    (spinorHom x y (t e.1 e.2) (A e.1 e.2) * spinorHom x y (t e.2 e.1) (A e.2 e.1))

private theorem valid_tail {n : Nat} {e : Nat × Nat} {E : List (Nat × Nat)}
    (h : isValidGraph n (e :: E)) : isValidGraph n E :=
  ⟨(List.nodup_cons.mp h.1).2, fun a ha => h.2.1 a (List.mem_cons_of_mem _ ha),
    fun a ha hb => h.2.2 a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)⟩

private theorem contract (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) (t : Nat → Nat → Nat) :
    ((allEdgeAssignments E).map (fun A => (E.map (edgeWeight x y t A)).prod)).sum =
      (E.map (weight x y t)).prod := by
  induction E with
  | nil => simp [allEdgeAssignments]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    have hm : (i,j) ∈ (i,j) :: E := by simp
    have hi : i ≠ j := (h.2.1 (i,j) hm).2.2
    have hd : (i,j) ∉ E := (List.nodup_cons.mp h.1).1
    have hs : (j,i) ∉ E := fun he => h.2.2 (i,j) hm (List.mem_cons_of_mem _ he)
    have ht (A : Nat → Nat → Bool) (ab : Bool × Bool) :
        (E.map (edgeWeight x y t (overrideBits A i j ab))).prod =
          (E.map (edgeWeight x y t A)).prod := by
      congr 1
      apply List.map_congr_left
      rintro ⟨u,v⟩ he
      have h₁ : ¬(u = i ∧ v = j) := fun ⟨rfl,rfl⟩ => hd he
      have h₂ : ¬(u = j ∧ v = i) := fun ⟨rfl,rfl⟩ => hs he
      have h₃ : ¬(v = i ∧ u = j) := fun ⟨hv,hu⟩ => h₂ ⟨hu,hv⟩
      have h₄ : ¬(v = j ∧ u = i) := fun ⟨hv,hu⟩ => h₁ ⟨hu,hv⟩
      simp [edgeWeight, overrideBits, Bool.and_eq_true, h₁,h₂,h₃,h₄]
    have hhead (A : Nat → Nat → Bool) (ab : Bool × Bool) :
        edgeWeight x y t (overrideBits A i j ab) (i,j) =
          omegaForm ab.1 ab.2 *
            (spinorHom x y (t i j) ab.1 * spinorHom x y (t j i) ab.2) := by
      simp [edgeWeight, overrideBits, hi, Ne.symm hi]
    change (( (allEdgeAssignments E).flatMap fun A =>
        [(false,false),(false,true),(true,false),(true,true)].map (overrideBits A i j)).map
        (fun A => (((i,j) :: E).map (edgeWeight x y t A)).prod)).sum = _
    rw [sum_flat]
    have hmap : ∀ A : Nat → Nat → Bool,
        (([(false,false),(false,true),(true,false),(true,true)].map (overrideBits A i j)).map
          (fun A => (((i,j) :: E).map (edgeWeight x y t A)).prod)).sum =
        weight x y t (i,j) * (E.map (edgeWeight x y t A)).prod := by
      intro A
      simp only [List.map_map, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.prod_cons, ht, hhead, omegaForm, spinorHom, Bool.false_eq_true,
        if_false, if_true, weight, bracket]
      ring
    change _ = weight x y t (i,j) * (E.map (weight x y t)).prod
    rw [← ih (valid_tail h), ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left (fun A _ => hmap A)

private theorem spinor_table (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) :
    spinorIGHom n E x y = tableSum (List.range n) E x y := by
  let P (t : Nat → Nat → Nat) (A : Nat → Nat → Bool) :=
    ((List.range n).map fun v =>
      ((neighbors E v).map fun u => spinorHom x y (t v u) (A v u)).prod).prod
  have hfull (A : Nat → Nat → Bool) :
      fullTensorHom n E x y A = ((tables (rowChoices E) (fun _ => id) (List.range n)).map
        (fun t => P t A)).sum := by
    dsimp only [P]
    rw [expand_tables (rowChoices E) (fun _ => id) (fun v (t : Nat → Nat) =>
      ((neighbors E v).map fun u => spinorHom x y (t u) (A v u)).prod) _ List.nodup_range]
    unfold fullTensorHom
    congr 1
    exact List.map_congr_left (fun v _ => vertex_expand n E h x y A v)
  unfold spinorIGHom tableSum
  simp only [hfull, ← List.sum_map_mul_left]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro t _
  have hterm (A : Nat → Nat → Bool) :
      omegaProd E A * P t A = (E.map (edgeWeight x y t A)).prod := by
    rw [show P t A = _ from prod_neighbors n E _ h, omegaProd, ← prod_mul]
    rfl
  simp only [hterm, contract n E h]

private theorem perm_table (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) :
    permIGHom n E x y = tableSum (List.range n) E x y := by
  let N := List.range n
  let D (v : Nat) := perms (neighbors E v)
  have ht := tables_congr D (fun v p => lookupAssoc ((neighbors E v).zip p))
    (fun _ => []) N
  simp only [List.zip_nil_right, lookupAssoc] at ht
  change tables (rowChoices E) (fun _ => id) N = _ at ht
  unfold tableSum permIGHom
  rw [ht, tables_eq]
  simp only [List.map_map, Function.comp_apply]
  change ((choices D N).map _).sum = ((choices D N).map _).sum
  congr 1
  apply List.map_congr_left
  intro ps hp
  congr 1
  apply List.map_congr_left
  rintro ⟨i,j⟩ he
  obtain ⟨hi,hj,_⟩ := h.2.1 (i,j) he
  have hget (v : Nat) (hv : v < n) : tableOf (fun _ => []) N ps v = ps.getD v [] := by
    simpa [N, List.range_eq_range'] using
      tableOf_range' (fun _ => []) D ps 0 n (by simpa [N,List.range_eq_range'] using hp) v hv
  simp [applyLocalPerm, weight, bracket, hget i hi, hget j hj]

theorem equivalence (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (x y : Nat → Int) : spinorIGHom n E x y = permIGHom n E x y :=
  (spinor_table n E h x y).trans (perm_table n E h x y).symm

private theorem row_mem (l : List Nat) (h : l.Nodup) (t : Nat → Nat) :
    t ∈ (perms l).map (fun p => lookupAssoc (l.zip p)) ↔
      (l.map t).Perm l ∧ ∀ j, j ∉ l → t j = j := by
  constructor
  · intro ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    rw [perms_eq, List.mem_permutations'] at hp
    rw [map_lookup_zip l p h hp.length_eq]
    exact ⟨hp, fun j hj => lookup_absent l p j hj⟩
  · rintro ⟨ht, ho⟩
    apply List.mem_map.mpr
    refine ⟨l.map t, ?_, ?_⟩
    · rwa [perms_eq, List.mem_permutations']
    · funext j
      by_cases hj : j ∈ l
      · exact lookup_zip_map l t j hj
      · exact (lookup_absent l _ j hj).trans (ho j hj).symm

private theorem row_nodup (l : List Nat) (h : l.Nodup) :
    ((perms l).map (fun p => lookupAssoc (l.zip p))).Nodup := by
  rw [perms_eq]
  apply List.Nodup.map_on _ ((List.permutations_perm_permutations' l).nodup_iff.mp
    (List.nodup_permutations l h))
  intro p hp q hq he
  have h₁ := (List.mem_permutations'.mp hp).length_eq
  have h₂ := (List.mem_permutations'.mp hq).length_eq
  rw [← map_lookup_zip l p h h₁, ← map_lookup_zip l q h h₂, he]

private theorem row_perm {l m : List Nat} (h : l.Perm m) (hl : l.Nodup) :
    ((perms l).map fun p => lookupAssoc (l.zip p)).Perm
      ((perms m).map fun p => lookupAssoc (m.zip p)) := by
  have hm := h.nodup_iff.mp hl
  apply (List.perm_ext_iff_of_nodup (row_nodup l hl) (row_nodup m hm)).2
  intro t
  rw [row_mem l hl, row_mem m hm]
  constructor
  · rintro ⟨hp, ho⟩
    exact ⟨((h.map t).symm.trans hp).trans h, fun j hj => ho j (fun hj' => hj (h.mem_iff.mp hj'))⟩
  · rintro ⟨hp, ho⟩
    exact ⟨((h.map t).trans hp).trans h.symm, fun j hj => ho j (fun hj' => hj (h.mem_iff.mpr hj'))⟩

private theorem table_mem {α : Type} (D : Nat → List α) (d : Nat → α)
    (vs : List Nat) (hv : vs.Nodup) (t : Nat → α) :
    t ∈ tables D d vs ↔
      (∀ v ∈ vs, t v ∈ D v) ∧ (∀ v ∉ vs, t v = d v) := by
  induction vs generalizing t with
  | nil =>
    simp only [tables, List.mem_singleton, List.not_mem_nil, false_implies, implies_true,
      true_and, not_false_eq_true, forall_const]
    exact ⟨fun he v => congrFun he v, funext⟩
  | cons v vs ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp hv
    simp only [tables, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨p, hp, s, hm, rfl⟩
      obtain ⟨hin, hout⟩ := (ih hs s).mp hm
      constructor
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simpa [addRow] using hp
        · have hne : u ≠ v := fun e => hv (e ▸ hu)
          simpa [addRow, hne] using hin u hu
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        simp [addRow, hu.1, hout u hu.2]
    · rintro ⟨hin, hout⟩
      refine ⟨t v, hin v (by simp), addRow t v (d v), ?_, ?_⟩
      · apply (ih hs _).mpr
        constructor
        · intro u hu
          have hne : u ≠ v := fun e => hv (e ▸ hu)
          simpa [addRow, hne] using hin u (List.mem_cons_of_mem _ hu)
        · intro u hu
          by_cases e : u = v
          · simp [addRow, e]
          · simp [addRow, e, hout u (by simp [e, hu])]
      · funext u
        by_cases e : u = v <;> simp [addRow, e]

private theorem tables_nodup {α : Type} (D : Nat → List α) (d : Nat → α)
    (vs : List Nat) (hv : vs.Nodup) (hD : ∀ v ∈ vs, (D v).Nodup) :
    (tables D d vs).Nodup := by
  induction vs with
  | nil => simp [tables]
  | cons v vs ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp hv
    have hd := hD v (by simp)
    have ht : (tables D d vs).Nodup := ih hs (fun u hu => hD u (List.mem_cons_of_mem _ hu))
    rw [tables, List.nodup_flatMap]
    refine ⟨fun p _ => ht.map_on ?_, hd.imp ?_⟩
    · intro t ht s hs he
      funext u
      by_cases e : u = v
      · subst u
        exact (((table_mem D d vs (by assumption) t).mp ht).2 v hv).trans
          (((table_mem D d vs (by assumption) s).mp hs).2 v hv).symm
      · simpa [addRow, e] using congrFun he u
    · intro p q hn
      apply List.disjoint_left.mpr
      intro t hp hq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, _, he⟩ := List.mem_map.mp hq
      exact hn (by simpa [addRow] using (congrFun he v).symm)

private theorem tables_perm {α : Type} (D D' : Nat → List α) (d : Nat → α)
    (vs vs' : List Nat) (hvs : vs.Perm vs') (hv : vs.Nodup)
    (hD : ∀ v ∈ vs, (D v).Nodup) (h : ∀ v ∈ vs, (D v).Perm (D' v)) :
    (tables D d vs).Perm (tables D' d vs') := by
  have hv' := hvs.nodup_iff.mp hv
  have hD' v (hm : v ∈ vs') := (h v (hvs.mem_iff.mpr hm)).nodup_iff.mp
    (hD v (hvs.mem_iff.mpr hm))
  apply (List.perm_ext_iff_of_nodup (tables_nodup D d vs hv hD)
    (tables_nodup D' d vs' hv' hD')).mpr
  intro t
  rw [table_mem D d vs hv, table_mem D' d vs' hv']
  simp only [← hvs.mem_iff]
  exact and_congr_left' (forall_congr' fun v => forall_congr' fun hm => (h v hm).mem_iff)

private theorem valid_of_darts (n : Nat) (E : List (Nat × Nat))
    (hd : (darts E).Nodup) (hb : ∀ e ∈ E, e.1 < n ∧ e.2 < n) : isValidGraph n E := by
  induction E with
  | nil => simp [isValidGraph]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    rw [darts_cons] at hd
    change ((i,j) :: (j,i) :: darts E).Nodup at hd
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hd
    obtain ⟨h₃, h₄⟩ := List.nodup_cons.mp h₂
    have ha : (i,j) ∉ E := fun he => h₁ (List.mem_cons_of_mem _ ((dart_mem E i j).mpr (Or.inl he)))
    have hs : (j,i) ∉ E := fun he => h₃ ((dart_mem E j i).mpr (Or.inl he))
    have hn : i ≠ j := fun he => h₁ (by simp [he])
    obtain ⟨ht,hb',hr⟩ := ih h₄ (fun e he => hb e (List.mem_cons_of_mem _ he))
    refine ⟨List.nodup_cons.mpr ⟨ha,ht⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨(hb _ (by simp)).1, (hb _ (by simp)).2, hn⟩
      · exact hb' e he
    · rintro ⟨a,b⟩ he hf
      rcases List.mem_cons.mp he with he | he <;> rcases List.mem_cons.mp hf with hf | hf
      · simp_all
      · cases he; exact hs hf
      · have hab : (a,b) = (j,i) := congrArg Prod.swap hf
        exact hs (hab ▸ he)
      · exact hr (a,b) he hf

private theorem darts_append (E F : List (Nat × Nat)) :
    darts (E ++ F) = darts E ++ darts F := by simp [darts]

private theorem bracket_rev (x y : Nat → Int) (i j : Nat) :
    bracket x y j i = -bracket x y i j := by unfold bracket; ring

private theorem weight_rev (x y : Nat → Int) (t : Nat → Nat → Nat) (e : Nat × Nat) :
    weight x y t e.swap = -weight x y t e := bracket_rev x y _ _

theorem reversal (n : Nat) (pre : List (Nat × Nat)) (i j : Nat) (post : List (Nat × Nat))
    (h : isValidGraph n (pre ++ (i,j) :: post)) (x y : Nat → Int) :
    spinorIGHom n (pre ++ (j,i) :: post) x y =
      -spinorIGHom n (pre ++ (i,j) :: post) x y := by
  let E := pre ++ (i,j) :: post
  let F := pre ++ (j,i) :: post
  have hd : (darts E).Perm (darts F) := by
    simp only [E,F,darts_append,darts_cons,Prod.swap_prod_mk]
    exact (List.Perm.swap ..).append_left _
  have hF : isValidGraph n F := by
    apply valid_of_darts n F (hd.nodup_iff.mp (darts_nodup n E h))
    intro e he
    simp only [F, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact ⟨(h.2.1 e (by simp [he])).1, (h.2.1 e (by simp [he])).2.1⟩
    · exact ⟨(h.2.1 (i,j) (by simp)).2.1, (h.2.1 (i,j) (by simp)).1⟩
    · exact ⟨(h.2.1 e (by simp [he])).1, (h.2.1 e (by simp [he])).2.1⟩
  change spinorIGHom n F x y = -spinorIGHom n E x y
  rw [spinor_table n F hF, spinor_table n E h]
  have hN (v : Nat) : neighbors F v = neighbors E v := by
    unfold neighbors F E
    simp only [List.filterMap_append, List.filterMap_cons, Prod.fst, Prod.snd]
    by_cases hi : i = v <;> by_cases hj : j = v <;> simp_all
  unfold tableSum
  have hrow : rowChoices F = rowChoices E := by
    funext v
    simp only [rowChoices, hN]
  rw [hrow, ← neg_one_mul, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [E,F,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
  rw [show weight x y t (j,i) = -weight x y t (i,j) from weight_rev x y t (i,j)]
  ring

private theorem bracket_linear (a b c d : Int) (x y : Nat → Int) (i j : Nat) :
    bracket (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) i j =
      (a*d-b*c) * bracket x y i j := by
  unfold bracket
  ring

theorem linear (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (a b c d : Int) (x y : Nat → Int) :
    spinorIGHom n E (fun v => a*x v+b*y v) (fun v => c*x v+d*y v) =
      (a*d-b*c)^E.length * spinorIGHom n E x y ∧
    jGraphHom E (fun v => a*x v+b*y v) (fun v => c*x v+d*y v) =
      (a*d-b*c)^E.length * jGraphHom E x y := by
  constructor
  · rw [spinor_table n E h, spinor_table n E h]
    unfold tableSum
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [show weight (fun v => a*x v+b*y v) (fun v => c*x v+d*y v) t =
        (fun e => (a*d-b*c) * weight x y t e) from
      funext (fun e => bracket_linear a b c d x y _ _), prod_mul, prod_const]
  · change (E.map (fun e => bracket (fun v => a*x v+b*y v) (fun v => c*x v+d*y v) e.1 e.2)).prod = _
    simp only [bracket_linear, prod_mul, prod_const]
    rfl

theorem affine (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (c t : Int) (x : Nat → Int) :
    spinorIG n E (fun v => c * x v) = c ^ E.length * spinorIG n E x ∧
    spinorIG n E (fun v => x v + t) = spinorIG n E x := by
  constructor
  · simpa [spinorIG] using (linear n E h 1 0 0 c (fun _ => 1) x).1
  · simpa [spinorIG, add_comm] using (linear n E h 1 0 t 1 (fun _ => 1) x).1

private theorem lambda_product (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (lam : Nat → Int) (t : Nat → Nat → Nat)
    (ht : ∀ v ∈ List.range n, ((neighbors E v).map (t v)).Perm (neighbors E v)) :
    (E.map (fun e => lam (t e.1 e.2) * lam (t e.2 e.1))).prod =
      ((List.range n).map (fun v => (lam v) ^ (neighbors E v).length)).prod := by
  rw [← prod_neighbors n E (fun v u => lam (t v u)) h]
  calc
    _ = ((List.range n).map (fun v => ((neighbors E v).map lam).prod)).prod := by
      congr 1
      apply List.map_congr_left
      intro v hv
      simpa only [List.map_map, Function.comp_def] using ((ht v hv).map lam).prod_eq
    _ = (E.map (fun e => lam e.2 * lam e.1)).prod := prod_neighbors n E (fun _ u => lam u) h
    _ = (E.map (fun e => lam e.1 * lam e.2)).prod := by simp only [mul_comm]
    _ = _ := by
      rw [← prod_neighbors n E (fun v _ => lam v) h]
      simp only [prod_const]

private theorem bracket_scale (lam x y : Nat → Int) (i j : Nat) :
    bracket (fun v => lam v * x v) (fun v => lam v * y v) i j =
      (lam i * lam j) * bracket x y i j := by
  unfold bracket
  ring

theorem multidegree (n : Nat) (E : List (Nat × Nat)) (h : isValidGraph n E)
    (lam x y : Nat → Int) :
    spinorIGHom n E (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map (fun v => (lam v) ^ (neighbors E v).length)).prod * spinorIGHom n E x y ∧
    jGraphHom E (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map (fun v => (lam v) ^ (neighbors E v).length)).prod * jGraphHom E x y := by
  constructor
  · rw [spinor_table n E h, spinor_table n E h]
    unfold tableSum
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t ht
    rw [show weight (fun v => lam v * x v) (fun v => lam v * y v) t =
        (fun e => (lam (t e.1 e.2) * lam (t e.2 e.1)) * weight x y t e) from
      funext (fun e => bracket_scale lam x y _ _), prod_mul]
    congr 1
    apply lambda_product n E h lam t
    intro v hv
    exact ((row_mem _ (neighbors_nodup n E h v) _).mp
      (((table_mem _ _ _ List.nodup_range _).mp ht).1 v hv)).1
  · change (E.map (fun e => bracket (fun v => lam v * x v) (fun v => lam v * y v) e.1 e.2)).prod = _
    simp only [bracket_scale, prod_mul]
    have hp := lambda_product n E h lam (fun _ u => u) (fun v _ => by simp)
    rw [← prod_mul E (fun e => lam e.1) (fun e => lam e.2)]
    rw [show (E.map fun e => lam e.1 * lam e.2).prod = _ from
      by simpa only [mul_comm] using hp]
    rfl

private def mapEdge (s : Nat → Nat) (e : Nat × Nat) : Nat × Nat :=
  (s e.1, s e.2)

private theorem mapEdge_inj (s : Nat → Nat) (hs : Function.Injective s) :
    Function.Injective (mapEdge s) := by
  intro a b he
  exact Prod.ext (hs (congrArg Prod.fst he)) (hs (congrArg Prod.snd he))

private theorem neighbors_image (E : List (Nat × Nat)) (s : Nat → Nat)
    (hs : Function.Injective s) (v : Nat) :
    neighbors (E.map (mapEdge s)) (s v) = (neighbors E v).map s := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    have hi : s i = s v ↔ i = v := hs.eq_iff
    have hj : s j = s v ↔ j = v := hs.eq_iff
    simp only [neighbors, List.map_cons, List.filterMap_cons, mapEdge, beq_iff_eq,
      Prod.fst, Prod.snd] at ih ⊢
    by_cases h₁ : i = v <;> by_cases h₂ : j = v <;> simp [hi,hj,h₁,h₂,ih]

private theorem insertEverywhere_map {α β : Type} (s : α → β) (a : α) (l : List α) :
    insertEverywhere (s a) (l.map s) = (insertEverywhere a l).map (List.map s) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [insertEverywhere, ih, List.map_map, Function.comp_def]

private theorem perms_map {α β : Type} (s : α → β) (l : List α) :
    perms (l.map s) = (perms l).map (List.map s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [perms, ih, insertEverywhere_map, List.map_flatMap, List.flatMap_map,
    Function.comp_def]

private theorem lookup_image (s : Nat → Nat) (hs : Function.Injective s) (l p : List Nat) (j : Nat) :
    lookupAssoc ((l.map s).zip (p.map s)) (s j) = s (lookupAssoc (l.zip p) j) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      by_cases he : a = j <;> simp [lookupAssoc, hs.eq_iff, he, ih]

private def pushRow (s r : Nat → Nat) (p : Nat → Nat) (j : Nat) : Nat :=
  if s (r j) = j then s (p (r j)) else j

private def pushTable (s r : Nat → Nat) (t : Nat → Nat → Nat) (i : Nat) : Nat → Nat :=
  if s (r i) = i then pushRow s r (t (r i)) else id

private theorem pushRow_apply (s r : Nat → Nat) (hr : Function.LeftInverse r s)
    (p : Nat → Nat) (j : Nat) : pushRow s r p (s j) = s (p j) := by simp [pushRow, hr j]

private theorem pushTable_apply (s r : Nat → Nat) (hr : Function.LeftInverse r s)
    (t : Nat → Nat → Nat) (i j : Nat) :
    pushTable s r t (s i) (s j) = s (t i j) := by
  simp [pushTable, hr i, pushRow_apply s r hr]

private theorem row_image (E : List (Nat × Nat)) (s r : Nat → Nat)
    (hr : Function.LeftInverse r s) (v : Nat) :
    rowChoices (E.map (mapEdge s)) (s v) = (rowChoices E v).map (pushRow s r) := by
  unfold rowChoices
  rw [neighbors_image E s hr.injective, perms_map]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  funext j
  by_cases hj : s (r j) = j
  · have he : lookupAssoc (((neighbors E v).map s).zip (p.map s)) j =
        s (lookupAssoc ((neighbors E v).zip p) (r j)) := by
      simpa only [hj] using lookup_image s hr.injective (neighbors E v) p (r j)
    simp [he, pushRow, hj]
  · rw [lookup_absent _ _ j, pushRow, if_neg hj]
    intro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    subst j
    exact hj (by rw [hr a])

private theorem pushTable_default (s r : Nat → Nat) : pushTable s r (fun _ => id) = fun _ => id := by
  funext i j
  by_cases hi : s (r i) = i <;> by_cases hj : s (r j) = j <;> simp [pushTable, pushRow, hi, hj]

private theorem pushTable_update (s r : Nat → Nat) (hr : Function.LeftInverse r s)
    (t : Nat → Nat → Nat) (v : Nat) (p : Nat → Nat) :
    pushTable s r (addRow t v p) = addRow (pushTable s r t) (s v) (pushRow s r p) := by
  funext i
  by_cases hi : i = s v
  · subst i
    simp [pushTable, addRow, hr v]
  · by_cases hj : s (r i) = i
    · have hne : r i ≠ v := fun he => hi (hj.symm.trans (congrArg s he))
      simp [pushTable, addRow, hi, hj, hne]
    · simp [pushTable, addRow, hi, hj]

private theorem tables_image (E : List (Nat × Nat)) (s r : Nat → Nat)
    (hr : Function.LeftInverse r s) (vs : List Nat) :
    tables (rowChoices (E.map (mapEdge s))) (fun _ => id) (vs.map s) =
      (tables (rowChoices E) (fun _ => id) vs).map (pushTable s r) := by
  induction vs with
  | nil => simp [tables,pushTable_default]
  | cons v vs ih =>
    simp only [List.map_cons, tables, row_image E s r hr, ih, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def, pushTable_update s r hr]

private theorem tableSum_image (E : List (Nat × Nat)) (s r : Nat → Nat)
    (hr : Function.LeftInverse r s) (vs : List Nat) (x y : Nat → Int) :
    tableSum (vs.map s) (E.map (mapEdge s)) x y =
      tableSum vs E (fun v => x (s v)) (fun v => y (s v)) := by
  unfold tableSum
  rw [tables_image E s r hr]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t _
  congr 1
  apply List.map_congr_left
  intro e _
  simp [weight, bracket, mapEdge, pushTable_apply s r hr]

private theorem darts_image (E : List (Nat × Nat)) (s : Nat → Nat) :
    darts (E.map (mapEdge s)) = (darts E).map (mapEdge s) := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [darts_cons, ih, mapEdge, Prod.swap]

private theorem perm_subset {α : Type} {l m : List α} (h : l.Nodup)
    (hs : l ⊆ m) (hlen : l.length = m.length) : l.Perm m := by
  obtain ⟨l', hp, hl⟩ := h.subperm hs
  exact hp.symm.trans (List.Perm.of_eq (hl.eq_of_length (hp.length_eq.trans hlen)))

private def orientTo (E : List (Nat × Nat)) (e : Nat × Nat) : Nat × Nat :=
  if E.contains e.swap then e.swap else e

private theorem orientTo_perm (n : Nat) (E I : List (Nat × Nat)) (hI : isValidGraph n I)
    (hd : (darts I).Perm (darts E)) (hl : I.length = E.length) :
    (I.map (orientTo E)).Perm E := by
  apply perm_subset _ _ (by simpa using hl)
  · apply hI.1.map_on
    intro e he f hf hEq
    have hno : e.swap ≠ f := fun heq => (show e.swap ∉ I from hI.2.2 e he) (heq ▸ hf)
    have hno' : e ≠ f.swap := fun heq => (show f.swap ∉ I from hI.2.2 f hf) (heq ▸ he)
    by_cases h₁ : E.contains e.swap = true <;> by_cases h₂ : E.contains f.swap = true
    · exact congrArg Prod.swap (by simpa only [orientTo, if_pos h₁, if_pos h₂] using hEq)
    · exact (hno (by simpa only [orientTo, if_pos h₁, if_neg h₂] using hEq)).elim
    · exact (hno' (by simpa only [orientTo, if_neg h₁, if_pos h₂] using hEq)).elim
    · simpa only [orientTo, if_neg h₁, if_neg h₂] using hEq
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨i,j⟩ := f
    have hm := hd.mem_iff.mp ((dart_mem I i j).mpr (Or.inl hf))
    rw [dart_mem] at hm
    by_cases hf' : E.contains (j,i) = true
    · simpa only [orientTo, Prod.swap_prod_mk, if_pos hf'] using List.contains_iff_mem.mp hf'
    · simpa only [orientTo, Prod.swap_prod_mk, if_neg hf'] using hm.resolve_right (fun hn => hf' (List.contains_iff_mem.mpr hn))

private theorem sign_product {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun e => if p e then (-1 : Int) else 1)).prod = (-1 : Int) ^ (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases hp : p e = true <;> simp [List.filter_cons, hp, ih, pow_succ']

private theorem weight_orient (E I : List (Nat × Nat)) (x y : Nat → Int) (t : Nat → Nat → Nat) :
    (I.map (weight x y t)).prod =
      (-1 : Int) ^ (I.filter (fun e => E.contains e.swap)).length *
        ((I.map (orientTo E)).map (weight x y t)).prod := by
  rw [← sign_product, List.map_map, ← prod_mul]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases he : E.contains e.swap = true
  · simp only [orientTo, Function.comp_apply, if_pos he, neg_one_mul, weight_rev, neg_neg]
  · simp only [orientTo, Function.comp_apply, if_neg he, one_mul]

theorem automorphism (n : Nat) (E : List (Nat × Nat)) (σ σInv : Nat → Nat)
    (h : isValidGraph n E) (ha : isGraphAuto n E σ σInv) (x y : Nat → Int) :
    spinorIGHom n E (fun v => x (σ v)) (fun v => y (σ v)) =
      (-1 : Int) ^ reversedEdgesCount E σ * spinorIGHom n E x y := by
  let s (v : Nat) := if v < n then σ v else v
  let r (v : Nat) := if v < n then σInv v else v
  let I := E.map (mapEdge s)
  have hleft : Function.LeftInverse r s := by
    intro v
    by_cases hv : v < n
    · obtain ⟨hσ, _, hr, _⟩ := ha.1 v hv
      simp [r,s,hv,hσ,hr]
    · simp [r,s,hv]
  have hs (v : Nat) (hv : v < n) : s v = σ v := if_pos hv
  have hV : ((List.range n).map s).Perm (List.range n) := by
    apply perm_subset (List.nodup_range.map hleft.injective) _ (by simp)
    intro v hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hv
    have hb := List.mem_range.mp ha'
    exact List.mem_range.mpr (hs a hb ▸ (ha.1 a hb).1)
  have hd : (darts I).Perm (darts E) := by
    rw [show darts I = (darts E).map (mapEdge s) from darts_image E s]
    apply perm_subset ((darts_nodup n E h).map (mapEdge_inj s hleft.injective)) _ (by simp)
    intro e he
    obtain ⟨⟨i,j⟩, hm, rfl⟩ := List.mem_map.mp he
    rw [dart_mem] at hm
    have hi : i < n := hm.elim (fun hm => (h.2.1 _ hm).1) (fun hm => (h.2.1 _ hm).2.1)
    have hj : j < n := hm.elim (fun hm => (h.2.1 _ hm).2.1) (fun hm => (h.2.1 _ hm).1)
    change (s i,s j) ∈ darts E
    rw [dart_mem, hs i hi, hs j hj]
    exact (ha.2 i j hi hj).mp hm
  have hI : isValidGraph n I := by
    apply valid_of_darts n I (hd.nodup_iff.mpr (darts_nodup n E h))
    intro e he
    obtain ⟨⟨i,j⟩, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi,hj,_⟩ := h.2.1 (i,j) hm
    change s i < n ∧ s j < n
    rw [hs i hi, hs j hj]
    exact ⟨(ha.1 i hi).1, (ha.1 j hj).1⟩
  have hE : (I.map (orientTo E)).Perm E := orientTo_perm n E I hI hd (by simp [I])
  have ht : (tables (rowChoices I) (fun _ => id) ((List.range n).map s)).Perm
      (tables (rowChoices E) (fun _ => id) (List.range n)) := by
    apply tables_perm _ _ _ _ _ hV (List.nodup_range.map hleft.injective)
    · intro v _
      exact row_nodup _ (neighbors_nodup n I hI v)
    · intro v _
      apply row_perm _ (neighbors_nodup n I hI v)
      rw [neighbors_eq I v (fun e he => (hI.2.1 e he).2.2),
        neighbors_eq E v (fun e he => (h.2.1 e he).2.2)]
      exact (hd.filter _).map _
  have hcount : (I.filter (fun e => E.contains e.swap)).length = reversedEdgesCount E σ := by
    unfold I reversedEdgesCount
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    rintro ⟨i,j⟩ he
    obtain ⟨hi,hj,_⟩ := h.2.1 (i,j) he
    simp [Function.comp_def,mapEdge,hs i hi,hs j hj]
  have hweight (t : Nat → Nat → Nat) :
      (I.map (weight x y t)).prod =
        (-1 : Int) ^ reversedEdgesCount E σ * (E.map (weight x y t)).prod := by
    rw [weight_orient E I, hcount, (hE.map (weight x y t)).prod_eq]
  have hcoords :
      tableSum (List.range n) E (fun v => x (σ v)) (fun v => y (σ v)) =
        tableSum (List.range n) E (fun v => x (s v)) (fun v => y (s v)) := by
    unfold tableSum
    congr 1
    apply List.map_congr_left
    intro t hm
    have hv v (hb : v < n) := (table_mem _ _ _ List.nodup_range t).mp hm |>.1 v (List.mem_range.mpr hb)
    have hval (i j : Nat) (hi : i < n) (hj : j ∈ neighbors E i) : t i j < n := by
      have hp := ((row_mem _ (neighbors_nodup n E h i) (t i)).mp (hv i hi)).1
      have hmem := hp.mem_iff.mp (List.mem_map_of_mem hj)
      rcases (neighbors_mem n E h i (t i j)).mp hmem with hh | hh
      · exact (h.2.1 _ hh).2.1
      · exact (h.2.1 _ hh).1
    congr 1
    apply List.map_congr_left
    rintro ⟨i,j⟩ he
    obtain ⟨hi,hj,_⟩ := h.2.1 (i,j) he
    simp [weight, bracket, hs _ (hval i j hi ((neighbors_mem n E h i j).mpr (Or.inl he))),
      hs _ (hval j i hj ((neighbors_mem n E h j i).mpr (Or.inr he)))]
  rw [spinor_table n E h, spinor_table n E h, hcoords, ← tableSum_image E s r hleft]
  unfold tableSum
  rw [(ht.map (fun t => (I.map (weight x y t)).prod)).sum_eq, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left (fun t _ => hweight t)

private def mergeRows {α : Type} (vs : List Nat) (t u : Nat → α) (v : Nat) : α :=
  if v ∈ vs then t v else u v

private theorem tables_append {α : Type} (D : Nat → List α) (d : Nat → α)
    (vs ws : List Nat) :
    tables D d (vs ++ ws) = (tables D d vs).flatMap fun t =>
      (tables D d ws).map (mergeRows vs t) := by
  induction vs with
  | nil => simp [tables, mergeRows, show mergeRows [] d = id from by funext t v; simp [mergeRows]]
  | cons v vs ih =>
    simp only [List.cons_append, tables, ih, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def]
    congr 1
    funext p
    congr 1
    funext t
    congr 1
    funext u a
    by_cases ha : a = v <;> simp [mergeRows, addRow, ha]

private theorem tables_congr_on {α : Type} (D D' : Nat → List α) (d : Nat → α)
    (vs : List Nat) (h : ∀ v ∈ vs, D v = D' v) :
    tables D d vs = tables D' d vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [tables, tables, h v (by simp), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private theorem no_neighbors (E : List (Nat × Nat)) (v : Nat)
    (h : ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v) : neighbors E v = [] := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have he := h e (List.mem_cons_self)
    simp only [neighbors, List.filterMap_cons, beq_iff_eq, if_neg he.1, if_neg he.2] at ih ⊢
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

theorem union (n m : Nat) (E F : List (Nat × Nat)) (hE : isValidGraph n E)
    (hF : isValidGraph m F) (x y : Nat → Int) :
    spinorIGHom (n+m) (disjointUnionEdges n E F) x y =
      spinorIGHom n E x y * spinorIGHom m F (fun v => x (v+n)) (fun v => y (v+n)) := by
  let s (v : Nat) := v+n
  let r (v : Nat) := v-n
  have hs : Function.LeftInverse r s := fun v => by simp [r,s]
  let I := F.map (mapEdge s)
  let K := E ++ I
  have hEl (e : Nat × Nat) (he : e ∈ darts E) : e.1 < n ∧ e.2 < n := by
    obtain ⟨i,j⟩ := e
    rcases (dart_mem E i j).mp he with he | he
    · exact ⟨(hE.2.1 _ he).1,(hE.2.1 _ he).2.1⟩
    · exact ⟨(hE.2.1 _ he).2.1,(hE.2.1 _ he).1⟩
  have hIl (e : Nat × Nat) (he : e ∈ darts I) : n ≤ e.1 ∧ n ≤ e.2 := by
    rw [show darts I = (darts F).map (mapEdge s) from darts_image F s] at he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp he
    change n ≤ i+n ∧ n ≤ j+n
    omega
  have hK : isValidGraph (n+m) K := by
    apply valid_of_darts
    · rw [show darts K = darts E ++ darts I from darts_append E I, List.nodup_append]
      refine ⟨darts_nodup n E hE, ?_, ?_⟩
      · rw [show darts I = (darts F).map (mapEdge s) from darts_image F s]
        exact (darts_nodup m F hF).map (mapEdge_inj s hs.injective)
      · rintro a ha b hb rfl
        have he := (hEl a ha).1
        have hi := (hIl a hb).1
        omega
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h₁,h₂,_⟩ := hE.2.1 e he
        omega
      · obtain ⟨⟨i,j⟩,hf,rfl⟩ := List.mem_map.mp he
        obtain ⟨hi,hj,_⟩ := hF.2.1 (i,j) hf
        change i+n < n+m ∧ j+n < n+m
        omega
  let V := List.range n
  let W := (List.range m).map s
  have hVW : List.range (n+m) = V ++ W := by
    rw [List.range_add]
    simp [V,W,s,Nat.add_comm]
  have hW (v : Nat) (hv : v ∈ W) : n ≤ v := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    dsimp [s]
    omega
  have nV (v : Nat) (hv : v ∈ V) : neighbors K v = neighbors E v := by
    have hv' := List.mem_range.mp hv
    have hn : neighbors I v = [] := by
      apply no_neighbors
      intro e he
      have hd : e ∈ darts I := (dart_mem I e.1 e.2).mpr (Or.inl he)
      obtain ⟨h₁,h₂⟩ := hIl e hd
      omega
    change neighbors (E ++ I) v = _
    rw [show neighbors (E ++ I) v = neighbors E v ++ neighbors I v from List.filterMap_append]
    rw [hn, List.append_nil]
  have nW (v : Nat) (hv : v ∈ W) : neighbors K v = neighbors I v := by
    have hv' := hW v hv
    have hn : neighbors E v = [] := by
      apply no_neighbors
      intro e he
      have hd : e ∈ darts E := (dart_mem E e.1 e.2).mpr (Or.inl he)
      obtain ⟨h₁,h₂⟩ := hEl e hd
      omega
    change neighbors (E ++ I) v = _
    rw [show neighbors (E ++ I) v = neighbors E v ++ neighbors I v from List.filterMap_append]
    rw [hn, List.nil_append]
  change spinorIGHom (n+m) K x y = _
  rw [spinor_table (n+m) K hK, spinor_table n E hE, spinor_table m F hF,
    ← tableSum_image F s r hs, hVW]
  unfold tableSum
  rw [tables_append, tables_congr_on (rowChoices K) (rowChoices E) _ V
      (fun v hv => by simp only [rowChoices, nV v hv]),
    tables_congr_on (rowChoices K) (rowChoices I) _ W
      (fun v hv => by simp only [rowChoices, nW v hv]),
    sum_flat, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [← List.sum_map_mul_left]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro u _
  have h₁ : (E.map (weight x y (mergeRows V t u))).prod = (E.map (weight x y t)).prod := by
    congr 1
    apply List.map_congr_left
    intro a ha
    obtain ⟨h₁,h₂,_⟩ := hE.2.1 a ha
    simp [weight, mergeRows, V, h₁,h₂]
  have h₂ : (I.map (weight x y (mergeRows V t u))).prod = (I.map (weight x y u)).prod := by
    congr 1
    apply List.map_congr_left
    intro a ha
    have hd : a ∈ darts I := (dart_mem I a.1 a.2).mpr (Or.inl ha)
    obtain ⟨h₁,h₂⟩ := hIl a hd
    simp [weight, mergeRows, V, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂]
  change ((E ++ I).map (weight x y (mergeRows V t u))).prod = _
  rw [List.map_append, List.prod_append, h₁, h₂]
  simp only [I, List.map_map, Function.comp_def]

private theorem complete_mem (n i j : Nat) :
    (i,j) ∈ completeEdges n ↔ i < j ∧ j < n := by
  unfold completeEdges
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    cases he
    simpa using (List.mem_filter.mp hb).2 |> fun hlt =>
      And.intro (of_decide_eq_true hlt) (List.mem_range.mp (List.mem_filter.mp hb).1)
  · intro ⟨hij,hj⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hij⟩,rfl⟩⟩

theorem complete_valid (n : Nat) : isValidGraph n (completeEdges n) := by
  refine ⟨?_,?_,?_⟩
  · rw [completeEdges, List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map (fun a b he => congrArg Prod.snd he), ?_⟩
    apply List.nodup_range.imp
    intro i j h
    apply List.disjoint_left.mpr
    intro a hi hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨y, _, he⟩ := List.mem_map.mp hj
    exact h (congrArg Prod.fst he).symm
  · rintro ⟨i,j⟩ hm
    obtain ⟨hi,hj⟩ := (complete_mem n i j).mp hm
    exact ⟨by omega,hj,by omega⟩
  · rintro ⟨i,j⟩ hm hn
    have h₁ := ((complete_mem n i j).mp hm).1
    have h₂ := ((complete_mem n j i).mp hn).1
    omega

private theorem swap_bound (n u v : Nat) (hu : u < n) (hv : v < n) (i : Nat) (hi : i < n) :
    swapVert u v i < n := by
  by_cases h₁ : i = u
  · simpa [swapVert,h₁] using hv
  · by_cases h₂ : i = v
    · rw [swapVert]
      simp only [beq_iff_eq, if_neg h₁, if_pos h₂]
      exact hu
    · simpa [swapVert,h₁,h₂] using hi

private theorem swap_inv (u v : Nat) (h : u ≠ v) (i : Nat) :
    swapVert u v (swapVert u v i) = i := by
  by_cases h₁ : i = u <;> by_cases h₂ : i = v <;> simp_all [swapVert,Ne.symm h]

private theorem swap_auto (n u v : Nat) (huv : u < v) (hv : v < n) :
    isGraphAuto n (completeEdges n) (swapVert u v) (swapVert u v) := by
  have hu : u < n := by omega
  have hinv := swap_inv u v (Nat.ne_of_lt huv)
  have hinj : Function.Injective (swapVert u v) := Function.LeftInverse.injective hinv
  refine ⟨fun i hi => ⟨swap_bound n u v hu hv i hi,swap_bound n u v hu hv i hi,hinv i,hinv i⟩, ?_⟩
  intro i j hi hj
  have hb := swap_bound n u v hu hv i hi
  have hc := swap_bound n u v hu hv j hj
  simp only [complete_mem,hi,hj,hb,hc,and_true]
  constructor
  · intro h
    have hn : i ≠ j := by omega
    have hm : swapVert u v i ≠ swapVert u v j := fun he => hn (hinj he)
    omega
  · intro h
    have hn : swapVert u v i ≠ swapVert u v j := by omega
    have hm : i ≠ j := fun he => hn (congrArg (swapVert u v) he)
    omega

private theorem swap_inversion (u v i j : Nat) (huv : u < v) (hij : i < j) :
    swapVert u v j < swapVert u v i ↔
      (i = u ∧ j = v) ∨ (i = u ∧ u < j ∧ j < v) ∨ (j = v ∧ u < i ∧ i < v) := by
  have hne : u ≠ v := Nat.ne_of_lt huv
  by_cases h₁ : i = u <;> by_cases h₂ : i = v <;>
    by_cases h₃ : j = u <;> by_cases h₄ : j = v <;>
    simp_all [swapVert, Ne.symm hne] <;> omega

private theorem swap_count (n u v : Nat) (huv : u < v) (hv : v < n) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v-u-1) + 1 := by
  let M := List.range' (u+1) (v-u-1)
  let L := M.map (fun w => (u,w))
  let R := M.map (fun w => (w,v))
  let C := (u,v) :: (L ++ R)
  let E := completeEdges n
  let p (e : Nat × Nat) := E.contains (swapVert u v e.2,swapVert u v e.1)
  have hM (w : Nat) : w ∈ M ↔ u < w ∧ w < v := by
    simp only [M, List.mem_range', Nat.one_mul]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · rintro ⟨h₁,h₂⟩
      exact ⟨w-u-1,by omega,by omega⟩
  have hL (i j : Nat) : (i,j) ∈ L ↔ i = u ∧ u < j ∧ j < v := by
    simp only [L, List.mem_map, Prod.mk.injEq, hM]
    constructor
    · rintro ⟨w,hw,rfl,rfl⟩
      exact ⟨rfl,hw⟩
    · rintro ⟨rfl,hw⟩
      exact ⟨j,hw,rfl,rfl⟩
  have hR (i j : Nat) : (i,j) ∈ R ↔ j = v ∧ u < i ∧ i < v := by
    simp only [R, List.mem_map, Prod.mk.injEq, hM]
    constructor
    · rintro ⟨w,hw,rfl,rfl⟩
      exact ⟨rfl,hw⟩
    · rintro ⟨rfl,hw⟩
      exact ⟨i,hw,rfl,rfl⟩
  have hn : C.Nodup := by
    change ((u,v) :: (L ++ R)).Nodup
    rw [List.nodup_cons,List.mem_append,hL,hR,List.nodup_append]
    refine ⟨by omega, (List.nodup_range').map (fun a b he => congrArg Prod.snd he),
      (List.nodup_range').map (fun a b he => congrArg Prod.fst he), ?_⟩
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    obtain ⟨h₁,h₂,h₃⟩ := (hL a b).mp ha
    obtain ⟨h₄,h₅,h₆⟩ := (hR c d).mp hb
    have hh := congrArg Prod.fst he
    change a = c at hh
    omega
  have hp : (E.filter p).Perm C := by
    apply (List.perm_ext_iff_of_nodup ((complete_valid n).1.filter p) hn).mpr
    rintro ⟨i,j⟩
    simp only [List.mem_filter,p,List.contains_iff_mem,E,complete_mem,C,List.mem_cons,
      Prod.mk.injEq,List.mem_append,hL,hR]
    constructor
    · rintro ⟨⟨hij,hj⟩,hh,_⟩
      exact (swap_inversion u v i j huv hij).mp hh
    · intro hh
      have hij : i < j := by omega
      have hj : j < n := by omega
      exact ⟨⟨hij,hj⟩,(swap_inversion u v i j huv hij).mpr hh,
        swap_bound n u v (by omega) hv i (by omega)⟩
  change (E.filter p).length = _
  rw [hp.length_eq]
  simp only [C,L,R,M,List.length_cons,List.length_append,List.length_map,List.length_range']
  omega

theorem complete_swap (n u v : Nat) (huv : u < v) (hv : v < n) (x : Nat → Int) :
    reversedEdgesCount (completeEdges n) (swapVert u v) = 2 * (v-u-1) + 1 ∧
    spinorIG n (completeEdges n) (fun k => x (swapVert u v k)) =
      -spinorIG n (completeEdges n) x ∧
    (x u = x v → spinorIG n (completeEdges n) x = 0) := by
  refine ⟨swap_count n u v huv hv, ?_, ?_⟩
  · have h := automorphism n (completeEdges n) (swapVert u v) (swapVert u v)
      (complete_valid n) (swap_auto n u v huv hv) (fun _ => 1) x
    rw [swap_count n u v huv hv, pow_add, pow_mul] at h
    norm_num [spinorIG] at h ⊢
    exact h
  · intro he
    have hx : (fun k => x (swapVert u v k)) = x := by
      funext i
      by_cases hi : i = u <;> by_cases hj : i = v <;> simp [swapVert,hi,hj,he,Nat.ne_of_lt huv,Ne.symm (Nat.ne_of_lt huv)]
    have h := automorphism n (completeEdges n) (swapVert u v) (swapVert u v)
      (complete_valid n) (swap_auto n u v huv hv) (fun _ => 1) x
    rw [swap_count n u v huv hv, pow_add, pow_mul, hx] at h
    norm_num at h
    unfold spinorIG
    omega


theorem triangle_value (x0 x1 x2 : Int) :
    spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) =
      4 * (x0 - x1) * (x0 - x2) * (x1 - x2) := by
  let E : List (Nat × Nat) := [(0,1),(0,2),(1,2)]
  have hE : completeEdges 3 = E := rfl
  rw [hE]
  have hvalid : isValidGraph 3 E := hE ▸ complete_valid 3
  unfold spinorIG
  rw [equivalence 3 E hvalid]
  have hV : List.range 3 = [0,1,2] := rfl
  have h0 : neighbors E 0 = [1,2] := rfl
  have h1 : neighbors E 1 = [0,2] := rfl
  have h2 : neighbors E 2 = [0,1] := rfl
  simp only [permIGHom, allLocalPerms, hV, List.foldr_cons, List.foldr_nil, h0, h1, h2,
    perms, insertEverywhere, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  simp only [E, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd, applyLocalPerm, h0, h1, h2,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    lookupAssoc, Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, vec3,
    one_mul, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring


theorem path_value (x0 x1 x2 : Int) :
    spinorIG 3 [(0,1),(0,2)] (vec3 x0 x1 x2) =
      2 * (x0 - x1) * (x0 - x2) := by
  let E : List (Nat × Nat) := [(0,1),(0,2)]
  change spinorIG 3 E _ = _
  have hvalid : isValidGraph 3 E := by
    simp [E, isValidGraph] <;> decide
  unfold spinorIG
  rw [equivalence 3 E hvalid]
  have hV : List.range 3 = [0,1,2] := rfl
  have h0 : neighbors E 0 = [1,2] := rfl
  have h1 : neighbors E 1 = [0] := rfl
  have h2 : neighbors E 2 = [0] := rfl
  simp only [permIGHom, allLocalPerms, hV, List.foldr_cons, List.foldr_nil, h0, h1, h2,
    perms, insertEverywhere, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  simp only [E, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd, applyLocalPerm, h0, h1, h2,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    lookupAssoc, Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, vec3,
    one_mul, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring


theorem bipartite_value (x0 x1 x2 x3 : Int) :
    spinorIG 4 [(0,2),(0,3),(1,2),(1,3)] (vec4 x0 x1 x2 x3) =
      16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
        2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
        16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
        40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
        16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
        2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
        16 * x2 ^ 2 * x3 ^ 2 := by
  let E : List (Nat × Nat) := [(0,2),(0,3),(1,2),(1,3)]
  change spinorIG 4 E _ = _
  have hvalid : isValidGraph 4 E := by
    simp [E, isValidGraph] <;> decide
  unfold spinorIG
  rw [equivalence 4 E hvalid]
  have hV : List.range 4 = [0,1,2,3] := rfl
  have h0 : neighbors E 0 = [2,3] := rfl
  have h1 : neighbors E 1 = [2,3] := rfl
  have h2 : neighbors E 2 = [0,1] := rfl
  have h3 : neighbors E 3 = [0,1] := rfl
  simp only [permIGHom, allLocalPerms, hV, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3,
    perms, insertEverywhere, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  simp only [E, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd, applyLocalPerm, h0, h1, h2, h3,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    lookupAssoc, Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, vec4,
    one_mul, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring


set_option maxHeartbeats 25000000 in
set_option maxRecDepth 10000 in
theorem complete_four_value (x0 x1 x2 x3 : Int) :
    spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
      144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3) := by
  let E : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  have hE : completeEdges 4 = E := rfl
  rw [hE]
  have hvalid : isValidGraph 4 E := hE ▸ complete_valid 4
  unfold spinorIG
  rw [equivalence 4 E hvalid]
  have hV : List.range 4 = [0,1,2,3] := rfl
  have h0 : neighbors E 0 = [1,2,3] := rfl
  have h1 : neighbors E 1 = [0,2,3] := rfl
  have h2 : neighbors E 2 = [0,1,3] := rfl
  have h3 : neighbors E 3 = [0,1,2] := rfl
  simp only [permIGHom, allLocalPerms, hV, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3,
    perms, insertEverywhere, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  simp (config := {maxSteps := 3000000}) only [E, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd, applyLocalPerm, h0, h1, h2, h3,
    List.getD_cons_zero, List.getD_cons_succ, List.zip_cons_cons, List.zip_nil_right,
    lookupAssoc, Nat.reduceBEq, Bool.false_eq_true, if_false, if_true, vec4,
    one_mul, mul_one, sub_self, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring

end GraphProof
end OMA

open OMA.GraphProof

theorem OMA.solution : type_of% @OMA.S_mo_382335.main := by
  refine ⟨?_, ?_, affine, linear, multidegree, ?_, ?_, complete_valid, complete_swap, ?_, ?_⟩
  · intro n E h x y
    exact ⟨equivalence n E h x y, equivalence n E h _ _⟩
  · intro n pre i j post h x y
    exact ⟨reversal n pre i j post h x y, reversal n pre i j post h _ _⟩
  · intro n E σ σInv h ha x y
    exact ⟨automorphism n E σ σInv h ha x y, automorphism n E σ σInv h ha (fun _ => 1) x⟩
  · intro n m E F hE hF x y
    exact ⟨union n m E F hE hF x y, union n m E F hE hF (fun _ => 1) x⟩
  · intro x0 x1 x2
    exact ⟨triangle_value x0 x1 x2, path_value x0 x1 x2⟩
  · intro x0 x1 x2 x3
    exact ⟨complete_four_value x0 x1 x2 x3, bipartite_value x0 x1 x2 x3⟩
