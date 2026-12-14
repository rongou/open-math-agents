import OMAStatements.S_mo_462618

namespace OMA.P_mo_462618

open OMA.S_mo_462618

/-! ## 1. General List, Permutation & Clique Enumeration Lemmas -/

private theorem list_nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih =>
    rw [List.cons_append]
    rw [List.nodup_cons] at h₁ ⊢
    refine ⟨?_, ih h₁.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    cases hmem with
    | inl h => exact h₁.1 h
    | inr h => exact hdisj a List.mem_cons_self h

private theorem list_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at hl
    refine ⟨?_, ih (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    have ha : a = y := hinj a List.mem_cons_self y (List.mem_cons_of_mem a hy) hfy.symm
    exact hl.1 (ha ▸ hy)

private theorem list_nodup_singleton {α : Type} (x : α) : ([x] : List α).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem list_nodup_of_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), ih h.2⟩

private theorem list_nodup_attach {α : Type} {l : List α} (hl : l.Nodup) : l.attach.Nodup := by
  apply list_nodup_of_map (fun i : {x // x ∈ l} => i.val)
  have h : l.attach.map (fun i : {x // x ∈ l} => id i.val) = l.map id := List.attach_map_val
  rw [List.map_id] at h
  exact h.symm ▸ hl

private theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases hp : p a with
    | false => exact ih hl.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      exact hl.1 (List.mem_filter.mp hmem).1

private theorem list_nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    apply list_nodup_append (hf a List.mem_cons_self)
    · exact ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro z hz hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨y, hy, hzy⟩ := hmem
      have hne : a ≠ y := fun h => hl.1 (h ▸ hy)
      exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hy) hne z hz hzy

private theorem list_nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ]
    apply list_nodup_append ih (list_nodup_singleton n)
    intro x hx hmem
    rw [List.mem_singleton] at hmem
    rw [List.mem_range] at hx
    omega

private theorem mem_cliquesFrom_iff {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat)
    (c : List (Fin N)) :
    c ∈ cliquesFrom I k ↔ IsClique I c ∧ ∀ x ∈ c, k ≤ x.val := by
  induction hlen : N - k generalizing k c with
  | zero =>
    have hge : ¬ (k < N) := by omega
    rw [cliquesFrom, dif_neg hge, List.mem_singleton]
    constructor
    · intro hc; subst hc; exact ⟨trivial, fun _ hx => nomatch hx⟩
    · rintro ⟨_, hbound⟩
      cases c with
      | nil => rfl
      | cons a _ =>
        have ha := hbound a List.mem_cons_self
        omega
  | succ d ih =>
    have hk : k < N := by omega
    rw [cliquesFrom, dif_pos hk]
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.all_eq_true]
    constructor
    · intro h
      cases h with
      | inl hrest =>
        have hr := (ih (k + 1) c (by omega)).mp hrest
        exact ⟨hr.1, fun x hx => Nat.le_of_succ_le (hr.2 x hx)⟩
      | inr hcons =>
        obtain ⟨cs, ⟨hcs_mem, hcs_I⟩, rfl⟩ := hcons
        have hr := (ih (k + 1) cs (by omega)).mp hcs_mem
        refine ⟨⟨fun b hb => ⟨hr.2 b hb, hcs_I b hb⟩, hr.1⟩, ?_⟩
        intro x hx
        cases hx with
        | head => exact Nat.le_refl k
        | tail _ hxt => exact Nat.le_of_succ_le (hr.2 x hxt)
    · rintro ⟨hclique, hbound⟩
      cases c with
      | nil =>
        left
        exact (ih (k + 1) [] (by omega)).mpr ⟨trivial, fun _ hx => nomatch hx⟩
      | cons a cs =>
        have ha : k ≤ a.val := hbound a List.mem_cons_self
        by_cases hak : a.val = k
        · right
          have ha_eq : a = ⟨k, hk⟩ := Fin.ext hak
          refine ⟨cs, ⟨?_, ?_⟩, by rw [ha_eq]⟩
          · exact (ih (k + 1) cs (by omega)).mpr ⟨hclique.2, fun b hb => by
              have hlt := (hclique.1 b hb).1
              omega⟩
          · intro b hb
            rw [← ha_eq]
            exact (hclique.1 b hb).2
        · left
          refine (ih (k + 1) (a :: cs) (by omega)).mpr ⟨hclique, ?_⟩
          intro x hx
          cases hx with
          | head => omega
          | tail _ hxt =>
            have hlt := (hclique.1 x hxt).1
            omega

private theorem cliquesFrom_nodup {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) :
    (cliquesFrom I k).Nodup := by
  induction hlen : N - k generalizing k with
  | zero =>
    have hge : ¬ (k < N) := by omega
    rw [cliquesFrom, dif_neg hge]
    exact list_nodup_singleton []
  | succ d ih =>
    have hk : k < N := by omega
    rw [cliquesFrom, dif_pos hk]
    have hrest : (cliquesFrom I (k + 1)).Nodup := ih (k + 1) (by omega)
    apply list_nodup_append hrest
    · apply list_nodup_map (fun x _ y _ hxy => List.cons.inj hxy |>.2)
      exact list_nodup_filter _ hrest
    · intro c hc hmem
      rw [List.mem_map] at hmem
      obtain ⟨cs, _, rfl⟩ := hmem
      have hge := ((mem_cliquesFrom_iff I (k + 1) (⟨k, hk⟩ :: cs)).mp hc).2 ⟨k, hk⟩ List.mem_cons_self
      dsimp only at hge
      omega

private theorem allCliques_nodup {N : Nat} (I : Fin N → Fin N → Bool) :
    (allCliques I).Nodup :=
  cliquesFrom_nodup I 0

private theorem mem_allCliques_iff {N : Nat} (I : Fin N → Fin N → Bool) (c : List (Fin N)) :
    c ∈ allCliques I ↔ IsClique I c := by
  rw [allCliques, mem_cliquesFrom_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Nat.zero_le _⟩⟩

private theorem cliquesOfSize_nodup {N : Nat} (I : Fin N → Fin N → Bool) (s : Nat) :
    (cliquesOfSize I s).Nodup :=
  list_nodup_filter _ (allCliques_nodup I)

private theorem mem_cliquesOfSize_iff {N : Nat} (I : Fin N → Fin N → Bool) (s : Nat)
    (c : List (Fin N)) :
    c ∈ cliquesOfSize I s ↔ IsClique I c ∧ c.length = s := by
  simp only [cliquesOfSize, List.mem_filter, mem_allCliques_iff, beq_iff_eq]

private theorem isBlockedBool_iff {N : Nat} (I : Fin N → Fin N → Bool) (C₁ C₂ : List (Fin N)) :
    isBlockedBool I C₁ C₂ = true ↔ IsBlocked I C₁ C₂ := by
  simp only [isBlockedBool, List.all_eq_true, List.any_eq_true, Bool.not_eq_true', IsBlocked]

/-! ## 2. Cartier–Foata Normal Form Algorithm & Bijection with `Trace I` -/

/-- Insert a letter into a strictly sorted list (maintaining strict order if not present). -/
private def insertSorted {N : Nat} (a : Fin N) : List (Fin N) → List (Fin N)
  | [] => [a]
  | x :: xs => if a.val < x.val then a :: x :: xs else x :: insertSorted a xs

private theorem mem_insertSorted {N : Nat} (a x : Fin N) (xs : List (Fin N)) :
    x ∈ insertSorted a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp only [insertSorted, List.mem_singleton, List.not_mem_nil, or_false]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases h : a.val < y.val
    · rw [if_pos h]
      simp only [List.mem_cons]
    · rw [if_neg h]
      simp only [List.mem_cons, ih]
      exact ⟨fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem length_insertSorted {N : Nat} (a : Fin N) (xs : List (Fin N)) :
    (insertSorted a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases h : a.val < y.val
    · rw [if_pos h]; rfl
    · rw [if_neg h, List.length_cons, ih, List.length_cons]

private theorem insertSorted_isClique {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {a : Fin N} {C : List (Fin N)} (hC : IsClique I C) (hcomm : ∀ b ∈ C, I a b = true) :
    IsClique I (insertSorted a C) := by
  induction C with
  | nil => simp only [insertSorted, IsClique]; exact ⟨(fun _ hx => nomatch hx), trivial⟩
  | cons x xs ih =>
    simp only [insertSorted]
    by_cases hlt : a.val < x.val
    · rw [if_pos hlt]
      refine ⟨?_, hC⟩
      intro b hb
      cases hb with
      | head => exact ⟨hlt, hcomm x List.mem_cons_self⟩
      | tail _ hbx =>
        exact ⟨Nat.lt_trans hlt (hC.1 b hbx).1, hcomm b (List.mem_cons_of_mem x hbx)⟩
    · rw [if_neg hlt]
      have hne : a.val ≠ x.val := by
        intro heq
        have hax : a = x := Fin.ext heq
        have h1 := hcomm x List.mem_cons_self
        rw [hax, hI.1 x] at h1
        exact Bool.noConfusion h1
      have hxlt : x.val < a.val := by omega
      refine ⟨?_, ih hC.2 (fun b hb => hcomm b (List.mem_cons_of_mem x hb))⟩
      intro b hb
      rw [mem_insertSorted] at hb
      cases hb with
      | inl hba =>
        subst hba
        exact ⟨hxlt, by rw [hI.2]; exact hcomm x List.mem_cons_self⟩
      | inr hbxs => exact hC.1 b hbxs

private theorem insertSorted_comm {N : Nat} {a b : Fin N} (hne : a ≠ b) (C : List (Fin N)) :
    insertSorted a (insertSorted b C) = insertSorted b (insertSorted a C) := by
  have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  induction C with
  | nil =>
    simp only [insertSorted]
    by_cases h : a.val < b.val
    · have h2 : ¬ (b.val < a.val) := by omega
      rw [if_pos h, if_neg h2]
    · have h2 : b.val < a.val := by omega
      rw [if_neg h, if_pos h2]
  | cons x xs ih =>
    simp only [insertSorted]
    by_cases hax : a.val < x.val <;> by_cases hbx : b.val < x.val
    · rw [if_pos hbx, if_pos hax]
      simp only [insertSorted]
      by_cases hab : a.val < b.val
      · have hba : ¬ (b.val < a.val) := by omega
        rw [if_pos hab, if_neg hba, if_pos hbx]
      · have hba : b.val < a.val := by omega
        rw [if_neg hab, if_pos hba, if_pos hax]
    · rw [if_neg hbx, if_pos hax]
      simp only [insertSorted, if_pos hax]
      have hba : ¬ (b.val < a.val) := by omega
      rw [if_neg hba, if_neg hbx]
    · rw [if_pos hbx, if_neg hax]
      simp only [insertSorted, if_pos hbx]
      have hab : ¬ (a.val < b.val) := by omega
      rw [if_neg hab, if_neg hax]
    · rw [if_neg hbx, if_neg hax]
      simp only [insertSorted, if_neg hax, if_neg hbx, ih]

private theorem trace_swap_right {N : Nat} {I : Fin N → Fin N → Bool}
    (u : List (Fin N)) (a : Fin N) (hcomm : ∀ x ∈ u, I x a = true) :
    Quot.mk (TraceStep I) (u ++ [a]) = Quot.mk (TraceStep I) (a :: u) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hxs : Quot.mk (TraceStep I) (xs ++ [a]) = Quot.mk (TraceStep I) (a :: xs) :=
      ih (fun y hy => hcomm y (List.mem_cons_of_mem x hy))
    have h1 : Quot.mk (TraceStep I) (x :: (xs ++ [a])) = Quot.mk (TraceStep I) (x :: a :: xs) := by
      have hlift : ∀ v₁ v₂ : List (Fin N),
          Quot.mk (TraceStep I) v₁ = Quot.mk (TraceStep I) v₂ →
          Quot.mk (TraceStep I) (x :: v₁) = Quot.mk (TraceStep I) (x :: v₂) := by
        intro v₁ v₂ hv
        let f : Trace I → Trace I :=
          Quot.lift (fun v => Quot.mk (TraceStep I) (x :: v)) (by
            intro w₁ w₂ hw
            cases hw with
            | swap p q c d hcd =>
              exact Quot.sound (TraceStep.swap (x :: p) q c d hcd))
        exact congrArg f hv
      exact hlift _ _ hxs
    calc Quot.mk (TraceStep I) ((x :: xs) ++ [a])
        = Quot.mk (TraceStep I) (x :: (xs ++ [a])) := rfl
      _ = Quot.mk (TraceStep I) (x :: a :: xs) := h1
      _ = Quot.mk (TraceStep I) (a :: x :: xs) :=
          Quot.sound (TraceStep.swap [] xs x a (hcomm x List.mem_cons_self))

private theorem trace_append_congr {N : Nat} {I : Fin N → Fin N → Bool}
    {u₁ u₂ v₁ v₂ : List (Fin N)}
    (hu : Quot.mk (TraceStep I) u₁ = Quot.mk (TraceStep I) u₂)
    (hv : Quot.mk (TraceStep I) v₁ = Quot.mk (TraceStep I) v₂) :
    Quot.mk (TraceStep I) (u₁ ++ v₁) = Quot.mk (TraceStep I) (u₂ ++ v₂) := by
  have h1 : Quot.mk (TraceStep I) (u₁ ++ v₁) = Quot.mk (TraceStep I) (u₂ ++ v₁) := by
    let f : Trace I → Trace I :=
      Quot.lift (fun u => Quot.mk (TraceStep I) (u ++ v₁)) (by
        intro a b hab
        cases hab with
        | swap p q c d hcd =>
          have h := TraceStep.swap p (q ++ v₁) c d hcd
          simp only [List.append_assoc, List.cons_append] at h ⊢
          exact Quot.sound h)
    exact congrArg f hu
  have h2 : Quot.mk (TraceStep I) (u₂ ++ v₁) = Quot.mk (TraceStep I) (u₂ ++ v₂) := by
    let g : Trace I → Trace I :=
      Quot.lift (fun v => Quot.mk (TraceStep I) (u₂ ++ v)) (by
        intro a b hab
        cases hab with
        | swap p q c d hcd =>
          have h := TraceStep.swap (u₂ ++ p) q c d hcd
          simp only [List.append_assoc] at h ⊢
          exact Quot.sound h)
    exact congrArg g hv
  exact h1.trans h2

private theorem trace_insertSorted {N : Nat} {I : Fin N → Fin N → Bool}
    (a : Fin N) (C : List (Fin N)) (hcomm : ∀ x ∈ C, I x a = true) :
    Quot.mk (TraceStep I) (insertSorted a C) = Quot.mk (TraceStep I) (C ++ [a]) := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertSorted]
    by_cases hlt : a.val < x.val
    · rw [if_pos hlt]
      exact (trace_swap_right (x :: xs) a hcomm).symm
    · rw [if_neg hlt]
      have hxs := ih (fun y hy => hcomm y (List.mem_cons_of_mem x hy))
      exact trace_append_congr (u₁ := [x]) (u₂ := [x]) rfl hxs

/-- Helper for right-appending a letter `a` to a Foata normal form:
returns `(true, ws')` if `a` was blocked and placed inside `ws'`, or `(false, ws)` if `a`
commuted with every letter in `ws`. -/
private def foataSnocAux {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N) :
    List (List (Fin N)) → Bool × List (List (Fin N))
  | [] => (false, [])
  | C :: rest =>
    let r := foataSnocAux I a rest
    if r.1 then
      (true, C :: r.2)
    else if C.all (fun x => I x a) then
      (false, C :: rest)
    else
      match rest with
      | [] => (true, [C, [a]])
      | D :: rest₂ => (true, C :: insertSorted a D :: rest₂)

/-- Right-append a single letter `a` to a Foata normal form. -/
private def foataSnoc {N : Nat} (I : Fin N → Fin N → Bool)
    (ws : List (List (Fin N))) (a : Fin N) : List (List (Fin N)) :=
  let r := foataSnocAux I a ws
  if r.1 then r.2
  else
    match ws with
    | [] => [[a]]
    | C :: rest => insertSorted a C :: rest

/-- Compute the Cartier–Foata normal form of any word `w : List (Fin N)`. -/
private def toFoataList {N : Nat} (I : Fin N → Fin N → Bool) (w : List (Fin N)) :
    List (List (Fin N)) :=
  w.foldl (foataSnoc I) []

private theorem foataSnocAux_false_iff {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N)
    (ws : List (List (Fin N))) :
    (foataSnocAux I a ws).1 = false ↔ ∀ C ∈ ws, ∀ x ∈ C, I x a = true := by
  induction ws with
  | nil =>
    simp only [foataSnocAux, List.not_mem_nil, false_implies, implies_true]
  | cons C rest ih =>
    simp only [foataSnocAux]
    cases hr : (foataSnocAux I a rest).1 with
    | true =>
      simp only [↓reduceIte, Bool.true_eq_false, false_iff]
      intro hall
      have hfalse := ih.mpr (fun D hD => hall D (List.mem_cons_of_mem C hD))
      rw [hfalse] at hr
      exact Bool.noConfusion hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrest := ih.mp hr
      cases hC : C.all (fun x => I x a) with
      | true =>
        simp only [↓reduceIte, true_iff]
        rw [List.all_eq_true] at hC
        intro D hD
        cases hD with
        | head => exact hC
        | tail _ hD' => exact hrest D hD'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfalse_out : (match rest with | [] => (true, [C, [a]]) | D :: rest₂ => (true, C :: insertSorted a D :: rest₂)).1 = true := by
          cases rest <;> rfl
        rw [hfalse_out]
        simp only [Bool.true_eq_false, false_iff]
        intro hall
        have hCt : C.all (fun x => I x a) = true := List.all_eq_true.mpr (hall C List.mem_cons_self)
        rw [hCt] at hC
        exact Bool.noConfusion hC

private theorem foataSnocAux_true_props {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (a : Fin N) (ws : List (List (Fin N))) (hws : IsFoataWord I ws)
    (htrue : (foataSnocAux I a ws).1 = true) :
    IsFoataWord I (foataSnocAux I a ws).2 ∧
    (foataSnocAux I a ws).2.flatten.length = ws.flatten.length + 1 ∧
    Quot.mk (TraceStep I) (foataSnocAux I a ws).2.flatten = Quot.mk (TraceStep I) (ws.flatten ++ [a]) ∧
    (∀ C₀ rest₀, ws = C₀ :: rest₀ → ∃ rest', (foataSnocAux I a ws).2 = C₀ :: rest') := by
  induction ws with
  | nil =>
    simp only [foataSnocAux] at htrue
    exact Bool.noConfusion htrue
  | cons C rest ih =>
    simp only [foataSnocAux] at htrue ⊢
    cases hr : (foataSnocAux I a rest).1 with
    | true =>
      rw [hr] at htrue
      simp only [↓reduceIte]
      have hrest_fw : IsFoataWord I rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hws.2.2.2
      obtain ⟨hfw', hlen', htr', hhead'⟩ := ih hrest_fw hr
      refine ⟨?_, ?_, ?_, fun C₀ rest₀ heq => ?_⟩
      · cases rest with
        | nil =>
          simp only [foataSnocAux] at hr
          exact Bool.noConfusion hr
        | cons D rest₂ =>
          obtain ⟨rest'', hrest''⟩ := hhead' D rest₂ rfl
          rw [hrest''] at hfw' ⊢
          exact ⟨hws.1, hws.2.1, hws.2.2.1, hfw'⟩
      · simp only [List.flatten_cons, List.length_append, hlen', Nat.add_assoc]
      · simp only [List.flatten_cons, List.append_assoc]
        exact trace_append_congr rfl htr'
      · cases heq
        exact ⟨(foataSnocAux I a rest).2, rfl⟩
    | false =>
      rw [hr] at htrue
      simp only [Bool.false_eq_true, ↓reduceIte] at htrue ⊢
      have hrest_comm := (foataSnocAux_false_iff I a rest).mp hr
      cases hC : C.all (fun x => I x a) with
      | true =>
        rw [hC] at htrue
        simp only [↓reduceIte] at htrue
        exact Bool.noConfusion htrue
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hC_blocks_a : ∃ x ∈ C, I x a = false := by
          by_cases hex : ∃ x ∈ C, I x a = false
          · exact hex
          · exfalso
            have hall : C.all (fun x => I x a) = true := by
              rw [List.all_eq_true]
              intro x hx
              cases hix : I x a with
              | true => rfl
              | false => exact False.elim (hex ⟨x, hx, hix⟩)
            rw [hall] at hC
            exact Bool.noConfusion hC
        cases rest with
        | nil =>
          refine ⟨?_, ?_, ?_, fun C₀ rest₀ heq => by cases heq; exact ⟨[[a]], rfl⟩⟩
          · simp only [IsFoataWord, IsClique]
            refine ⟨hws.1, hws.2, ?_, ⟨List.cons_ne_nil a [], ⟨(fun _ hx => nomatch hx), trivial⟩⟩⟩
            intro b hb
            rw [List.mem_singleton] at hb
            subst hb
            exact hC_blocks_a
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
              List.length_singleton]
          · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        | cons D rest₂ =>
          have hD_comm : ∀ x ∈ D, I x a = true := hrest_comm D List.mem_cons_self
          have hDa_comm : ∀ x ∈ D, I a x = true := fun x hx => by rw [hI.2]; exact hD_comm x hx
          have hD_clq : IsClique I D := by
            cases rest₂ with
            | nil => exact hws.2.2.2.2
            | cons _ _ => exact hws.2.2.2.2.1
          have hDa_clq : IsClique I (insertSorted a D) := insertSorted_isClique hI hD_clq hDa_comm
          have hDa_ne : insertSorted a D ≠ [] := by
            intro hnil
            have hlen := length_insertSorted a D
            rw [hnil, List.length_nil] at hlen
            omega
          have hC_bl : IsBlocked I C (insertSorted a D) := by
            intro b hb
            rw [mem_insertSorted] at hb
            cases hb with
            | inl hba => subst hba; exact hC_blocks_a
            | inr hbD => exact hws.2.2.1 b hbD
          refine ⟨?_, ?_, ?_, fun C₀ rest₀ heq => by cases heq; exact ⟨insertSorted a D :: rest₂, rfl⟩⟩
          · refine ⟨hws.1, hws.2.1, hC_bl, ?_⟩
            cases rest₂ with
            | nil => exact ⟨hDa_ne, hDa_clq⟩
            | cons E rest₃ =>
              refine ⟨hDa_ne, hDa_clq, ?_, hws.2.2.2.2.2.2⟩
              intro b hb
              obtain ⟨x, hxD, hxb⟩ := hws.2.2.2.2.2.1 b hb
              exact ⟨x, (mem_insertSorted a x D).mpr (Or.inr hxD), hxb⟩
          · simp only [List.flatten_cons, List.length_append, length_insertSorted]
            omega
          · simp only [List.flatten_cons, List.append_assoc]
            apply trace_append_congr rfl
            have hswap_rest2 : Quot.mk (TraceStep I) (rest₂.flatten ++ [a]) =
                Quot.mk (TraceStep I) (a :: rest₂.flatten) := by
              apply trace_swap_right
              intro x hx
              rw [List.mem_flatten] at hx
              obtain ⟨E, hE, hxE⟩ := hx
              exact hrest_comm E (List.mem_cons_of_mem D hE) x hxE
            calc Quot.mk (TraceStep I) (insertSorted a D ++ rest₂.flatten)
                = Quot.mk (TraceStep I) ((D ++ [a]) ++ rest₂.flatten) :=
                    trace_append_congr (trace_insertSorted a D hD_comm) rfl
              _ = Quot.mk (TraceStep I) (D ++ (a :: rest₂.flatten)) := by
                    simp only [List.append_assoc, List.singleton_append]
              _ = Quot.mk (TraceStep I) (D ++ (rest₂.flatten ++ [a])) :=
                    trace_append_congr rfl hswap_rest2.symm

private theorem foataSnoc_props {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (ws : List (List (Fin N))) (a : Fin N) (hws : IsFoataWord I ws) :
    IsFoataWord I (foataSnoc I ws a) ∧
    (foataSnoc I ws a).flatten.length = ws.flatten.length + 1 ∧
    Quot.mk (TraceStep I) (foataSnoc I ws a).flatten = Quot.mk (TraceStep I) (ws.flatten ++ [a]) := by
  simp only [foataSnoc]
  cases hr : (foataSnocAux I a ws).1 with
  | true =>
    simp only [↓reduceIte]
    have h := foataSnocAux_true_props hI a ws hws hr
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hall := (foataSnocAux_false_iff I a ws).mp hr
    cases ws with
    | nil =>
      simp only [IsFoataWord, IsClique]
      exact ⟨⟨List.cons_ne_nil a [], ⟨(fun _ hx => nomatch hx), trivial⟩⟩, rfl, rfl⟩
    | cons C rest =>
      have hC_comm : ∀ x ∈ C, I x a = true := hall C List.mem_cons_self
      have hCa_comm : ∀ x ∈ C, I a x = true := fun x hx => by rw [hI.2]; exact hC_comm x hx
      have hC_clq : IsClique I C := by
        cases rest with
        | nil => exact hws.2
        | cons _ _ => exact hws.2.1
      have hCa_clq : IsClique I (insertSorted a C) := insertSorted_isClique hI hC_clq hCa_comm
      have hCa_ne : insertSorted a C ≠ [] := by
        intro hnil
        have hlen := length_insertSorted a C
        rw [hnil, List.length_nil] at hlen
        omega
      refine ⟨?_, ?_, ?_⟩
      · cases rest with
        | nil => exact ⟨hCa_ne, hCa_clq⟩
        | cons D rest₂ =>
          refine ⟨hCa_ne, hCa_clq, ?_, hws.2.2.2⟩
          intro b hb
          obtain ⟨x, hxC, hxb⟩ := hws.2.2.1 b hb
          exact ⟨x, (mem_insertSorted a x C).mpr (Or.inr hxC), hxb⟩
      · simp only [List.flatten_cons, List.length_append, length_insertSorted]
        omega
      · simp only [List.flatten_cons, List.append_assoc]
        have hswap_rest : Quot.mk (TraceStep I) (rest.flatten ++ [a]) =
            Quot.mk (TraceStep I) (a :: rest.flatten) := by
          apply trace_swap_right
          intro x hx
          rw [List.mem_flatten] at hx
          obtain ⟨E, hE, hxE⟩ := hx
          exact hall E (List.mem_cons_of_mem C hE) x hxE
        calc Quot.mk (TraceStep I) (insertSorted a C ++ rest.flatten)
            = Quot.mk (TraceStep I) ((C ++ [a]) ++ rest.flatten) :=
                trace_append_congr (trace_insertSorted a C hC_comm) rfl
          _ = Quot.mk (TraceStep I) (C ++ (a :: rest.flatten)) := by
                simp only [List.append_assoc, List.singleton_append]
          _ = Quot.mk (TraceStep I) (C ++ (rest.flatten ++ [a])) :=
                trace_append_congr rfl hswap_rest.symm

private theorem list_all_insertSorted {N : Nat} {I : Fin N → Fin N → Bool}
    {a b : Fin N} (hab : I a b = true) (C : List (Fin N)) :
    (insertSorted a C).all (fun x => I x b) = C.all (fun x => I x b) := by
  cases h : C.all (fun x => I x b) with
  | true =>
    rw [List.all_eq_true] at h ⊢
    intro x hx
    rw [mem_insertSorted] at hx
    cases hx with
    | inl hxa => subst hxa; exact hab
    | inr hxC => exact h x hxC
  | false =>
    cases h2 : (insertSorted a C).all (fun x => I x b) with
    | false => rfl
    | true =>
      rw [List.all_eq_true] at h2
      have h1 : C.all (fun x => I x b) = true := by
        rw [List.all_eq_true]
        intro x hx
        exact h2 x ((mem_insertSorted a x C).mpr (Or.inr hx))
      rw [h1] at h
      exact Bool.noConfusion h

private theorem foataSnocAux_mem_letters {N : Nat} (I : Fin N → Fin N → Bool) (a : Fin N)
    (ws : List (List (Fin N))) (ht : (foataSnocAux I a ws).1 = true) :
    ∀ E ∈ (foataSnocAux I a ws).2, ∀ x ∈ E, x = a ∨ ∃ F ∈ ws, x ∈ F := by
  induction ws with
  | nil => simp only [foataSnocAux] at ht; exact Bool.noConfusion ht
  | cons F r ihr =>
    simp only [foataSnocAux] at ht ⊢
    cases hra : (foataSnocAux I a r).1 with
    | true =>
      simp only [↓reduceIte]
      intro E hE x hx
      cases hE with
      | head => exact Or.inr ⟨F, List.mem_cons_self, hx⟩
      | tail _ hEr =>
        cases ihr hra E hEr x hx with
        | inl hxa => exact Or.inl hxa
        | inr h => obtain ⟨G, hG, hxG⟩ := h; exact Or.inr ⟨G, List.mem_cons_of_mem F hG, hxG⟩
    | false =>
      rw [hra] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      cases hFa : F.all (fun x => I x a) with
      | true => rw [hFa] at ht; simp only [↓reduceIte] at ht; exact Bool.noConfusion ht
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases r with
        | nil =>
          intro E hE x hx
          cases hE with
          | head => exact Or.inr ⟨F, List.mem_cons_self, hx⟩
          | tail _ hE2 =>
            cases hE2 with
            | head =>
              cases hx with
              | head => exact Or.inl rfl
              | tail _ hx' => exact nomatch hx'
            | tail _ hE3 => exact nomatch hE3
        | cons G r2 =>
          intro E hE x hx
          cases hE with
          | head => exact Or.inr ⟨F, List.mem_cons_self, hx⟩
          | tail _ hE2 =>
            cases hE2 with
            | head =>
              rw [mem_insertSorted] at hx
              cases hx with
              | inl hxa => exact Or.inl hxa
              | inr hxG => exact Or.inr ⟨G, List.mem_cons_of_mem F List.mem_cons_self, hxG⟩
            | tail _ hE3 => exact Or.inr ⟨E, List.mem_cons_of_mem F (List.mem_cons_of_mem G hE3), hx⟩

private theorem foataSnocAux_comm {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {a b : Fin N} (hab : I a b = true) (ws : List (List (Fin N))) :
    foataSnoc I (foataSnoc I ws a) b = foataSnoc I (foataSnoc I ws b) a := by
  have hba : I b a = true := by rw [hI.2]; exact hab
  have hne : a ≠ b := by
    intro heq; subst heq; rw [hI.1] at hab; exact Bool.noConfusion hab
  -- Simultaneous structural induction on `ws` tracking `foataSnocAux` for both `a` and `b`
  have haux : ∀ ws : List (List (Fin N)),
      ((foataSnocAux I a ws).1 = true → (foataSnocAux I b ws).1 = true →
        (foataSnocAux I b (foataSnocAux I a ws).2).1 = true ∧
        (foataSnocAux I a (foataSnocAux I b ws).2).1 = true ∧
        (foataSnocAux I b (foataSnocAux I a ws).2).2 =
          (foataSnocAux I a (foataSnocAux I b ws).2).2) ∧
      ((foataSnocAux I a ws).1 = true → (foataSnocAux I b ws).1 = false →
        (foataSnocAux I b (foataSnocAux I a ws).2).1 = false) ∧
      ((foataSnocAux I a ws).1 = false → (foataSnocAux I b ws).1 = true →
        (foataSnocAux I a (foataSnocAux I b ws).2).1 = false) := by
    intro ws
    induction ws with
    | nil =>
      refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
    | cons C rest ih =>
      refine ⟨?_, ?_, ?_⟩
      · -- Both `a` and `b` blocked in `C :: rest`
        intro hat hbt
        simp only [foataSnocAux] at hat hbt ⊢
        cases hra : (foataSnocAux I a rest).1 <;> cases hrb : (foataSnocAux I b rest).1
        · -- Neither blocked in `rest`: both blocked at `C`!
          rw [hra] at hat; rw [hrb] at hbt
          simp only [Bool.false_eq_true, ↓reduceIte] at hat hbt ⊢
          cases hCa : C.all (fun x => I x a) with
          | true => rw [hCa] at hat; simp only [↓reduceIte] at hat; exact Bool.noConfusion hat
          | false =>
            cases hCb : C.all (fun x => I x b) with
            | true => rw [hCb] at hbt; simp only [↓reduceIte] at hbt; exact Bool.noConfusion hbt
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases rest with
              | nil =>
                simp only [foataSnocAux, List.all_cons, List.all_nil, Bool.and_true, hab, hba,
                  Bool.false_eq_true, ↓reduceIte, hCa, hCb, true_and]
                congr 1; congr 1
                have h1 : insertSorted b [a] = insertSorted b (insertSorted a []) := rfl
                have h2 : insertSorted a [b] = insertSorted a (insertSorted b []) := rfl
                rw [h1, h2, insertSorted_comm hne.symm]
              | cons D rest₂ =>
                have hbr_all := (foataSnocAux_false_iff I b (D :: rest₂)).mp hrb
                have har_all := (foataSnocAux_false_iff I a (D :: rest₂)).mp hra
                have hbr' : (foataSnocAux I b (insertSorted a D :: rest₂)).1 = false := by
                  rw [foataSnocAux_false_iff]; intro F hF; cases hF with
                  | head => intro x hx; rw [mem_insertSorted] at hx; cases hx with
                    | inl h => subst h; exact hab | inr h => exact hbr_all D List.mem_cons_self x h
                  | tail _ h => exact hbr_all F (List.mem_cons_of_mem D h)
                have har' : (foataSnocAux I a (insertSorted b D :: rest₂)).1 = false := by
                  rw [foataSnocAux_false_iff]; intro F hF; cases hF with
                  | head => intro x hx; rw [mem_insertSorted] at hx; cases hx with
                    | inl h => subst h; exact hba | inr h => exact har_all D List.mem_cons_self x h
                  | tail _ h => exact har_all F (List.mem_cons_of_mem D h)
                rw [foataSnocAux, foataSnocAux, hbr', har']
                simp only [Bool.false_eq_true, ↓reduceIte, hCa, hCb, true_and]
                rw [insertSorted_comm hne.symm]
        · -- `a` blocked at `C`, `b` blocked in `rest`
          rw [hra] at hat; rw [hrb] at hbt
          simp only [Bool.false_eq_true, ↓reduceIte] at hat ⊢
          cases hCa : C.all (fun x => I x a) with
          | true => rw [hCa] at hat; simp only [↓reduceIte] at hat; exact Bool.noConfusion hat
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have har_after_b : (foataSnocAux I a (foataSnocAux I b rest).2).1 = false :=
              ih.2.2 hra hrb
            cases rest with
            | nil => simp only [foataSnocAux] at hrb; exact Bool.noConfusion hrb
            | cons D rest₂ =>
              -- Show `(foataSnocAux I b (insertSorted a D :: rest₂))` has `.1 = true` and same `.2`
              have hstep : (foataSnocAux I b (insertSorted a D :: rest₂)).1 = true ∧
                  (foataSnocAux I b (insertSorted a D :: rest₂)).2 =
                    match (foataSnocAux I b (D :: rest₂)).2 with
                    | [] => []
                    | E :: rest₃ => insertSorted a E :: rest₃ := by
                simp only [foataSnocAux] at hrb ⊢
                cases hrb2 : (foataSnocAux I b rest₂).1 with
                | true =>
                  simp only [↓reduceIte, true_and]
                | false =>
                  rw [hrb2] at hrb
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrb ⊢
                  rw [list_all_insertSorted hab D]
                  cases hDb : D.all (fun x => I x b) with
                  | true => rw [hDb] at hrb; simp only [↓reduceIte] at hrb; exact Bool.noConfusion hrb
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases rest₂ <;> exact ⟨rfl, rfl⟩
              have hhead_b : ∃ E rest₃, (foataSnocAux I b (D :: rest₂)).2 = E :: rest₃ := by
                simp only [foataSnocAux] at hrb ⊢
                cases hrb2 : (foataSnocAux I b rest₂).1 with
                | true => exact ⟨D, (foataSnocAux I b rest₂).2, rfl⟩
                | false =>
                  rw [hrb2] at hrb; simp only [Bool.false_eq_true, ↓reduceIte] at hrb ⊢
                  cases hDb : D.all (fun x => I x b) with
                  | true => rw [hDb] at hrb; simp only [↓reduceIte] at hrb; exact Bool.noConfusion hrb
                  | false => cases rest₂ with
                    | nil => exact ⟨D, [[b]], rfl⟩
                    | cons F rest₃ => exact ⟨D, insertSorted b F :: rest₃, rfl⟩
              obtain ⟨E, rest₃, hE⟩ := hhead_b
              rw [hE] at hstep har_after_b
              rw [foataSnocAux, hstep.1, hstep.2, hE, foataSnocAux, har_after_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hCa, true_and]
        · -- `a` blocked in `rest`, `b` blocked at `C` (symmetric to above)
          rw [hra] at hat; rw [hrb] at hbt
          simp only [Bool.false_eq_true, ↓reduceIte] at hbt ⊢
          cases hCb : C.all (fun x => I x b) with
          | true => rw [hCb] at hbt; simp only [↓reduceIte] at hbt; exact Bool.noConfusion hbt
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hbr_after_a : (foataSnocAux I b (foataSnocAux I a rest).2).1 = false :=
              ih.2.1 hra hrb
            cases rest with
            | nil => simp only [foataSnocAux] at hra; exact Bool.noConfusion hra
            | cons D rest₂ =>
              have hstep : (foataSnocAux I a (insertSorted b D :: rest₂)).1 = true ∧
                  (foataSnocAux I a (insertSorted b D :: rest₂)).2 =
                    match (foataSnocAux I a (D :: rest₂)).2 with
                    | [] => []
                    | E :: rest₃ => insertSorted b E :: rest₃ := by
                simp only [foataSnocAux] at hra ⊢
                cases hra2 : (foataSnocAux I a rest₂).1 with
                | true => simp only [↓reduceIte, true_and]
                | false =>
                  rw [hra2] at hra
                  simp only [Bool.false_eq_true, ↓reduceIte] at hra ⊢
                  rw [list_all_insertSorted hba D]
                  cases hDa : D.all (fun x => I x a) with
                  | true => rw [hDa] at hra; simp only [↓reduceIte] at hra; exact Bool.noConfusion hra
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases rest₂ <;> exact ⟨rfl, rfl⟩
              have hhead_a : ∃ E rest₃, (foataSnocAux I a (D :: rest₂)).2 = E :: rest₃ := by
                simp only [foataSnocAux] at hra ⊢
                cases hra2 : (foataSnocAux I a rest₂).1 with
                | true => exact ⟨D, (foataSnocAux I a rest₂).2, rfl⟩
                | false =>
                  rw [hra2] at hra; simp only [Bool.false_eq_true, ↓reduceIte] at hra ⊢
                  cases hDa : D.all (fun x => I x a) with
                  | true => rw [hDa] at hra; simp only [↓reduceIte] at hra; exact Bool.noConfusion hra
                  | false => cases rest₂ with
                    | nil => exact ⟨D, [[a]], rfl⟩
                    | cons F rest₃ => exact ⟨D, insertSorted a F :: rest₃, rfl⟩
              obtain ⟨E, rest₃, hE⟩ := hhead_a
              rw [hE] at hstep hbr_after_a
              rw [foataSnocAux, hstep.1, hstep.2, hE, foataSnocAux, hbr_after_a]
              simp only [Bool.false_eq_true, ↓reduceIte, hCb, true_and]
        · -- Both blocked in `rest`: direct IH!
          simp only [↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih.1 hra hrb
          simp only [foataSnocAux, h1, h2, ↓reduceIte, true_and]
          exact congrArg (C :: ·) h3
      · -- `a` blocked in `C :: rest`, `b` not blocked in `C :: rest`
        intro hat hbf
        have hball := (foataSnocAux_false_iff I b (C :: rest)).mp hbf
        rw [foataSnocAux_false_iff]
        intro D hD x hx
        cases foataSnocAux_mem_letters I a (C :: rest) hat D hD x hx with
        | inl hxa => subst hxa; exact hab
        | inr hF => obtain ⟨F, hF, hxF⟩ := hF; exact hball F hF x hxF
      · -- `a` not blocked in `C :: rest`, `b` blocked in `C :: rest`
        intro haf hbt
        have haall := (foataSnocAux_false_iff I a (C :: rest)).mp haf
        rw [foataSnocAux_false_iff]
        intro D hD x hx
        cases foataSnocAux_mem_letters I b (C :: rest) hbt D hD x hx with
        | inl hxb => subst hxb; exact hba
        | inr hF => obtain ⟨F, hF, hxF⟩ := hF; exact haall F hF x hxF
  -- Now finish `foataSnoc` from `haux`!
  simp only [foataSnoc]
  by_cases ha : (foataSnocAux I a ws).1 = true <;> by_cases hb : (foataSnocAux I b ws).1 = true
  · -- Both blocked
    obtain ⟨h1, h2, h3⟩ := (haux ws).1 ha hb
    simp only [if_pos ha, if_pos hb, if_pos h1, if_pos h2, h3]
  · -- `a` blocked, `b` not blocked
    have hbf : (foataSnocAux I b ws).1 = false := Bool.eq_false_iff.mpr hb
    have hbf_after := (haux ws).2.1 ha hbf
    simp only [if_pos ha, if_neg hb]
    cases ws with
    | nil => simp only [foataSnocAux] at ha; exact Bool.noConfusion ha
    | cons C rest =>
      have hstep : (foataSnocAux I a (insertSorted b C :: rest)).1 = true ∧
          (foataSnocAux I a (insertSorted b C :: rest)).2 =
            match (foataSnocAux I a (C :: rest)).2 with
            | [] => []
            | E :: rest' => insertSorted b E :: rest' := by
        simp only [foataSnocAux] at ha ⊢
        cases hra : (foataSnocAux I a rest).1 with
        | true => simp only [↓reduceIte, true_and]
        | false =>
          rw [hra] at ha; simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
          rw [list_all_insertSorted hba C]
          cases hCa : C.all (fun x => I x a) with
          | true => rw [hCa] at ha; simp only [↓reduceIte] at ha; exact Bool.noConfusion ha
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases rest <;> exact ⟨rfl, rfl⟩
      have hhead : ∃ E rest', (foataSnocAux I a (C :: rest)).2 = E :: rest' := by
        simp only [foataSnocAux] at ha ⊢
        cases hra : (foataSnocAux I a rest).1 with
        | true => exact ⟨C, (foataSnocAux I a rest).2, rfl⟩
        | false =>
          rw [hra] at ha; simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
          cases hCa : C.all (fun x => I x a) with
          | true => rw [hCa] at ha; simp only [↓reduceIte] at ha; exact Bool.noConfusion ha
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases rest with
            | nil => exact ⟨C, [[a]], rfl⟩
            | cons D rest₂ => exact ⟨C, insertSorted a D :: rest₂, rfl⟩
      obtain ⟨E, rest', hE⟩ := hhead
      rw [hbf_after, hstep.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep.2, hE]
  · -- `a` not blocked, `b` blocked
    have haf : (foataSnocAux I a ws).1 = false := Bool.eq_false_iff.mpr ha
    have haf_after := (haux ws).2.2 haf hb
    simp only [if_neg ha, if_pos hb]
    cases ws with
    | nil => simp only [foataSnocAux] at hb; exact Bool.noConfusion hb
    | cons C rest =>
      have hstep : (foataSnocAux I b (insertSorted a C :: rest)).1 = true ∧
          (foataSnocAux I b (insertSorted a C :: rest)).2 =
            match (foataSnocAux I b (C :: rest)).2 with
            | [] => []
            | E :: rest' => insertSorted a E :: rest' := by
        simp only [foataSnocAux] at hb ⊢
        cases hrb : (foataSnocAux I b rest).1 with
        | true => simp only [↓reduceIte, true_and]
        | false =>
          rw [hrb] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
          rw [list_all_insertSorted hab C]
          cases hCb : C.all (fun x => I x b) with
          | true => rw [hCb] at hb; simp only [↓reduceIte] at hb; exact Bool.noConfusion hb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases rest <;> exact ⟨rfl, rfl⟩
      have hhead : ∃ E rest', (foataSnocAux I b (C :: rest)).2 = E :: rest' := by
        simp only [foataSnocAux] at hb ⊢
        cases hrb : (foataSnocAux I b rest).1 with
        | true => exact ⟨C, (foataSnocAux I b rest).2, rfl⟩
        | false =>
          rw [hrb] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
          cases hCb : C.all (fun x => I x b) with
          | true => rw [hCb] at hb; simp only [↓reduceIte] at hb; exact Bool.noConfusion hb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases rest with
            | nil => exact ⟨C, [[b]], rfl⟩
            | cons D rest₂ => exact ⟨C, insertSorted b D :: rest₂, rfl⟩
      obtain ⟨E, rest', hE⟩ := hhead
      rw [haf_after, hstep.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep.2, hE]
  · -- Neither blocked in `ws`
    have haf : (foataSnocAux I a ws).1 = false := Bool.eq_false_iff.mpr ha
    have hbf : (foataSnocAux I b ws).1 = false := Bool.eq_false_iff.mpr hb
    have ha_all := (foataSnocAux_false_iff I a ws).mp haf
    have hb_all := (foataSnocAux_false_iff I b ws).mp hbf
    simp only [if_neg ha, if_neg hb]
    cases ws with
    | nil =>
      simp only [foataSnocAux, List.all_cons, List.all_nil, Bool.and_true, hab, hba,
        Bool.false_eq_true, ↓reduceIte]
      have h1 : insertSorted b [a] = insertSorted b (insertSorted a []) := rfl
      have h2 : insertSorted a [b] = insertSorted a (insertSorted b []) := rfl
      rw [h1, h2, insertSorted_comm hne.symm]
    | cons C rest =>
      have hba' : (foataSnocAux I b (insertSorted a C :: rest)).1 = false := by
        rw [foataSnocAux_false_iff]; intro F hF; cases hF with
        | head => intro x hx; rw [mem_insertSorted] at hx; cases hx with
          | inl h => subst h; exact hab | inr h => exact hb_all C List.mem_cons_self x h
        | tail _ h => exact hb_all F (List.mem_cons_of_mem C h)
      have hab' : (foataSnocAux I a (insertSorted b C :: rest)).1 = false := by
        rw [foataSnocAux_false_iff]; intro F hF; cases hF with
        | head => intro x hx; rw [mem_insertSorted] at hx; cases hx with
          | inl h => subst h; exact hba | inr h => exact ha_all C List.mem_cons_self x h
        | tail _ h => exact ha_all F (List.mem_cons_of_mem C h)
      rw [hba', hab']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [insertSorted_comm hne.symm]

private theorem toFoataList_respects_step {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {u v : List (Fin N)} (h : TraceStep I u v) :
    toFoataList I u = toFoataList I v := by
  cases h with
  | swap p q a b hab =>
    simp only [toFoataList, List.foldl_append, List.foldl_cons]
    rw [foataSnocAux_comm hI hab]

private def toFoata {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I) :
    Trace I → List (List (Fin N)) :=
  Quot.lift (toFoataList I) (fun _ _ h => toFoataList_respects_step hI h)

private theorem toFoataList_props {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (w : List (Fin N)) :
    IsFoataWord I (toFoataList I w) ∧
    (toFoataList I w).flatten.length = w.length ∧
    Quot.mk (TraceStep I) (toFoataList I w).flatten = Quot.mk (TraceStep I) w := by
  have hgen : ∀ (ws : List (List (Fin N))) (u : List (Fin N)),
      IsFoataWord I ws →
      IsFoataWord I (u.foldl (foataSnoc I) ws) ∧
      (u.foldl (foataSnoc I) ws).flatten.length = ws.flatten.length + u.length ∧
      Quot.mk (TraceStep I) (u.foldl (foataSnoc I) ws).flatten =
        Quot.mk (TraceStep I) (ws.flatten ++ u) := by
    intro ws u
    induction u generalizing ws with
    | nil =>
      intro hws
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, List.append_nil]
      exact ⟨hws, trivial, trivial⟩
    | cons a u ih =>
      intro hws
      simp only [List.foldl_cons]
      obtain ⟨hfw1, hlen1, htr1⟩ := foataSnoc_props hI ws a hws
      obtain ⟨hfw2, hlen2, htr2⟩ := ih (foataSnoc I ws a) hfw1
      refine ⟨hfw2, ?_, ?_⟩
      · rw [hlen2, hlen1, List.length_cons]; omega
      · rw [htr2]
        calc Quot.mk (TraceStep I) ((foataSnoc I ws a).flatten ++ u)
            = Quot.mk (TraceStep I) ((ws.flatten ++ [a]) ++ u) := trace_append_congr htr1 rfl
          _ = Quot.mk (TraceStep I) (ws.flatten ++ a :: u) := by
                simp only [List.append_assoc, List.singleton_append]
  have h0 := hgen [] w trivial
  simp only [List.flatten_nil, List.length_nil, Nat.zero_add, List.nil_append] at h0
  exact h0

private theorem foataSnoc_append_blocked {N : Nat} {I : Fin N → Fin N → Bool}
    (ws : List (List (Fin N))) (C : List (Fin N)) (a : Fin N)
    (hbl : ∃ x ∈ C, I x a = false) :
    foataSnoc I (ws ++ [C]) a = ws ++ [C, [a]] := by
  have haux : ∀ ws : List (List (Fin N)),
      foataSnocAux I a (ws ++ [C]) = (true, ws ++ [C, [a]]) := by
    intro ws
    induction ws with
    | nil =>
      simp only [List.nil_append, foataSnocAux, Bool.false_eq_true, ↓reduceIte]
      have hCf : C.all (fun x => I x a) = false := by
        cases h : C.all (fun x => I x a) with
        | false => rfl
        | true =>
          obtain ⟨x, hx, hxa⟩ := hbl
          have ht := List.all_eq_true.mp h x hx
          rw [hxa] at ht; exact Bool.noConfusion ht
      rw [hCf]; rfl
    | cons D rest ih =>
      simp only [List.cons_append, foataSnocAux, ih, ↓reduceIte]
  unfold foataSnoc
  rw [haux ws]
  rfl

private theorem foataSnoc_append_last {N : Nat} {I : Fin N → Fin N → Bool}
    (ws : List (List (Fin N))) (C D : List (Fin N)) (a : Fin N)
    (hbl : ∃ x ∈ C, I x a = false) (hcomm : ∀ x ∈ D, I x a = true) :
    foataSnoc I (ws ++ [C, D]) a = ws ++ [C, insertSorted a D] := by
  have haux : ∀ ws : List (List (Fin N)),
      foataSnocAux I a (ws ++ [C, D]) = (true, ws ++ [C, insertSorted a D]) := by
    intro ws
    induction ws with
    | nil =>
      simp only [List.nil_append, foataSnocAux, Bool.false_eq_true, ↓reduceIte]
      have hDt : D.all (fun x => I x a) = true := List.all_eq_true.mpr hcomm
      have hCf : C.all (fun x => I x a) = false := by
        cases h : C.all (fun x => I x a) with
        | false => rfl
        | true =>
          obtain ⟨x, hx, hxa⟩ := hbl
          have ht := List.all_eq_true.mp h x hx
          rw [hxa] at ht; exact Bool.noConfusion ht
      simp only [hDt, hCf, ↓reduceIte, Bool.false_eq_true]
    | cons E rest ih =>
      simp only [List.cons_append, foataSnocAux, ih, ↓reduceIte]
  unfold foataSnoc
  rw [haux ws]
  rfl

private theorem insertSorted_append_sorted {N : Nat} (xs : List (Fin N)) (a : Fin N)
    (h : ∀ x ∈ xs, x.val < a.val) :
    insertSorted a xs = xs ++ [a] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.val < a.val := h x List.mem_cons_self
    have hnot : ¬ (a.val < x.val) := by omega
    simp only [insertSorted, if_neg hnot, List.cons_append]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_foataSnoc_clique_nil {N : Nat} {I : Fin N → Fin N → Bool} (_hI : IsIndep I)
    (C : List (Fin N)) (hCne : C ≠ []) (hC : IsClique I C) :
    C.foldl (foataSnoc I) [] = [C] := by
  have hgen : ∀ (pre suf : List (Fin N)),
      pre ≠ [] →
      (∀ x ∈ pre, ∀ y ∈ suf, x.val < y.val ∧ I x y = true) →
      IsClique I suf →
      suf.foldl (foataSnoc I) [pre] = [pre ++ suf] := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _ _ _; simp only [List.foldl_nil, List.append_nil]
    | cons a suf ih =>
      intro hpre hps hsuf
      simp only [List.foldl_cons]
      have hcomm : ∀ x ∈ pre, I x a = true := fun x hx => (hps x hx a List.mem_cons_self).2
      have hlt : ∀ x ∈ pre, x.val < a.val := fun x hx => (hps x hx a List.mem_cons_self).1
      have hsnoc : foataSnoc I [pre] a = [pre ++ [a]] := by
        unfold foataSnoc
        have hpt : pre.all (fun x => I x a) = true := List.all_eq_true.mpr hcomm
        simp only [foataSnocAux, hpt, Bool.false_eq_true, ↓reduceIte]
        rw [insertSorted_append_sorted pre a hlt]
      rw [hsnoc]
      have hne' : pre ++ [a] ≠ [] := by intro h; cases pre <;> simp at h
      have hps' : ∀ x ∈ pre ++ [a], ∀ y ∈ suf, x.val < y.val ∧ I x y = true := by
        intro x hx y hy
        rw [List.mem_append, List.mem_singleton] at hx
        cases hx with
        | inl hxp => exact hps x hxp y (List.mem_cons_of_mem a hy)
        | inr hxa => subst hxa; exact hsuf.1 y hy
      rw [ih (pre ++ [a]) hne' hps' hsuf.2, List.append_assoc, List.singleton_append]
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons a cs =>
    simp only [List.foldl_cons]
    have hfirst : foataSnoc I [] a = [[a]] := rfl
    rw [hfirst]
    exact hgen [a] cs (List.cons_ne_nil a [])
      (fun x hx y hy => by rw [List.mem_singleton] at hx; subst hx; exact hC.1 y hy) hC.2

private theorem foldl_foataSnoc_clique_blocked {N : Nat} {I : Fin N → Fin N → Bool}
    (ws : List (List (Fin N))) (B C : List (Fin N))
    (hCne : C ≠ []) (hC : IsClique I C) (hbl : IsBlocked I B C) :
    C.foldl (foataSnoc I) (ws ++ [B]) = ws ++ [B, C] := by
  have hgen : ∀ (pre suf : List (Fin N)),
      (∀ x ∈ pre, ∀ y ∈ suf, x.val < y.val ∧ I x y = true) →
      IsClique I suf →
      IsBlocked I B suf →
      suf.foldl (foataSnoc I) (ws ++ [B, pre]) = ws ++ [B, pre ++ suf] := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _ _ _; simp only [List.foldl_nil, List.append_nil]
    | cons a suf ih =>
      intro hps hsuf hbls
      simp only [List.foldl_cons]
      have hcomm : ∀ x ∈ pre, I x a = true := fun x hx => (hps x hx a List.mem_cons_self).2
      have hlt : ∀ x ∈ pre, x.val < a.val := fun x hx => (hps x hx a List.mem_cons_self).1
      rw [foataSnoc_append_last ws B pre a (hbls a List.mem_cons_self) hcomm,
          insertSorted_append_sorted pre a hlt]
      have hps' : ∀ x ∈ pre ++ [a], ∀ y ∈ suf, x.val < y.val ∧ I x y = true := by
        intro x hx y hy
        rw [List.mem_append, List.mem_singleton] at hx
        cases hx with
        | inl hxp => exact hps x hxp y (List.mem_cons_of_mem a hy)
        | inr hxa => subst hxa; exact hsuf.1 y hy
      rw [ih (pre ++ [a]) hps' hsuf.2 (fun y hy => hbls y (List.mem_cons_of_mem a hy)),
          List.append_assoc, List.singleton_append]
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons a cs =>
    simp only [List.foldl_cons]
    rw [foataSnoc_append_blocked ws B a (hbl a List.mem_cons_self)]
    exact hgen [a] cs
      (fun x hx y hy => by rw [List.mem_singleton] at hx; subst hx; exact hC.1 y hy)
      hC.2 (fun y hy => hbl y (List.mem_cons_of_mem a hy))

private theorem toFoataList_flatten_eq {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (ws : List (List (Fin N))) (hws : IsFoataWord I ws) :
    toFoataList I ws.flatten = ws := by
  have hgen : ∀ (acc rest : List (List (Fin N))) (B : List (Fin N)),
      IsFoataWord I (B :: rest) →
      rest.flatten.foldl (foataSnoc I) (acc ++ [B]) = acc ++ (B :: rest) := by
    intro acc rest
    induction rest generalizing acc with
    | nil => intro B _; simp only [List.flatten_nil, List.foldl_nil]
    | cons C rest₂ ih =>
      intro B hfw
      have hCne : C ≠ [] := by cases rest₂ with | nil => exact hfw.2.2.2.1 | cons _ _ => exact hfw.2.2.2.1
      have hCclq : IsClique I C := by cases rest₂ with | nil => exact hfw.2.2.2.2 | cons _ _ => exact hfw.2.2.2.2.1
      have hbl : IsBlocked I B C := hfw.2.2.1
      simp only [List.flatten_cons, List.foldl_append]
      rw [foldl_foataSnoc_clique_blocked acc B C hCne hCclq hbl]
      have hreassoc : acc ++ [B, C] = (acc ++ [B]) ++ [C] := by simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hreassoc, ih (acc ++ [B]) C hfw.2.2.2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  cases ws with
  | nil => rfl
  | cons B rest =>
    unfold toFoataList
    simp only [List.flatten_cons, List.foldl_append]
    have hBne : B ≠ [] := by cases rest with | nil => exact hws.1 | cons _ _ => exact hws.1
    have hBclq : IsClique I B := by cases rest with | nil => exact hws.2 | cons _ _ => exact hws.2.1
    rw [foldl_foataSnoc_clique_nil hI B hBne hBclq]
    have h := hgen [] rest B hws
    simp only [List.nil_append] at h
    exact h

private theorem foataWordsAux_props {N : Nat} (I : Fin N → Fin N → Bool) (k : Nat) :
    ∀ prev : List (Fin N),
      (foataWordsAux I prev k).Nodup ∧
      ∀ ws : List (List (Fin N)),
        ws ∈ foataWordsAux I prev k ↔
          IsFoataWord I ws ∧ ws.flatten.length = k ∧
          (prev ≠ [] → ∀ C rest, ws = C :: rest → IsBlocked I prev C) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro prev
    cases k with
    | zero =>
      simp only [foataWordsAux, List.mem_singleton]
      refine ⟨list_nodup_singleton [], fun ws => ?_⟩
      constructor
      · intro h; subst h
        exact ⟨trivial, rfl, fun _ _ _ heq => nomatch heq⟩
      · rintro ⟨hfw, hlen, _⟩
        cases ws with
        | nil => rfl
        | cons C rest =>
          have hCne : C ≠ [] := by cases rest with | nil => exact hfw.1 | cons _ _ => exact hfw.1
          simp only [List.flatten_cons, List.length_append] at hlen
          cases C with
          | nil => exact False.elim (hCne rfl)
          | cons _ _ => simp only [List.length_cons] at hlen; omega
    | succ k =>
      simp only [foataWordsAux]
      have hnodup : ((List.range (k + 1)).flatMap (fun j =>
          let s := j + 1
          let cands := (cliquesOfSize I s).filter (fun C => prev.isEmpty || isBlockedBool I prev C)
          cands.flatMap (fun C => (foataWordsAux I C (k - j)).map (C :: ·)))).Nodup := by
        apply list_nodup_flatMap (list_nodup_range (k + 1))
        · intro j hj
          have hjlt : j < k + 1 := List.mem_range.mp hj
          apply list_nodup_flatMap (list_nodup_filter _ (cliquesOfSize_nodup I (j + 1)))
          · intro C _
            apply list_nodup_map (fun x _ y _ hxy => List.cons.inj hxy |>.2)
            exact (ih (k - j) (by omega) C).1
          · intro C₁ _ C₂ _ hne ws h1 h2
            rw [List.mem_map] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1
            obtain ⟨_, _, heq⟩ := h2
            exact hne (List.cons.inj heq).1.symm
        · intro j₁ _ j₂ _ hne ws h1 h2
          rw [List.mem_flatMap] at h1 h2
          obtain ⟨C₁, hC₁, hw1⟩ := h1
          obtain ⟨C₂, hC₂, hw2⟩ := h2
          rw [List.mem_map] at hw1 hw2
          obtain ⟨_, _, rfl⟩ := hw1
          obtain ⟨_, _, heq⟩ := hw2
          have hCeq : C₂ = C₁ := (List.cons.inj heq).1
          subst hCeq
          have hl1 := ((mem_cliquesOfSize_iff I (j₁ + 1) C₂).mp (List.mem_filter.mp hC₁).1).2
          have hl2 := ((mem_cliquesOfSize_iff I (j₂ + 1) C₂).mp (List.mem_filter.mp hC₂).1).2
          omega
      refine ⟨hnodup, fun ws => ?_⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_filter, mem_cliquesOfSize_iff,
        List.mem_map, Bool.or_eq_true, List.isEmpty_iff, isBlockedBool_iff]
      constructor
      · rintro ⟨j, hjlt, C, ⟨⟨hCclq, hClen⟩, hbl⟩, rest, hrest_mem, rfl⟩
        have hrest := (ih (k - j) (by omega) C).2 rest |>.mp hrest_mem
        have hCne : C ≠ [] := by intro h; rw [h, List.length_nil] at hClen; omega
        refine ⟨?_, ?_, ?_⟩
        · cases rest with
          | nil => exact ⟨hCne, hCclq⟩
          | cons D rest₂ =>
            exact ⟨hCne, hCclq, hrest.2.2 hCne D rest₂ rfl, hrest.1⟩
        · simp only [List.flatten_cons, List.length_append, hClen, hrest.2.1]; omega
        · intro hprev C' rest' heq
          cases heq
          cases hbl with
          | inl hemp => exact False.elim (hprev hemp)
          | inr hb => exact hb
      · rintro ⟨hfw, hlen, hprev_bl⟩
        cases ws with
        | nil => simp only [List.flatten_nil, List.length_nil] at hlen; omega
        | cons C rest =>
          have hCne : C ≠ [] := by cases rest with | nil => exact hfw.1 | cons _ _ => exact hfw.1
          have hCclq : IsClique I C := by cases rest with | nil => exact hfw.2 | cons _ _ => exact hfw.2.1
          have hClen_pos : 0 < C.length := by cases C with | nil => exact False.elim (hCne rfl) | cons _ _ => simp
          simp only [List.flatten_cons, List.length_append] at hlen
          refine ⟨C.length - 1, by omega, C, ⟨⟨hCclq, by omega⟩, ?_⟩, rest, ?_, rfl⟩
          · cases prev with
            | nil => exact Or.inl rfl
            | cons p ps => exact Or.inr (hprev_bl (List.cons_ne_nil p ps) C rest rfl)
          · apply (ih (k - (C.length - 1)) (by omega) C).2 rest |>.mpr
            refine ⟨?_, by omega, ?_⟩
            · cases rest with | nil => trivial | cons _ _ => exact hfw.2.2.2
            · intro _ D rest₂ heq
              subst heq
              exact hfw.2.2.1

private theorem part1_bijection {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) (k : Nat) :
    (foataWordsOfLen I k).Nodup ∧
    (∀ ws : List (List (Fin N)),
      ws ∈ foataWordsOfLen I k ↔ IsFoataWord I ws ∧ ws.flatten.length = k) ∧
    (∀ t : Trace I, traceLen t = k →
      ∃ ws ∈ foataWordsOfLen I k, Quot.mk (TraceStep I) ws.flatten = t) ∧
    (∀ ws₁ ∈ foataWordsOfLen I k, ∀ ws₂ ∈ foataWordsOfLen I k,
      Quot.mk (TraceStep I) ws₁.flatten = Quot.mk (TraceStep I) ws₂.flatten → ws₁ = ws₂) := by
  have haux := foataWordsAux_props I k []
  have hmem : ∀ ws, ws ∈ foataWordsOfLen I k ↔ IsFoataWord I ws ∧ ws.flatten.length = k := by
    intro ws
    rw [foataWordsOfLen, haux.2]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hne => False.elim (hne rfl)⟩⟩
  refine ⟨haux.1, hmem, ?_, ?_⟩
  · intro t hw
    induction t using Quot.ind with
    | _ w =>
      have hprops := toFoataList_props hI w
      exact ⟨toFoataList I w, (hmem _).mpr ⟨hprops.1, hprops.2.1.trans hw⟩, hprops.2.2⟩
  · intro ws₁ h1 ws₂ h2 heq
    have h1' := (hmem ws₁).mp h1
    have h2' := (hmem ws₂).mp h2
    have htf := congrArg (toFoata hI) heq
    change toFoataList I ws₁.flatten = toFoataList I ws₂.flatten at htf
    rw [toFoataList_flatten_eq hI ws₁ h1'.1, toFoataList_flatten_eq hI ws₂ h2'.1] at htf
    exact htf

/-! ## 3. Exact Cartier–Foata Generating Function Identity `μ_I(t) · F_I(t) = 1` -/

/-- Erase the first occurrence of `a` in a word `w` (for constructive left-cancellation). -/
private def eraseFirst {N : Nat} (a : Fin N) : List (Fin N) → List (Fin N)
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

private theorem eraseFirst_respects_step {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (a : Fin N) {u v : List (Fin N)} (h : TraceStep I u v) :
    Quot.mk (TraceStep I) (eraseFirst a u) = Quot.mk (TraceStep I) (eraseFirst a v) := by
  cases h with
  | swap p q x y hxy =>
    have hne : x ≠ y := by intro heq; subst heq; rw [hI.1] at hxy; exact Bool.noConfusion hxy
    induction p with
    | nil =>
      simp only [List.nil_append, eraseFirst]
      by_cases hxa : x = a
      · subst hxa
        have hya : y ≠ x := hne.symm
        simp only [↓reduceIte, if_neg hya]
      · by_cases hya : y = a
        · subst hya
          simp only [↓reduceIte, if_neg hxa]
        · simp only [if_neg hxa, if_neg hya]
          exact Quot.sound (TraceStep.swap [] (eraseFirst a q) x y hxy)
    | cons z p ih =>
      simp only [List.cons_append, eraseFirst]
      by_cases hza : z = a
      · rw [if_pos hza, if_pos hza]
        exact Quot.sound (TraceStep.swap p q x y hxy)
      · rw [if_neg hza, if_neg hza]
        exact trace_append_congr (u₁ := [z]) (u₂ := [z]) rfl ih

private theorem trace_left_cancel {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    (a : Fin N) {u v : List (Fin N)}
    (h : Quot.mk (TraceStep I) (a :: u) = Quot.mk (TraceStep I) (a :: v)) :
    Quot.mk (TraceStep I) u = Quot.mk (TraceStep I) v := by
  let f : Trace I → Trace I :=
    Quot.lift (fun w => Quot.mk (TraceStep I) (eraseFirst a w))
      (fun _ _ hs => eraseFirst_respects_step hI a hs)
  have hf := congrArg f h
  change Quot.mk (TraceStep I) (eraseFirst a (a :: u)) =
      Quot.mk (TraceStep I) (eraseFirst a (a :: v)) at hf
  simp only [eraseFirst, ↓reduceIte] at hf
  exact hf

private theorem clique_comm_all {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {C : List (Fin N)} (hC : IsClique I C) {a b : Fin N} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) :
    I a b = true := by
  induction C with
  | nil => exact nomatch ha
  | cons x xs ih =>
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hb' => exact (hC.1 b hb').2
    | tail _ ha' =>
      cases hb with
      | head => rw [hI.2]; exact (hC.1 a ha').2
      | tail _ hb' => exact ih hC.2 ha' hb'

private theorem clique_erase_isClique {N : Nat} {I : Fin N → Fin N → Bool}
    {C : List (Fin N)} (hC : IsClique I C) (a : Fin N) :
    IsClique I (eraseFirst a C) := by
  induction C with
  | nil => trivial
  | cons x xs ih =>
    simp only [eraseFirst]
    by_cases hxa : x = a
    · rw [if_pos hxa]; exact hC.2
    · rw [if_neg hxa]
      refine ⟨fun b hb => hC.1 b ?_, ih hC.2⟩
      have hmem : ∀ (ys : List (Fin N)), b ∈ eraseFirst a ys → b ∈ ys := by
        intro ys
        induction ys with
        | nil => intro h; exact nomatch h
        | cons y ys' ihy =>
          simp only [eraseFirst]
          by_cases hya : y = a
          · rw [if_pos hya]; intro h; exact List.mem_cons_of_mem y h
          · rw [if_neg hya]; intro h; cases h with
            | head => exact List.mem_cons_self
            | tail _ h' => exact List.mem_cons_of_mem y (ihy h')
      exact hmem xs hb

private theorem mem_eraseFirst_of_clique {N : Nat} {I : Fin N → Fin N → Bool}
    {C : List (Fin N)} (hC : IsClique I C) {a x : Fin N} :
    x ∈ eraseFirst a C ↔ x ∈ C ∧ x ≠ a := by
  induction C with
  | nil => simp only [eraseFirst, List.not_mem_nil, false_and]
  | cons y ys ih =>
    simp only [eraseFirst]
    by_cases hya : y = a
    · subst hya
      rw [if_pos rfl]
      constructor
      · intro hx
        have hlt := (hC.1 x hx).1
        exact ⟨List.mem_cons_of_mem y hx, fun h => by subst h; omega⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ h' => exact h'
    · rw [if_neg hya, List.mem_cons, List.mem_cons, ih hC.2]
      constructor
      · intro h
        cases h with
        | inl hxy => subst hxy; exact ⟨Or.inl rfl, hya⟩
        | inr h' => exact ⟨Or.inr h'.1, h'.2⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | inl hxy => exact Or.inl hxy
        | inr h' => exact Or.inr ⟨h', hne⟩

private theorem length_eraseFirst_of_mem {N : Nat} {a : Fin N} {xs : List (Fin N)} (h : a ∈ xs) :
    (eraseFirst a xs).length + 1 = xs.length := by
  induction xs with
  | nil => exact nomatch h
  | cons x xs ih =>
    simp only [eraseFirst]
    by_cases hxa : x = a
    · rw [if_pos hxa, List.length_cons]
    · rw [if_neg hxa, List.length_cons, List.length_cons]
      cases h with
      | head => exact False.elim (hxa rfl)
      | tail _ h' => rw [ih h']

private theorem insertSorted_eraseFirst {N : Nat} {I : Fin N → Fin N → Bool}
    {C : List (Fin N)} (hC : IsClique I C) {a : Fin N} (ha : a ∈ C) :
    insertSorted a (eraseFirst a C) = C := by
  induction C with
  | nil => exact nomatch ha
  | cons x xs ih =>
    simp only [eraseFirst]
    by_cases hxa : x = a
    · subst hxa
      rw [if_pos rfl]
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hlt : x.val < y.val := (hC.1 y List.mem_cons_self).1
        simp only [insertSorted, if_pos hlt]
    · rw [if_neg hxa]
      cases ha with
      | head => exact False.elim (hxa rfl)
      | tail _ ha' =>
        have hlt : x.val < a.val := (hC.1 a ha').1
        have hnot : ¬ (a.val < x.val) := by omega
        simp only [insertSorted, if_neg hnot, ih hC.2 ha']

private theorem eraseFirst_insertSorted {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {C : List (Fin N)} (hC : IsClique I C) {a : Fin N} (hcomm : ∀ b ∈ C, I a b = true) :
    eraseFirst a (insertSorted a C) = C := by
  induction C with
  | nil => simp only [insertSorted, eraseFirst, ↓reduceIte]
  | cons x xs ih =>
    have hne : x ≠ a := by
      intro heq; subst heq; have h1 := hcomm x List.mem_cons_self; rw [hI.1] at h1; exact Bool.noConfusion h1
    simp only [insertSorted]
    by_cases hlt : a.val < x.val
    · rw [if_pos hlt, eraseFirst, if_pos rfl]
    · rw [if_neg hlt, eraseFirst, if_neg hne, ih hC.2 (fun b hb => hcomm b (List.mem_cons_of_mem x hb))]

private theorem trace_clique_pull_front {N : Nat} {I : Fin N → Fin N → Bool} (_hI : IsIndep I)
    {C : List (Fin N)} (hC : IsClique I C) {a : Fin N} (ha : a ∈ C) :
    Quot.mk (TraceStep I) C = Quot.mk (TraceStep I) (a :: eraseFirst a C) := by
  induction C with
  | nil => exact nomatch ha
  | cons x xs ih =>
    simp only [eraseFirst]
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl]
    · rw [if_neg hxa]
      cases ha with
      | head => exact False.elim (hxa rfl)
      | tail _ ha' =>
        have hstep := ih hC.2 ha'
        have h1 : Quot.mk (TraceStep I) (x :: xs) = Quot.mk (TraceStep I) (x :: a :: eraseFirst a xs) :=
          trace_append_congr (u₁ := [x]) (u₂ := [x]) rfl hstep
        exact h1.trans (Quot.sound (TraceStep.swap [] (eraseFirst a xs) x a (hC.1 a ha').2))

private theorem firstBlock_subset_of_foataSnoc {N : Nat} (I : Fin N → Fin N → Bool)
    (ws : List (List (Fin N))) (a : Fin N) :
    ∀ x ∈ ws.headD [], x ∈ (foataSnoc I ws a).headD [] := by
  cases ws with
  | nil => intro x hx; exact nomatch hx
  | cons C rest =>
    simp only [foataSnoc, List.headD_cons]
    cases hr : (foataSnocAux I a (C :: rest)).1 with
    | true =>
      simp only [↓reduceIte]
      simp only [foataSnocAux] at hr ⊢
      cases hrr : (foataSnocAux I a rest).1 with
      | true => simp only [↓reduceIte, List.headD_cons]; exact fun x hx => hx
      | false =>
        rw [hrr] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
        cases hC : C.all (fun x => I x a) with
        | true => rw [hC] at hr; simp only [↓reduceIte] at hr; exact Bool.noConfusion hr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases rest <;> simp only [List.headD_cons] <;> exact fun x hx => hx
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      intro x hx
      exact (mem_insertSorted a x C).mpr (Or.inr hx)

private theorem clique_subset_firstBlock {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {C : List (Fin N)} (hC : IsClique I C) (w : List (Fin N)) :
    ∀ x ∈ C, x ∈ (toFoataList I (C ++ w)).headD [] := by
  cases C with
  | nil => intro _ hx; exact nomatch hx
  | cons c cs =>
    unfold toFoataList
    rw [List.foldl_append, foldl_foataSnoc_clique_nil hI (c :: cs) (List.cons_ne_nil c cs) hC]
    have hmono : ∀ (u : List (Fin N)) (ws : List (List (Fin N))),
        ∀ x ∈ ws.headD [], x ∈ (u.foldl (foataSnoc I) ws).headD [] := by
      intro u
      induction u with
      | nil => intro ws x hx; exact hx
      | cons a u ih =>
        intro ws x hx
        simp only [List.foldl_cons]
        exact ih (foataSnoc I ws a) x (firstBlock_subset_of_foataSnoc I ws a x hx)
    exact hmono w [c :: cs]

private theorem mem_firstBlock_implies_pullable {N : Nat} {I : Fin N → Fin N → Bool} (hI : IsIndep I)
    {w : List (Fin N)} {a : Fin N} (ha : a ∈ (toFoataList I w).headD []) :
    a ∈ w ∧ Quot.mk (TraceStep I) w = Quot.mk (TraceStep I) (a :: eraseFirst a w) := by
  have hprops := toFoataList_props hI w
  cases hf : toFoataList I w with
  | nil => rw [hf] at ha; exact nomatch ha
  | cons M rest =>
    rw [hf, List.headD_cons] at ha
    have hMclq : IsClique I M := by
      rw [hf] at hprops
      cases rest with | nil => exact hprops.1.2 | cons _ _ => exact hprops.1.2.1
    have htr : Quot.mk (TraceStep I) w = Quot.mk (TraceStep I) (M ++ rest.flatten) := by
      have h := hprops.2.2
      rw [hf, List.flatten_cons] at h
      exact h.symm
    have hpull : Quot.mk (TraceStep I) w = Quot.mk (TraceStep I) (a :: (eraseFirst a M ++ rest.flatten)) := by
      rw [htr]
      have hm := trace_clique_pull_front hI hMclq ha
      exact trace_append_congr hm rfl
    -- Membership is invariant under `TraceStep`
    have hmem_inv : ∀ u v : List (Fin N),
        Quot.mk (TraceStep I) u = Quot.mk (TraceStep I) v → (a ∈ u ↔ a ∈ v) := by
      intro u v huv
      let p : Trace I → Prop := Quot.lift (fun l => a ∈ l) (by
        intro l₁ l₂ hs
        cases hs with
        | swap p q x y _ =>
          apply propext
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (h | rfl | rfl | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (h | rfl | rfl | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr h)))
      exact iff_of_eq (congrArg p huv)
    have haw : a ∈ w := (hmem_inv w _ hpull).mpr List.mem_cons_self
    have herase : Quot.mk (TraceStep I) (eraseFirst a w) =
        Quot.mk (TraceStep I) (eraseFirst a (a :: (eraseFirst a M ++ rest.flatten))) := by
      let f : Trace I → Trace I :=
        Quot.lift (fun l => Quot.mk (TraceStep I) (eraseFirst a l))
          (fun _ _ hs => eraseFirst_respects_step hI a hs)
      exact congrArg f hpull
    simp only [eraseFirst, ↓reduceIte] at herase
    refine ⟨haw, ?_⟩
    rw [hpull]
    exact trace_append_congr (u₁ := [a]) (u₂ := [a]) rfl herase.symm

private theorem listSumInt_append (xs ys : List Int) :
    (xs ++ ys).foldr (· + ·) 0 = xs.foldr (· + ·) 0 + ys.foldr (· + ·) 0 := by
  induction xs with
  | nil => simp only [List.nil_append, List.foldr_nil, Int.zero_add]
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, Int.add_assoc]

private theorem listSumInt_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.foldr (· + ·) 0 = ys.foldr (· + ·) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem list_nodup_perm_of_bij {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (f : α → α) (hmem : ∀ x ∈ L, f x ∈ L) (hinv : ∀ x ∈ L, f (f x) = x) :
    (L.map f).Perm L := by
  have hnd_map : (L.map f).Nodup := by
    apply list_nodup_map _ hnd
    intro x hx y hy hxy
    calc x = f (f x) := (hinv x hx).symm
      _ = f (f y) := congrArg f hxy
      _ = y := hinv y hy
  exact (List.perm_ext_iff_of_nodup hnd_map hnd).mpr (fun y => by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hmem x hx
    · intro hy; exact ⟨f y, hmem y hy, hinv y hy⟩)

private theorem sumSigned_eq_zero_of_involution {α : Type} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (f : α → α) (sgn : α → Int)
    (hmem : ∀ x ∈ L, f x ∈ L)
    (hinv : ∀ x ∈ L, f (f x) = x)
    (hneg : ∀ x ∈ L, sgn (f x) = -sgn x) :
    (L.map sgn).foldr (· + ·) 0 = 0 := by
  have hperm : (L.map f).Perm L := list_nodup_perm_of_bij hnd f hmem hinv
  have hsum_eq : ((L.map f).map sgn).foldr (· + ·) 0 = (L.map sgn).foldr (· + ·) 0 :=
    listSumInt_perm (hperm.map sgn)
  have hadd : ∀ xs : List α, (∀ x ∈ xs, sgn (f x) = -sgn x) →
      (xs.map sgn).foldr (· + ·) 0 + ((xs.map f).map sgn).foldr (· + ·) 0 = 0 := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      have h1 : sgn x + (xs.map sgn).foldr (· + ·) 0 +
          (sgn (f x) + ((xs.map f).map sgn).foldr (· + ·) 0) =
          (sgn x + sgn (f x)) +
          ((xs.map sgn).foldr (· + ·) 0 + ((xs.map f).map sgn).foldr (· + ·) 0) := by omega
      rw [h1, hx, hxs]; omega
  have h2 := hadd L hneg
  rw [hsum_eq] at h2
  omega

private theorem list_foldr_add_const (n : Nat) (v : Int) {α : Type} (xs : List α)
    (h : xs.length = n) :
    (xs.map (fun _ => v)).foldr (· + ·) 0 = (n : Int) * v := by
  subst h
  induction xs with
  | nil => simp only [List.map_nil, List.foldr_nil, List.length_nil, Int.ofNat_zero, Int.zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, List.length_cons]
    have hsucc : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul, Int.add_comm]

private theorem list_foldr_flatMap {α : Type} (xs : List α) (f : α → List Int) :
    (xs.flatMap f).foldr (· + ·) 0 = (xs.map (fun x => (f x).foldr (· + ·) 0)).foldr (· + ·) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, listSumInt_append, ih]

private theorem finSumInt_eq_foldr_range (n : Nat) (f : Nat → Int) :
    finSumInt n f = ((List.range n).map f).foldr (· + ·) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, listSumInt_append, List.map_singleton]
    simp only [finSumInt, List.foldr_cons, List.foldr_nil, Int.add_zero, ih]

private theorem part1_generating_fn {N : Nat} (I : Fin N → Fin N → Bool) (hI : IsIndep I) :
    fpsMulInt (cliquePoly I) (fun k => (foataCount I k : Int)) = fpsOneInt := by
  funext n
  cases n with
  | zero =>
    simp only [fpsMulInt, finSumInt, Int.zero_add, Nat.sub_self, fpsOneInt, ↓reduceIte]
    have hcl0 : cliquePoly I 0 = 1 := by
      unfold cliquePoly
      have hfil : (allCliques I).filter (fun c => c.length == 0) = [[]] := by
        have hnd := list_nodup_filter (fun c : List (Fin N) => c.length == 0) (allCliques_nodup I)
        have hmem : ∀ c, c ∈ (allCliques I).filter (fun c => c.length == 0) ↔ c = [] := by
          intro c
          simp only [List.mem_filter, mem_allCliques_iff, beq_iff_eq, List.length_eq_zero_iff]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨trivial, rfl⟩⟩
        have hperm := (List.perm_ext_iff_of_nodup hnd (list_nodup_singleton [])).mpr (fun c => by
          rw [hmem, List.mem_singleton])
        exact List.perm_singleton.mp hperm
      rw [hfil]; rfl
    have hfc0 : foataCount I 0 = 1 := by
      simp only [foataCount, foataWordsOfLen, foataWordsAux, List.length_singleton]
    rw [hcl0, hfc0]; rfl
  | succ m =>
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [fpsOneInt, if_neg hne0]
    let n := m + 1
    let pairs : List (List (Fin N) × List (List (Fin N))) :=
      (List.range (n + 1)).flatMap (fun j =>
        (cliquesOfSize I j).flatMap (fun C =>
          (foataWordsOfLen I (n - j)).map (fun ws => (C, ws))))
    let sgn : List (Fin N) × List (List (Fin N)) → Int :=
      fun p => if p.1.length % 2 = 0 then 1 else -1
    have hsum_eq : fpsMulInt (cliquePoly I) (fun k => (foataCount I k : Int)) n =
        (pairs.map sgn).foldr (· + ·) 0 := by
      unfold fpsMulInt
      rw [finSumInt_eq_foldr_range]
      simp only [pairs, List.map_flatMap, list_foldr_flatMap]
      congr 1
      apply List.map_congr_left
      intro j _
      have hinner : (cliquesOfSize I j).map (fun C =>
            ((foataWordsOfLen I (n - j)).map (fun ws => sgn (C, ws))).foldr (· + ·) 0) =
          (cliquesOfSize I j).map (fun _ =>
            (foataCount I (n - j) : Int) * (if j % 2 = 0 then 1 else -1)) := by
        apply List.map_congr_left
        intro C hC
        have hlenC : C.length = j := ((mem_cliquesOfSize_iff I j C).mp hC).2
        have hmap : (foataWordsOfLen I (n - j)).map (fun ws => sgn (C, ws)) =
            (foataWordsOfLen I (n - j)).map (fun _ => if j % 2 = 0 then (1 : Int) else -1) := by
          apply List.map_congr_left; intro ws _; simp only [sgn, hlenC]
        rw [hmap]
        exact list_foldr_add_const (foataCount I (n - j)) _ (foataWordsOfLen I (n - j)) rfl
      have hmap_comp : (cliquesOfSize I j).map (fun C =>
            (((foataWordsOfLen I (n - j)).map (fun ws => (C, ws))).map sgn).foldr (· + ·) 0) =
          (cliquesOfSize I j).map (fun C =>
            ((foataWordsOfLen I (n - j)).map (fun ws => sgn (C, ws))).foldr (· + ·) 0) := by
        apply List.map_congr_left; intro C _; rw [List.map_map]; rfl
      rw [hmap_comp, hinner, list_foldr_add_const (cliquesOfSize I j).length _ (cliquesOfSize I j) rfl]
      unfold cliquePoly cliquesOfSize
      cases hpar : j % 2 == 0 with
      | true =>
        have h0 : j % 2 = 0 := beq_iff_eq.mp hpar
        simp only [if_pos h0, Int.mul_one]
      | false =>
        have h0 : j % 2 ≠ 0 := fun heq => by rw [beq_iff_eq.mpr heq] at hpar; exact Bool.noConfusion hpar
        simp only [if_neg h0]
        rw [Int.mul_neg, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.mul_comm]
    rw [hsum_eq]
    have hpairs_nodup : pairs.Nodup := by
      apply list_nodup_flatMap (list_nodup_range (n + 1))
      · intro j _
        apply list_nodup_flatMap (cliquesOfSize_nodup I j)
        · intro C _
          apply list_nodup_map (fun x _ y _ h => (Prod.mk.inj h).2)
          exact (part1_bijection I hI (n - j)).1
        · intro C₁ _ C₂ _ hne p h1 h2
          rw [List.mem_map] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1
          obtain ⟨_, _, heq⟩ := h2
          exact hne (Prod.mk.inj heq).1.symm
      · intro j₁ _ j₂ _ hne p h1 h2
        rw [List.mem_flatMap] at h1 h2
        obtain ⟨C₁, hC₁, hp1⟩ := h1
        obtain ⟨C₂, hC₂, hp2⟩ := h2
        rw [List.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        have hCeq : C₂ = C₁ := (Prod.mk.inj heq).1
        subst hCeq
        have hl1 := ((mem_cliquesOfSize_iff I j₁ C₂).mp hC₁).2
        have hl2 := ((mem_cliquesOfSize_iff I j₂ C₂).mp hC₂).2
        omega
    have hmem_pairs : ∀ p : List (Fin N) × List (List (Fin N)),
        p ∈ pairs ↔ IsClique I p.1 ∧ IsFoataWord I p.2 ∧ p.1.length + p.2.flatten.length = n := by
      intro ⟨C, ws⟩
      simp only [pairs, List.mem_flatMap, List.mem_range, mem_cliquesOfSize_iff,
        (part1_bijection I hI _).2.1, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hjlt, C', ⟨hCclq, hClen⟩, ws', ⟨hfw, hlen⟩, rfl, rfl⟩
        exact ⟨hCclq, hfw, by omega⟩
      · rintro ⟨hCclq, hfw, htot⟩
        exact ⟨C.length, by omega, C, ⟨hCclq, rfl⟩, ws, ⟨hfw, by omega⟩, rfl, rfl⟩
    -- Define the sign-reversing involution on `pairs`
    let step : List (Fin N) × List (List (Fin N)) → List (Fin N) × List (List (Fin N)) :=
      fun p =>
        match (toFoataList I (p.1 ++ p.2.flatten)).headD [] with
        | [] => p
        | a :: _ =>
          if a ∈ p.1 then
            (eraseFirst a p.1, toFoataList I (a :: p.2.flatten))
          else
            (insertSorted a p.1, toFoataList I (eraseFirst a p.2.flatten))
    -- Key properties of `step` on any `p ∈ pairs`
    have hstep_props : ∀ p ∈ pairs,
        step p ∈ pairs ∧
        Quot.mk (TraceStep I) ((step p).1 ++ (step p).2.flatten) =
          Quot.mk (TraceStep I) (p.1 ++ p.2.flatten) ∧
        step (step p) = p ∧
        sgn (step p) = -sgn p := by
      intro ⟨C, ws⟩ hp
      obtain ⟨hCclq, hfw, htot⟩ := (hmem_pairs (C, ws)).mp hp
      dsimp only at htot
      have htot_pos : 0 < (C ++ ws.flatten).length := by
        have hn : n = m + 1 := rfl
        rw [List.length_append]; omega
      have hft_props := toFoataList_props hI (C ++ ws.flatten)
      have hM_ne : (toFoataList I (C ++ ws.flatten)).headD [] ≠ [] := by
        cases hft : toFoataList I (C ++ ws.flatten) with
        | nil =>
          rw [hft, List.flatten_nil, List.length_nil] at hft_props
          omega
        | cons M rest =>
          rw [hft] at hft_props
          cases rest with
          | nil => exact hft_props.1.1
          | cons _ _ => exact hft_props.1.1
      have hM_clq : IsClique I ((toFoataList I (C ++ ws.flatten)).headD []) := by
        cases hft : toFoataList I (C ++ ws.flatten) with
        | nil => exact False.elim (hM_ne (by rw [hft]; rfl))
        | cons M rest =>
          rw [hft] at hft_props
          cases rest with | nil => exact hft_props.1.2 | cons _ _ => exact hft_props.1.2.1
      cases hM : (toFoataList I (C ++ ws.flatten)).headD [] with
      | nil => exact False.elim (hM_ne hM)
      | cons a Mrest =>
        have haM : a ∈ (toFoataList I (C ++ ws.flatten)).headD [] := by rw [hM]; exact List.mem_cons_self
        have hC_sub_M : ∀ x ∈ C, x ∈ a :: Mrest := fun x hx => by
          have := clique_subset_firstBlock hI hCclq ws.flatten x hx
          rw [hM] at this; exact this
        have hM_clq' : IsClique I (a :: Mrest) := by rw [← hM]; exact hM_clq
        by_cases haC : a ∈ C
        · -- Case 1: `a ∈ C`, move `a` from `C` to `ws`
          have hstep_eq : step (C, ws) = (eraseFirst a C, toFoataList I (a :: ws.flatten)) := by
            simp only [step, hM, if_pos haC]
          rw [hstep_eq]
          have hC'_clq : IsClique I (eraseFirst a C) := clique_erase_isClique hCclq a
          have hws'_props := toFoataList_props hI (a :: ws.flatten)
          have hlenC' : (eraseFirst a C).length + 1 = C.length := length_eraseFirst_of_mem haC
          have htot' : (eraseFirst a C).length + (toFoataList I (a :: ws.flatten)).flatten.length = n := by
            have hn : n = m + 1 := rfl
            rw [hws'_props.2.1, List.length_cons]; omega
          have htr' : Quot.mk (TraceStep I) (eraseFirst a C ++ (toFoataList I (a :: ws.flatten)).flatten) =
              Quot.mk (TraceStep I) (C ++ ws.flatten) := by
            have h1 := trace_append_congr (u₁ := eraseFirst a C) (u₂ := eraseFirst a C) rfl hws'_props.2.2
            have hcomm : ∀ x ∈ eraseFirst a C, I x a = true := fun x hx => by
              have hx' := (mem_eraseFirst_of_clique hCclq).mp hx
              exact clique_comm_all hI hCclq hx'.1 haC hx'.2
            have h2 : Quot.mk (TraceStep I) (eraseFirst a C ++ (a :: ws.flatten)) =
                Quot.mk (TraceStep I) ((a :: eraseFirst a C) ++ ws.flatten) := by
              have hs := trace_swap_right (eraseFirst a C) a hcomm
              calc Quot.mk (TraceStep I) (eraseFirst a C ++ (a :: ws.flatten))
                  = Quot.mk (TraceStep I) ((eraseFirst a C ++ [a]) ++ ws.flatten) := by
                      simp only [List.append_assoc, List.singleton_append]
                _ = Quot.mk (TraceStep I) ((a :: eraseFirst a C) ++ ws.flatten) :=
                      trace_append_congr hs rfl
            have h3 : Quot.mk (TraceStep I) ((a :: eraseFirst a C) ++ ws.flatten) =
                Quot.mk (TraceStep I) (C ++ ws.flatten) :=
              trace_append_congr (trace_clique_pull_front hI hCclq haC).symm rfl
            exact h1.trans (h2.trans h3)
          have hM' : (toFoataList I (eraseFirst a C ++ (toFoataList I (a :: ws.flatten)).flatten)).headD [] = a :: Mrest := by
            have htf := congrArg (toFoata hI) htr'
            change toFoataList I _ = toFoataList I _ at htf
            rw [htf, hM]
          have ha_not_C' : a ∉ eraseFirst a C := fun h => ((mem_eraseFirst_of_clique hCclq).mp h).2 rfl
          have hinv : step (eraseFirst a C, toFoataList I (a :: ws.flatten)) = (C, ws) := by
            simp only [step, hM', if_neg ha_not_C']
            refine Prod.ext (insertSorted_eraseFirst hCclq haC) ?_
            -- `eraseFirst a (toFoataList I (a :: ws.flatten)).flatten ≈ ws.flatten`
            let ef : Trace I → Trace I :=
              Quot.lift (fun l => Quot.mk (TraceStep I) (eraseFirst a l))
                (fun _ _ hs => eraseFirst_respects_step hI a hs)
            have hef := congrArg ef hws'_props.2.2
            change Quot.mk (TraceStep I) (eraseFirst a (toFoataList I (a :: ws.flatten)).flatten) =
                Quot.mk (TraceStep I) (eraseFirst a (a :: ws.flatten)) at hef
            simp only [eraseFirst, ↓reduceIte] at hef
            have htf := congrArg (toFoata hI) hef
            change toFoataList I _ = toFoataList I ws.flatten at htf
            rw [htf, toFoataList_flatten_eq hI ws hfw]
          refine ⟨(hmem_pairs _).mpr ⟨hC'_clq, hws'_props.1, htot'⟩, htr', hinv, ?_⟩
          simp only [sgn]
          by_cases hpar : C.length % 2 = 0
          · have hpar' : (eraseFirst a C).length % 2 ≠ 0 := by omega
            simp only [if_pos hpar, if_neg hpar']
          · have hpar' : (eraseFirst a C).length % 2 = 0 := by omega
            simp only [if_neg hpar, if_pos hpar']; rfl
        · -- Case 2: `a ∉ C`, move `a` from `ws` to `C`
          have hstep_eq : step (C, ws) = (insertSorted a C, toFoataList I (eraseFirst a ws.flatten)) := by
            simp only [step, hM, if_neg haC]
          rw [hstep_eq]
          have hcomm_aC : ∀ x ∈ C, I a x = true := fun x hx => by
            have hxM := hC_sub_M x hx
            cases hxM with
            | head => exact False.elim (haC hx)
            | tail _ hx' => exact (hM_clq'.1 x hx').2
          have hcomm_Ca : ∀ x ∈ C, I x a = true := fun x hx => by rw [hI.2]; exact hcomm_aC x hx
          have hC'_clq : IsClique I (insertSorted a C) := insertSorted_isClique hI hCclq hcomm_aC
          have hpull := mem_firstBlock_implies_pullable hI haM
          have herase_append : eraseFirst a (C ++ ws.flatten) = C ++ eraseFirst a ws.flatten := by
            have hgen : ∀ L : List (Fin N), a ∉ L → eraseFirst a (L ++ ws.flatten) = L ++ eraseFirst a ws.flatten := by
              intro L
              induction L with
              | nil => intro _; rfl
              | cons x xs ih =>
                intro hna
                have hxa : x ≠ a := fun h => hna (h ▸ List.mem_cons_self)
                simp only [List.cons_append, eraseFirst, if_neg hxa,
                  ih (fun h => hna (List.mem_cons_of_mem x h))]
            exact hgen C haC
          have haw : a ∈ ws.flatten := by
            rw [List.mem_append] at hpull
            cases hpull.1 with
            | inl h => exact False.elim (haC h)
            | inr h => exact h
          have hws_pull : Quot.mk (TraceStep I) ws.flatten =
              Quot.mk (TraceStep I) (a :: eraseFirst a ws.flatten) := by
            have h1 := hpull.2
            rw [herase_append] at h1
            have h2 : Quot.mk (TraceStep I) (C ++ ws.flatten) =
                Quot.mk (TraceStep I) (C ++ (a :: eraseFirst a ws.flatten)) := by
              calc Quot.mk (TraceStep I) (C ++ ws.flatten)
                  = Quot.mk (TraceStep I) (a :: (C ++ eraseFirst a ws.flatten)) := h1
                _ = Quot.mk (TraceStep I) ((a :: C) ++ eraseFirst a ws.flatten) := rfl
                _ = Quot.mk (TraceStep I) ((C ++ [a]) ++ eraseFirst a ws.flatten) :=
                    trace_append_congr (trace_swap_right C a hcomm_Ca).symm rfl
                _ = Quot.mk (TraceStep I) (C ++ (a :: eraseFirst a ws.flatten)) := by
                    simp only [List.append_assoc, List.singleton_append]
            -- Left-cancel `C` letter by letter!
            have hcancel_list : ∀ (L u v : List (Fin N)),
                Quot.mk (TraceStep I) (L ++ u) = Quot.mk (TraceStep I) (L ++ v) →
                Quot.mk (TraceStep I) u = Quot.mk (TraceStep I) v := by
              intro L
              induction L with
              | nil => intro _ _ h; exact h
              | cons x xs ih =>
                intro u v h
                exact ih u v (trace_left_cancel hI x h)
            exact hcancel_list C ws.flatten (a :: eraseFirst a ws.flatten) h2
          have hws'_props := toFoataList_props hI (eraseFirst a ws.flatten)
          have hlen_ws' : (eraseFirst a ws.flatten).length + 1 = ws.flatten.length :=
            length_eraseFirst_of_mem haw
          have htot' : (insertSorted a C).length + (toFoataList I (eraseFirst a ws.flatten)).flatten.length = n := by
            have hn : n = m + 1 := rfl
            rw [length_insertSorted, hws'_props.2.1]; omega
          have htr' : Quot.mk (TraceStep I) (insertSorted a C ++ (toFoataList I (eraseFirst a ws.flatten)).flatten) =
              Quot.mk (TraceStep I) (C ++ ws.flatten) := by
            calc Quot.mk (TraceStep I) (insertSorted a C ++ (toFoataList I (eraseFirst a ws.flatten)).flatten)
                = Quot.mk (TraceStep I) ((C ++ [a]) ++ eraseFirst a ws.flatten) :=
                    trace_append_congr (trace_insertSorted a C hcomm_Ca) hws'_props.2.2
              _ = Quot.mk (TraceStep I) (C ++ (a :: eraseFirst a ws.flatten)) := by
                    simp only [List.append_assoc, List.singleton_append]
              _ = Quot.mk (TraceStep I) (C ++ ws.flatten) :=
                    trace_append_congr rfl hws_pull.symm
          have hM' : (toFoataList I (insertSorted a C ++ (toFoataList I (eraseFirst a ws.flatten)).flatten)).headD [] = a :: Mrest := by
            have htf := congrArg (toFoata hI) htr'
            change toFoataList I _ = toFoataList I _ at htf
            rw [htf, hM]
          have ha_in_C' : a ∈ insertSorted a C := (mem_insertSorted a a C).mpr (Or.inl rfl)
          have hinv : step (insertSorted a C, toFoataList I (eraseFirst a ws.flatten)) = (C, ws) := by
            simp only [step, hM', if_pos ha_in_C']
            refine Prod.ext (eraseFirst_insertSorted hI hCclq hcomm_aC) ?_
            have h2 : Quot.mk (TraceStep I) (a :: (toFoataList I (eraseFirst a ws.flatten)).flatten) =
                Quot.mk (TraceStep I) ws.flatten := by
              exact (trace_append_congr (u₁ := [a]) (u₂ := [a]) rfl hws'_props.2.2).trans hws_pull.symm
            have htf := congrArg (toFoata hI) h2
            change toFoataList I _ = toFoataList I ws.flatten at htf
            rw [htf, toFoataList_flatten_eq hI ws hfw]
          refine ⟨(hmem_pairs _).mpr ⟨hC'_clq, hws'_props.1, htot'⟩, htr', hinv, ?_⟩
          simp only [sgn, length_insertSorted]
          by_cases hpar : C.length % 2 = 0
          · have hpar' : (C.length + 1) % 2 ≠ 0 := by omega
            simp only [if_pos hpar, if_neg hpar']
          · have hpar' : (C.length + 1) % 2 = 0 := by omega
            simp only [if_neg hpar, if_pos hpar']; rfl
    exact sumSigned_eq_zero_of_involution hpairs_nodup step sgn
      (fun p hp => (hstep_props p hp).1)
      (fun p hp => (hstep_props p hp).2.2.1)
      (fun p hp => (hstep_props p hp).2.2.2)

/-! ## 4. Cartier–Foata Cayley-Graph Diameter Lower Bound (Part 2) -/

private theorem evalWord_append {N : Nat} {G : Type} (gen : Fin N → G → G)
    (u v : List (Fin N)) (x : G) :
    evalWord gen (u ++ v) x = evalWord gen v (evalWord gen u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, evalWord, ih]

private theorem evalWord_respects_trace {N : Nat} {I : Fin N → Fin N → Bool} {G : Type}
    {gen : Fin N → G → G} (hI : IsIndep I) (hresp : RespectsIndep I gen)
    {w₁ w₂ : List (Fin N)}
    (heq : Quot.mk (TraceStep I) w₁ = Quot.mk (TraceStep I) w₂) (x : G) :
    evalWord gen w₁ x = evalWord gen w₂ x := by
  let f : Trace I → (G → G) :=
    Quot.lift (evalWord gen) (by
      intro u v hs
      cases hs with
      | swap p q a b hab =>
        funext y
        simp only [evalWord_append, evalWord]
        have hba : I b a = true := by rw [hI.2]; exact hab
        rw [hresp b a hba])
  exact congrFun (congrArg f heq) x

private theorem nodup_length_le_of_subset {α : Type} {L M : List α}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) :
    L.length ≤ M.length := by
  -- Constructive proof without DecidableEq using `List.Subperm`? Wait: we only need `L ⊆ M` where we can split `M` at each `x ∈ L`!
  induction L generalizing M with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have haM : a ∈ M := hsub a List.mem_cons_self
    -- Split `M` into `M₁ ++ a :: M₂`
    have hsplit : ∃ M₁ M₂ : List α, M = M₁ ++ a :: M₂ := by
      clear ih hsub hnd
      induction M with
      | nil => exact nomatch haM
      | cons m ms ihm =>
        cases haM with
        | head => exact ⟨[], ms, rfl⟩
        | tail _ h' =>
          obtain ⟨M₁, M₂, rfl⟩ := ihm h'
          exact ⟨m :: M₁, M₂, rfl⟩
    obtain ⟨M₁, M₂, rfl⟩ := hsplit
    have hsub' : ∀ x ∈ t, x ∈ M₁ ++ M₂ := by
      intro x hx
      have hxM := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hxM
      rw [List.mem_append]
      cases hxM with
      | inl h1 => exact Or.inl h1
      | inr h2 =>
        cases h2 with
        | inl hxa => exact False.elim (hnd.1 (hxa ▸ hx))
        | inr h3 => exact Or.inr h3
    have hlen := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hlen ⊢
    omega

private def allFoataUpTo {N : Nat} (I : Fin N → Fin N → Bool) : Nat → List (List (List (Fin N)))
  | 0 => foataWordsOfLen I 0
  | D + 1 => allFoataUpTo I D ++ foataWordsOfLen I (D + 1)

private theorem length_allFoataUpTo {N : Nat} (I : Fin N → Fin N → Bool) (D : Nat) :
    (allFoataUpTo I D).length = cumFoataCount I D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    simp only [allFoataUpTo, List.length_append, ih, cumFoataCount, foataCount]

private theorem mem_allFoataUpTo_of_le {N : Nat} (I : Fin N → Fin N → Bool) {D k : Nat}
    (hk : k ≤ D) {ws : List (List (Fin N))} (hws : ws ∈ foataWordsOfLen I k) :
    ws ∈ allFoataUpTo I D := by
  induction D with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hws
  | succ D ih =>
    simp only [allFoataUpTo, List.mem_append]
    by_cases heq : k = D + 1
    · subst heq; exact Or.inr hws
    · exact Or.inl (ih (by omega))

private theorem part2_diameter_bound {N : Nat} (I : Fin N → Fin N → Bool) (G : Type)
    (gen : Fin N → G → G) (hI : IsIndep I) (hresp : RespectsIndep I gen) :
    (∀ w₁ w₂ : List (Fin N),
      Quot.mk (TraceStep I) w₁ = Quot.mk (TraceStep I) w₂ →
      ∀ x : G, evalWord gen w₁ x = evalWord gen w₂ x) ∧
    (∀ (x₀ : G) (D : Nat) (L : List G),
      L.Nodup →
      (∀ y ∈ L, ∃ w : List (Fin N), w.length ≤ D ∧ evalWord gen w x₀ = y) →
      L.length ≤ cumFoataCount I D) := by
  refine ⟨fun w₁ w₂ heq x => evalWord_respects_trace hI hresp heq x, ?_⟩
  intro x₀ D L hnd hreach
  let M : List G := (allFoataUpTo I D).map (fun ws => evalWord gen ws.flatten x₀)
  have hsub : ∀ y ∈ L, y ∈ M := by
    intro y hy
    obtain ⟨w, hlen, rfl⟩ := hreach y hy
    have hprops := toFoataList_props hI w
    have hws_mem : toFoataList I w ∈ foataWordsOfLen I w.length :=
      ((part1_bijection I hI w.length).2.1 _).mpr ⟨hprops.1, hprops.2.1⟩
    have hup : toFoataList I w ∈ allFoataUpTo I D := mem_allFoataUpTo_of_le I hlen hws_mem
    rw [List.mem_map]
    exact ⟨toFoataList I w, hup, evalWord_respects_trace hI hresp hprops.2.2 x₀⟩
  calc L.length ≤ M.length := nodup_length_le_of_subset hnd hsub
    _ = (allFoataUpTo I D).length := List.length_map _
    _ = cumFoataCount I D := length_allFoataUpTo I D

/-! ## 5. Masterball / Globe A/B Permutation Group & Exact Clique Polynomials (Part 3) -/

private theorem iterFun_globeRot {A B : Nat} (hB : 0 < B) (k : Fin (A + 1)) (t : Nat)
    (p : GlobeTile A B) :
    iterFun (globeRot A B hB k) t p =
      if p.1 = k then (p.1, ⟨(p.2.val + t) % (2 * B), Nat.mod_lt _ (by omega)⟩) else p := by
  induction t generalizing p with
  | zero =>
    simp only [iterFun, Nat.add_zero]
    by_cases h : p.1 = k
    · rw [if_pos h]
      exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt p.2.isLt).symm)
    · rw [if_neg h]
  | succ t ih =>
    simp only [iterFun, ih, globeRot]
    by_cases h : p.1 = k
    · rw [if_pos h]
      dsimp only
      rw [if_pos h, if_pos h]
      refine Prod.ext rfl (Fin.ext ?_)
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 t]
    · simp only [if_neg h]

private theorem globeRot_comm {A B : Nat} (hB : 0 < B) (k l : Fin (A + 1)) (p : GlobeTile A B) :
    globeRot A B hB k (globeRot A B hB l p) = globeRot A B hB l (globeRot A B hB k p) := by
  unfold globeRot
  by_cases hpk : p.1 = k <;> by_cases hpl : p.1 = l
  · simp only [if_pos hpl, if_pos hpk]
  · simp only [if_neg hpl, if_pos hpk]
  · simp only [if_pos hpl, if_neg hpk]
  · simp only [if_neg hpl, if_neg hpk]

private theorem globeFlip_invol {A B : Nat} (hB : 0 < B) (m : Fin (2 * B)) (p : GlobeTile A B) :
    globeFlip A B hB m (globeFlip A B hB m p) = p := by
  unfold globeFlip
  dsimp only
  let off := (p.2.val + 2 * B - m.val) % (2 * B)
  by_cases hlt : off < B
  · rw [if_pos hlt]
    dsimp only
    have hnew_off : ((m.val + (B - 1 - off)) % (2 * B) + 2 * B - m.val) % (2 * B) = B - 1 - off := by
      have hm := m.isLt
      have h1 : (m.val + (B - 1 - off)) % (2 * B) + 2 * B - m.val =
          (m.val + (B - 1 - off)) % (2 * B) + (2 * B - m.val) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : m.val + (B - 1 - off) + (2 * B - m.val) = (B - 1 - off) + 2 * B := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt2 : ((m.val + (B - 1 - off)) % (2 * B) + 2 * B - m.val) % (2 * B) < B := by
      rw [hnew_off]; omega
    rw [if_pos hlt2]
    apply Prod.ext
    · apply Fin.ext; dsimp only; have := p.1.isLt; omega
    · apply Fin.ext; dsimp only
      rw [hnew_off]
      have hsub : B - 1 - (B - 1 - off) = off := by omega
      rw [hsub]
      have hm := m.isLt
      have hp := p.2.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h3 : m.val + (p.2.val + 2 * B - m.val) = p.2.val + 2 * B := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · rw [if_neg hlt, if_neg hlt]

private theorem globeFlip_nontriv {A B : Nat} (hB : 0 < B) (m : Fin (2 * B))
    (hAB : 1 ≤ A ∨ 2 ≤ B) :
    ∃ p : GlobeTile A B, globeFlip A B hB m p ≠ p := by
  let p : GlobeTile A B := (⟨0, Nat.zero_lt_succ A⟩, m)
  refine ⟨p, fun heq => ?_⟩
  have hoff : (m.val + 2 * B - m.val) % (2 * B) = 0 := by
    have h1 : m.val + 2 * B - m.val = 2 * B := by omega
    rw [h1, Nat.mod_self]
  unfold globeFlip at heq
  dsimp only [p] at heq
  simp only [hoff, if_pos hB] at heq
  cases hAB with
  | inl hA =>
    have h1 := congrArg (fun q => q.1.val) heq
    dsimp only at h1; omega
  | inr hB2 =>
    have h2 := congrArg (fun q => q.2.val) heq
    dsimp only at h2
    have hm := m.isLt
    have hmod : (m.val + (B - 1 - 0)) % (2 * B) = m.val → False := by
      intro h
      by_cases hsum : m.val + (B - 1) < 2 * B
      · rw [Nat.sub_zero, Nat.mod_eq_of_lt hsum] at h; omega
      · have hsub : (m.val + (B - 1)) % (2 * B) = m.val + (B - 1) - 2 * B := by
          have hlt2 : m.val + (B - 1) - 2 * B < 2 * B := by omega
          have hge2 : 2 * B ≤ m.val + (B - 1) := by omega
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
        rw [Nat.sub_zero, hsub] at h; omega
    exact hmod h2

private theorem globeFlip_opposite_comm {A B : Nat} (hB : 0 < B) (m : Fin (2 * B))
    (p : GlobeTile A B) :
    let m' : Fin (2 * B) := ⟨(m.val + B) % (2 * B), Nat.mod_lt _ (by omega)⟩
    globeFlip A B hB m (globeFlip A B hB m' p) =
      globeFlip A B hB m' (globeFlip A B hB m p) := by
  intro m'
  have hoff_rel : ∀ q : GlobeTile A B,
      ((q.2.val + 2 * B - m'.val) % (2 * B) < B) ↔ ¬ ((q.2.val + 2 * B - m.val) % (2 * B) < B) := by
    intro q
    have hm := m.isLt
    have hq := q.2.isLt
    have hm'_val : m'.val = (m.val + B) % (2 * B) := rfl
    have hsum : (q.2.val + 2 * B - m'.val) % (2 * B) =
        ((q.2.val + 2 * B - m.val) % (2 * B) + B) % (2 * B) := by
      have hm'lt : m'.val < 2 * B := m'.isLt
      by_cases hmb : m.val + B < 2 * B
      · have hmv : m'.val = m.val + B := by rw [hm'_val, Nat.mod_eq_of_lt hmb]
        rw [hmv]
        by_cases hqm : m.val + B ≤ q.2.val + 2 * B
        · have h1 : q.2.val + 2 * B - (m.val + B) + 2 * B = (q.2.val + 2 * B - m.val) + B := by omega
          rw [← Nat.add_mod_right (q.2.val + 2 * B - (m.val + B)) (2 * B), h1]
          rw [Nat.add_mod (q.2.val + 2 * B - m.val) B (2 * B),
              Nat.add_mod ((q.2.val + 2 * B - m.val) % (2 * B)) B (2 * B), Nat.mod_mod]
        · omega
      · have hmv : m'.val = m.val + B - 2 * B := by
          rw [hm'_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmv]
        have h1 : q.2.val + 2 * B - (m.val + B - 2 * B) = (q.2.val + 2 * B - m.val) + B := by omega
        rw [h1, Nat.add_mod (q.2.val + 2 * B - m.val) B (2 * B),
            Nat.add_mod ((q.2.val + 2 * B - m.val) % (2 * B)) B (2 * B), Nat.mod_mod]
    rw [hsum]
    let off := (q.2.val + 2 * B - m.val) % (2 * B)
    have hoff_lt : off < 2 * B := Nat.mod_lt _ (by omega)
    by_cases hlt : off < B
    · have h1 : (off + B) % (2 * B) = off + B := Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    · have h1 : (off + B) % (2 * B) = off + B - 2 * B := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]; omega
  -- If `p` is in `m`'s hemisphere, `m'` fixes `p` AND `m'` fixes `globeFlip m p`!
  -- If `p` is in `m'`'s hemisphere, `m` fixes `p` AND `m` fixes `globeFlip m' p`!
  have hstay : ∀ (u : Fin (2 * B)) (q : GlobeTile A B),
      (q.2.val + 2 * B - u.val) % (2 * B) < B →
      ((globeFlip A B hB u q).2.val + 2 * B - u.val) % (2 * B) < B := by
    intro u q hq
    unfold globeFlip; dsimp only; rw [if_pos hq]; dsimp only
    let off := (q.2.val + 2 * B - u.val) % (2 * B)
    have hu := u.isLt
    have h1 : (u.val + (B - 1 - off)) % (2 * B) + 2 * B - u.val =
        (u.val + (B - 1 - off)) % (2 * B) + (2 * B - u.val) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : u.val + (B - 1 - off) + (2 * B - u.val) = (B - 1 - off) + 2 * B := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hp : (p.2.val + 2 * B - m.val) % (2 * B) < B
  · have hp' : ¬ ((p.2.val + 2 * B - m'.val) % (2 * B) < B) := by
      intro h; exact ((hoff_rel p).mp h) hp
    have hfix1 : globeFlip A B hB m' p = p := by unfold globeFlip; dsimp only; rw [if_neg hp']
    have hmp_in := hstay m p hp
    have hmp' : ¬ (((globeFlip A B hB m p).2.val + 2 * B - m'.val) % (2 * B) < B) := by
      intro h; exact ((hoff_rel _).mp h) hmp_in
    have hfix2 : globeFlip A B hB m' (globeFlip A B hB m p) = globeFlip A B hB m p := by
      have hgen : ∀ q : GlobeTile A B, ¬ ((q.2.val + 2 * B - m'.val) % (2 * B) < B) →
          globeFlip A B hB m' q = q := fun q hq => by unfold globeFlip; dsimp only; rw [if_neg hq]
      exact hgen _ hmp'
    rw [hfix1, hfix2]
  · have hp' : (p.2.val + 2 * B - m'.val) % (2 * B) < B := (hoff_rel p).mpr hp
    have hfix1 : globeFlip A B hB m p = p := by unfold globeFlip; dsimp only; rw [if_neg hp]
    have hmp'_in := hstay m' p hp'
    have hmp : ¬ (((globeFlip A B hB m' p).2.val + 2 * B - m.val) % (2 * B) < B) :=
      (hoff_rel _).mp hmp'_in
    have hfix2 : globeFlip A B hB m (globeFlip A B hB m' p) = globeFlip A B hB m' p := by
      have hgen : ∀ q : GlobeTile A B, ¬ ((q.2.val + 2 * B - m.val) % (2 * B) < B) →
          globeFlip A B hB m q = q := fun q hq => by unfold globeFlip; dsimp only; rw [if_neg hq]
      exact hgen _ hmp
    rw [hfix1, hfix2]

private theorem globeRotIndep_isIndep (A B : Nat) : IsIndep (globeRotIndep A B) := by
  constructor
  · intro a; simp only [globeRotIndep, ne_eq, not_true_eq_false, false_and, decide_false]
  · intro a b
    simp only [globeRotIndep]
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩

private theorem globeFullIndep_isIndep (A B : Nat) (_hB : 0 < B) : IsIndep (globeFullIndep A B) := by
  constructor
  · intro a; simp only [globeFullIndep, ne_eq, not_true_eq_false, false_and, decide_false]
  · intro a b
    simp only [globeFullIndep]
    apply decide_eq_decide.mpr
    have hsym : ∀ u v : Fin ((A + 1) + 2 * B),
        A + 1 ≤ u.val → A + 1 ≤ v.val →
        (u.val - (A + 1) + B) % (2 * B) = v.val - (A + 1) →
        (v.val - (A + 1) + B) % (2 * B) = u.val - (A + 1) := by
      intro u v hu hv h
      rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : u.val - (A + 1) + B + B = u.val - (A + 1) + 2 * B := by omega
      have hlt : u.val - (A + 1) < 2 * B := by have := u.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    constructor
    · rintro ⟨hne, h | ⟨hu, hv, heq⟩⟩
      · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hv, hu, hsym a b hu hv heq⟩⟩
    · rintro ⟨hne, h | ⟨hv, hu, heq⟩⟩
      · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hu, hv, hsym b a hv hu heq⟩⟩

private theorem globeGen_respects_rotIndep (A B : Nat) (hB : 0 < B) :
    RespectsIndep (globeRotIndep A B) (globeGen A B hB) := by
  intro u v huv x
  simp only [globeRotIndep, decide_eq_true_eq] at huv
  unfold globeGen
  rw [dif_pos huv.2.1, dif_pos huv.2.2]
  exact globeRot_comm hB _ _ x

private theorem globeGen_respects_fullIndep (A B : Nat) (hB : 0 < B) :
    RespectsIndep (globeFullIndep A B) (globeGen A B hB) := by
  intro u v huv x
  simp only [globeFullIndep, decide_eq_true_eq] at huv
  rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv, heq⟩
  · unfold globeGen
    rw [dif_pos hu, dif_pos hv]
    exact globeRot_comm hB _ _ x
  · unfold globeGen
    have hnu : ¬ (u.val < A + 1) := by omega
    have hnv : ¬ (v.val < A + 1) := by omega
    rw [dif_neg hnu, dif_neg hnv]
    let mu : Fin (2 * B) := ⟨u.val - (A + 1), by omega⟩
    let mv : Fin (2 * B) := ⟨v.val - (A + 1), by omega⟩
    have hv_eq : mv = ⟨(mu.val + B) % (2 * B), Nat.mod_lt _ (by omega)⟩ := Fin.ext heq.symm
    change globeFlip A B hB mu (globeFlip A B hB mv x) = globeFlip A B hB mv (globeFlip A B hB mu x)
    rw [hv_eq]
    exact globeFlip_opposite_comm hB mu x

-- Exact counting of cliques of a complete graph `K_m` inside `Fin N`
private theorem filter_length_append {α : Type} (p : α → Bool) (xs ys : List α) :
    ((xs ++ ys).filter p).length = (xs.filter p).length + (ys.filter p).length := by
  rw [List.filter_append, List.length_append]

private theorem count_cliques_complete_prefix {N : Nat} (I : Fin N → Fin N → Bool)
    (M : Nat) (hMN : M ≤ N)
    (hI_in : ∀ u v : Fin N, u.val < M → v.val < M → u.val ≠ v.val → I u v = true)
    (hI_cross : ∀ u v : Fin N, u.val < M → M ≤ v.val → I u v = false) :
    ∀ (k : Nat), k ≤ M → ∀ n : Nat,
      ((cliquesFrom I k).filter (fun c => c.length == n)).length =
        natChoose (M - k) n +
        (if n = 0 then 0 else ((cliquesFrom I M).filter (fun c => c.length == n)).length) := by
  intro k hk
  induction hlen : M - k generalizing k with
  | zero =>
    have hkm : k = M := by omega
    subst k
    intro n
    cases n with
    | zero =>
      simp only [natChoose, ↓reduceIte, Nat.add_zero]
      have hnd := cliquesFrom_nodup I M
      have hmem : ∀ c, c ∈ (cliquesFrom I M).filter (fun c => c.length == 0) ↔ c = [] := by
        intro c
        simp only [List.mem_filter, mem_cliquesFrom_iff, beq_iff_eq, List.length_eq_zero_iff]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨trivial, fun _ hx => nomatch hx⟩, rfl⟩⟩
      have hperm := (List.perm_ext_iff_of_nodup (list_nodup_filter _ hnd) (list_nodup_singleton [])).mpr
        (fun c => by rw [hmem, List.mem_singleton])
      rw [hperm.length_eq]; rfl
    | succ n =>
      simp only [natChoose, Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte]
  | succ d ih =>
    have hklt : k < M := by omega
    have hkN : k < N := Nat.lt_of_lt_of_le hklt hMN
    intro n
    rw [cliquesFrom, dif_pos hkN]
    rw [filter_length_append]
    have hrest := ih (k + 1) (by omega) (by omega)
    -- Every clique `cs ∈ cliquesFrom I (k + 1)` that commutes with `k` must lie entirely inside `{k+1, ..., M-1}`!
    let a : Fin N := ⟨k, hkN⟩
    have hfil_comm : (cliquesFrom I (k + 1)).filter (fun cs => cs.all (fun b => I a b)) =
        (cliquesFrom I (k + 1)).filter (fun cs => cs.all (fun b => decide (b.val < M))) := by
      have hcongr : ∀ (xs : List (List (Fin N))) (p q : List (Fin N) → Bool),
          (∀ c ∈ xs, p c = q c) → xs.filter p = xs.filter q := by
        intro xs p q h
        induction xs with
        | nil => rfl
        | cons x xs' ihx =>
          simp only [List.filter_cons, h x List.mem_cons_self,
            ihx (fun y hy => h y (List.mem_cons_of_mem x hy))]
      apply hcongr
      intro cs hcs
      have hge := ((mem_cliquesFrom_iff I (k + 1) cs).mp hcs).2
      cases h1 : cs.all (fun b => I a b) with
      | true =>
        symm; rw [List.all_eq_true]
        intro b hb
        rw [decide_eq_true_eq]
        by_cases hbm : b.val < M
        · exact hbm
        · exfalso
          have hfalse := hI_cross a b hklt (by omega)
          have htrue := List.all_eq_true.mp h1 b hb
          rw [hfalse] at htrue; exact Bool.noConfusion htrue
      | false =>
        symm
        cases h2 : cs.all (fun b => decide (b.val < M)) with
        | false => rfl
        | true =>
          exfalso
          have ht : cs.all (fun b => I a b) = true := by
            rw [List.all_eq_true]
            intro b hb
            have hbm : b.val < M := decide_eq_true_eq.mp (List.all_eq_true.mp h2 b hb)
            have hbk : k + 1 ≤ b.val := hge b hb
            exact hI_in a b hklt hbm (by dsimp only [a]; omega)
          rw [ht] at h1; exact Bool.noConfusion h1
    -- Count of cliques in `{k+1, ..., M-1}` of size `r` is `natChoose d r`
    have hcount_sub : ∀ r : Nat,
        (((cliquesFrom I (k + 1)).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
          (fun c => c.length == r)).length = natChoose d r := by
      -- Prove generally for any `j ≤ M` that cliques in `cliquesFrom I j` supported on `< M` have count `natChoose (M - j) r`
      have hgen : ∀ (j : Nat), j ≤ M → ∀ r : Nat,
          (((cliquesFrom I j).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
            (fun c => c.length == r)).length = natChoose (M - j) r := by
        intro j hj
        induction hjd : M - j generalizing j with
        | zero =>
          have hjm : j = M := by omega
          subst j
          intro r
          cases r with
          | zero =>
            have hnd : (((cliquesFrom I M).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
                (fun c => c.length == 0)).Nodup :=
              list_nodup_filter _ (list_nodup_filter _ (cliquesFrom_nodup I M))
            have hmem : ∀ c, c ∈ (((cliquesFrom I M).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
                (fun c => c.length == 0)) ↔ c = [] := by
              intro c
              simp only [List.mem_filter, mem_cliquesFrom_iff, List.all_eq_true, decide_eq_true_eq,
                beq_iff_eq, List.length_eq_zero_iff]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨⟨trivial, fun _ hx => nomatch hx⟩, fun _ hx => nomatch hx⟩, rfl⟩⟩
            have hperm := (List.perm_ext_iff_of_nodup hnd (list_nodup_singleton [])).mpr
              (fun c => by rw [hmem, List.mem_singleton])
            rw [hperm.length_eq]; rfl
          | succ r =>
            have hemp : (((cliquesFrom I M).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
                (fun c => c.length == r + 1)) = [] := by
              cases h : (((cliquesFrom I M).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
                  (fun c => c.length == r + 1)) with
              | nil => rfl
              | cons c _ =>
                have hc : c ∈ (((cliquesFrom I M).filter (fun cs => cs.all (fun b => decide (b.val < M)))).filter
                    (fun c => c.length == r + 1)) := by rw [h]; exact List.mem_cons_self
                simp only [List.mem_filter, mem_cliquesFrom_iff, List.all_eq_true, decide_eq_true_eq,
                  beq_iff_eq] at hc
                cases c with
                | nil => simp only [List.length_nil] at hc; omega
                | cons x _ =>
                  have h1 := hc.1.1.2 x List.mem_cons_self
                  have h2 := hc.1.2 x List.mem_cons_self
                  omega
            rw [hemp]; rfl
        | succ d' ihj =>
          have hjlt : j < M := by omega
          have hjN : j < N := Nat.lt_of_lt_of_le hjlt hMN
          intro r
          rw [cliquesFrom, dif_pos hjN, List.filter_append, filter_length_append]
          have h1 := ihj (j + 1) (by omega) (by omega) r
          rw [h1]
          let b : Fin N := ⟨j, hjN⟩
          have hfil2 : (cliquesFrom I (j + 1)).filter (fun cs => cs.all (fun x => I b x)) =
              (cliquesFrom I (j + 1)).filter (fun cs => cs.all (fun x => decide (x.val < M))) := by
            have hcongr : ∀ (xs : List (List (Fin N))) (p q : List (Fin N) → Bool),
                (∀ c ∈ xs, p c = q c) → xs.filter p = xs.filter q := by
              intro xs p q h
              induction xs with
              | nil => rfl
              | cons x xs' ihx =>
                simp only [List.filter_cons, h x List.mem_cons_self,
                  ihx (fun y hy => h y (List.mem_cons_of_mem x hy))]
            apply hcongr; intro cs hcs
            have hge := ((mem_cliquesFrom_iff I (j + 1) cs).mp hcs).2
            cases hA : cs.all (fun x => I b x) with
            | true =>
              symm; rw [List.all_eq_true]; intro x hx; rw [decide_eq_true_eq]
              by_cases hxm : x.val < M
              · exact hxm
              · exfalso; have hf := hI_cross b x hjlt (by omega)
                have ht := List.all_eq_true.mp hA x hx
                rw [hf] at ht; exact Bool.noConfusion ht
            | false =>
              symm; cases hB : cs.all (fun x => decide (x.val < M)) with
              | false => rfl
              | true =>
                exfalso; have ht : cs.all (fun x => I b x) = true := by
                  rw [List.all_eq_true]; intro x hx
                  exact hI_in b x hjlt (decide_eq_true_eq.mp (List.all_eq_true.mp hB x hx)) (by have := hge x hx; dsimp only [b]; omega)
                rw [ht] at hA; exact Bool.noConfusion hA
          rw [hfil2]
          -- Filtering `(xs.map (b :: ·))` by `all (< M)` keeps everything since `b.val < M` and every `cs ∈ xs` already satisfies `all (< M)`!
          have hkeep : ∀ xs : List (List (Fin N)),
              (∀ cs ∈ xs, cs.all (fun x => decide (x.val < M)) = true) →
              ((xs.map (b :: ·)).filter (fun cs => cs.all (fun x => decide (x.val < M)))) =
                xs.map (b :: ·) := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons cs xs' ihx =>
              have hbM : b.val < M := hjlt
              simp only [List.map_cons, List.filter_cons, List.all_cons, decide_eq_true_eq.mpr hbM,
                hxs cs List.mem_cons_self, Bool.and_true, ↓reduceIte]
              rw [ihx (fun y hy => hxs y (List.mem_cons_of_mem cs hy))]
          rw [hkeep _ (fun cs hcs => (List.mem_filter.mp hcs).2)]
          cases r with
          | zero =>
            have hemp : (((cliquesFrom I (j + 1)).filter (fun cs => cs.all (fun x => decide (x.val < M)))).map
                (b :: ·)).filter (fun c => c.length == 0) = [] := by
              rw [List.filter_eq_nil_iff]
              intro c hc
              rw [List.mem_map] at hc
              obtain ⟨cs, _, rfl⟩ := hc
              simp only [List.length_cons, beq_iff_eq, Nat.succ_ne_zero, not_false_eq_true]
            rw [hemp, List.length_nil, Nat.add_zero]; simp only [natChoose]
          | succ r =>
            have hmap_fil : ∀ xs : List (List (Fin N)),
                ((xs.map (b :: ·)).filter (fun c => c.length == r + 1)).length =
                  (xs.filter (fun c => c.length == r)).length := by
              intro xs
              induction xs with
              | nil => rfl
              | cons cs xs' ihx =>
                simp only [List.map_cons, List.filter_cons, List.length_cons]
                cases h1 : cs.length == r with
                | true =>
                  have h2 : ((cs.length + 1) == (r + 1)) = true := beq_iff_eq.mpr (by have := beq_iff_eq.mp h1; omega)
                  simp only [h2, ↓reduceIte, List.length_cons, ihx]
                | false =>
                  have h2 : ((cs.length + 1) == (r + 1)) = false := by
                    cases h3 : (cs.length + 1) == (r + 1) with
                    | false => rfl
                    | true =>
                      have := beq_iff_eq.mp h3
                      have h4 : (cs.length == r) = true := beq_iff_eq.mpr (by omega)
                      rw [h4] at h1; exact Bool.noConfusion h1
                  simp only [h2, Bool.false_eq_true, ↓reduceIte, ihx]
            rw [hmap_fil, ihj (j + 1) (by omega) (by omega) r]
            simp only [natChoose, Nat.add_comm]
      intro r
      have h := hgen (k + 1) (by omega) r
      have hd : M - (k + 1) = d := by omega
      rw [hd] at h; exact h
    rw [hrest n, hfil_comm]
    cases n with
    | zero =>
      have hemp : (((cliquesFrom I (k + 1)).filter (fun cs => cs.all (fun b => decide (b.val < M)))).map
          (a :: ·)).filter (fun c => c.length == 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        rw [List.mem_map] at hc
        obtain ⟨cs, _, rfl⟩ := hc
        simp only [List.length_cons, beq_iff_eq, Nat.succ_ne_zero, not_false_eq_true]
      rw [hemp, List.length_nil, Nat.add_zero]
      simp only [natChoose, ↓reduceIte, Nat.add_zero]
    | succ n =>
      have hmap_fil : ∀ xs : List (List (Fin N)),
          ((xs.map (a :: ·)).filter (fun c => c.length == n + 1)).length =
            (xs.filter (fun c => c.length == n)).length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons cs xs' ihx =>
          simp only [List.map_cons, List.filter_cons, List.length_cons]
          cases h1 : cs.length == n with
          | true =>
            have h2 : ((cs.length + 1) == (n + 1)) = true := beq_iff_eq.mpr (by have := beq_iff_eq.mp h1; omega)
            simp only [h2, ↓reduceIte, List.length_cons, ihx]
          | false =>
            have h2 : ((cs.length + 1) == (n + 1)) = false := by
              cases h3 : (cs.length + 1) == (n + 1) with
              | false => rfl
              | true =>
                have := beq_iff_eq.mp h3
                have h4 : (cs.length == n) = true := beq_iff_eq.mpr (by omega)
                rw [h4] at h1; exact Bool.noConfusion h1
            simp only [h2, Bool.false_eq_true, ↓reduceIte, ihx]
      rw [hmap_fil, hcount_sub n]
      simp only [Nat.succ_ne_zero, ↓reduceIte, natChoose]
      omega

private theorem globeRotIndep_cliquePoly (A B : Nat) (n : Nat) :
    cliquePoly (globeRotIndep A B) n =
      (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
      (if n = 1 then (2 * B : Int) else 0) := by
  have hpref := count_cliques_complete_prefix (globeRotIndep A B) (A + 1) (by omega)
    (fun u v hu hv hne => by simp only [globeRotIndep, decide_eq_true_eq]; exact ⟨hne, hu, hv⟩)
    (fun u v hu hv => by simp only [globeRotIndep, decide_eq_false_iff_not]; omega)
    0 (Nat.zero_le _) n
  rw [Nat.sub_zero] at hpref
  -- Compute `((cliquesFrom (globeRotIndep A B) (A + 1)).filter (fun c => c.length == n)).length`
  have htail : ∀ n : Nat, n ≠ 0 →
      ((cliquesFrom (globeRotIndep A B) (A + 1)).filter (fun c => c.length == n)).length =
        if n = 1 then 2 * B else 0 := by
    intro n hn0
    cases n with
    | zero => exact False.elim (hn0 rfl)
    | succ r =>
      cases r with
      | zero =>
        simp only [↓reduceIte]
        have hnd := list_nodup_filter (fun c : List (Fin ((A + 1) + 2 * B)) => c.length == 1)
          (cliquesFrom_nodup (globeRotIndep A B) (A + 1))
        let target : List (List (Fin ((A + 1) + 2 * B))) :=
          (List.range (2 * B)).attach.map (fun ⟨j, hj⟩ => [⟨A + 1 + j, by have := List.mem_range.mp hj; omega⟩])
        have hnd_t : target.Nodup := by
          apply list_nodup_map
          · intro x _ y _ hxy
            have h1 := (List.cons.inj hxy).1
            have h2 := congrArg Fin.val h1
            dsimp only at h2
            exact Subtype.ext (by omega)
          · exact list_nodup_attach (list_nodup_range (2 * B))
        have hperm : ((cliquesFrom (globeRotIndep A B) (A + 1)).filter (fun c => c.length == 1)).Perm target := by
          rw [List.perm_ext_iff_of_nodup hnd hnd_t]
          intro c
          simp only [List.mem_filter, mem_cliquesFrom_iff, beq_iff_eq, target, List.mem_map,
            List.mem_attach, true_and, Subtype.exists, List.mem_range]
          constructor
          · rintro ⟨⟨_, hge⟩, hlen⟩
            cases c with
            | nil => simp only [List.length_nil] at hlen; omega
            | cons x xs =>
              cases xs with
              | cons _ _ => simp only [List.length_cons] at hlen; omega
              | nil =>
                have hx := hge x List.mem_cons_self
                exact ⟨x.val - (A + 1), by have := x.isLt; omega, congrArg (fun y => [y]) (Fin.ext (by dsimp only; omega))⟩
          · rintro ⟨j, hj, rfl⟩
            simp only [IsClique]
            refine ⟨⟨⟨(fun _ hx => nomatch hx), trivial⟩, fun x hx => ?_⟩, rfl⟩
            rw [List.mem_singleton] at hx; subst hx; dsimp only; omega
        rw [hperm.length_eq]
        simp only [target, List.length_map, List.length_attach, List.length_range]
      | succ r =>
        have hne1 : r + 2 ≠ 1 := by omega
        rw [if_neg hne1]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro c hc hlen
        rw [beq_iff_eq] at hlen
        have h := (mem_cliquesFrom_iff (globeRotIndep A B) (A + 1) c).mp hc
        cases c with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons x xs =>
          cases xs with
          | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
          | cons y _ =>
            have hIxy := (h.1.1 y List.mem_cons_self).2
            have hx := h.2 x List.mem_cons_self
            simp only [globeRotIndep, decide_eq_true_eq] at hIxy
            omega
  unfold cliquePoly allCliques
  rw [hpref]
  cases n with
  | zero => simp only [↓reduceIte, Nat.add_zero, Nat.zero_mod]; exact (Int.sub_zero _).symm
  | succ r =>
    have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    rw [if_neg hne0, htail (r + 1) hne0]
    cases r with
    | zero =>
      simp only [↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < 2), Nat.one_ne_zero]
      omega
    | succ r =>
      have hne1 : r + 2 ≠ 1 := by omega
      simp only [if_neg hne1, Nat.add_zero, Int.sub_zero]

private theorem globeFullIndep_cliquePoly (A B : Nat) (hB : 0 < B) (n : Nat) :
    cliquePoly (globeFullIndep A B) n =
      (if n % 2 = 0 then (natChoose (A + 1) n : Int) else -(natChoose (A + 1) n : Int)) -
      (if n = 1 then (2 * B : Int) else 0) +
      (if n = 2 then (B : Int) else 0) := by
  have hpref := count_cliques_complete_prefix (globeFullIndep A B) (A + 1) (by omega)
    (fun u v hu hv hne => by simp only [globeFullIndep, decide_eq_true_eq]; exact ⟨hne, Or.inl ⟨hu, hv⟩⟩)
    (fun u v hu hv => by simp only [globeFullIndep, decide_eq_false_iff_not]; omega)
    0 (Nat.zero_le _) n
  rw [Nat.sub_zero] at hpref
  have htail : ∀ n : Nat, n ≠ 0 →
      ((cliquesFrom (globeFullIndep A B) (A + 1)).filter (fun c => c.length == n)).length =
        if n = 1 then 2 * B else if n = 2 then B else 0 := by
    intro n hn0
    cases n with
    | zero => exact False.elim (hn0 rfl)
    | succ r =>
      cases r with
      | zero =>
        simp only [↓reduceIte]
        have hnd := list_nodup_filter (fun c : List (Fin ((A + 1) + 2 * B)) => c.length == 1)
          (cliquesFrom_nodup (globeFullIndep A B) (A + 1))
        let target : List (List (Fin ((A + 1) + 2 * B))) :=
          (List.range (2 * B)).attach.map (fun ⟨j, hj⟩ => [⟨A + 1 + j, by have := List.mem_range.mp hj; omega⟩])
        have hnd_t : target.Nodup := by
          apply list_nodup_map
          · intro x _ y _ hxy
            have h2 := congrArg Fin.val (List.cons.inj hxy).1
            dsimp only at h2; exact Subtype.ext (by omega)
          · exact list_nodup_attach (list_nodup_range (2 * B))
        have hperm : ((cliquesFrom (globeFullIndep A B) (A + 1)).filter (fun c => c.length == 1)).Perm target := by
          rw [List.perm_ext_iff_of_nodup hnd hnd_t]
          intro c
          simp only [List.mem_filter, mem_cliquesFrom_iff, beq_iff_eq, target, List.mem_map,
            List.mem_attach, true_and, Subtype.exists, List.mem_range]
          constructor
          · rintro ⟨⟨_, hge⟩, hlen⟩
            cases c with
            | nil => simp only [List.length_nil] at hlen; omega
            | cons x xs =>
              cases xs with
              | cons _ _ => simp only [List.length_cons] at hlen; omega
              | nil =>
                have hx := hge x List.mem_cons_self
                exact ⟨x.val - (A + 1), by have := x.isLt; omega, congrArg (fun y => [y]) (Fin.ext (by dsimp only; omega))⟩
          · rintro ⟨j, hj, rfl⟩
            simp only [IsClique]
            refine ⟨⟨⟨(fun _ hx => nomatch hx), trivial⟩, fun x hx => ?_⟩, rfl⟩
            rw [List.mem_singleton] at hx; subst hx; dsimp only; omega
        rw [hperm.length_eq]
        simp only [target, List.length_map, List.length_attach, List.length_range]
      | succ r =>
        cases r with
        | zero =>
          simp only [Nat.reduceEqDiff, ↓reduceIte]
          have hnd := list_nodup_filter (fun c : List (Fin ((A + 1) + 2 * B)) => c.length == 2)
            (cliquesFrom_nodup (globeFullIndep A B) (A + 1))
          let target : List (List (Fin ((A + 1) + 2 * B))) :=
            (List.range B).attach.map (fun ⟨j, hj⟩ =>
              [⟨A + 1 + j, by have := List.mem_range.mp hj; omega⟩,
               ⟨A + 1 + (j + B), by have := List.mem_range.mp hj; omega⟩])
          have hnd_t : target.Nodup := by
            apply list_nodup_map
            · intro x _ y _ hxy
              have h2 := congrArg Fin.val (List.cons.inj hxy).1
              dsimp only at h2; exact Subtype.ext (by omega)
            · exact list_nodup_attach (list_nodup_range B)
          have hperm : ((cliquesFrom (globeFullIndep A B) (A + 1)).filter (fun c => c.length == 2)).Perm target := by
            rw [List.perm_ext_iff_of_nodup hnd hnd_t]
            intro c
            simp only [List.mem_filter, mem_cliquesFrom_iff, beq_iff_eq, target, List.mem_map,
              List.mem_attach, true_and, Subtype.exists, List.mem_range]
            constructor
            · rintro ⟨⟨hclq, hge⟩, hlen⟩
              cases c with
              | nil => simp only [List.length_nil] at hlen; omega
              | cons x xs =>
                cases xs with
                | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
                | cons y ys =>
                  cases ys with
                  | cons _ _ => simp only [List.length_cons] at hlen; omega
                  | nil =>
                    have hxy := hclq.1 y List.mem_cons_self
                    have hxge := hge x List.mem_cons_self
                    have hyge := hge y (List.mem_cons_of_mem x List.mem_cons_self)
                    have hIxy := hxy.2
                    simp only [globeFullIndep, decide_eq_true_eq] at hIxy
                    rcases hIxy.2 with ⟨h1, _⟩ | ⟨_, _, hmod⟩
                    · omega
                    · have hylt : y.val - (A + 1) < 2 * B := by have := y.isLt; omega
                      have hxlt : x.val - (A + 1) < B := by
                        by_cases hxB : x.val - (A + 1) < B
                        · exact hxB
                        · exfalso
                          have hm : (x.val - (A + 1) + B) % (2 * B) = x.val - (A + 1) + B - 2 * B := by
                            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := x.isLt; omega)]
                          rw [hm] at hmod; omega
                      have hy_eq : y.val = A + 1 + (x.val - (A + 1) + B) := by
                        rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
                      refine ⟨x.val - (A + 1), hxlt, ?_⟩
                      congr 1
                      · exact Fin.ext (by dsimp only; omega)
                      · congr 1; exact Fin.ext hy_eq.symm
            · rintro ⟨j, hj, rfl⟩
              simp only [IsClique]
              refine ⟨⟨⟨fun b hb => ?_, ⟨(fun _ hx => nomatch hx), trivial⟩⟩, fun z hz => ?_⟩, rfl⟩
              · rw [List.mem_singleton] at hb; subst hb
                refine ⟨by dsimp only; omega, ?_⟩
                simp only [globeFullIndep, decide_eq_true_eq]
                refine ⟨by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
                have h1 : A + 1 + j - (A + 1) + B = j + B := by omega
                have h2 : A + 1 + (j + B) - (A + 1) = j + B := by omega
                rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
              · cases hz with
                | head => dsimp only; omega
                | tail _ h2 => cases h2 with | head => dsimp only; omega | tail _ h3 => exact nomatch h3
          rw [hperm.length_eq]
          simp only [target, List.length_map, List.length_attach, List.length_range]
        | succ r =>
          have hne1 : r + 3 ≠ 1 := by omega
          have hne2 : r + 3 ≠ 2 := by omega
          simp only [if_neg hne1, if_neg hne2]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc hlen
          rw [beq_iff_eq] at hlen
          have h := (mem_cliquesFrom_iff (globeFullIndep A B) (A + 1) c).mp hc
          cases c with
          | nil => simp only [List.length_nil] at hlen; omega
          | cons x xs =>
            cases xs with
            | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
            | cons y ys =>
              cases ys with
              | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
              | cons z _ =>
                have hxy := h.1.1 y List.mem_cons_self
                have hxz := h.1.1 z (List.mem_cons_of_mem y List.mem_cons_self)
                have hyz := h.1.2.1 z List.mem_cons_self
                have hxge := h.2 x List.mem_cons_self
                have hIxy := hxy.2
                have hIxz := hxz.2
                simp only [globeFullIndep, decide_eq_true_eq] at hIxy hIxz
                rcases hIxy.2 with ⟨h1, _⟩ | ⟨_, _, hm1⟩
                · omega
                · rcases hIxz.2 with ⟨h1, _⟩ | ⟨_, _, hm2⟩
                  · omega
                  · have hlt : y.val < z.val := hyz.1
                    omega
  unfold cliquePoly allCliques
  rw [hpref]
  cases n with
  | zero => simp only [↓reduceIte, Nat.add_zero, Nat.zero_mod, Nat.reduceEqDiff]; rw [Int.sub_zero, Int.add_zero]
  | succ r =>
    have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
    rw [if_neg hne0, htail (r + 1) hne0]
    cases r with
    | zero =>
      simp only [↓reduceIte, Nat.reduceEqDiff, Nat.mod_eq_of_lt (by omega : 1 < 2), Nat.one_ne_zero,
        Int.add_zero]
      omega
    | succ r =>
      cases r with
      | zero =>
        simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.mod_self, Int.sub_zero]
        omega
      | succ r =>
        have hne1 : r + 3 ≠ 1 := by omega
        have hne2 : r + 3 ≠ 2 := by omega
        simp only [if_neg hne1, if_neg hne2, Nat.add_zero, Int.sub_zero, Int.add_zero]

/-! ## 6. Manin Matrices vs Cartier–Foata Matrices & Non-Commutative Cramer Rule (Part 4) -/

/-- Explicit `2 × 2` integer matrices as a concrete non-commutative ring witness. -/
private structure Mat2Int where
  a : Int
  b : Int
  c : Int
  d : Int

private theorem Mat2Int.ext {x y : Mat2Int} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

private def Mat2Int.add (x y : Mat2Int) : Mat2Int :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

private def Mat2Int.neg (x : Mat2Int) : Mat2Int :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

private def Mat2Int.mul (x y : Mat2Int) : Mat2Int :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

private local instance : Ring Mat2Int where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add := Mat2Int.add
  neg := Mat2Int.neg
  mul := Mat2Int.mul
  nsmul n x := ⟨(n : Int) * x.a, (n : Int) * x.b, (n : Int) * x.c, (n : Int) * x.d⟩
  zsmul z x := ⟨z * x.a, z * x.b, z * x.c, z * x.d⟩
  add_assoc x y z := Mat2Int.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add x := Mat2Int.ext (Int.zero_add _) (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  add_zero x := Mat2Int.ext (Int.add_zero _) (Int.add_zero _) (Int.add_zero _) (Int.add_zero _)
  add_comm x y := Mat2Int.ext (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  neg_add_cancel x := Mat2Int.ext (Int.add_left_neg _) (Int.add_left_neg _) (Int.add_left_neg _) (Int.add_left_neg _)
  nsmul_zero x := Mat2Int.ext (Int.zero_mul _) (Int.zero_mul _) (Int.zero_mul _) (Int.zero_mul _)
  nsmul_succ n x := Mat2Int.ext
    (by change ((n + 1 : Nat) : Int) * x.a = (n : Int) * x.a + x.a; rw [Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change ((n + 1 : Nat) : Int) * x.b = (n : Int) * x.b + x.b; rw [Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change ((n + 1 : Nat) : Int) * x.c = (n : Int) * x.c + x.c; rw [Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change ((n + 1 : Nat) : Int) * x.d = (n : Int) * x.d + x.d; rw [Int.natCast_succ, Int.add_mul, Int.one_mul])
  zsmul_zero' x := Mat2Int.ext (Int.zero_mul _) (Int.zero_mul _) (Int.zero_mul _) (Int.zero_mul _)
  zsmul_succ' n x := Mat2Int.ext
    (by change (Int.ofNat n.succ) * x.a = (Int.ofNat n) * x.a + x.a; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change (Int.ofNat n.succ) * x.b = (Int.ofNat n) * x.b + x.b; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change (Int.ofNat n.succ) * x.c = (Int.ofNat n) * x.c + x.c; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_succ, Int.add_mul, Int.one_mul])
    (by change (Int.ofNat n.succ) * x.d = (Int.ofNat n) * x.d + x.d; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_succ, Int.add_mul, Int.one_mul])
  zsmul_neg' n x := Mat2Int.ext
    (by change (Int.negSucc n) * x.a = -((Int.ofNat n.succ) * x.a); rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.natCast_succ, Int.neg_mul])
    (by change (Int.negSucc n) * x.b = -((Int.ofNat n.succ) * x.b); rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.natCast_succ, Int.neg_mul])
    (by change (Int.negSucc n) * x.c = -((Int.ofNat n.succ) * x.c); rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.natCast_succ, Int.neg_mul])
    (by change (Int.negSucc n) * x.d = -((Int.ofNat n.succ) * x.d); rw [Int.negSucc_eq, Int.ofNat_eq_natCast, Int.natCast_succ, Int.neg_mul])
  left_distrib x y z := Mat2Int.ext
    (by change x.a * (y.a + z.a) + x.b * (y.c + z.c) = (x.a * y.a + x.b * y.c) + (x.a * z.a + x.b * z.c); rw [Int.mul_add, Int.mul_add]; omega)
    (by change x.a * (y.b + z.b) + x.b * (y.d + z.d) = (x.a * y.b + x.b * y.d) + (x.a * z.b + x.b * z.d); rw [Int.mul_add, Int.mul_add]; omega)
    (by change x.c * (y.a + z.a) + x.d * (y.c + z.c) = (x.c * y.a + x.d * y.c) + (x.c * z.a + x.d * z.c); rw [Int.mul_add, Int.mul_add]; omega)
    (by change x.c * (y.b + z.b) + x.d * (y.d + z.d) = (x.c * y.b + x.d * y.d) + (x.c * z.b + x.d * z.d); rw [Int.mul_add, Int.mul_add]; omega)
  right_distrib x y z := Mat2Int.ext
    (by change (x.a + y.a) * z.a + (x.b + y.b) * z.c = (x.a * z.a + x.b * z.c) + (y.a * z.a + y.b * z.c); rw [Int.add_mul, Int.add_mul]; omega)
    (by change (x.a + y.a) * z.b + (x.b + y.b) * z.d = (x.a * z.b + x.b * z.d) + (y.a * z.b + y.b * z.d); rw [Int.add_mul, Int.add_mul]; omega)
    (by change (x.c + y.c) * z.a + (x.d + y.d) * z.c = (x.c * z.a + x.d * z.c) + (y.c * z.a + y.d * z.c); rw [Int.add_mul, Int.add_mul]; omega)
    (by change (x.c + y.c) * z.b + (x.d + y.d) * z.d = (x.c * z.b + x.d * z.d) + (y.c * z.b + y.d * z.d); rw [Int.add_mul, Int.add_mul]; omega)
  zero_mul x := Mat2Int.ext
    (by change 0 * x.a + 0 * x.c = 0; rw [Int.zero_mul, Int.zero_mul, Int.add_zero])
    (by change 0 * x.b + 0 * x.d = 0; rw [Int.zero_mul, Int.zero_mul, Int.add_zero])
    (by change 0 * x.a + 0 * x.c = 0; rw [Int.zero_mul, Int.zero_mul, Int.add_zero])
    (by change 0 * x.b + 0 * x.d = 0; rw [Int.zero_mul, Int.zero_mul, Int.add_zero])
  mul_zero x := Mat2Int.ext
    (by change x.a * 0 + x.b * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.add_zero])
    (by change x.a * 0 + x.b * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.add_zero])
    (by change x.c * 0 + x.d * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.add_zero])
    (by change x.c * 0 + x.d * 0 = 0; rw [Int.mul_zero, Int.mul_zero, Int.add_zero])
  mul_assoc x y z := Mat2Int.ext
    (by change (x.a * y.a + x.b * y.c) * z.a + (x.a * y.b + x.b * y.d) * z.c = x.a * (y.a * z.a + y.b * z.c) + x.b * (y.c * z.a + y.d * z.c); simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
    (by change (x.a * y.a + x.b * y.c) * z.b + (x.a * y.b + x.b * y.d) * z.d = x.a * (y.a * z.b + y.b * z.d) + x.b * (y.c * z.b + y.d * z.d); simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
    (by change (x.c * y.a + x.d * y.c) * z.a + (x.c * y.b + x.d * y.d) * z.c = x.c * (y.a * z.a + y.b * z.c) + x.d * (y.c * z.a + y.d * z.c); simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
    (by change (x.c * y.a + x.d * y.c) * z.b + (x.c * y.b + x.d * y.d) * z.d = x.c * (y.a * z.b + y.b * z.d) + x.d * (y.c * z.b + y.d * z.d); simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
  one_mul x := Mat2Int.ext
    (by change 1 * x.a + 0 * x.c = x.a; rw [Int.one_mul, Int.zero_mul, Int.add_zero])
    (by change 1 * x.b + 0 * x.d = x.b; rw [Int.one_mul, Int.zero_mul, Int.add_zero])
    (by change 0 * x.a + 1 * x.c = x.c; rw [Int.zero_mul, Int.one_mul, Int.zero_add])
    (by change 0 * x.b + 1 * x.d = x.d; rw [Int.zero_mul, Int.one_mul, Int.zero_add])
  mul_one x := Mat2Int.ext
    (by change x.a * 1 + x.b * 0 = x.a; rw [Int.mul_one, Int.mul_zero, Int.add_zero])
    (by change x.a * 0 + x.b * 1 = x.b; rw [Int.mul_zero, Int.mul_one, Int.zero_add])
    (by change x.c * 1 + x.d * 0 = x.c; rw [Int.mul_one, Int.mul_zero, Int.add_zero])
    (by change x.c * 0 + x.d * 1 = x.d; rw [Int.mul_zero, Int.mul_one, Int.zero_add])

private theorem part4_manin :
    (∀ (n : Nat) (R : Type) [Ring R] (M : Fin n → Fin n → R),
      IsRowCommuting M → IsManinMatrix M) ∧
    (∃ (R : Type) (_ : Ring R) (M : Fin 2 → Fin 2 → R),
      IsManinMatrix M ∧ ¬ IsRowCommuting M) ∧
    (∀ (R : Type) [Ring R] (M : Fin 2 → Fin 2 → R),
      IsManinMatrix M →
      colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0 ∧
      ∀ i j : Fin 2, matMul2 (adj2 M) M i j = if i = j then colDet2 M else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Row-commuting implies Manin
    intro n R _ M hrc
    constructor
    · intro i j k
      by_cases hij : i = j
      · subst hij; rfl
      · exact hrc i j k k hij
    · intro i j k l
      by_cases hij : i = j
      · subst hij; rfl
      · rw [hrc i j k l hij, hrc j i k l (Ne.symm hij), sub_self, sub_self]
  · -- Strictness witness: `M = [[E₁₁, E₁₂], [E₁₁, E₁₂]]` over `Mat2Int`
    let e11 : Mat2Int := ⟨1, 0, 0, 0⟩
    let e12 : Mat2Int := ⟨0, 1, 0, 0⟩
    let M : Fin 2 → Fin 2 → Mat2Int := fun _ j => if j.val = 0 then e11 else e12
    refine ⟨Mat2Int, inferInstance, M, ⟨?_, ?_⟩, ?_⟩
    · intro i j k
      simp only [M]
    · intro i j k l
      simp only [M]
    · intro hrc
      have h := hrc 0 1 0 1 (by decide)
      have hb := congrArg Mat2Int.b h
      have h10 : (1 : Int) = 0 := hb
      omega
  · -- Exact 2×2 non-commutative Manin Cramer rule
    intro R _ M ⟨hcol, hcross⟩
    have h01_cross : M 0 0 * M 1 1 - M 1 1 * M 0 0 = M 1 0 * M 0 1 - M 0 1 * M 1 0 :=
      hcross 0 1 0 1
    have hdet_eq : colDet2 M = M 1 1 * M 0 0 - M 0 1 * M 1 0 := by
      unfold colDet2
      have h1 : (M 0 0 * M 1 1 - M 1 1 * M 0 0) + M 1 1 * M 0 0 = M 0 0 * M 1 1 :=
        sub_add_cancel _ _
      have h2 : M 0 0 * M 1 1 - M 1 0 * M 0 1 =
          ((M 1 0 * M 0 1 - M 0 1 * M 1 0) + M 1 1 * M 0 0) - M 1 0 * M 0 1 := by
        rw [← h01_cross, h1]
      rw [h2]
      have hsub : ∀ x y z : R, (x - y + z) - x = z - y := by
        intro x y z
        -- In `Ring R`, `sub_eq_add_neg` and `add_comm`
        simp only [sub_eq_add_neg]
        calc x + -y + z + -x = x + (-y + z) + -x := by rw [add_assoc x (-y) z]
          _ = x + (z + -y) + -x := by rw [add_comm (-y) z]
          _ = x + ((z + -y) + -x) := by rw [add_assoc]
          _ = x + (-x + (z + -y)) := by rw [add_comm (z + -y) (-x)]
          _ = (x + -x) + (z + -y) := by rw [← add_assoc]
          _ = z + -y := by rw [add_neg_cancel, zero_add]
      -- Wait: `x = M 1 0 * M 0 1`, `y = M 0 1 * M 1 0`, `z = M 1 1 * M 0 0`
      exact hsub (M 1 0 * M 0 1) (M 0 1 * M 1 0) (M 1 1 * M 0 0)
    refine ⟨hdet_eq, fun i j => ?_⟩
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | _, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    have hj : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | _, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [matMul2, adj2, Fin.val_zero, Fin.val_one, neg_mul, ← sub_eq_add_neg, ↓reduceIte, hdet_eq]
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [matMul2, adj2, Fin.val_zero, Fin.val_one, neg_mul, if_neg hne]
      rw [hcol 1 0 1, add_neg_cancel]
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [matMul2, adj2, Fin.val_zero, Fin.val_one, neg_mul, if_neg hne]
      rw [hcol 1 0 0, neg_add_cancel]
    · simp only [matMul2, adj2, Fin.val_zero, Fin.val_one, neg_mul, ↓reduceIte, colDet2, sub_eq_add_neg, add_comm]

private theorem main_proof : type_of% @OMA.S_mo_462618.main := by
  refine ⟨?_, ?_, ?_, part4_manin⟩
  · intro N I hI
    exact ⟨part1_bijection I hI, part1_generating_fn I hI⟩
  · intro N I G gen hI hresp
    exact part2_diameter_bound I G gen hI hresp
  · intro A B hB
    refine ⟨?_, globeRot_comm hB, ?_, globeRotIndep_isIndep A B, globeFullIndep_isIndep A B hB,
      globeGen_respects_rotIndep A B hB, globeGen_respects_fullIndep A B hB,
      globeRotIndep_cliquePoly A B, globeFullIndep_cliquePoly A B hB⟩
    · intro k
      refine ⟨?_, ?_⟩
      · intro p
        rw [iterFun_globeRot]
        by_cases h : p.1 = k
        · rw [if_pos h]
          refine Prod.ext rfl (Fin.ext ?_)
          dsimp only
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
        · rw [if_neg h]
      · intro t ht0 htlt
        refine ⟨(k, ⟨0, by omega⟩), fun heq => ?_⟩
        rw [iterFun_globeRot, if_pos rfl] at heq
        have hval := congrArg (fun q => q.2.val) heq
        dsimp only at hval
        rw [Nat.zero_add, Nat.mod_eq_of_lt htlt] at hval
        omega
    · intro m
      exact ⟨globeFlip_invol hB m, globeFlip_nontriv hB m, globeFlip_opposite_comm hB m⟩

end OMA.P_mo_462618

theorem OMA.solution : type_of% @OMA.S_mo_462618.main := OMA.P_mo_462618.main_proof
