import OMAStatements.S_mo_296456

open OMA.S_mo_296456

namespace OMA.P_mo_296456

/-! ## Section 1: Basic List, Magma, Rotate, Conjugate, and Lexicographic Order Lemmas -/

private theorem length_pos_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

private theorem dropLast_append_getLast {α : Type} {l : List α} (h : l ≠ []) :
    l.dropLast ++ [l.getLast h] = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hr : b :: rest' ≠ [] := by simp
      simp only [List.dropLast_cons_of_ne_nil hr, List.getLast_cons hr, List.cons_append]
      exact congrArg (a :: ·) (ih hr)

private theorem len_pos {α : Type} (t : Magma α) : 0 < t.len := by
  induction t with
  | leaf _ => simp [Magma.len]
  | node u _ ihu _ => simp [Magma.len]; omega

private theorem foliage_length {α : Type} (t : Magma α) : t.foliage.length = t.len := by
  induction t with
  | leaf _ => rfl
  | node u v ihu ihv => simp [Magma.foliage, Magma.len, ihu, ihv]

private theorem foliage_ne_nil {α : Type} (t : Magma α) : t.foliage ≠ [] := by
  intro h
  have hlen := foliage_length t
  rw [h] at hlen
  have hpos := len_pos t
  simp at hlen
  omega

private theorem rotate_length {α : Type} (w : List α) (i : Nat) :
    (rotate w i).length = w.length := by
  unfold rotate
  simp
  omega

private theorem rotate_zero {α : Type} (w : List α) : rotate w 0 = w := by
  simp [rotate]

private theorem rotate_getElem {α : Type} (w : List α) (i m : Nat) (hi : i ≤ w.length)
    (hm : m < (rotate w i).length) :
    (rotate w i)[m] = w[(i + m) % w.length]'(by
      have hlen : w.length > 0 := by
        rw [rotate_length] at hm; omega
      exact Nat.mod_lt _ hlen) := by
  have hm' : m < w.length := by rw [rotate_length] at hm; exact hm
  have hm_app : m < (w.drop i ++ w.take i).length := hm
  change (w.drop i ++ w.take i)[m]'hm_app = _
  by_cases hlt : m < w.length - i
  · have h1 : m < (w.drop i).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_drop]
    congr 1
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have h1 : (w.drop i).length ≤ m := by simp; omega
    rw [List.getElem_append_right h1, List.getElem_take]
    congr 1
    have hd : (w.drop i).length = w.length - i := by simp
    rw [hd]
    have hsum : i + m = w.length + (m - (w.length - i)) := by omega
    rw [hsum, Nat.add_mod_left]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem rotate_rotate {α : Type} (w : List α) (i j : Nat)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (hne : w ≠ []) :
    rotate (rotate w i) j = rotate w ((i + j) % w.length) := by
  have hpos : 0 < w.length := length_pos_of_ne_nil hne
  apply List.ext_getElem
  · simp [rotate_length]
  · intro m h1 h2
    have hj' : j ≤ (rotate w i).length := by rw [rotate_length]; exact hj
    rw [rotate_getElem (rotate w i) j m hj' h1]
    have hm' : (j + m) % (rotate w i).length < (rotate w i).length := by
      apply Nat.mod_lt; rw [rotate_length]; exact hpos
    rw [rotate_getElem w i ((j + m) % (rotate w i).length) hi hm']
    rw [rotate_getElem w ((i + j) % w.length) m (Nat.le_of_lt (Nat.mod_lt _ hpos)) h2]
    congr 1
    rw [rotate_length]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((i + j) % w.length) m, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc]

private theorem conjugate_refl {α : Type} (u : List α) : Conjugate u u :=
  ⟨[], u, by simp, by simp⟩

private theorem conjugate_symm {α : Type} {u v : List α} (h : Conjugate u v) :
    Conjugate v u := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨q, p, rfl, rfl⟩

private theorem conjugate_length {α : Type} {u v : List α} (h : Conjugate u v) :
    u.length = v.length := by
  rcases h with ⟨p, q, rfl, rfl⟩
  simp [Nat.add_comm]

private theorem conjugate_count {α : Type} [BEq α] {u v : List α} (h : Conjugate u v) (a : α) :
    u.count a = v.count a := by
  rcases h with ⟨p, q, rfl, rfl⟩
  simp [List.count_append, Nat.add_comm]

private theorem conjugate_mem_iff {α : Type} {u v : List α} (h : Conjugate u v) (a : α) :
    a ∈ u ↔ a ∈ v := by
  rcases h with ⟨p, q, rfl, rfl⟩
  simp [or_comm]

private theorem conjugate_rotate {α : Type} (w : List α) (i : Nat) :
    Conjugate w (rotate w i) :=
  ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, rfl⟩

private theorem conjugate_iff_rotate {α : Type} {u v : List α} (hne : u ≠ []) :
    Conjugate u v ↔ ∃ i, i < u.length ∧ rotate u i = v := by
  constructor
  · rintro ⟨p, q, rfl, rfl⟩
    by_cases hp : p.length < (p ++ q).length
    · refine ⟨p.length, hp, ?_⟩
      simp [rotate]
    · have hq : q = [] := by
        cases q with
        | nil => rfl
        | cons _ _ => simp at hp
      subst hq
      refine ⟨0, length_pos_of_ne_nil hne, ?_⟩
      simp [rotate]
  · rintro ⟨i, _, rfl⟩
    exact conjugate_rotate u i

private theorem conjugate_trans {α : Type} {u v w : List α}
    (h1 : Conjugate u v) (h2 : Conjugate v w) : Conjugate u w := by
  cases u with
  | nil =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero (conjugate_length h1).symm
    subst hv
    exact h2
  | cons a as =>
    have hu : a :: as ≠ [] := by simp
    have hv : v ≠ [] := by
      intro h; rw [h] at h1; exact hu (List.eq_nil_of_length_eq_zero (conjugate_length h1))
    rw [conjugate_iff_rotate hu] at h1
    rw [conjugate_iff_rotate hv] at h2
    rcases h1 with ⟨i, hi, rfl⟩
    rcases h2 with ⟨j, hj, rfl⟩
    rw [rotate_length] at hj
    rw [rotate_rotate (a :: as) i j (Nat.le_of_lt hi) (Nat.le_of_lt hj) hu]
    exact conjugate_rotate (a :: as) ((i + j) % (a :: as).length)

private theorem conjugate_map {α β : Type} (f : α → β) {u v : List α} (h : Conjugate u v) :
    Conjugate (u.map f) (v.map f) := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨p.map f, q.map f, by simp, by simp⟩

private theorem conjugate_flatMap {α β : Type} (f : α → List β) {u v : List α} (h : Conjugate u v) :
    Conjugate (u.flatMap f) (v.flatMap f) := by
  rcases h with ⟨p, q, rfl, rfl⟩
  exact ⟨p.flatMap f, q.flatMap f, by simp, by simp⟩

private theorem lexLt_irrefl {k : Nat} (u : List (Fin k)) : lexLt u u = false := by
  induction u with
  | nil => rfl
  | cons a as ih => simp [lexLt, ih]

private theorem lexLt_trans {k : Nat} {u v w : List (Fin k)}
    (h1 : lexLt u v = true) (h2 : lexLt v w = true) : lexLt u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [lexLt] at h1
    | cons _ _ =>
      cases w with
      | nil => simp [lexLt] at h2
      | cons _ _ => rfl
  | cons a as ih =>
    cases v with
    | nil => simp [lexLt] at h1
    | cons b bs =>
      cases w with
      | nil => simp [lexLt] at h2
      | cons c cs =>
        simp only [lexLt] at h1 h2 ⊢
        split at h1
        · split at h2
          · rw [if_pos (by omega)]
          · split at h2
            · simp at h2
            · rw [if_pos (by omega)]
        · split at h1
          · simp at h1
          · split at h2
            · rw [if_pos (by omega)]
            · split at h2
              · simp at h2
              · rw [if_neg (by omega), if_neg (by omega)]
                exact ih h1 h2

private theorem lexLt_trichotomy {k : Nat} (u v : List (Fin k)) :
    u = v ∨ lexLt u v = true ∨ lexLt v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons _ _ => exact Or.inr (Or.inl rfl)
  | cons a as ih =>
    cases v with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      by_cases hab : a.val < b.val
      · exact Or.inr (Or.inl (by simp [lexLt, hab]))
      · by_cases hba : b.val < a.val
        · exact Or.inr (Or.inr (by simp [lexLt, hba]))
        · have heq : a = b := Fin.ext (by omega)
          subst heq
          rcases ih bs with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by simp [lexLt, h1]))
          · exact Or.inr (Or.inr (by simp [lexLt, h2]))

/-! ## Section 2: Primitive Lists and Lyndon Rotations -/

private def Primitive {α : Type} (cs : List α) : Prop :=
  cs ≠ [] ∧ ∀ k, 0 < k → k < cs.length → rotate cs k ≠ cs

private theorem primitive_singleton {α : Type} (x : α) : Primitive [x] :=
  ⟨by simp, fun k _ hk2 => by simp at hk2; omega⟩

private theorem primitive_of_conjugate {α : Type} {u v : List α}
    (hconj : Conjugate u v) (hprim : Primitive u) : Primitive v := by
  rcases hprim with ⟨hne, hrot⟩
  have hvne : v ≠ [] := by
    intro h; rw [h] at hconj; exact hne (List.eq_nil_of_length_eq_zero (conjugate_length hconj))
  refine ⟨hvne, fun k hk1 hk2 heq => ?_⟩
  rw [conjugate_iff_rotate hne] at hconj
  rcases hconj with ⟨i, hi, rfl⟩
  rw [rotate_length] at hk2
  rw [rotate_rotate u i k (Nat.le_of_lt hi) (Nat.le_of_lt hk2) hne] at heq
  have hpos : 0 < u.length := length_pos_of_ne_nil hne
  have h1 : rotate (rotate u ((i + k) % u.length)) (u.length - i) =
      rotate (rotate u i) (u.length - i) := by rw [heq]
  rw [rotate_rotate u ((i + k) % u.length) (u.length - i)
      (Nat.le_of_lt (Nat.mod_lt _ hpos)) (by omega) hne] at h1
  rw [rotate_rotate u i (u.length - i) (Nat.le_of_lt hi) (by omega) hne] at h1
  have hleft : ((i + k) % u.length + (u.length - i)) % u.length = k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i + k + (u.length - i) = u.length + k := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hk2
  have hright : (i + (u.length - i)) % u.length = 0 := by
    have hsum : i + (u.length - i) = u.length := by omega
    rw [hsum, Nat.mod_self]
  rw [hleft, hright, rotate_zero] at h1
  exact hrot k hk1 hk2 h1

private theorem primitive_of_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    {u : List α} (h : Primitive u) : Primitive (u.map f) := by
  refine ⟨by simp [h.1], fun k hk1 hk2 heq => ?_⟩
  rw [List.length_map] at hk2
  have hrot : (rotate u k).map f = u.map f := by
    simpa [rotate, List.map_append, List.map_drop, List.map_take] using heq
  have hEq : rotate u k = u := by
    apply List.ext_getElem (rotate_length u k)
    intro i h1 h2
    have hget : ((rotate u k).map f)[i]'(by simp; exact h1) = (u.map f)[i]'(by simp; exact h2) := by
      simp [hrot]
    simp only [List.getElem_map] at hget
    exact hf _ _ hget
  exact h.2 k hk1 hk2 hEq

private theorem primitive_of_map_inv {α β : Type} (f : α → β) {u : List α}
    (h : Primitive (u.map f)) : Primitive u := by
  refine ⟨fun hu => h.1 (by simp [hu]), fun k hk1 hk2 heq => ?_⟩
  have hrot : rotate (u.map f) k = u.map f := by
    simp [rotate, ← List.map_drop, ← List.map_take, ← List.map_append]
    exact congrArg (List.map f) heq
  exact h.2 k hk1 (by simp [hk2]) hrot

private theorem primitive_of_lyndon {k : Nat} {w : List (Fin k)} (h : IsLyndon w) :
    Primitive w := by
  refine ⟨h.1, fun i hi1 hi2 heq => ?_⟩
  have hlt := h.2 i hi1 hi2
  rw [heq, lexLt_irrefl] at hlt
  exact Bool.false_ne_true hlt

private theorem lyndon_unique_of_conjugate {k : Nat} {u v : List (Fin k)}
    (hu : IsLyndon u) (hv : IsLyndon v) (hconj : Conjugate u v) : u = v := by
  rw [conjugate_iff_rotate hu.1] at hconj
  rcases hconj with ⟨i, hi, rfl⟩
  by_cases hi0 : i = 0
  · subst hi0; exact (rotate_zero u).symm
  · have hlt1 : lexLt u (rotate u i) = true := hu.2 i (by omega) hi
    have hpos : 0 < u.length := length_pos_of_ne_nil hu.1
    have hj1 : 0 < u.length - i := by omega
    have hj2 : u.length - i < (rotate u i).length := by rw [rotate_length]; omega
    have hlt2 : lexLt (rotate u i) (rotate (rotate u i) (u.length - i)) = true :=
      hv.2 (u.length - i) hj1 hj2
    rw [rotate_rotate u i (u.length - i) (Nat.le_of_lt hi) (by omega) hu.1] at hlt2
    have hmod : (i + (u.length - i)) % u.length = 0 := by
      have hsum : i + (u.length - i) = u.length := by omega
      rw [hsum, Nat.mod_self]
    rw [hmod, rotate_zero] at hlt2
    have hcontra := lexLt_trans hlt1 hlt2
    rw [lexLt_irrefl] at hcontra
    exact absurd hcontra Bool.false_ne_true

/-- Lexicographically smallest word among rotations `rotate w 0, ..., rotate w n`. -/
private def minRotAux {k : Nat} (w : List (Fin k)) : Nat → List (Fin k)
  | 0 => w
  | n + 1 =>
    let cur := minRotAux w n
    let cand := rotate w (n + 1)
    if lexLt cand cur then cand else cur

private def minRot {k : Nat} (w : List (Fin k)) : List (Fin k) :=
  minRotAux w (w.length - 1)

private theorem minRotAux_spec {k : Nat} (w : List (Fin k)) (n : Nat) (hn : n < w.length) :
    (∃ j, j ≤ n ∧ minRotAux w n = rotate w j) ∧
    (∀ j, j ≤ n → minRotAux w n = rotate w j ∨ lexLt (minRotAux w n) (rotate w j) = true) := by
  induction n with
  | zero =>
    refine ⟨⟨0, Nat.le_refl 0, (rotate_zero w).symm⟩, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact Or.inl (rotate_zero w).symm
  | succ m ih =>
    rcases ih (by omega) with ⟨⟨j0, hj0, hcur⟩, hle⟩
    dsimp only [minRotAux]
    split
    · rename_i hlt
      refine ⟨⟨m + 1, Nat.le_refl _, rfl⟩, fun j hj => ?_⟩
      by_cases hjm : j = m + 1
      · subst hjm; exact Or.inl rfl
      · rcases hle j (by omega) with heq | hlt2
        · rw [← heq]; exact Or.inr hlt
        · exact Or.inr (lexLt_trans hlt hlt2)
    · rename_i hnot
      refine ⟨⟨j0, by omega, hcur⟩, fun j hj => ?_⟩
      by_cases hjm : j = m + 1
      · subst hjm
        rcases lexLt_trichotomy (minRotAux w m) (rotate w (m + 1)) with heq | h1 | h2
        · exact Or.inl heq
        · exact Or.inr h1
        · exact absurd h2 hnot
      · exact hle j (by omega)

private theorem minRot_conjugate {k : Nat} {w : List (Fin k)} (hne : w ≠ []) :
    Conjugate w (minRot w) := by
  have hpos : 0 < w.length := length_pos_of_ne_nil hne
  rcases (minRotAux_spec w (w.length - 1) (by omega)).1 with ⟨j, _, heq⟩
  rw [minRot, heq]
  exact conjugate_rotate w j

private theorem isLyndon_minRot {k : Nat} {w : List (Fin k)} (hprim : Primitive w) :
    IsLyndon (minRot w) := by
  have hpos : 0 < w.length := length_pos_of_ne_nil hprim.1
  rcases minRotAux_spec w (w.length - 1) (by omega) with ⟨⟨j0, hj0, heq⟩, hle⟩
  have hj0_le : j0 ≤ w.length := Nat.le_trans hj0 (Nat.sub_le _ _)
  have hmin_ne : minRot w ≠ [] := by
    intro h
    have hlen := conjugate_length (minRot_conjugate hprim.1)
    rw [h] at hlen; exact hprim.1 (List.eq_nil_of_length_eq_zero hlen)
  refine ⟨hmin_ne, fun i hi1 hi2 => ?_⟩
  have hlen_min : (minRot w).length = w.length := (conjugate_length (minRot_conjugate hprim.1)).symm
  rw [hlen_min] at hi2
  have hprim_min : Primitive (minRot w) := primitive_of_conjugate (minRot_conjugate hprim.1) hprim
  have hne_rot : rotate (minRot w) i ≠ minRot w :=
    hprim_min.2 i hi1 (by rw [hlen_min]; exact hi2)
  have hrot_eq : rotate (minRot w) i = rotate w ((j0 + i) % w.length) := by
    rw [minRot, heq, rotate_rotate w j0 i hj0_le (Nat.le_of_lt hi2) hprim.1]
  have hmod_le : (j0 + i) % w.length ≤ w.length - 1 := by
    have hlt := Nat.mod_lt (j0 + i) hpos; omega
  rcases hle ((j0 + i) % w.length) hmod_le with heq2 | hlt2
  · rw [← minRot, ← hrot_eq] at heq2
    exact absurd heq2.symm hne_rot
  · rw [← minRot, ← hrot_eq] at hlt2
    exact hlt2

/-! ## Section 3: Lazard-Viennot-Melancon-Reutenauer Bijection -/

section Lazard

variable {k : Nat} (H : GenHallSet (Fin k))

private theorem hall_lt_asymm {a b : Magma (Fin k)} (h : H.lt a b) : ¬ H.lt b a :=
  fun h2 => H.lt_irrefl a (H.lt_trans a b a h h2)

/-- Helper predicates for left-child comparison to keep `match` cleanly packaged. -/
private def LeftLt (x : Magma (Fin k)) : Magma (Fin k) → Prop
  | .leaf _ => True
  | .node b _ => H.lt b x

private def LeftLe (x : Magma (Fin k)) : Magma (Fin k) → Prop
  | .leaf _ => True
  | .node b _ => b = x ∨ H.lt b x

/-- Minimum element of a non-empty list with respect to `H.lt`. -/
private def minElemAux (acc : Magma (Fin k)) : List (Magma (Fin k)) → Magma (Fin k)
  | [] => acc
  | x :: xs =>
    letI := H.decLt
    if H.lt x acc then minElemAux x xs else minElemAux acc xs

private def minElemList : (cs : List (Magma (Fin k))) → cs ≠ [] → Magma (Fin k)
  | x :: xs, _ => minElemAux H x xs

private theorem minElemAux_spec (acc : Magma (Fin k)) (xs : List (Magma (Fin k)))
    (hacc : H.mem acc) (hxs : ∀ t ∈ xs, H.mem t) :
    (minElemAux H acc xs = acc ∨ minElemAux H acc xs ∈ xs) ∧
    (acc = minElemAux H acc xs ∨ H.lt (minElemAux H acc xs) acc) ∧
    (∀ t ∈ xs, t = minElemAux H acc xs ∨ H.lt (minElemAux H acc xs) t) := by
  induction xs generalizing acc with
  | nil => exact ⟨Or.inl rfl, Or.inl rfl, fun _ h => absurd h (by simp)⟩
  | cons x rest ih =>
    have hx : H.mem x := hxs x (by simp)
    have hrest : ∀ t ∈ rest, H.mem t := fun t ht => hxs t (by simp [ht])
    dsimp only [minElemAux]
    let _ := H.decLt
    split
    · rename_i hlt
      rcases ih x hx hrest with ⟨hmem, hle_x, hle_rest⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with h1 | h2
        · exact Or.inr (by simp [h1])
        · exact Or.inr (by simp [h2])
      · rcases hle_x with h1 | h2
        · rw [← h1]; exact Or.inr hlt
        · exact Or.inr (H.lt_trans _ _ _ h2 hlt)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hle_x
        · exact hle_rest t ht'
    · rename_i hnot
      rcases ih acc hacc hrest with ⟨hmem, hle_acc, hle_rest⟩
      have hacc_le_x : x = acc ∨ H.lt acc x := by
        rcases H.lt_total x acc hx hacc with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd h2 hnot
        · exact Or.inr h3
      refine ⟨?_, hle_acc, ?_⟩
      · rcases hmem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [h2])
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · rcases hacc_le_x with rfl | hax
          · exact hle_acc
          · rcases hle_acc with h1 | h2
            · rw [← h1]; exact Or.inr hax
            · exact Or.inr (H.lt_trans _ _ _ h2 hax)
        · exact hle_rest t ht'

private theorem minElemList_mem {cs : List (Magma (Fin k))} (hne : cs ≠ [])
    (hmem : ∀ t ∈ cs, H.mem t) : minElemList H cs hne ∈ cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases (minElemAux_spec H x xs (hmem x (by simp)) (fun t ht => hmem t (by simp [ht]))).1 with
      h1 | h2
    · simp [minElemList, h1]
    · simp [minElemList, h2]

private theorem minElemList_le {cs : List (Magma (Fin k))} (hne : cs ≠ [])
    (hmem : ∀ t ∈ cs, H.mem t) :
    ∀ t ∈ cs, t = minElemList H cs hne ∨ H.lt (minElemList H cs hne) t := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases minElemAux_spec H x xs (hmem x (by simp)) (fun t ht => hmem t (by simp [ht])) with
      ⟨_, hle_x, hle_xs⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hle_x
    · exact hle_xs t ht'

private theorem minElemList_eq_of_le {cs : List (Magma (Fin k))} (hne : cs ≠ [])
    (hmem : ∀ t ∈ cs, H.mem t) {x : Magma (Fin k)} (hx : x ∈ cs)
    (hle : ∀ t ∈ cs, t = x ∨ H.lt x t) : minElemList H cs hne = x := by
  have h1 := minElemList_le H hne hmem x hx
  have h2 := hle (minElemList H cs hne) (minElemList_mem H hne hmem)
  rcases h1 with h1 | h1
  · exact h1.symm
  · rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 (hall_lt_asymm H h1)

private theorem minElemList_of_conjugate {cs₁ cs₂ : List (Magma (Fin k))}
    (h₁ : cs₁ ≠ []) (h₂ : cs₂ ≠ []) (hconj : Conjugate cs₁ cs₂)
    (hmem₁ : ∀ t ∈ cs₁, H.mem t) :
    minElemList H cs₁ h₁ = minElemList H cs₂ h₂ := by
  have hmem₂ : ∀ t ∈ cs₂, H.mem t := fun t ht => hmem₁ t ((conjugate_mem_iff hconj t).mpr ht)
  apply minElemList_eq_of_le H h₁ hmem₁
  · exact (conjugate_mem_iff hconj _).mpr (minElemList_mem H h₂ hmem₂)
  · intro t ht
    exact minElemList_le H h₂ hmem₂ t ((conjugate_mem_iff hconj t).mp ht)

/-- Maximum element of a non-empty list with respect to `H.lt`. -/
private def maxElemAux (acc : Magma (Fin k)) : List (Magma (Fin k)) → Magma (Fin k)
  | [] => acc
  | x :: xs =>
    letI := H.decLt
    if H.lt acc x then maxElemAux x xs else maxElemAux acc xs

private def maxElemList : (cs : List (Magma (Fin k))) → cs ≠ [] → Magma (Fin k)
  | x :: xs, _ => maxElemAux H x xs

private theorem maxElemAux_spec (acc : Magma (Fin k)) (xs : List (Magma (Fin k)))
    (hacc : H.mem acc) (hxs : ∀ t ∈ xs, H.mem t) :
    (maxElemAux H acc xs = acc ∨ maxElemAux H acc xs ∈ xs) ∧
    (acc = maxElemAux H acc xs ∨ H.lt acc (maxElemAux H acc xs)) ∧
    (∀ t ∈ xs, t = maxElemAux H acc xs ∨ H.lt t (maxElemAux H acc xs)) := by
  induction xs generalizing acc with
  | nil => exact ⟨Or.inl rfl, Or.inl rfl, fun _ h => absurd h (by simp)⟩
  | cons x rest ih =>
    have hx : H.mem x := hxs x (by simp)
    have hrest : ∀ t ∈ rest, H.mem t := fun t ht => hxs t (by simp [ht])
    dsimp only [maxElemAux]
    let _ := H.decLt
    split
    · rename_i hlt
      rcases ih x hx hrest with ⟨hmem, hge_x, hge_rest⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with h1 | h2
        · exact Or.inr (by simp [h1])
        · exact Or.inr (by simp [h2])
      · rcases hge_x with h1 | h2
        · rw [← h1]; exact Or.inr hlt
        · exact Or.inr (H.lt_trans _ _ _ hlt h2)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hge_x
        · exact hge_rest t ht'
    · rename_i hnot
      rcases ih acc hacc hrest with ⟨hmem, hge_acc, hge_rest⟩
      have hx_le_acc : x = acc ∨ H.lt x acc := by
        rcases H.lt_total acc x hacc hx with h1 | h2 | h3
        · exact Or.inl h1.symm
        · exact absurd h2 hnot
        · exact Or.inr h3
      refine ⟨?_, hge_acc, ?_⟩
      · rcases hmem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [h2])
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · rcases hx_le_acc with rfl | hxa
          · exact hge_acc
          · rcases hge_acc with h1 | h2
            · rw [← h1]; exact Or.inr hxa
            · exact Or.inr (H.lt_trans _ _ _ hxa h2)
        · exact hge_rest t ht'

private theorem maxElemList_mem {cs : List (Magma (Fin k))} (hne : cs ≠ [])
    (hmem : ∀ t ∈ cs, H.mem t) : maxElemList H cs hne ∈ cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases (maxElemAux_spec H x xs (hmem x (by simp)) (fun t ht => hmem t (by simp [ht]))).1 with
      h1 | h2
    · simp [maxElemList, h1]
    · simp [maxElemList, h2]

private theorem maxElemList_ge {cs : List (Magma (Fin k))} (hne : cs ≠ [])
    (hmem : ∀ t ∈ cs, H.mem t) :
    ∀ t ∈ cs, t = maxElemList H cs hne ∨ H.lt t (maxElemList H cs hne) := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases maxElemAux_spec H x xs (hmem x (by simp)) (fun t ht => hmem t (by simp [ht])) with
      ⟨_, hge_x, hge_xs⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hge_x
    · exact hge_xs t ht'

/-- Lazard invariant for a cyclic list of Hall trees. -/
private def LazardInv (cs : List (Magma (Fin k))) : Prop :=
  Primitive cs ∧
  (∀ t ∈ cs, H.mem t) ∧
  (∀ t ∈ cs, match t with
    | .leaf _ => True
    | .node b _ => ∀ u ∈ cs, H.lt b u)

private theorem lazardInv_of_conjugate {cs₁ cs₂ : List (Magma (Fin k))}
    (hconj : Conjugate cs₁ cs₂) (hinv : LazardInv H cs₁) : LazardInv H cs₂ := by
  refine ⟨primitive_of_conjugate hconj hinv.1,
    fun t ht => hinv.2.1 t ((conjugate_mem_iff hconj t).mpr ht),
    fun t ht => ?_⟩
  have h1 := hinv.2.2 t ((conjugate_mem_iff hconj t).mpr ht)
  cases t with
  | leaf _ => trivial
  | node b c =>
    intro u hu
    exact h1 u ((conjugate_mem_iff hconj u).mpr hu)

private theorem lazardInv_singleton {h : Magma (Fin k)} (hh : H.mem h) :
    LazardInv H [h] := by
  refine ⟨primitive_singleton h, fun t ht => by simp at ht; subst ht; exact hh, fun t ht => ?_⟩
  simp at ht
  rw [ht]
  cases h with
  | leaf _ => trivial
  | node b c =>
    intro u hu
    simp at hu; rw [hu]
    exact H.lt_node_left b c hh

private theorem lazardInv_leaves {w : List (Fin k)} (hprim : Primitive w) :
    LazardInv H (w.map Magma.leaf) := by
  refine ⟨primitive_of_map Magma.leaf (fun _ _ h => Magma.leaf.inj h) hprim,
    fun t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_map.mp ht with ⟨a, _, rfl⟩
    exact H.leaf_mem a
  · rcases List.mem_map.mp ht with ⟨a, _, rfl⟩
    trivial

/-- Find index of first element not equal to `x`. -/
private def findNeIdx {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: rest => if a ≠ x then 0 else findNeIdx x rest + 1

private theorem findNeIdx_lt {α : Type} [DecidableEq α] (x : α) (cs : List α)
    (hex : ∃ t ∈ cs, t ≠ x) : findNeIdx x cs < cs.length := by
  induction cs with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons a rest ih =>
    dsimp only [findNeIdx]
    split
    · simp
    · rename_i hnot
      have hax : a = x := by
        by_cases h : a = x
        · exact h
        · exact absurd h hnot
      have hex' : ∃ t ∈ rest, t ≠ x := by
        rcases hex with ⟨t, ht, hne⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact absurd hax hne
        · exact ⟨t, ht', hne⟩
      have := ih hex'
      simp; omega

private theorem findNeIdx_getElem {α : Type} [DecidableEq α] (x : α) (cs : List α)
    (hex : ∃ t ∈ cs, t ≠ x) :
    cs[findNeIdx x cs]'(findNeIdx_lt x cs hex) ≠ x := by
  induction cs with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons a rest ih =>
    dsimp only [findNeIdx]
    split
    · rename_i hne; exact hne
    · rename_i hnot
      have hax : a = x := by
        by_cases h : a = x
        · exact h
        · exact absurd h hnot
      have hex' : ∃ t ∈ rest, t ≠ x := by
        rcases hex with ⟨t, ht, hne⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact absurd hax hne
        · exact ⟨t, ht', hne⟩
      exact ih hex'

/-- Rotate `cs` so its last element is not `x`. -/
private def rotateToEndNe {α : Type} [DecidableEq α] (x : α) (cs : List α) : List α :=
  rotate cs (findNeIdx x cs + 1)

private theorem rotateToEndNe_conjugate {α : Type} [DecidableEq α] (x : α) (cs : List α) :
    Conjugate cs (rotateToEndNe x cs) :=
  conjugate_rotate cs (findNeIdx x cs + 1)

private theorem rotateToEndNe_getLast_ne {α : Type} [DecidableEq α] (x : α) (cs : List α)
    (hex : ∃ t ∈ cs, t ≠ x) :
    ∀ hne : rotateToEndNe x cs ≠ [], (rotateToEndNe x cs).getLast hne ≠ x := by
  intro hne
  have hlt := findNeIdx_lt x cs hex
  have hget := findNeIdx_getElem x cs hex
  have hlen : (rotateToEndNe x cs).length = cs.length := rotate_length cs _
  rw [List.getLast_eq_getElem]
  have hidx : (rotateToEndNe x cs).length - 1 < (rotate cs (findNeIdx x cs + 1)).length := by
    rw [rotate_length]; omega
  change (rotate cs (findNeIdx x cs + 1))[(rotateToEndNe x cs).length - 1]'hidx ≠ x
  rw [rotate_getElem cs (findNeIdx x cs + 1) _ (by omega) hidx]
  have hmod : (findNeIdx x cs + 1 + ((rotateToEndNe x cs).length - 1)) % cs.length =
      findNeIdx x cs := by
    rw [hlen]
    have hsum : findNeIdx x cs + 1 + (cs.length - 1) = cs.length + findNeIdx x cs := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hlt
  simp only [hmod]
  exact hget

/-- Right-to-left Lazard absorption of `x` into the immediately following tree. -/
private def absorbAux {α : Type} [DecidableEq α] (x : Magma α) :
    List (Magma α) → List (Magma α)
  | [] => []
  | a :: rest =>
    match absorbAux x rest with
    | [] => [a]
    | b :: bs => if a = x then Magma.node x b :: bs else a :: b :: bs

private theorem absorbAux_cons {α : Type} [DecidableEq α] (x a : Magma α)
    (rest : List (Magma α)) :
    absorbAux x (a :: rest) =
      match absorbAux x rest with
      | [] => [a]
      | b :: bs => if a = x then Magma.node x b :: bs else a :: b :: bs := rfl

/-- Left inverse of `absorbAux x`: peel off all leading left children equal to `x`. -/
private def peel {α : Type} [DecidableEq α] (x : Magma α) : Magma α → List (Magma α)
  | .node a b => if a = x then x :: peel x b else [.node a b]
  | t => [t]

private def expand {α : Type} [DecidableEq α] (x : Magma α) (ts : List (Magma α)) :
    List (Magma α) :=
  ts.flatMap (peel x)

private theorem expand_cons {α : Type} [DecidableEq α] (x t : Magma α) (ts : List (Magma α)) :
    expand x (t :: ts) = peel x t ++ expand x ts := rfl

private theorem peel_node_eq {α : Type} [DecidableEq α] (x c : Magma α) :
    peel x (Magma.node x c) = x :: peel x c := by simp [peel]

private theorem peel_node_ne {α : Type} [DecidableEq α] {x b : Magma α} (c : Magma α) (h : b ≠ x) :
    peel x (Magma.node b c) = [Magma.node b c] := by simp [peel, h]

private theorem absorbAux_ne_nil {α : Type} [DecidableEq α] (x : Magma α)
    {cs : List (Magma α)} (hne : cs ≠ []) : absorbAux x cs ≠ [] := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rw [absorbAux_cons]
    cases absorbAux x rest with
    | nil => simp
    | cons b bs =>
      by_cases hax : a = x <;> simp [hax]

private theorem absorbAux_length_le {α : Type} [DecidableEq α] (x : Magma α)
    (cs : List (Magma α)) : (absorbAux x cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [absorbAux]
  | cons a rest ih =>
    rw [absorbAux_cons]
    cases h : absorbAux x rest with
    | nil => simp
    | cons b bs =>
      rw [h] at ih
      by_cases hax : a = x <;> simp [hax] at ih ⊢ <;> omega

private theorem absorbAux_length_lt {α : Type} [DecidableEq α] (x : Magma α)
    {cs : List (Magma α)} (hne : cs ≠ []) (hlast : cs.getLast hne ≠ x) (hx : x ∈ cs) :
    (absorbAux x cs).length < cs.length := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hx hlast
      exact absurd hx.symm hlast
    | cons c rest' =>
      have hrne : c :: rest' ≠ [] := by simp
      have hrlast : (c :: rest').getLast hrne ≠ x := by simpa using hlast
      have hres := absorbAux_ne_nil x hrne
      rw [absorbAux_cons]
      cases h : absorbAux x (c :: rest') with
      | nil => exact absurd h hres
      | cons b bs =>
        by_cases hax : a = x
        · simp only [if_pos hax]
          have hle := absorbAux_length_le x (c :: rest')
          rw [h] at hle
          simp at hle ⊢; omega
        · simp only [if_neg hax]
          have hx' : x ∈ c :: rest' := by
            rcases List.mem_cons.mp hx with rfl | ht
            · exact absurd rfl hax
            · exact ht
          have hlt := ih hrne hrlast hx'
          rw [h] at hlt
          simp at hlt ⊢; omega

private theorem absorbAux_foliage {α : Type} [DecidableEq α] (x : Magma α)
    (cs : List (Magma α)) :
    (absorbAux x cs).flatMap Magma.foliage = cs.flatMap Magma.foliage := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    rw [absorbAux_cons]
    cases h : absorbAux x rest with
    | nil =>
      have hr : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => exact absurd h (absorbAux_ne_nil x (by simp))
      subst hr; rfl
    | cons b bs =>
      rw [h] at ih
      by_cases hax : a = x
      · simp only [if_pos hax]
        rw [hax]
        simp only [List.flatMap_cons, Magma.foliage, List.append_assoc]
        rw [← List.flatMap_cons, ih]
      · simp only [if_neg hax]
        simp only [List.flatMap_cons]
        rw [← List.flatMap_cons, ih]

private theorem absorbAux_append {α : Type} [DecidableEq α] (x : Magma α)
    {p q : List (Magma α)} (hp : p ≠ []) (hq : q ≠ []) (hplast : p.getLast hp ≠ x) :
    absorbAux x (p ++ q) = absorbAux x p ++ absorbAux x q := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hax : a ≠ x := by simpa using hplast
      have hqne := absorbAux_ne_nil x hq
      simp only [List.cons_append, List.nil_append]
      rw [absorbAux_cons, absorbAux_cons]
      cases h : absorbAux x q with
      | nil => exact absurd h hqne
      | cons b bs => simp [absorbAux, hax]
    | cons c rest' =>
      have hrne : c :: rest' ≠ [] := by simp
      have hrlast : (c :: rest').getLast hrne ≠ x := by simpa using hplast
      have ih' := ih hrne hrlast
      have hrabs := absorbAux_ne_nil x hrne
      rw [List.cons_append, absorbAux_cons, ih']
      have hrhs := absorbAux_cons x a (c :: rest')
      rw [hrhs]
      cases h : absorbAux x (c :: rest') with
      | nil => exact absurd h hrabs
      | cons b bs =>
        by_cases hax : a = x
        · simp [hax]
        · simp [hax]

private theorem absorbAux_hall_inv (x : Magma (Fin k)) (hx : H.mem x)
    {cs : List (Magma (Fin k))} (hne : cs ≠ []) (hlast : cs.getLast hne ≠ x)
    (hall : ∀ a ∈ cs, H.mem a ∧ (a = x ∨ H.lt x a) ∧ LeftLt H x a) :
    ∀ t ∈ absorbAux x cs, H.mem t ∧ H.lt x t ∧ LeftLe H x t := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hax : a ≠ x := by simpa using hlast
      rcases hall a (by simp) with ⟨ha_mem, ha_ge, ha_left⟩
      have hxa : H.lt x a := by
        rcases ha_ge with rfl | hlt
        · exact absurd rfl hax
        · exact hlt
      intro t ht
      simp [absorbAux] at ht
      rw [ht]
      refine ⟨ha_mem, hxa, ?_⟩
      cases a with
      | leaf _ => trivial
      | node b c => exact Or.inr ha_left
    | cons c rest' =>
      have hrne : c :: rest' ≠ [] := by simp
      have hrlast : (c :: rest').getLast hrne ≠ x := by simpa using hlast
      have hrall : ∀ u ∈ c :: rest', H.mem u ∧ (u = x ∨ H.lt x u) ∧ LeftLt H x u :=
        fun u hu => hall u (by simp [hu])
      have ih' := ih hrne hrlast hrall
      have hrabs := absorbAux_ne_nil x hrne
      rw [absorbAux_cons]
      cases h : absorbAux x (c :: rest') with
      | nil => exact absurd h hrabs
      | cons b bs =>
        rw [h] at ih'
        rcases ih' b (by simp) with ⟨hb_mem, hxb, hb_left⟩
        by_cases hax : a = x
        · simp only [if_pos hax]
          have hnode : H.mem (Magma.node x b) :=
            (H.node_mem_iff x b).mpr ⟨hx, hb_mem, hxb, by cases b <;> exact hb_left⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨hnode, H.lt_node_left x b hnode, Or.inl rfl⟩
          · exact ih' t (by simp [ht'])
        · simp only [if_neg hax]
          rcases hall a (by simp) with ⟨ha_mem, ha_ge, ha_left⟩
          have hxa : H.lt x a := by
            rcases ha_ge with rfl | hlt
            · exact absurd rfl hax
            · exact hlt
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · refine ⟨ha_mem, hxa, ?_⟩
            cases t with
            | leaf _ => trivial
            | node d e => exact Or.inr ha_left
          · exact ih' t ht'

private theorem peel_of_left_lt (x t : Magma (Fin k)) (hleft : LeftLt H x t) :
    peel x t = [t] := by
  cases t with
  | leaf _ => rfl
  | node b c =>
    dsimp only [peel]
    rw [if_neg]
    intro heq
    subst heq
    exact H.lt_irrefl b hleft

private theorem expand_absorbAux (x : Magma (Fin k))
    {cs : List (Magma (Fin k))} (hne : cs ≠ []) (hlast : cs.getLast hne ≠ x)
    (hleft : ∀ a ∈ cs, LeftLt H x a) :
    expand x (absorbAux x cs) = cs := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [absorbAux, expand, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact peel_of_left_lt H x a (hleft a (by simp))
    | cons c rest' =>
      have hrne : c :: rest' ≠ [] := by simp
      have hrlast : (c :: rest').getLast hrne ≠ x := by simpa using hlast
      have hrleft : ∀ u ∈ c :: rest', LeftLt H x u := fun u hu => hleft u (by simp [hu])
      have ih' := ih hrne hrlast hrleft
      have hrabs := absorbAux_ne_nil x hrne
      rw [absorbAux_cons]
      cases h : absorbAux x (c :: rest') with
      | nil => exact absurd h hrabs
      | cons b bs =>
        rw [h] at ih'
        by_cases hax : a = x
        · simp only [if_pos hax]
          rw [hax]
          simp only [expand, List.flatMap_cons, peel, ite_true] at ih' ⊢
          rw [List.cons_append, ih']
        · simp only [if_neg hax]
          simp only [expand, List.flatMap_cons] at ih' ⊢
          rw [peel_of_left_lt H x a (hleft a (by simp)), List.singleton_append, ih']

private theorem peel_ne_nil {α : Type} [DecidableEq α] (x t : Magma α) :
    peel x t ≠ [] := by
  cases t with
  | leaf _ => simp [peel]
  | node a b => dsimp only [peel]; by_cases h : a = x <;> simp [h]

private theorem expand_rotate {α : Type} [DecidableEq α] (x : Magma α)
    (ts : List (Magma α)) (j : Nat) :
    expand x (rotate ts j) = rotate (expand x ts) ((expand x (ts.take j)).length) := by
  have hsplit : expand x ts = expand x (ts.take j) ++ expand x (ts.drop j) := by
    have h1 : ts = ts.take j ++ ts.drop j := (List.take_append_drop j ts).symm
    calc expand x ts = expand x (ts.take j ++ ts.drop j) := congrArg (expand x) h1
      _ = expand x (ts.take j) ++ expand x (ts.drop j) := List.flatMap_append
  rw [hsplit]
  unfold expand rotate
  simp [List.flatMap_append]

private theorem expand_take_length_bounds {α : Type} [DecidableEq α] (x : Magma α)
    (ts : List (Magma α)) (j : Nat) (hj1 : 0 < j) (hj2 : j < ts.length) :
    0 < (expand x (ts.take j)).length ∧
    (expand x (ts.take j)).length < (expand x ts).length := by
  have hlen : (expand x ts).length =
      (expand x (ts.take j)).length + (expand x (ts.drop j)).length := by
    have h1 : ts = ts.take j ++ ts.drop j := (List.take_append_drop j ts).symm
    have h2 : expand x ts = expand x (ts.take j) ++ expand x (ts.drop j) := by
      calc expand x ts = expand x (ts.take j ++ ts.drop j) := congrArg (expand x) h1
        _ = expand x (ts.take j) ++ expand x (ts.drop j) := List.flatMap_append
    rw [h2, List.length_append]
  have hpos_take : 0 < (expand x (ts.take j)).length := by
    cases ht : ts.take j with
    | nil =>
      have : (ts.take j).length = 0 := by simp [ht]
      rw [List.length_take] at this; omega
    | cons a rest =>
      simp only [expand, List.flatMap_cons, List.length_append]
      have := length_pos_of_ne_nil (peel_ne_nil x a)
      omega
  have hpos_drop : 0 < (expand x (ts.drop j)).length := by
    cases hd : ts.drop j with
    | nil =>
      have : (ts.drop j).length = 0 := by simp [hd]
      rw [List.length_drop] at this; omega
    | cons a rest =>
      simp only [expand, List.flatMap_cons, List.length_append]
      have := length_pos_of_ne_nil (peel_ne_nil x a)
      omega
  exact ⟨hpos_take, by rw [hlen]; omega⟩

private theorem absorbAux_primitive (x : Magma (Fin k))
    {cs : List (Magma (Fin k))} (hprim : Primitive cs) (hlast : cs.getLast hprim.1 ≠ x)
    (hleft : ∀ a ∈ cs, LeftLt H x a) :
    Primitive (absorbAux x cs) := by
  refine ⟨absorbAux_ne_nil x hprim.1, fun j hj1 hj2 heq => ?_⟩
  have hexp : expand x (rotate (absorbAux x cs) j) = expand x (absorbAux x cs) :=
    congrArg (expand x) heq
  rw [expand_rotate] at hexp
  rw [expand_absorbAux H x hprim.1 hlast hleft] at hexp
  have hbounds := expand_take_length_bounds x (absorbAux x cs) j hj1 hj2
  rw [expand_absorbAux H x hprim.1 hlast hleft] at hbounds
  exact hprim.2 _ hbounds.1 hbounds.2 hexp

private theorem exists_ne_of_primitive {α : Type} [DecidableEq α] {cs : List α}
    (hprim : Primitive cs) (hlen : 2 ≤ cs.length) (x : α) :
    ∃ t ∈ cs, t ≠ x := by
  have hnot_all : ¬ ∀ i : Fin cs.length, cs[i.val] = x := by
    intro h
    have hrot : rotate cs 1 = cs := by
      apply List.ext_getElem (rotate_length cs 1)
      intro m h1 h2
      rw [rotate_getElem cs 1 m (by omega) h1]
      have hpos : 0 < cs.length := by omega
      rw [h ⟨(1 + m) % cs.length, Nat.mod_lt _ hpos⟩, h ⟨m, h2⟩]
    exact hprim.2 1 (by omega) (by omega) hrot
  have hfind : ∀ l : List α, (¬ ∀ i : Fin l.length, l[i.val] = x) → ∃ t ∈ l, t ≠ x := by
    intro l
    induction l with
    | nil => intro hn; exact absurd (fun i => Fin.elim0 i) hn
    | cons a rest ih =>
      intro hn
      by_cases hax : a = x
      · subst hax
        have hn' : ¬ ∀ i : Fin rest.length, rest[i.val] = a := by
          intro hall
          apply hn
          intro ⟨idx, hidx⟩
          cases idx with
          | zero => rfl
          | succ m => exact hall ⟨m, by simp at hidx; omega⟩
        rcases ih hn' with ⟨t, ht, hne⟩
        exact ⟨t, by simp [ht], hne⟩
      · exact ⟨a, by simp, hax⟩
  exact hfind cs hnot_all

/-- One Lazard elimination step on a cyclic list of length `≥ 2`. -/
private def lazardStep (cs : List (Magma (Fin k))) (hne : cs ≠ []) : List (Magma (Fin k)) :=
  let x := minElemList H cs hne
  let cs' := rotateToEndNe x cs
  absorbAux x cs'

private theorem lazardStep_spec {cs : List (Magma (Fin k))}
    (hinv : LazardInv H cs) (hlen : 2 ≤ cs.length) :
    LazardInv H (lazardStep H cs hinv.1.1) ∧
    (lazardStep H cs hinv.1.1).length < cs.length ∧
    Conjugate (cs.flatMap Magma.foliage) ((lazardStep H cs hinv.1.1).flatMap Magma.foliage) := by
  let x := minElemList H cs hinv.1.1
  have hx_mem : H.mem x := hinv.2.1 x (minElemList_mem H hinv.1.1 hinv.2.1)
  have hex : ∃ t ∈ cs, t ≠ x := exists_ne_of_primitive hinv.1 hlen x
  let cs' := rotateToEndNe x cs
  have hconj : Conjugate cs cs' := rotateToEndNe_conjugate x cs
  have hinv' : LazardInv H cs' := lazardInv_of_conjugate H hconj hinv
  have hlast' : cs'.getLast hinv'.1.1 ≠ x := rotateToEndNe_getLast_ne x cs hex hinv'.1.1
  have hx_in' : x ∈ cs' := (conjugate_mem_iff hconj x).mp (minElemList_mem H hinv.1.1 hinv.2.1)
  have hmin' : minElemList H cs' hinv'.1.1 = x :=
    (minElemList_of_conjugate H hinv.1.1 hinv'.1.1 hconj hinv.2.1).symm
  have hall' : ∀ a ∈ cs', H.mem a ∧ (a = x ∨ H.lt x a) ∧ LeftLt H x a := by
    intro a ha
    refine ⟨hinv'.2.1 a ha, ?_, ?_⟩
    · rw [← hmin']; exact minElemList_le H hinv'.1.1 hinv'.2.1 a ha
    · have h1 := hinv'.2.2 a ha
      cases a with
      | leaf _ => trivial
      | node b c => exact h1 x hx_in'
  have hstep_hall := absorbAux_hall_inv H x hx_mem hinv'.1.1 hlast' hall'
  have hprim_step : Primitive (absorbAux x cs') :=
    absorbAux_primitive H x hinv'.1 hlast' (fun a ha => (hall' a ha).2.2)
  have hinv_step : LazardInv H (absorbAux x cs') := by
    refine ⟨hprim_step, fun t ht => (hstep_hall t ht).1, fun t ht => ?_⟩
    have htl := (hstep_hall t ht).2.2
    cases t with
    | leaf _ => trivial
    | node b c =>
      intro u hu
      have hxu := (hstep_hall u hu).2.1
      rcases htl with rfl | hbx
      · exact hxu
      · exact H.lt_trans b x u hbx hxu
  have hlt_len : (absorbAux x cs').length < cs.length := by
    have h1 := absorbAux_length_lt x hinv'.1.1 hlast' hx_in'
    rw [← conjugate_length hconj] at h1
    exact h1
  have hfol : Conjugate (cs.flatMap Magma.foliage) ((absorbAux x cs').flatMap Magma.foliage) := by
    rw [absorbAux_foliage]
    exact conjugate_flatMap Magma.foliage hconj
  exact ⟨hinv_step, hlt_len, hfol⟩

private theorem lazardStep_conjugate {cs₁ cs₂ : List (Magma (Fin k))}
    (hinv₁ : LazardInv H cs₁) (hinv₂ : LazardInv H cs₂) (hconj : Conjugate cs₁ cs₂)
    (hlen₁ : 2 ≤ cs₁.length) :
    Conjugate (lazardStep H cs₁ hinv₁.1.1) (lazardStep H cs₂ hinv₂.1.1) := by
  have hlen₂ : 2 ≤ cs₂.length := by rw [← conjugate_length hconj]; exact hlen₁
  let x := minElemList H cs₁ hinv₁.1.1
  have hmin_eq : minElemList H cs₂ hinv₂.1.1 = x :=
    (minElemList_of_conjugate H hinv₁.1.1 hinv₂.1.1 hconj hinv₁.2.1).symm
  have hex₁ : ∃ t ∈ cs₁, t ≠ x := exists_ne_of_primitive hinv₁.1 hlen₁ x
  have hex₂ : ∃ t ∈ cs₂, t ≠ x := exists_ne_of_primitive hinv₂.1 hlen₂ x
  let cs₁' := rotateToEndNe x cs₁
  let cs₂' := rotateToEndNe x cs₂
  have hc₁ : Conjugate cs₁ cs₁' := rotateToEndNe_conjugate x cs₁
  have hc₂ : Conjugate cs₂ cs₂' := rotateToEndNe_conjugate x cs₂
  have hc12 : Conjugate cs₁' cs₂' := conjugate_trans (conjugate_symm hc₁) (conjugate_trans hconj hc₂)
  have hne₁' : cs₁' ≠ [] := (lazardInv_of_conjugate H hc₁ hinv₁).1.1
  have hne₂' : cs₂' ≠ [] := (lazardInv_of_conjugate H hc₂ hinv₂).1.1
  have hlast₁' : cs₁'.getLast hne₁' ≠ x := rotateToEndNe_getLast_ne x cs₁ hex₁ hne₁'
  have hlast₂' : cs₂'.getLast hne₂' ≠ x := rotateToEndNe_getLast_ne x cs₂ hex₂ hne₂'
  show Conjugate (absorbAux x cs₁')
    (absorbAux (minElemList H cs₂ hinv₂.1.1) (rotateToEndNe (minElemList H cs₂ hinv₂.1.1) cs₂))
  rw [hmin_eq]
  change Conjugate (absorbAux x cs₁') (absorbAux x cs₂')
  rcases hc12 with ⟨p, q, hpq, hqp⟩
  cases p with
  | nil =>
    simp at hpq hqp; rw [hpq, hqp]; exact conjugate_refl _
  | cons a ps =>
    cases q with
    | nil =>
      simp at hpq hqp; rw [hpq, hqp]; exact conjugate_refl _
    | cons b qs =>
      have hp_ne : a :: ps ≠ [] := by simp
      have hq_ne : b :: qs ≠ [] := by simp
      have hp_last : (a :: ps).getLast hp_ne ≠ x := by
        have h1 : (b :: qs ++ a :: ps).getLast (by simp) = (a :: ps).getLast hp_ne :=
          List.getLast_append_of_ne_nil (by simp) hp_ne
        have h2 : cs₂'.getLast hne₂' = (b :: qs ++ a :: ps).getLast (by simp) := by
          simp [hqp]
        rw [← h1, ← h2]; exact hlast₂'
      have hq_last : (b :: qs).getLast hq_ne ≠ x := by
        have h1 : (a :: ps ++ b :: qs).getLast (by simp) = (b :: qs).getLast hq_ne :=
          List.getLast_append_of_ne_nil (by simp) hq_ne
        have h2 : cs₁'.getLast hne₁' = (a :: ps ++ b :: qs).getLast (by simp) := by
          simp [hpq]
        rw [← h1, ← h2]; exact hlast₁'
      rw [hpq, hqp, absorbAux_append x hp_ne hq_ne hp_last, absorbAux_append x hq_ne hp_ne hq_last]
      exact ⟨absorbAux x (a :: ps), absorbAux x (b :: qs), rfl, rfl⟩

/-- The Lazard elimination loop mapping any primitive list of leaves to its unique Hall tree. -/
private def lazardLoop : Nat → (cs : List (Magma (Fin k))) → cs ≠ [] → Magma (Fin k)
  | _, [h], _ => h
  | 0, a :: _ :: _, _ => a
  | fuel + 1, a :: b :: rest, hne =>
    let cs := a :: b :: rest
    let next := lazardStep H cs hne
    if hnext : next = [] then a
    else lazardLoop fuel next hnext

private theorem lazardLoop_spec (fuel : Nat) {cs : List (Magma (Fin k))}
    (hinv : LazardInv H cs) (hfuel : cs.length ≤ fuel + 1) :
    H.mem (lazardLoop H fuel cs hinv.1.1) ∧
    Conjugate (cs.flatMap Magma.foliage) (lazardLoop H fuel cs hinv.1.1).foliage := by
  induction fuel generalizing cs with
  | zero =>
    cases cs with
    | nil => exact absurd rfl hinv.1.1
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨hinv.2.1 a (by simp), ?_⟩
        simp [lazardLoop]
        exact conjugate_refl _
      | cons b rest' =>
        simp at hfuel
  | succ f ih =>
    cases cs with
    | nil => exact absurd rfl hinv.1.1
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨hinv.2.1 a (by simp), ?_⟩
        simp [lazardLoop]
        exact conjugate_refl _
      | cons b rest' =>
        have hlen : 2 ≤ (a :: b :: rest').length := by simp
        rcases lazardStep_spec H hinv hlen with ⟨hinv', hlt, hfol⟩
        dsimp only [lazardLoop]
        rw [dif_neg hinv'.1.1]
        rcases ih hinv' (by omega) with ⟨hmem', hfol'⟩
        exact ⟨hmem', conjugate_trans hfol hfol'⟩

private theorem lazardLoop_conjugate (fuel₁ fuel₂ : Nat) {cs₁ cs₂ : List (Magma (Fin k))}
    (hinv₁ : LazardInv H cs₁) (hinv₂ : LazardInv H cs₂) (hconj : Conjugate cs₁ cs₂)
    (hf₁ : cs₁.length ≤ fuel₁ + 1) (hf₂ : cs₂.length ≤ fuel₂ + 1) :
    lazardLoop H fuel₁ cs₁ hinv₁.1.1 = lazardLoop H fuel₂ cs₂ hinv₂.1.1 := by
  induction fuel₁ generalizing fuel₂ cs₁ cs₂ with
  | zero =>
    cases cs₁ with
    | nil => exact absurd rfl hinv₁.1.1
    | cons a rest₁ =>
      cases rest₁ with
      | nil =>
        have hlen₂ : cs₂.length = 1 := (conjugate_length hconj).symm
        cases cs₂ with
        | nil => simp only [List.length_nil] at hlen₂; exfalso; omega
        | cons b rest₂ =>
          cases rest₂ with
          | nil =>
            have hab : a = b := by
              have h := (conjugate_mem_iff hconj a).mp (by simp)
              simp at h; exact h
            subst hab
            cases fuel₂ <;> rfl
          | cons _ _ => simp only [List.length_cons] at hlen₂; exfalso; omega
      | cons _ _ => simp only [List.length_cons] at hf₁; exfalso; omega
  | succ f₁ ih =>
    cases cs₁ with
    | nil => exact absurd rfl hinv₁.1.1
    | cons a rest₁ =>
      cases rest₁ with
      | nil =>
        have hlen₂ : cs₂.length = 1 := (conjugate_length hconj).symm
        cases cs₂ with
        | nil => simp only [List.length_nil] at hlen₂; exfalso; omega
        | cons b rest₂ =>
          cases rest₂ with
          | nil =>
            have hab : a = b := by
              have h := (conjugate_mem_iff hconj a).mp (by simp)
              simp at h; exact h
            subst hab
            cases fuel₂ <;> rfl
          | cons _ _ => simp only [List.length_cons] at hlen₂; exfalso; omega
      | cons b rest₁' =>
        have hlen₁ : 2 ≤ (a :: b :: rest₁').length := by simp
        have hlen₂ : 2 ≤ cs₂.length := by rw [← conjugate_length hconj]; exact hlen₁
        cases fuel₂ with
        | zero => exfalso; omega
        | succ f₂ =>
          cases cs₂ with
          | nil => simp only [List.length_nil] at hlen₂; exfalso; omega
          | cons c rest₂ =>
            cases rest₂ with
            | nil => simp only [List.length_cons, List.length_nil] at hlen₂; exfalso; omega
            | cons d rest₂' =>
              rcases lazardStep_spec H hinv₁ hlen₁ with ⟨hinv₁', hlt₁, _⟩
              rcases lazardStep_spec H hinv₂ hlen₂ with ⟨hinv₂', hlt₂, _⟩
              have hconj' := lazardStep_conjugate H hinv₁ hinv₂ hconj hlen₁
              dsimp only [lazardLoop]
              rw [dif_neg hinv₁'.1.1, dif_neg hinv₂'.1.1]
              exact ih f₂ hinv₁' hinv₂' hconj' (by omega) (by omega)

/-! ### Reverse Lazard Unrolling (`peel` / `expand` at `maxLeft`) -/

private theorem peel_spec (x t : Magma (Fin k))
    (ht : H.mem t) (hxt : H.lt x t) (hleft : LeftLe H x t) :
    (∀ u ∈ peel x t, H.mem u ∧ (u = x ∨ H.lt x u) ∧ LeftLt H x u) ∧
    ((peel x t).getLast (peel_ne_nil x t) ≠ x) ∧
    (∀ i, (hi : i + 1 < (peel x t).length) → (peel x t)[i]'(by omega) = x) ∧
    ((peel x t).flatMap Magma.foliage = t.foliage) := by
  induction t with
  | leaf a =>
    have hne : Magma.leaf a ≠ x := fun h => H.lt_irrefl x (h ▸ hxt)
    refine ⟨fun u hu => ?_, by simp [peel, hne], fun i hi => by simp [peel] at hi, by simp [peel]⟩
    simp [peel] at hu; subst hu
    exact ⟨ht, Or.inr hxt, trivial⟩
  | node b c _ ihc =>
    by_cases hbx : b = x
    · subst hbx
      simp only [peel_node_eq]
      rcases (H.node_mem_iff b c).mp ht with ⟨hb_mem, hc_mem, hbc, hc_left⟩
      have hc_left' : LeftLe H b c := by cases c <;> exact hc_left
      rcases ihc hc_mem hbc hc_left' with ⟨hc_all, hc_last, hc_init, hc_fol⟩
      refine ⟨fun u hu => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · refine ⟨hb_mem, Or.inl rfl, ?_⟩
          cases u with
          | leaf _ => trivial
          | node d e => exact H.lt_node_left d e hb_mem
        · exact hc_all u hu'
      · simp [List.getLast_cons (peel_ne_nil b c), hc_last]
      · intro i hi
        cases i with
        | zero => rfl
        | succ m =>
          simp only [List.length_cons] at hi
          exact hc_init m (by omega)
      · simp [Magma.foliage, hc_fol]
    · simp only [peel_node_ne c hbx]
      have hblt : H.lt b x := by
        rcases hleft with rfl | hlt
        · exact absurd rfl hbx
        · exact hlt
      have hne : Magma.node b c ≠ x := fun h => H.lt_irrefl x (h ▸ hxt)
      refine ⟨fun u hu => ?_, by simp [hne], fun i hi => by simp at hi, by simp⟩
      simp at hu; subst hu
      exact ⟨ht, Or.inr hxt, hblt⟩

private theorem absorbAux_peel_append (x t : Magma (Fin k))
    (ht : H.mem t) (hxt : H.lt x t) (hleft : LeftLe H x t)
    (rest : List (Magma (Fin k))) (hrest : rest ≠ []) :
    absorbAux x (peel x t ++ rest) = t :: absorbAux x rest := by
  induction t with
  | leaf a =>
    have hne : Magma.leaf a ≠ x := fun h => H.lt_irrefl x (h ▸ hxt)
    simp only [peel, List.singleton_append]
    rw [absorbAux_cons]
    cases h : absorbAux x rest with
    | nil => exact absurd h (absorbAux_ne_nil x hrest)
    | cons d ds => simp [hne]
  | node b c _ ihc =>
    dsimp only [peel]
    by_cases hbx : b = x
    · subst hbx
      rw [if_pos rfl]
      rcases (H.node_mem_iff b c).mp ht with ⟨_, hc_mem, hbc, hc_left⟩
      have ih' := ihc hc_mem hbc (by cases c <;> exact hc_left)
      rw [List.cons_append, absorbAux_cons, ih']
      simp
    · rw [if_neg hbx]
      have hne : Magma.node b c ≠ x := fun h => H.lt_irrefl x (h ▸ hxt)
      simp only [List.singleton_append]
      rw [absorbAux_cons]
      cases h : absorbAux x rest with
      | nil => exact absurd h (absorbAux_ne_nil x hrest)
      | cons d ds => simp [hne]

private theorem absorbAux_peel_singleton (x t : Magma (Fin k))
    (ht : H.mem t) (hxt : H.lt x t) (hleft : LeftLe H x t) :
    absorbAux x (peel x t) = [t] := by
  induction t with
  | leaf a => simp [peel, absorbAux]
  | node b c _ ihc =>
    dsimp only [peel]
    by_cases hbx : b = x
    · subst hbx
      rw [if_pos rfl]
      rcases (H.node_mem_iff b c).mp ht with ⟨_, hc_mem, hbc, hc_left⟩
      rw [absorbAux_cons, ihc hc_mem hbc (by cases c <;> exact hc_left)]
      simp
    · rw [if_neg hbx]; simp [absorbAux]

private theorem absorbAux_expand (x : Magma (Fin k)) (ts : List (Magma (Fin k)))
    (hall : ∀ t ∈ ts, H.mem t ∧ H.lt x t ∧ LeftLe H x t) :
    absorbAux x (expand x ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases hall t (by simp) with ⟨ht, hxt, htl⟩
    cases rest with
    | nil =>
      simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact absorbAux_peel_singleton H x t ht hxt htl
    | cons u rest' =>
      have hrne : expand x (u :: rest') ≠ [] := by
        simp only [expand, List.flatMap_cons]
        intro h
        exact peel_ne_nil x u (List.append_eq_nil_iff.mp h).1
      rw [expand_cons, absorbAux_peel_append H x t ht hxt htl _ hrne]
      congr 1
      exact ih (fun v hv => hall v (by simp [hv]))

private theorem expand_cut_align (x : Magma (Fin k)) (ts : List (Magma (Fin k)))
    (hall : ∀ t ∈ ts, H.mem t ∧ H.lt x t ∧ LeftLe H x t)
    (m : Nat) (hm1 : 0 < m) (hm2 : m < (expand x ts).length)
    (hne_prev : (expand x ts)[m - 1]'(by omega) ≠ x) :
    ∃ j, 0 < j ∧ j < ts.length ∧ m = (expand x (ts.take j)).length := by
  induction ts generalizing m with
  | nil => simp [expand] at hm2
  | cons t rest ih =>
    rcases hall t (by simp) with ⟨ht, hxt, htl⟩
    rcases peel_spec H x t ht hxt htl with ⟨_, _, hinit, _⟩
    have hexp_len : (expand x (t :: rest)).length = (peel x t).length + (expand x rest).length := by
      simp [expand]
    by_cases hlt : m < (peel x t).length
    · exfalso
      have hget : (expand x (t :: rest))[m - 1]'(by omega) = (peel x t)[m - 1]'(by omega) := by
        change (peel x t ++ expand x rest)[m - 1]'(by simp; omega) = _
        exact List.getElem_append_left (by omega)
      rw [hget] at hne_prev
      exact hne_prev (hinit (m - 1) (by omega))
    · by_cases heq : m = (peel x t).length
      · have hrlen : 0 < rest.length := by
          cases rest with
          | nil =>
            have h0 : (expand x [t]).length = (peel x t).length := by simp [expand]
            omega
          | cons _ _ => simp
        refine ⟨1, by omega, by simp; omega, ?_⟩
        simp [expand, heq]
      · have hm'1 : 0 < m - (peel x t).length := by omega
        have hm'2 : m - (peel x t).length < (expand x rest).length := by omega
        have hget : (expand x (t :: rest))[m - 1]'(by omega) =
            (expand x rest)[m - (peel x t).length - 1]'(by omega) := by
          change (peel x t ++ expand x rest)[m - 1]'(by simp; omega) = _
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hget] at hne_prev
        rcases ih (fun u hu => hall u (by simp [hu])) (m - (peel x t).length)
            hm'1 hm'2 hne_prev with ⟨j, hj1, hj2, hmj⟩
        refine ⟨j + 1, by omega, by simp; omega, ?_⟩
        rw [List.take_succ_cons, expand_cons, List.length_append]
        omega

private theorem expand_getLast_ne (x : Magma (Fin k)) {ts : List (Magma (Fin k))}
    (hne : ts ≠ []) (hall : ∀ t ∈ ts, H.mem t ∧ H.lt x t ∧ LeftLe H x t)
    (hne_exp : expand x ts ≠ []) :
    (expand x ts).getLast hne_exp ≠ x := by
  have hlast_ts := List.getLast_mem hne
  rcases hall _ hlast_ts with ⟨ht, hxt, htl⟩
  have hpeel_last := (peel_spec H x _ ht hxt htl).2.1
  have hdrop : ts = ts.dropLast ++ [ts.getLast hne] := (dropLast_append_getLast hne).symm
  have hexp_eq : expand x ts = expand x ts.dropLast ++ peel x (ts.getLast hne) := by
    calc expand x ts = expand x (ts.dropLast ++ [ts.getLast hne]) := congrArg (expand x) hdrop
      _ = expand x ts.dropLast ++ expand x [ts.getLast hne] := List.flatMap_append
      _ = expand x ts.dropLast ++ peel x (ts.getLast hne) := by simp [expand]
  have hlast_eq : (expand x ts).getLast hne_exp =
      (peel x (ts.getLast hne)).getLast (peel_ne_nil x _) := by
    simp [hexp_eq, peel_ne_nil]
  rw [hlast_eq]
  exact hpeel_last

private theorem expand_primitive (x : Magma (Fin k)) {ts : List (Magma (Fin k))}
    (hprim : Primitive ts) (hall : ∀ t ∈ ts, H.mem t ∧ H.lt x t ∧ LeftLe H x t) :
    Primitive (expand x ts) := by
  have hne_exp : expand x ts ≠ [] := by
    cases ts with
    | nil => exact absurd rfl hprim.1
    | cons t rest =>
      simp only [expand, List.flatMap_cons]
      intro h
      exact peel_ne_nil x t (List.append_eq_nil_iff.mp h).1
  have hlast_ne := expand_getLast_ne H x hprim.1 hall hne_exp
  refine ⟨hne_exp, fun m hm1 hm2 hrot => ?_⟩
  have hne_prev : (expand x ts)[m - 1]'(by omega) ≠ x := by
    have hrot_ne : rotate (expand x ts) m ≠ [] := by
      intro h; have := rotate_length (expand x ts) m; rw [h] at this; simp at this; omega
    have h1 : (rotate (expand x ts) m).getLast hrot_ne = (expand x ts).getLast hne_exp := by
      simp [hrot]
    rw [List.getLast_eq_getElem] at h1
    have hidx : (rotate (expand x ts) m).length - 1 < (rotate (expand x ts) m).length := by
      rw [rotate_length]; omega
    rw [rotate_getElem (expand x ts) m _ (Nat.le_of_lt hm2) hidx] at h1
    have hmod : (m + ((rotate (expand x ts) m).length - 1)) % (expand x ts).length = m - 1 := by
      rw [rotate_length]
      have hsum : m + ((expand x ts).length - 1) = (expand x ts).length + (m - 1) := by omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h1
    rw [h1]
    exact hlast_ne
  rcases expand_cut_align H x ts hall m hm1 hm2 hne_prev with ⟨j, hj1, hj2, hmj⟩
  rw [hmj, ← expand_rotate] at hrot
  have habs := congrArg (absorbAux x) hrot
  have hall_rot : ∀ t ∈ rotate ts j, H.mem t ∧ H.lt x t ∧ LeftLe H x t :=
    fun t ht => hall t ((conjugate_mem_iff (conjugate_rotate ts j) t).mpr ht)
  rw [absorbAux_expand H x (rotate ts j) hall_rot, absorbAux_expand H x ts hall] at habs
  exact hprim.2 j hj1 hj2 habs

/-- Collect left children of all compound nodes in `cs`. -/
private def compoundLefts : List (Magma (Fin k)) → List (Magma (Fin k))
  | [] => []
  | .leaf _ :: rest => compoundLefts rest
  | .node b _ :: rest => b :: compoundLefts rest

private theorem compoundLefts_mem_iff {cs : List (Magma (Fin k))} {b : Magma (Fin k)} :
    b ∈ compoundLefts cs ↔ ∃ c, Magma.node b c ∈ cs := by
  induction cs with
  | nil => simp [compoundLefts]
  | cons t rest ih =>
    cases t with
    | leaf _ => simp [compoundLefts, ih]
    | node d e =>
      simp only [compoundLefts, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨e, Or.inl rfl⟩
        · exact ⟨c, Or.inr hc⟩
      · rintro ⟨c, h | hc⟩
        · injection h with h1 _; exact Or.inl h1
        · exact Or.inr ⟨c, hc⟩

private theorem expand_length_gt_of_node (x : Magma (Fin k)) (cs : List (Magma (Fin k)))
    (hex : ∃ c, Magma.node x c ∈ cs) : cs.length < (expand x cs).length := by
  induction cs with
  | nil => rcases hex with ⟨_, h⟩; simp at h
  | cons t rest ih =>
    rw [expand_cons, List.length_append, List.length_cons]
    have hpeel_pos : 1 ≤ (peel x t).length := length_pos_of_ne_nil (peel_ne_nil x t)
    have hrest_le : rest.length ≤ (expand x rest).length := by
      clear ih hex t hpeel_pos
      induction rest with
      | nil => simp [expand]
      | cons u rs ihr =>
        rw [expand_cons, List.length_append, List.length_cons]
        have := length_pos_of_ne_nil (peel_ne_nil x u)
        omega
    rcases hex with ⟨c, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [peel_node_eq, List.length_cons]
      have := length_pos_of_ne_nil (peel_ne_nil x c)
      omega
    · have hlt := ih ⟨c, hrest⟩
      omega

private theorem expand_foliage (x : Magma (Fin k)) (cs : List (Magma (Fin k)))
    (hall : ∀ t ∈ cs, H.mem t ∧ H.lt x t ∧ LeftLe H x t) :
    (expand x cs).flatMap Magma.foliage = cs.flatMap Magma.foliage := by
  induction cs with
  | nil => rfl
  | cons t rest ih =>
    rcases hall t (by simp) with ⟨ht, hxt, htl⟩
    simp only [expand, List.flatMap_cons, List.flatMap_append]
    rw [(peel_spec H x t ht hxt htl).2.2.2]
    congr 1
    exact ih (fun u hu => hall u (by simp [hu]))

private theorem length_le_foliage_length {α : Type} (cs : List (Magma α)) :
    cs.length ≤ (cs.flatMap Magma.foliage).length := by
  induction cs with
  | nil => simp
  | cons t rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, foliage_length]
    have := len_pos t
    omega

private theorem eq_map_leaf_of_compoundLefts_nil {cs : List (Magma (Fin k))}
    (h : compoundLefts cs = []) :
    (cs.flatMap Magma.foliage).map Magma.leaf = cs := by
  induction cs with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | leaf a =>
      simp only [List.flatMap_cons, Magma.foliage, List.singleton_append, List.map_cons]
      congr 1
      exact ih h
    | node b c => simp [compoundLefts] at h

private theorem lazardLoop_step_eq (cs : List (Magma (Fin k)))
    (hinv : LazardInv H cs) (hlen : 2 ≤ cs.length) :
    lazardLoop H cs.length cs hinv.1.1 =
    lazardLoop H (lazardStep H cs hinv.1.1).length (lazardStep H cs hinv.1.1)
      (lazardStep_spec H hinv hlen).1.1.1 := by
  cases cs with
  | nil => exact absurd rfl hinv.1.1
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      rcases lazardStep_spec H hinv hlen with ⟨hinv_s, hlt_s, _⟩
      change lazardLoop H ((b :: rest').length + 1) (a :: b :: rest') hinv.1.1 = _
      dsimp only [lazardLoop]
      rw [dif_neg hinv_s.1.1]
      exact lazardLoop_conjugate H _ _ hinv_s hinv_s (conjugate_refl _)
        (by simp only [List.length_cons] at hlt_s ⊢; omega) (by omega)

/-- Reverse Lazard unrolling: `lazardLoop` on the foliage leaves recovers `lazardLoop cs`. -/
private theorem lazardLoop_unroll (diff : Nat) {cs : List (Magma (Fin k))}
    (hinv : LazardInv H cs)
    (hdiff : (cs.flatMap Magma.foliage).length - cs.length ≤ diff) :
    Primitive (cs.flatMap Magma.foliage) ∧
    ∀ hne : (cs.flatMap Magma.foliage).map Magma.leaf ≠ [],
      lazardLoop H (cs.flatMap Magma.foliage).length ((cs.flatMap Magma.foliage).map Magma.leaf) hne =
      lazardLoop H cs.length cs hinv.1.1 := by
  induction diff generalizing cs with
  | zero =>
    have hcomp : compoundLefts cs = [] := by
      cases hc : compoundLefts cs with
      | nil => rfl
      | cons b rest =>
        exfalso
        have hmem_b : b ∈ compoundLefts cs := by simp [hc]
        rcases compoundLefts_mem_iff.mp hmem_b with ⟨c, hnode⟩
        have hlen_gt : cs.length < (cs.flatMap Magma.foliage).length := by
          clear hdiff hc hmem_b hinv
          induction cs with
          | nil => simp at hnode
          | cons t rs ih =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append, foliage_length]
            rcases List.mem_cons.mp hnode with rfl | hmem'
            · have hb := len_pos b; have hcc := len_pos c
              have hle := length_le_foliage_length rs
              simp only [Magma.len]; omega
            · have ht := len_pos t
              have hlt := ih hmem'
              omega
        omega
    have heq := eq_map_leaf_of_compoundLefts_nil hcomp
    have hprim_leaves : Primitive ((cs.flatMap Magma.foliage).map Magma.leaf) := by
      rw [heq]; exact hinv.1
    have hprim_fol : Primitive (cs.flatMap Magma.foliage) :=
      primitive_of_map_inv Magma.leaf hprim_leaves
    refine ⟨hprim_fol, fun hne => ?_⟩
    have hinv_l := lazardInv_leaves H hprim_fol
    exact lazardLoop_conjugate H _ _ hinv_l hinv (by rw [heq]; exact conjugate_refl _)
      (by simp) (by omega)
  | succ d ih =>
    cases hc : compoundLefts cs with
    | nil =>
      have heq := eq_map_leaf_of_compoundLefts_nil hc
      have hprim_leaves : Primitive ((cs.flatMap Magma.foliage).map Magma.leaf) := by
        rw [heq]; exact hinv.1
      have hprim_fol : Primitive (cs.flatMap Magma.foliage) :=
        primitive_of_map_inv Magma.leaf hprim_leaves
      refine ⟨hprim_fol, fun hne => ?_⟩
      have hinv_l := lazardInv_leaves H hprim_fol
      exact lazardLoop_conjugate H _ _ hinv_l hinv (by rw [heq]; exact conjugate_refl _)
        (by simp) (by omega)
    | cons b₀ bs₀ =>
      have hcne : compoundLefts cs ≠ [] := by rw [hc]; simp
      have hcmem : ∀ b ∈ compoundLefts cs, H.mem b := by
        intro b hb
        rcases compoundLefts_mem_iff.mp hb with ⟨c, hnode⟩
        exact ((H.node_mem_iff b c).mp (hinv.2.1 _ hnode)).1
      let x := maxElemList H (compoundLefts cs) hcne
      have hx_in_c : x ∈ compoundLefts cs := maxElemList_mem H hcne hcmem
      rcases compoundLefts_mem_iff.mp hx_in_c with ⟨cx, hnode_x⟩
      have hall : ∀ t ∈ cs, H.mem t ∧ H.lt x t ∧ LeftLe H x t := by
        intro t ht
        refine ⟨hinv.2.1 t ht, hinv.2.2 _ hnode_x t ht, ?_⟩
        cases t with
        | leaf _ => trivial
        | node b c =>
          exact maxElemList_ge H hcne hcmem b (compoundLefts_mem_iff.mpr ⟨c, ht⟩)
      let cs₀ := expand x cs
      have hprim₀ : Primitive cs₀ := expand_primitive H x hinv.1 hall
      have hfol₀ : cs₀.flatMap Magma.foliage = cs.flatMap Magma.foliage :=
        expand_foliage H x cs hall
      have hall₀ : ∀ u ∈ cs₀, H.mem u ∧ (u = x ∨ H.lt x u) ∧ LeftLt H x u := by
        intro u hu
        rcases List.mem_flatMap.mp hu with ⟨t, ht, hup⟩
        rcases hall t ht with ⟨hmt, hxt, htl⟩
        exact (peel_spec H x t hmt hxt htl).1 u hup
      have hx_in_cs₀ : x ∈ cs₀ := by
        apply List.mem_flatMap.mpr
        exact ⟨Magma.node x cx, hnode_x, by simp [peel]⟩
      have hmin₀ : minElemList H cs₀ hprim₀.1 = x :=
        minElemList_eq_of_le H hprim₀.1 (fun u hu => (hall₀ u hu).1) hx_in_cs₀
          (fun u hu => (hall₀ u hu).2.1)
      have hinv₀ : LazardInv H cs₀ := by
        refine ⟨hprim₀, fun u hu => (hall₀ u hu).1, fun u hu => ?_⟩
        have hul := (hall₀ u hu).2.2
        cases u with
        | leaf _ => trivial
        | node b c =>
          intro v hv
          rcases (hall₀ v hv).2.1 with rfl | hxv
          · exact hul
          · exact H.lt_trans b x v hul hxv
      have hlen_gt : cs.length < cs₀.length := expand_length_gt_of_node x cs ⟨cx, hnode_x⟩
      have hdiff₀ : (cs₀.flatMap Magma.foliage).length - cs₀.length ≤ d := by
        rw [hfol₀]; omega
      rcases ih hinv₀ hdiff₀ with ⟨hprim_fol₀, hloop₀⟩
      rw [hfol₀] at hprim_fol₀ hloop₀
      refine ⟨hprim_fol₀, fun hne => ?_⟩
      rw [hloop₀ hne]
      have hlen₀ : 2 ≤ cs₀.length := by
        have := length_pos_of_ne_nil hinv.1.1; omega
      have hstep_conj : Conjugate (lazardStep H cs₀ hprim₀.1) cs := by
        have hex₀ : ∃ t ∈ cs₀, t ≠ x := exists_ne_of_primitive hprim₀ hlen₀ x
        let cs₀' := rotateToEndNe x cs₀
        have hc₀ : Conjugate cs₀ cs₀' := rotateToEndNe_conjugate x cs₀
        have hne₀' : cs₀' ≠ [] := (lazardInv_of_conjugate H hc₀ hinv₀).1.1
        have hlast₀' : cs₀'.getLast hne₀' ≠ x := rotateToEndNe_getLast_ne x cs₀ hex₀ hne₀'
        have hlast₀ : cs₀.getLast hprim₀.1 ≠ x := expand_getLast_ne H x hinv.1.1 hall hprim₀.1
        have habs₀ : absorbAux x cs₀ = cs := absorbAux_expand H x cs hall
        show Conjugate
          (absorbAux (minElemList H cs₀ hprim₀.1) (rotateToEndNe (minElemList H cs₀ hprim₀.1) cs₀))
          cs
        rw [hmin₀, ← habs₀]
        change Conjugate (absorbAux x cs₀') (absorbAux x cs₀)
        rcases hc₀ with ⟨p, q, hpq, hqp⟩
        cases p with
        | nil => simp at hpq hqp; rw [hpq, hqp]; exact conjugate_refl _
        | cons a ps =>
          cases q with
          | nil => simp at hpq hqp; rw [hpq, hqp]; exact conjugate_refl _
          | cons b qs =>
            have hp_ne : a :: ps ≠ [] := by simp
            have hq_ne : b :: qs ≠ [] := by simp
            have hp_last : (a :: ps).getLast hp_ne ≠ x := by
              have h1 : (b :: qs ++ a :: ps).getLast (by simp) = (a :: ps).getLast hp_ne :=
                List.getLast_append_of_ne_nil (by simp) hp_ne
              have h2 : cs₀'.getLast hne₀' = (b :: qs ++ a :: ps).getLast (by simp) := by
                simp [hqp]
              rw [← h1, ← h2]; exact hlast₀'
            have hq_last : (b :: qs).getLast hq_ne ≠ x := by
              have h1 : (a :: ps ++ b :: qs).getLast (by simp) = (b :: qs).getLast hq_ne :=
                List.getLast_append_of_ne_nil (by simp) hq_ne
              have h2 : cs₀.getLast hprim₀.1 = (a :: ps ++ b :: qs).getLast (by simp) := by
                simp [hpq]
              rw [← h1, ← h2]; exact hlast₀
            rw [hpq, hqp, absorbAux_append x hp_ne hq_ne hp_last,
              absorbAux_append x hq_ne hp_ne hq_last]
            exact ⟨absorbAux x (b :: qs), absorbAux x (a :: ps), rfl, rfl⟩
      rw [lazardLoop_step_eq H cs₀ hinv₀ hlen₀]
      exact lazardLoop_conjugate H _ _ (lazardStep_spec H hinv₀ hlen₀).1 hinv hstep_conj
        (by omega) (by omega)

private theorem hall_foliage_primitive {h : Magma (Fin k)} (hh : H.mem h) :
    Primitive h.foliage := by
  have h1 := (lazardLoop_unroll H h.foliage.length (lazardInv_singleton H hh) (by simp)).1
  simpa using h1

private theorem lazardLoop_foliage_eq {h : Magma (Fin k)} (hh : H.mem h) :
    ∀ hne : h.foliage.map Magma.leaf ≠ [],
      lazardLoop H h.foliage.length (h.foliage.map Magma.leaf) hne = h := by
  intro hne
  have h2 := (lazardLoop_unroll H h.foliage.length (lazardInv_singleton H hh) (by simp)).2
  have h2' : lazardLoop H h.foliage.length (h.foliage.map Magma.leaf) hne =
      lazardLoop H 1 [h] (by simp) := by
    simpa using h2 (by simpa using hne)
  exact h2'

/-- The explicit Viennot-Melancon-Reutenauer bijection between any generalized Hall set `H`
and the set of Lyndon words on `Fin k`. -/
private def hallLyndonEquiv :
    { h : Magma (Fin k) // H.mem h } ≃ { w : List (Fin k) // IsLyndon w } where
  toFun h :=
    ⟨minRot h.val.foliage, isLyndon_minRot (hall_foliage_primitive H h.property)⟩
  invFun w :=
    have hne : w.val.map Magma.leaf ≠ [] := by simp [w.property.1]
    have hinv := lazardInv_leaves H (primitive_of_lyndon w.property)
    ⟨lazardLoop H w.val.length (w.val.map Magma.leaf) hne,
      (lazardLoop_spec H w.val.length hinv (by simp)).1⟩
  left_inv h := by
    apply Subtype.ext
    have hprim := hall_foliage_primitive H h.property
    have hconj_w : Conjugate (minRot h.val.foliage) h.val.foliage :=
      conjugate_symm (minRot_conjugate (foliage_ne_nil h.val))
    have hinv₁ := lazardInv_leaves H (primitive_of_lyndon (isLyndon_minRot hprim))
    have hinv₂ := lazardInv_leaves H hprim
    have hconj_m := conjugate_map Magma.leaf hconj_w
    have hloop := lazardLoop_conjugate H (minRot h.val.foliage).length h.val.foliage.length
      hinv₁ hinv₂ hconj_m (by simp) (by simp)
    exact hloop.trans (lazardLoop_foliage_eq H h.property _)
  right_inv w := by
    apply Subtype.ext
    have hinv := lazardInv_leaves H (primitive_of_lyndon w.property)
    have hspec := lazardLoop_spec H w.val.length hinv (by simp)
    have hfol_leaves : (w.val.map Magma.leaf).flatMap Magma.foliage = w.val := by
      induction w.val with
      | nil => rfl
      | cons a rest ih => simp [Magma.foliage, ih]
    rw [hfol_leaves] at hspec
    have hconj_min :
        Conjugate w.val (minRot (lazardLoop H w.val.length (w.val.map Magma.leaf) hinv.1.1).foliage) :=
      conjugate_trans hspec.2 (minRot_conjugate (foliage_ne_nil _))
    have hlyn_min := isLyndon_minRot (hall_foliage_primitive H hspec.1)
    exact (lyndon_unique_of_conjugate w.property hlyn_min hconj_min).symm

private theorem hallLyndonEquiv_spec (h : { h : Magma (Fin k) // H.mem h }) :
    Conjugate h.val.foliage (hallLyndonEquiv H h).val ∧
    h.val.len = (hallLyndonEquiv H h).val.length ∧
    ∀ a : Fin k, h.val.foliage.count a = (hallLyndonEquiv H h).val.count a := by
  have hconj := minRot_conjugate (foliage_ne_nil h.val)
  refine ⟨hconj, ?_, fun a => conjugate_count hconj a⟩
  rw [← foliage_length h.val]
  exact conjugate_length hconj

end Lazard

/-! ## Section 4: Canonical Serre Hall Set and Length >= 3 Characterization -/

private theorem magmaStructLt_irrefl {k : Nat} (t : Magma (Fin k)) :
    magmaStructLt t t = false := by
  induction t with
  | leaf a => simp [magmaStructLt]
  | node a b iha ihb => simp [magmaStructLt, iha, ihb]

private theorem magmaStructLt_trans {k : Nat} {u v w : Magma (Fin k)}
    (h1 : magmaStructLt u v = true) (h2 : magmaStructLt v w = true) :
    magmaStructLt u w = true := by
  induction u generalizing v w with
  | leaf a =>
    cases v with
    | leaf b =>
      cases w with
      | leaf c =>
        simp [magmaStructLt] at h1 h2 ⊢; omega
      | node _ _ => rfl
    | node _ _ =>
      cases w with
      | leaf _ => simp [magmaStructLt] at h2
      | node _ _ => rfl
  | node a b iha ihb =>
    cases v with
    | leaf _ => simp [magmaStructLt] at h1
    | node c d =>
      cases w with
      | leaf _ => simp [magmaStructLt] at h2
      | node e f =>
        simp only [magmaStructLt] at h1 h2 ⊢
        split at h1
        · rename_i hac
          split at h2
          · rename_i hce
            rw [if_pos (iha hac hce)]
          · split at h2
            · rename_i hce_eq
              have : c = e := beq_iff_eq.mp hce_eq
              subst this
              rw [if_pos hac]
            · simp at h2
        · split at h1
          · rename_i hac_eq
            have : a = c := beq_iff_eq.mp hac_eq
            subst this
            split at h2
            · rename_i hae
              rw [if_pos hae]
            · split at h2
              · rename_i hae_eq
                have : a = e := beq_iff_eq.mp hae_eq
                subst this
                rw [if_neg (by simp [magmaStructLt_irrefl]), if_pos (beq_self_eq_true a)]
                exact ihb h1 h2
              · simp at h2
          · simp at h1

private theorem magmaStructLt_total {k : Nat} (u v : Magma (Fin k)) :
    u = v ∨ magmaStructLt u v = true ∨ magmaStructLt v u = true := by
  induction u generalizing v with
  | leaf a =>
    cases v with
    | leaf b =>
      by_cases hab : a.val < b.val
      · exact Or.inr (Or.inl (by simp [magmaStructLt, hab]))
      · by_cases hba : b.val < a.val
        · exact Or.inr (Or.inr (by simp [magmaStructLt, hba]))
        · exact Or.inl (congrArg Magma.leaf (Fin.ext (by omega)))
    | node _ _ => exact Or.inr (Or.inl rfl)
  | node a b iha ihb =>
    cases v with
    | leaf _ => exact Or.inr (Or.inr rfl)
    | node c d =>
      rcases iha c with rfl | hac | hca
      · rcases ihb d with rfl | hbd | hdb
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp [magmaStructLt, magmaStructLt_irrefl, hbd]))
        · exact Or.inr (Or.inr (by simp [magmaStructLt, magmaStructLt_irrefl, hdb]))
      · exact Or.inr (Or.inl (by simp [magmaStructLt, hac]))
      · exact Or.inr (Or.inr (by simp [magmaStructLt, hca]))

private theorem magmaLt_irrefl {k : Nat} (t : Magma (Fin k)) : magmaLt t t = false := by
  simp [magmaLt, magmaStructLt_irrefl]

private theorem magmaLt_trans {k : Nat} {u v w : Magma (Fin k)}
    (h1 : magmaLt u v = true) (h2 : magmaLt v w = true) : magmaLt u w = true := by
  unfold magmaLt at h1 h2 ⊢
  split at h1
  · split at h2
    · rw [if_pos (by omega)]
    · split at h2
      · simp at h2
      · rw [if_pos (by omega)]
  · split at h1
    · simp at h1
    · split at h2
      · rw [if_pos (by omega)]
      · split at h2
        · simp at h2
        · rw [if_neg (by omega), if_neg (by omega)]
          exact magmaStructLt_trans h1 h2

private theorem magmaLt_total {k : Nat} (u v : Magma (Fin k)) :
    u = v ∨ magmaLt u v = true ∨ magmaLt v u = true := by
  by_cases h1 : u.len < v.len
  · exact Or.inr (Or.inl (by simp [magmaLt, h1]))
  · by_cases h2 : v.len < u.len
    · exact Or.inr (Or.inr (by simp [magmaLt, h2]))
    · rcases magmaStructLt_total u v with rfl | hs1 | hs2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [magmaLt, h1, h2, hs1]))
      · exact Or.inr (Or.inr (by simp [magmaLt, h1, h2, hs2]))

private def canonicalSerreHall (k : Nat) : SerreHallSet (Fin k) where
  mem t := serreHallMem t = true
  lt u v := magmaLt u v = true
  lt_irrefl t h := Bool.false_ne_true (magmaLt_irrefl t ▸ h)
  lt_trans _ _ _ h1 h2 := magmaLt_trans h1 h2
  lt_total a b _ _ := magmaLt_total a b
  decMem t := inferInstanceAs (Decidable (serreHallMem t = true))
  decLt u v := inferInstanceAs (Decidable (magmaLt u v = true))
  leaf_mem _ := rfl
  node_mem_iff u v := by
    cases v with
    | leaf c =>
      simp [serreHallMem, Bool.and_eq_true]
    | node b c =>
      simp [serreHallMem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]
  lt_node_left u v _ := by
    have hv := len_pos v
    simp [magmaLt, Magma.len]; omega
  lt_of_len_lt u v _ _ hlen := by
    simp [magmaLt, hlen]

private theorem serre_len_ge_3_iff {k : Nat} (H : SerreHallSet (Fin k)) (w : Magma (Fin k))
    (hlen : 3 ≤ w.len) :
    H.mem w ↔
      ∃ a b c : Magma (Fin k),
        w = Magma.node a (Magma.node b c) ∧
        H.mem a ∧ H.mem b ∧ H.mem c ∧ H.mem (Magma.node b c) ∧
        (b = a ∨ H.lt b a) ∧ H.lt a (Magma.node b c) ∧ H.lt b c := by
  constructor
  · intro hw
    cases w with
    | leaf _ => simp [Magma.len] at hlen
    | node a v =>
      rcases (H.node_mem_iff a v).mp hw with ⟨ha, hv, hav, hcond⟩
      cases v with
      | leaf d =>
        have hlen_a : 2 ≤ a.len := by simp [Magma.len] at hlen; omega
        have hlt_da : H.lt (Magma.leaf d) a := H.lt_of_len_lt _ _ hv ha (by simp [Magma.len]; omega)
        exact absurd hlt_da (hall_lt_asymm H.toGenHallSet hav)
      | node b c =>
        rcases (H.node_mem_iff b c).mp hv with ⟨hb, hc, hbc, _⟩
        exact ⟨a, b, c, rfl, ha, hb, hc, hv, hcond, hav, hbc⟩
  · rintro ⟨a, b, c, rfl, ha, _, _, hbc_mem, hba, habc, _⟩
    exact (H.node_mem_iff a (Magma.node b c)).mpr ⟨ha, hbc_mem, habc, hba⟩

/-! ## Section 5: Concrete Positive and Negative Witnesses on `Fin 2` -/

private theorem lyndonWord5_isLyndon : IsLyndon lyndonWord5 := by
  refine ⟨by decide, fun i hi1 hi2 => ?_⟩
  have hlen : lyndonWord5.length = 5 := rfl
  rw [hlen] at hi2
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

private theorem lyndonTree5_not_in_any_serre (H : SerreHallSet (Fin 2)) :
    ¬ H.mem lyndonTree5 := by
  intro hmem
  have h1 := ((H.node_mem_iff _ _).mp hmem).2.1
  have h2 := ((H.node_mem_iff _ _).mp h1).2.1
  rcases (H.node_mem_iff _ _).mp h2 with ⟨hu, hv, huv, _⟩
  have hvu := H.lt_of_len_lt _ _ hv hu (by decide)
  exact hall_lt_asymm H.toGenHallSet huv hvu

private theorem fin2_cases (a : Fin 2) : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
  rcases a with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem serreHallLenLe3_iff (t : Magma (Fin 2)) (hlen : t.len ≤ 3) :
    serreHallMem t = true ↔ t ∈ serreHallLenLe3 := by
  cases t with
  | leaf a =>
    rcases fin2_cases a with rfl | rfl <;> decide
  | node u v =>
    have hu := len_pos u
    have hv := len_pos v
    simp only [Magma.len] at hlen
    cases u with
    | leaf a =>
      cases v with
      | leaf b =>
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> decide
      | node b c =>
        have hb := len_pos b; have hc := len_pos c
        simp only [Magma.len] at hlen
        cases b with
        | leaf b0 =>
          cases c with
          | leaf c0 =>
            rcases fin2_cases a with rfl | rfl <;>
            rcases fin2_cases b0 with rfl | rfl <;>
            rcases fin2_cases c0 with rfl | rfl <;> decide
          | node d e =>
            have hd := len_pos d; have he := len_pos e
            simp only [Magma.len] at hlen; omega
        | node d e =>
          have hd := len_pos d; have he := len_pos e
          simp only [Magma.len] at hlen; omega
    | node a b =>
      have ha := len_pos a; have hb := len_pos b
      simp only [Magma.len] at hlen
      cases a with
      | leaf a0 =>
        cases b with
        | leaf b0 =>
          cases v with
          | leaf c0 =>
            rcases fin2_cases a0 with rfl | rfl <;>
            rcases fin2_cases b0 with rfl | rfl <;>
            rcases fin2_cases c0 with rfl | rfl <;> decide
          | node d e =>
            have hd := len_pos d; have he := len_pos e
            simp only [Magma.len] at hlen; omega
        | node d e =>
          have hd := len_pos d; have he := len_pos e
          simp only [Magma.len] at hlen; omega
      | node d e =>
        have hd := len_pos d; have he := len_pos e
        simp only [Magma.len] at hlen; omega

private theorem serreHallTree5_conjugate : Conjugate serreHallTree5.foliage lyndonWord5 :=
  ⟨[⟨1, by decide⟩],
    [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩],
    rfl, rfl⟩

end OMA.P_mo_296456

open OMA.S_mo_296456 OMA.P_mo_296456

theorem OMA.solution : type_of% @OMA.S_mo_296456.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k H
    exact ⟨hallLyndonEquiv H, fun h => hallLyndonEquiv_spec H h⟩
  · intro k
    exact ⟨canonicalSerreHall k, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · intro k H w hlen
    exact serre_len_ge_3_iff H w hlen
  · exact ⟨lyndonWord5_isLyndon, rfl, rfl, lyndonTree5_not_in_any_serre⟩
  · exact ⟨serreHallLenLe3_iff, rfl, rfl, serreHallTree5_conjugate⟩
