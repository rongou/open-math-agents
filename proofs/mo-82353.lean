import OMAStatements.S_mo_82353
import Mathlib

open OMA.S_mo_82353

namespace OMA.Aux82353

/-- `Dom r s`: row `s` sits directly below row `r`: not longer, and strictly larger entrywise. -/
def Dom (r s : List ℕ) : Prop := s.length ≤ r.length ∧ List.Forall₂ (· < ·) (r.take s.length) s

instance (r s : List ℕ) : Decidable (Dom r s) := by unfold Dom; infer_instance

/-- Tableau validity: nonempty strictly increasing rows, each row dominating the next. -/
def IsTab : List (List ℕ) → Prop
  | [] => True
  | r :: T => r ≠ [] ∧ r.Pairwise (· < ·) ∧ Dom r (T.headD []) ∧ IsTab T

instance : DecidablePred IsTab := by
  intro T; induction T with
  | nil => exact isTrue trivial
  | cons r T ih => unfold IsTab; infer_instance

def sh (T : List (List ℕ)) : List ℕ := T.map List.length

/-- Words that are permutations of the finite set `S`. -/
def perms (S : Finset ℕ) : Finset (List ℕ) := ((S.sort (· ≤ ·)).permutations).toFinset

/-- Number of words with insertion tableau `T` (its entries form the set `T.flatten.toFinset`). -/
def N (T : List (List ℕ)) : ℕ := ((perms T.flatten.toFinset).filter (fun l => insertionTableau l = T)).card

/-- Cut a word into rows of the given lengths. -/
def split : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | a :: lam, l => l.take a :: split lam (l.drop a)

/-- Tableaux of shape `lam` on the set `S`. -/
def tabs (S : Finset ℕ) (lam : List ℕ) : Finset (List (List ℕ)) :=
  ((perms S).image (split lam)).filter (fun T => IsTab T ∧ sh T = lam)

/-- Corner rows of a shape. -/
def IsCorner (lam : List ℕ) (r : ℕ) : Prop := r < lam.length ∧ lam.getD (r + 1) 0 < lam.getD r 0

instance (lam : List ℕ) : DecidablePred (IsCorner lam) := by
  intro r; unfold IsCorner; infer_instance

/-- Remove one cell from row `r` (dropping the row if it becomes empty). -/
def decAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, 0 => if a = 1 then l else (a - 1) :: l
  | a :: l, r + 1 => a :: decAt l r

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def gd_mem : ∀ (l : List ℕ) (j : ℕ), j < l.length → l.getD j 0 ∈ l
  | [], j, h => by simp at h
  | u :: l, 0, _ => by simp
  | u :: l, j + 1, h => by
      simp only [List.getD_cons_succ, List.mem_cons]
      exact Or.inr (gd_mem l j (by simpa using h))

def gd_mid : ∀ (a b : List ℕ) (u : ℕ), (a ++ u :: b).getD a.length 0 = u
  | [], b, u => by simp
  | w :: a, b, u => by simpa using gd_mid a b u

def gd_ne : ∀ (a b : List ℕ) (u v j : ℕ), j ≠ a.length →
    (a ++ u :: b).getD j 0 = (a ++ v :: b).getD j 0
  | [], b, u, v, 0, h => by simp at h
  | [], b, u, v, j + 1, _ => by simp
  | w :: a, b, u, v, 0, _ => by simp
  | w :: a, b, u, v, j + 1, h => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact gd_ne a b u v j (by simpa using h)

def gd_app_lt : ∀ (a l : List ℕ) (j : ℕ), j < a.length → (a ++ l).getD j 0 = a.getD j 0
  | [], l, j, h => by simp at h
  | w :: a, l, 0, _ => by simp
  | w :: a, l, j + 1, h => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact gd_app_lt a l j (by simpa using h)

def gd_in_b : ∀ (a b : List ℕ) (u j : ℕ), a.length < j → j < (a ++ u :: b).length →
    (a ++ u :: b).getD j 0 ∈ b
  | [], b, u, 0, h, _ => by simp at h
  | [], b, u, j + 1, _, h2 => by
      simp only [List.nil_append, List.getD_cons_succ]
      exact gd_mem b j (by simpa using h2)
  | w :: a, b, u, 0, h, _ => by simp at h
  | w :: a, b, u, j + 1, h, h2 => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact gd_in_b a b u j (by simpa using h) (by simpa using h2)

def gd_inc : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ i j, i < j → j < l.length →
    l.getD i 0 < l.getD j 0
  | [], _, i, j, _, h => by simp at h
  | u :: l, hp, 0, j + 1, _, h => by
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [List.pairwise_cons] at hp
      exact hp.1 _ (gd_mem l j (by simpa using h))
  | u :: l, hp, i + 1, j + 1, hij, h => by
      simp only [List.getD_cons_succ]
      rw [List.pairwise_cons] at hp
      exact gd_inc l hp.2 i j (by lia) (by simpa using h)
  | u :: l, _, _, 0, hij, _ => by lia

def f2take : ∀ (s r : List ℕ), s.length ≤ r.length →
    (List.Forall₂ (· < ·) (r.take s.length) s ↔ ∀ j, j < s.length → r.getD j 0 < s.getD j 0)
  | [], r, _ => by simp
  | u :: s, [], h => by simp at h
  | u :: s, v :: r, h => by
      simp only [List.length_cons, List.take_succ_cons, List.forall₂_cons]
      rw [f2take s r (by simpa using h)]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        cases j with
        | zero => simpa using h1
        | succ j => simpa using h2 j (by lia)
      · intro H
        exact ⟨by simpa using H 0 (by lia), fun j hj => by simpa using H (j + 1) (by lia)⟩

def dom_iff (r s : List ℕ) : Dom r s ↔
    s.length ≤ r.length ∧ ∀ j, j < s.length → r.getD j 0 < s.getD j 0 := by
  unfold Dom
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (f2take s r h1).1 h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (f2take s r h1).2 h2⟩

/-- Row insertion: append or bump. -/
def rowInsert_spec (x : ℕ) : ∀ R : List ℕ,
    (rowInsert x R = (R ++ [x], none) ∧ ∀ z ∈ R, ¬ x < z) ∨
    ∃ a b y, R = a ++ y :: b ∧ rowInsert x R = (a ++ x :: b, some y) ∧ (∀ z ∈ a, ¬ x < z) ∧ x < y
  | [] => Or.inl ⟨by simp [rowInsert], by simp⟩
  | y :: r => by
      by_cases h : x < y
      · exact Or.inr ⟨[], r, y, rfl, by simp [rowInsert, h], by simp, h⟩
      · rcases rowInsert_spec x r with ⟨h1, h2⟩ | ⟨a, b, y', h1, h2, h3, h4⟩
        · left
          refine ⟨by simp [rowInsert, h, h1], ?_⟩
          intro z hz; rcases List.mem_cons.1 hz with rfl | hz
          · exact h
          · exact h2 z hz
        · right
          refine ⟨y :: a, b, y', by simp [h1], by simp [rowInsert, h, h2], ?_, h4⟩
          intro z hz; rcases List.mem_cons.1 hz with rfl | hz
          · exact h
          · exact h3 z hz

def rowInsert_mid (x y : ℕ) (b : List ℕ) (hxy : x < y) : ∀ a : List ℕ, (∀ z ∈ a, ¬ x < z) →
    rowInsert x (a ++ y :: b) = (a ++ x :: b, some y)
  | [], _ => by simp [rowInsert, hxy]
  | w :: a, h => by
      have hw : ¬ x < w := h w (by simp)
      have := rowInsert_mid x y b hxy a (fun z hz => h z (by simp [hz]))
      simp [rowInsert, hw, this]

def rowInsert_app (x : ℕ) : ∀ R : List ℕ, (∀ z ∈ R, ¬ x < z) → rowInsert x R = (R ++ [x], none)
  | [], _ => by simp [rowInsert]
  | w :: a, h => by
      have hw : ¬ x < w := h w (by simp)
      have := rowInsert_app x a (fun z hz => h z (by simp [hz]))
      simp [rowInsert, hw, this]

def si_none {x : ℕ} {R R' : List ℕ} (t : List (List ℕ)) (h : rowInsert x R = (R', none)) :
    schenstedInsert x (R :: t) = R' :: t := by simp [schenstedInsert, h]

def si_some {x y : ℕ} {R R' : List ℕ} (t : List (List ℕ)) (h : rowInsert x R = (R', some y)) :
    schenstedInsert x (R :: t) = R' :: schenstedInsert y t := by simp [schenstedInsert, h]

/-- Row (0-based) where the insertion of `x` into `T` ends. -/
def insRow (x : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: t => match rowInsert x r with
    | (_, none) => 0
    | (_, some y) => insRow y t + 1

def ir_none {x : ℕ} {R R' : List ℕ} (t : List (List ℕ)) (h : rowInsert x R = (R', none)) :
    insRow x (R :: t) = 0 := by simp [insRow, h]

def ir_some {x y : ℕ} {R R' : List ℕ} (t : List (List ℕ)) (h : rowInsert x R = (R', some y)) :
    insRow x (R :: t) = insRow y t + 1 := by simp [insRow, h]

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def HF (x : ℕ) (H Hn : List ℕ) : Prop :=
  (Hn = H ++ [x] ∧ ∀ z ∈ H, ¬ x < z) ∨
  ∃ c d z, H = c ++ z :: d ∧ Hn = c ++ x :: d ∧ (∀ w ∈ c, ¬ x < w) ∧ x < z

def hf_si (y : ℕ) : ∀ t : List (List ℕ), HF y (t.headD []) ((schenstedInsert y t).headD [])
  | [] => Or.inl ⟨by simp [schenstedInsert], by simp⟩
  | R :: t => by
      rcases rowInsert_spec y R with ⟨h1, h2⟩ | ⟨a, b, z, h0, h1, h2, h3⟩
      · rw [si_none t h1]; exact Or.inl ⟨rfl, h2⟩
      · rw [si_some t h1]; exact Or.inr ⟨a, b, z, h0, rfl, h2, h3⟩

def dom_step (a b H Hn : List ℕ) (x y : ℕ) (hax : ∀ z ∈ a, z < x) (hxy : x < y)
    (hD : Dom (a ++ y :: b) H) (hF : HF y H Hn) : Dom (a ++ x :: b) Hn := by
  rw [dom_iff] at hD ⊢
  obtain ⟨hl, hv⟩ := hD
  have hle : ∀ j, (a ++ x :: b).getD j 0 ≤ (a ++ y :: b).getD j 0 := by
    intro j
    by_cases hj : j = a.length
    · subst hj; rw [gd_mid, gd_mid]; lia
    · rw [gd_ne a b x y j hj]
  have hlt : ∀ j, j ≤ a.length → (a ++ x :: b).getD j 0 < y := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · rw [gd_app_lt a _ j hj]
      exact lt_trans (hax _ (gd_mem a j hj)) hxy
    · rw [gd_mid]; exact hxy
  have hlen : (a ++ x :: b).length = (a ++ y :: b).length := by simp
  rcases hF with ⟨rfl, hall⟩ | ⟨c, d, z, rfl, rfl, hc, hyz⟩
  · have hH : H.length ≤ a.length := by
      by_contra hc
      have := hv a.length (by lia)
      rw [gd_mid] at this
      exact hall _ (gd_mem H a.length (by lia)) this
    refine ⟨by simp at hl ⊢; lia, ?_⟩
    intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · rw [gd_app_lt H _ j hj']
      exact lt_of_le_of_lt (hle j) (hv j hj')
    · have := gd_mid H [] y
      rw [this]; exact hlt _ hH
  · have hcl : c.length ≤ a.length := by
      by_contra hcc
      have := hv a.length (by simp; lia)
      rw [gd_mid, gd_app_lt c _ _ (by lia)] at this
      exact hc _ (gd_mem c a.length (by lia)) this
    refine ⟨by simp at hl ⊢; lia, ?_⟩
    intro j hj
    by_cases hjc : j = c.length
    · subst hjc; rw [gd_mid]; exact hlt _ hcl
    · rw [gd_ne c d y z j hjc]
      exact lt_of_le_of_lt (hle j) (hv j (by simpa using hj))

def sh_getD0 (t : List (List ℕ)) : (sh t).getD 0 0 = (t.headD []).length := by
  cases t <;> simp [sh]

def corner_cons (u : ℕ) (L : List ℕ) (k : ℕ) : IsCorner (u :: L) (k + 1) ↔ IsCorner L k := by
  simp [IsCorner]

def perm_count {l1 l2 : List ℕ} (h : ∀ z, l1.count z = l2.count z) : l1.Perm l2 :=
  List.perm_iff_count.2 h

def fwd : ∀ (T : List (List ℕ)) (x : ℕ), IsTab T → (x :: T.flatten).Nodup →
    IsTab (schenstedInsert x T) ∧ (schenstedInsert x T).flatten.Perm (x :: T.flatten) ∧
    IsCorner (sh (schenstedInsert x T)) (insRow x T) ∧
    decAt (sh (schenstedInsert x T)) (insRow x T) = sh T
  | [], x, _, _ => by
      simp [schenstedInsert, insRow, IsTab, Dom, IsCorner, sh, decAt]
  | R :: t, x, hT, hnd => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hRp, hRD, ht⟩ := hT
      simp only [List.flatten_cons, List.nodup_cons, List.mem_append, not_or,
        List.nodup_append] at hnd
      obtain ⟨⟨hxR, hxt⟩, hRn, htn, hdisj⟩ := hnd
      rcases rowInsert_spec x R with ⟨h1, h2⟩ | ⟨a, b, y, rfl, h2, h3, h4⟩
      · rw [si_none t h1, ir_none t h1]
        have hx : ∀ z ∈ R, z < x := fun z hz =>
          lt_of_le_of_ne (not_lt.1 (h2 z hz)) (fun e => hxR (e ▸ hz))
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [IsTab]
          refine ⟨by simp, ?_, ?_, ht⟩
          · rw [List.pairwise_append]
            refine ⟨hRp, by simp, ?_⟩
            intro u hu v hv; simp at hv; subst hv; exact hx u hu
          · rw [dom_iff] at hRD ⊢
            refine ⟨by simp only [List.length_append, List.length_singleton]; lia, ?_⟩
            intro j hj
            rw [gd_app_lt R _ j (by lia)]; exact hRD.2 j hj
        · simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
          exact List.perm_middle
        · refine ⟨by simp [sh], ?_⟩
          simp only [sh, List.map_cons, List.length_append, List.length_singleton,
            List.getD_cons_succ, List.getD_cons_zero]
          have := sh_getD0 t; simp only [sh] at this; rw [this]
          have := ((dom_iff _ _).1 hRD).1; lia
        · have hl : R.length ≠ 0 := by simpa using hR0
          simp [sh, decAt, hl]
      · rw [si_some t h2, ir_some t h2]
        have hya : y ∈ a ++ y :: b := by simp
        have hnd' : (y :: t.flatten).Nodup :=
          List.nodup_cons.2 ⟨fun hy => hdisj y hya y hy rfl, htn⟩
        obtain ⟨i1, i2, i3, i4⟩ := fwd t y ht hnd'
        have hax : ∀ z ∈ a, z < x := fun z hz =>
          lt_of_le_of_ne (not_lt.1 (h3 z hz)) (fun e => hxR (by simp [e ▸ hz]))
        rw [List.pairwise_append, List.pairwise_cons] at hRp
        obtain ⟨hpa, ⟨hyb, hpb⟩, hab⟩ := hRp
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [IsTab]
          refine ⟨by simp, ?_, dom_step a b _ _ x y hax h4 hRD (hf_si y t), i1⟩
          rw [List.pairwise_append, List.pairwise_cons]
          refine ⟨hpa, ⟨fun z hz => lt_trans h4 (hyb z hz), hpb⟩, ?_⟩
          intro u hu v hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact hax u hu
          · exact hab u hu v (by simp [hv])
        · simp only [List.flatten_cons]
          refine (i2.append_left _).trans (perm_count fun z => ?_)
          simp only [List.count_append, List.count_cons]
          split_ifs <;> lia
        · simp only [sh, List.map_cons] at i3 ⊢
          exact (corner_cons _ _ _).2 i3
        · simp only [sh, List.map_cons] at i4 ⊢
          simp only [decAt, i4, List.length_append, List.length_cons]

def isTab_insertionTableau (l : List ℕ) (hl : l.Nodup) :
    IsTab (insertionTableau l) ∧ (insertionTableau l).flatten.Perm l := by
  unfold insertionTableau
  induction l using List.reverseRecOn with
  | nil => simp [IsTab]
  | append_singleton l x ih =>
      rw [List.nodup_append] at hl
      obtain ⟨hl1, _, hd⟩ := hl
      obtain ⟨h1, h2⟩ := ih hl1
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hnd : (x :: (List.foldl (fun T x => schenstedInsert x T) [] l).flatten).Nodup := by
        refine List.nodup_cons.2 ⟨fun hx => ?_, h2.nodup_iff.2 hl1⟩
        exact hd x (h2.subset hx) x (by simp) rfl
      obtain ⟨i1, i2, -, -⟩ := fwd _ x h1 hnd
      refine ⟨i1, i2.trans ?_⟩
      exact ((List.perm_cons x).2 h2).trans (List.perm_append_singleton x l).symm

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def cnt_lt (a b : List ℕ) (x y : ℕ) (hp : (a ++ y :: b).Pairwise (· < ·))
    (ha : ∀ z ∈ a, ¬ x < z) (hx : x < y) :
    (a ++ x :: b).countP (fun z => decide (z < y)) = a.length + 1 := by
  rw [List.pairwise_append, List.pairwise_cons] at hp
  rw [List.countP_append, List.countP_cons]
  have h1 : a.countP (fun z => decide (z < y)) = a.length :=
    List.countP_eq_length.2 (fun z hz => by
      have := ha z hz; simp; lia)
  have h2 : b.countP (fun z => decide (z < y)) = 0 :=
    List.countP_eq_zero.2 (fun z hz => by
      have := hp.2.1.1 z hz; simp; lia)
  rw [h1, h2]; simp [hx]

def row_uniq (a1 b1 a2 b2 : List ℕ) (x1 x2 y : ℕ) (h : a1 ++ x1 :: b1 = a2 ++ x2 :: b2)
    (hp1 : (a1 ++ y :: b1).Pairwise (· < ·)) (hp2 : (a2 ++ y :: b2).Pairwise (· < ·))
    (ha1 : ∀ z ∈ a1, ¬ x1 < z) (ha2 : ∀ z ∈ a2, ¬ x2 < z) (hx1 : x1 < y) (hx2 : x2 < y) :
    a1 = a2 ∧ x1 = x2 ∧ b1 = b2 := by
  have c1 := cnt_lt a1 b1 x1 y hp1 ha1 hx1
  have c2 := cnt_lt a2 b2 x2 y hp2 ha2 hx2
  rw [h] at c1
  have hl : a1.length = a2.length := by lia
  obtain ⟨e1, e2⟩ := List.append_inj h hl
  simp only [List.cons.injEq] at e2
  exact ⟨e1, e2.1, e2.2⟩

def nil_case {R : List ℕ} {x x' : ℕ} (t : List (List ℕ)) (hR : R ≠ [])
    (h : schenstedInsert x (R :: t) = [[x']]) (hr : insRow x (R :: t) = 0) : False := by
  rcases rowInsert_spec x R with ⟨h1, _⟩ | ⟨a, b, y, _, h1, _, _⟩
  · rw [si_none t h1] at h
    simp only [List.cons.injEq] at h
    have := congrArg List.length h.1
    simp at this; exact hR this
  · rw [ir_some t h1] at hr; lia

def uniq : ∀ (T1 T2 : List (List ℕ)) (x1 x2 : ℕ), IsTab T1 → IsTab T2 →
    schenstedInsert x1 T1 = schenstedInsert x2 T2 → insRow x1 T1 = insRow x2 T2 →
    T1 = T2 ∧ x1 = x2
  | [], [], x1, x2, _, _, h, _ => by simpa [schenstedInsert] using h
  | [], R2 :: t2, x1, x2, _, h2, h, hr => by
      simp only [IsTab] at h2
      exact (nil_case (x' := x1) t2 h2.1 (by rw [← h]; simp [schenstedInsert])
        (by rw [← hr]; simp [insRow])).elim
  | R1 :: t1, [], x1, x2, h1, _, h, hr => by
      simp only [IsTab] at h1
      exact (nil_case (x' := x2) t1 h1.1 (by rw [h]; simp [schenstedInsert])
        (by rw [hr]; simp [insRow])).elim
  | R1 :: t1, R2 :: t2, x1, x2, h1, h2, h, hr => by
      simp only [IsTab] at h1 h2
      rcases rowInsert_spec x1 R1 with ⟨e1, _⟩ | ⟨a1, b1, y1, rfl, e1, f1, g1⟩ <;>
      rcases rowInsert_spec x2 R2 with ⟨e2, _⟩ | ⟨a2, b2, y2, rfl, e2, f2, g2⟩
      · rw [si_none t1 e1, si_none t2 e2] at h
        simp only [List.cons.injEq] at h
        obtain ⟨hA, hB⟩ := List.append_inj h.1 (by
          have := congrArg List.length h.1; simp at this; lia)
        simp only [List.cons.injEq, and_true] at hB
        exact ⟨by rw [hA, h.2], hB⟩
      · rw [ir_none t1 e1, ir_some t2 e2] at hr; lia
      · rw [ir_some t1 e1, ir_none t2 e2] at hr; lia
      · rw [si_some t1 e1, si_some t2 e2] at h
        rw [ir_some t1 e1, ir_some t2 e2] at hr
        simp only [List.cons.injEq] at h
        obtain ⟨ht, hy⟩ := uniq t1 t2 y1 y2 h1.2.2.2 h2.2.2.2 h.2 (by lia)
        subst hy; subst ht
        obtain ⟨ea, ex, eb⟩ := row_uniq a1 b1 a2 b2 x1 x2 y1 h.1 h1.2.1 h2.2.1 f1 f2 g1 g2
        subst ea; subst eb; exact ⟨rfl, ex⟩

def HB (x : ℕ) (H' H : List ℕ) : Prop :=
  ∃ a b, H' = a ++ x :: b ∧ ((∃ z, x < z ∧ H = a ++ z :: b) ∨ (b = [] ∧ H = a))

def split_lt (y : ℕ) : ∀ R : List ℕ, R.Pairwise (· < ·) → (∃ z ∈ R, z < y) → y ∉ R →
    ∃ a x b, R = a ++ x :: b ∧ x < y ∧ ∀ z ∈ b, y < z
  | [], _, ⟨z, hz, _⟩, _ => by simp at hz
  | u :: R, hp, ⟨z, hz, hzy⟩, hy => by
      rw [List.pairwise_cons] at hp
      by_cases hex : ∃ w ∈ R, w < y
      · obtain ⟨a, x, b, rfl, h1, h2⟩ := split_lt y R hp.2 hex (fun h => hy (by simp [h]))
        exact ⟨u :: a, x, b, by simp, h1, h2⟩
      · push Not at hex
        have hu : u < y := by
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hzy
          · exact absurd hzy (not_lt.2 (hex z hz))
        refine ⟨[], u, R, by simp, hu, fun w hw => ?_⟩
        rcases lt_or_eq_of_le (hex w hw) with h | h
        · exact h
        · exact absurd (by simp [h, hw]) hy

def head_pw : ∀ t : List (List ℕ), IsTab t → (t.headD []).Pairwise (· < ·)
  | [], _ => by simp
  | R :: t, h => by simp only [IsTab] at h; simpa using h.2.1

def rev : ∀ (T' : List (List ℕ)), IsTab T' → T'.flatten.Nodup → ∀ r, IsCorner (sh T') r →
    ∃ T x, IsTab T ∧ schenstedInsert x T = T' ∧ insRow x T = r ∧
      T'.flatten.Perm (x :: T.flatten) ∧ HB x (T'.headD []) (T.headD [])
  | [], _, _, r, hc => by simp [IsCorner, sh] at hc
  | R' :: t', hT, hnd, 0, hc => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      have hlt : (t'.headD []).length < R'.length := by
        have h2 := hc.2
        simp only [sh, List.map_cons, List.getD_cons_succ, List.getD_cons_zero] at h2
        have := sh_getD0 t'; simp only [sh] at this; rw [this] at h2; exact h2
      obtain ⟨init, x, rfl⟩ : ∃ init x, R' = init ++ [x] :=
        ⟨R'.dropLast, R'.getLast hR0, (List.dropLast_append_getLast hR0).symm⟩
      rw [List.pairwise_append] at hp
      have hx : ∀ z ∈ init, z < x := fun z hz => hp.2.2 z hz x (by simp)
      by_cases hi : init = []
      · subst hi
        have ht0 : t' = [] := by
          cases t' with
          | nil => rfl
          | cons R2 t2 =>
              simp only [IsTab] at ht
              simp at hlt
              exact (ht.1 hlt).elim
        subst ht0
        exact ⟨[], x, by simp [IsTab], by simp [schenstedInsert], by simp [insRow], by simp,
          ⟨[], [], by simp, Or.inr ⟨rfl, rfl⟩⟩⟩
      · refine ⟨init :: t', x, ?_, ?_, ?_, ?_, ⟨init, [], rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
        · simp only [IsTab]
          refine ⟨hi, hp.1, ?_, ht⟩
          rw [dom_iff] at hD ⊢
          simp only [List.length_append, List.length_singleton] at hlt
          refine ⟨by lia, fun j hj => ?_⟩
          have := hD.2 j hj
          rwa [gd_app_lt init _ j (by lia)] at this
        · rw [si_none t' (rowInsert_app x init (fun z hz => not_lt.2 (le_of_lt (hx z hz))))]
        · exact ir_none t' (rowInsert_app x init (fun z hz => not_lt.2 (le_of_lt (hx z hz))))
        · simp only [List.flatten_cons, List.append_assoc, List.singleton_append]
          exact List.perm_middle
  | R' :: t', hT, hnd, k + 1, hc => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      have hc' : IsCorner (sh t') k := by
        simp only [sh, List.map_cons] at hc; exact (corner_cons _ _ _).1 hc
      simp only [List.flatten_cons, List.nodup_append] at hnd
      obtain ⟨hRn, htn, hdisj⟩ := hnd
      obtain ⟨t0, y, i1, i2, i3, i4, ⟨c, d, hcd, hB⟩⟩ := rev t' ht htn k hc'
      have hyt : y ∈ t'.flatten := i4.symm.subset (by simp)
      have hyR : y ∉ R' := fun h => hdisj y h y hyt rfl
      have hHp := head_pw t' ht
      rw [hcd] at hHp
      rw [dom_iff, hcd] at hD
      have hcR : c.length < R'.length := by
        have := hD.1; simp at this; lia
      have hz : R'.getD c.length 0 < y := by
        have := hD.2 c.length (by simp); rwa [gd_mid] at this
      obtain ⟨a, x, b, rfl, hxy, hb⟩ :=
        split_lt y R' hp ⟨_, gd_mem R' c.length hcR, hz⟩ hyR
      have hcl : c.length ≤ a.length := by
        by_contra hh
        have := gd_in_b a b x c.length (by lia) hcR
        exact absurd (hb _ this) (not_lt.2 (le_of_lt hz))
      have hp' := hp
      rw [List.pairwise_append, List.pairwise_cons] at hp'
      obtain ⟨hpa, ⟨hxb, hpb⟩, hab⟩ := hp'
      have hax : ∀ z ∈ a, z < x := fun z hz => hab z hz x (by simp)
      have hrow := rowInsert_mid x y b hxy a (fun z hz => not_lt.2 (le_of_lt (hax z hz)))
      refine ⟨(a ++ y :: b) :: t0, x, ?_, ?_, ?_, ?_, ⟨a, b, rfl, Or.inl ⟨y, hxy, rfl⟩⟩⟩
      · simp only [IsTab]
        refine ⟨by simp, ?_, ?_, i1⟩
        · rw [List.pairwise_append, List.pairwise_cons]
          refine ⟨hpa, ⟨hb, hpb⟩, fun u hu v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact lt_trans (hax u hu) hxy
          · exact hab u hu v (by simp [hv])
        · rw [dom_iff]
          have hne : ∀ j, j ≠ a.length → (a ++ y :: b).getD j 0 = (a ++ x :: b).getD j 0 :=
            fun j hj => gd_ne a b y x j hj
          rcases hB with ⟨z, hyz, hz0⟩ | ⟨rfl, hz0⟩
          · rw [hz0]
            refine ⟨by have := hD.1; simp at this ⊢; lia, fun j hj => ?_⟩
            by_cases hja : j = a.length
            · subst hja
              rw [gd_mid]
              by_cases hac : a.length = c.length
              · rw [hac, gd_mid]; exact hyz
              · rw [gd_ne c d z y _ hac]
                have := gd_inc _ hHp c.length a.length (by lia) (by simpa using hj)
                rwa [gd_mid] at this
            · rw [hne j hja]
              have h1 := hD.2 j (by simpa using hj)
              by_cases hjc : j = c.length
              · subst hjc; rw [gd_mid] at h1; rw [gd_mid]; exact lt_trans h1 hyz
              · rwa [gd_ne c d z y j hjc]
          · rw [hz0]
            refine ⟨by have := hD.1; simp at this ⊢; lia, fun j hj => ?_⟩
            rw [hne j (by lia)]
            have h1 := hD.2 j (by simp; lia)
            rwa [gd_app_lt c _ j hj] at h1
      · rw [si_some t0 hrow, i2]
      · rw [ir_some t0 hrow, i3]
      · simp only [List.flatten_cons]
        refine (i4.append_left _).trans (perm_count fun z => ?_)
        simp only [List.count_append, List.count_cons]
        split_ifs <;> lia

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def mem_perms (S : Finset ℕ) (l : List ℕ) : l ∈ perms S ↔ l.Nodup ∧ l.toFinset = S := by
  unfold perms
  rw [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (Finset.sort_nodup S _),
      (List.toFinset_eq_of_perm _ _ h).trans (Finset.sort_toFinset S _)⟩
  · rintro ⟨h1, h2⟩
    exact List.perm_of_nodup_nodup_toFinset_eq h1 (Finset.sort_nodup S _)
      (by rw [h2, Finset.sort_toFinset])

def split_map (f : ℕ → ℕ) : ∀ (lam l : List ℕ), split lam (l.map f) = (split lam l).map (List.map f)
  | [], l => by simp [split]
  | a :: lam, l => by
      simp only [split, List.map_cons, List.map_take]
      congr 1
      rw [← split_map f lam, List.map_drop]

def split_flatten : ∀ T : List (List ℕ), split (sh T) T.flatten = T
  | [] => rfl
  | R :: t => by
      show split (R.length :: sh t) (R ++ t.flatten) = R :: t
      simp [split, split_flatten t]

def flatten_split : ∀ (lam l : List ℕ), (split lam l).flatten = l.take lam.sum
  | [], l => by simp [split]
  | a :: lam, l => by
      simp only [split, List.flatten_cons, flatten_split lam, List.sum_cons, List.take_add]

def mem_tabs (S : Finset ℕ) (lam : List ℕ) (hsum : lam.sum = S.card) (T : List (List ℕ)) :
    T ∈ tabs S lam ↔ IsTab T ∧ sh T = lam ∧ T.flatten ∈ perms S := by
  unfold tabs
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rw [flatten_split]
    have := (mem_perms S l).1 hl
    have hlen : l.length = S.card := by rw [← this.2, List.toFinset_card_of_nodup this.1]
    rw [hsum, ← hlen, List.take_length]; exact hl
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨T.flatten, h3, by rw [← h2]; exact split_flatten T⟩, h1, h2⟩

def tabs_elem (S : Finset ℕ) (lam : List ℕ) (T : List (List ℕ)) (hT : T ∈ tabs S lam) :
    ∀ n ∈ T.flatten, n ∈ S := by
  unfold tabs at hT
  simp only [Finset.mem_filter, Finset.mem_image] at hT
  obtain ⟨⟨l, hl, rfl⟩, -, -⟩ := hT
  intro n hn
  rw [flatten_split] at hn
  rw [← ((mem_perms S l).1 hl).2, List.mem_toFinset]
  exact List.mem_of_mem_take hn

def gd_map (f : ℕ → ℕ) : ∀ (l : List ℕ) (j : ℕ), j < l.length → (l.map f).getD j 0 = f (l.getD j 0)
  | [], j, h => by simp at h
  | u :: l, 0, _ => by simp
  | u :: l, j + 1, h => by
      simp only [List.map_cons, List.getD_cons_succ]; exact gd_map f l j (by simpa using h)

def headD_map (f : ℕ → ℕ) (t : List (List ℕ)) :
    (t.map (List.map f)).headD [] = (t.headD []).map f := by cases t <;> simp

def head_sub (t : List (List ℕ)) : ∀ z ∈ t.headD [], z ∈ t.flatten := by
  cases t <;> simp_all

def isTab_map (f : ℕ → ℕ) : ∀ T : List (List ℕ), IsTab T →
    (∀ a ∈ T.flatten, ∀ b ∈ T.flatten, a < b → f a < f b) → IsTab (T.map (List.map f))
  | [], _, _ => trivial
  | R :: t, hT, hf => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      simp only [List.map_cons, IsTab]
      refine ⟨by simpa using hR0, ?_, ?_, isTab_map f t ht (fun a ha b hb h =>
        hf a (by simp [ha]) b (by simp [hb]) h)⟩
      · rw [List.pairwise_map]
        exact hp.imp_of_mem (fun ha hb h => hf _ (by simp [ha]) _ (by simp [hb]) h)
      · rw [headD_map, dom_iff]
        rw [dom_iff] at hD
        refine ⟨by simpa using hD.1, fun j hj => ?_⟩
        simp only [List.length_map] at hj
        rw [gd_map f _ j (by lia), gd_map f _ j hj]
        exact hf _ (by rw [List.flatten_cons]; exact List.mem_append.2 (Or.inl (gd_mem R j (by lia)))) _
          (by rw [List.flatten_cons]; exact List.mem_append.2 (Or.inr (head_sub t _ (gd_mem _ j hj))))
          (hD.2 j hj)

def tabs_map (S S' : Finset ℕ) (lam : List ℕ) (f : ℕ → ℕ)
    (hmono : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) (himg : S.image f = S')
    (T : List (List ℕ)) (hT : T ∈ tabs S lam) : T.map (List.map f) ∈ tabs S' lam := by
  have hel := tabs_elem S lam T hT
  unfold tabs at hT ⊢
  simp only [Finset.mem_filter, Finset.mem_image] at hT ⊢
  obtain ⟨⟨l, hl, rfl⟩, h1, h2⟩ := hT
  have hlp := (mem_perms S l).1 hl
  have hinS : ∀ n ∈ l, n ∈ S := fun n hn => by rw [← hlp.2]; simpa using hn
  refine ⟨⟨l.map f, ?_, split_map f lam l⟩, ?_, ?_⟩
  · rw [mem_perms]
    refine ⟨hlp.1.map_on (fun a ha b hb hab => ?_), ?_⟩
    · rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (ne_of_lt (hmono a (hinS a ha) b (hinS b hb) h))
      · exact h
      · exact absurd hab (ne_of_gt (hmono b (hinS b hb) a (hinS a ha) h))
    · rw [← himg, ← hlp.2]; ext y; simp
  · exact isTab_map f _ h1 (fun a ha b hb h => hmono a (hel a ha) b (hel b hb) h)
  · exact (by simp [sh] : sh ((split lam l).map (List.map f)) = sh (split lam l)).trans h2

def tabs_card_congr (S S' : Finset ℕ) (h : S.card = S'.card) (lam : List ℕ) :
    (tabs S lam).card = (tabs S' lam).card := by
  let e : S ≃o S' := (S.orderIsoOfFin h).symm.trans (S'.orderIsoOfFin rfl)
  let f : ℕ → ℕ := fun n => if hn : n ∈ S then (e ⟨n, hn⟩ : ℕ) else 0
  let g : ℕ → ℕ := fun n => if hn : n ∈ S' then (e.symm ⟨n, hn⟩ : ℕ) else 0
  have hfS : ∀ n (hn : n ∈ S), f n = (e ⟨n, hn⟩ : ℕ) := fun n hn => by simp [f, hn]
  have hgS : ∀ n (hn : n ∈ S'), g n = (e.symm ⟨n, hn⟩ : ℕ) := fun n hn => by simp [g, hn]
  have hgf : ∀ n ∈ S, g (f n) = n := fun n hn => by
    rw [hfS n hn, hgS _ (e ⟨n, hn⟩).2]; simp
  have hfg : ∀ n ∈ S', f (g n) = n := fun n hn => by
    rw [hgS n hn, hfS _ (e.symm ⟨n, hn⟩).2]; simp
  have hfm : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b := fun a ha b hb hab => by
    rw [hfS a ha, hfS b hb]
    have : (⟨a, ha⟩ : S) < ⟨b, hb⟩ := hab
    exact e.lt_iff_lt.2 this
  have hgm : ∀ a ∈ S', ∀ b ∈ S', a < b → g a < g b := fun a ha b hb hab => by
    rw [hgS a ha, hgS b hb]
    have : (⟨a, ha⟩ : S') < ⟨b, hb⟩ := hab
    exact e.symm.lt_iff_lt.2 this
  have hfi : S.image f = S' := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hfS x hx]; exact (e ⟨x, hx⟩).2
    · intro hy; exact ⟨g y, by rw [hgS y hy]; exact (e.symm ⟨y, hy⟩).2, hfg y hy⟩
  have hgi : S'.image g = S := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hgS x hx]; exact (e.symm ⟨x, hx⟩).2
    · intro hy; exact ⟨f y, by rw [hfS y hy]; exact (e ⟨y, hy⟩).2, hgf y hy⟩
  have inv : ∀ (A : Finset ℕ) (u v : ℕ → ℕ), (∀ n ∈ A, v (u n) = n) →
      ∀ T ∈ tabs A lam, (T.map (List.map u)).map (List.map v) = T := by
    intro A u v huv T hT
    have hel := tabs_elem A lam T hT
    rw [List.map_map]
    conv_rhs => rw [← List.map_id T]
    apply List.map_congr_left
    intro R hR
    rw [Function.comp_apply, List.map_map, id]
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro n hn
    exact huv n (hel n (List.mem_flatten.2 ⟨R, hR, hn⟩))
  apply Finset.card_nbij' (fun T => T.map (List.map f)) (fun T => T.map (List.map g))
  · intro T hT; exact tabs_map S S' lam f hfm hfi T hT
  · intro T hT; exact tabs_map S' S lam g hgm hgi T hT
  · intro T hT; exact inv S f g hgf T hT
  · intro T hT; exact inv S' g f hfg T hT

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def rowOf (m : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | R :: t => if m ∈ R then 0 else rowOf m t + 1

def rmv (m : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | R :: t => if m ∈ R then (if R.dropLast = [] then t else R.dropLast :: t) else R :: rmv m t

def addAt (m : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, [] => [[m]]
  | 0, R :: t => (R ++ [m]) :: t
  | _ + 1, [] => []
  | r + 1, R :: t => R :: addAt m r t

def last_max (R : List ℕ) (m : ℕ) (hp : R.Pairwise (· < ·)) (hm : m ∈ R)
    (hle : ∀ z ∈ R, z ≤ m) : R = R.dropLast ++ [m] := by
  have hne : R ≠ [] := List.ne_nil_of_mem hm
  have e := (List.dropLast_append_getLast hne).symm
  have h1 : R.getLast hne ≤ m := hle _ (List.getLast_mem hne)
  have h2 : m ≤ R.getLast hne := by
    have hm' := hm
    rw [e] at hm'
    rcases List.mem_append.1 hm' with h | h
    · have hp' := hp
      rw [e, List.pairwise_append] at hp'
      exact le_of_lt (hp'.2.2 m h _ (by simp))
    · simp at h; lia
  have : R.getLast hne = m := le_antisymm h1 h2
  rw [this] at e; exact e

def dom_prefix (R s u : List ℕ) (h : Dom R (s ++ u)) : Dom R s := by
  rw [dom_iff] at h ⊢
  refine ⟨by have := h.1; simp at this; lia, fun j hj => ?_⟩
  have := h.2 j (by simp; lia)
  rwa [gd_app_lt s u j hj] at this

def dom_ext (R u s : List ℕ) (h : Dom R s) : Dom (R ++ u) s := by
  rw [dom_iff] at h ⊢
  refine ⟨by simp; lia, fun j hj => ?_⟩
  rw [gd_app_lt R u j (by lia)]; exact h.2 j hj

def sum_decAt : ∀ (lam : List ℕ) (r : ℕ), IsCorner lam r → (decAt lam r).sum + 1 = lam.sum
  | [], r, h => by simp [IsCorner] at h
  | a :: l, 0, h => by
      have : 0 < a := by have := h.2; simp at this; lia
      simp only [decAt]
      split_ifs with ha <;> simp <;> lia
  | a :: l, r + 1, h => by
      have := sum_decAt l r ((corner_cons a l r).1 h)
      simp only [decAt, List.sum_cons]; lia

def remA (m : ℕ) : ∀ T : List (List ℕ), IsTab T → T.flatten.Nodup → m ∈ T.flatten →
    (∀ z ∈ T.flatten, z ≤ m) →
    IsCorner (sh T) (rowOf m T) ∧ IsTab (rmv m T) ∧ sh (rmv m T) = decAt (sh T) (rowOf m T) ∧
      addAt m (rowOf m T) (rmv m T) = T ∧ T.flatten.Perm (m :: (rmv m T).flatten) ∧
      ∃ s, T.headD [] = (rmv m T).headD [] ++ s
  | [], _, _, hm, _ => by simp at hm
  | R :: t, hT, hnd, hm, hle => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      simp only [List.flatten_cons, List.nodup_append] at hnd
      obtain ⟨hRn, htn, hdisj⟩ := hnd
      by_cases hmR : m ∈ R
      · have hRe := last_max R m hp hmR (fun z hz => hle z (by simp [hz]))
        have hro : rowOf m (R :: t) = 0 := by simp [rowOf, hmR]
        rw [hro]
        have hlt : (t.headD []).length ≤ R.dropLast.length := by
          by_contra hc
          rw [dom_iff] at hD
          have h1 := hD.2 R.dropLast.length (by lia)
          have e := gd_mid R.dropLast [] m
          rw [← hRe] at e
          rw [e] at h1
          have hz := head_sub t _ (gd_mem _ R.dropLast.length (by lia))
          have h2 := hle _ (by rw [List.flatten_cons]; exact List.mem_append.2 (Or.inr hz))
          have h3 : (t.headD []).getD R.dropLast.length 0 ≠ m := fun e => hdisj m hmR _ hz e.symm
          lia
        by_cases h0 : R.dropLast = []
        · have hR1 : R = [m] := by rw [hRe, h0]; rfl
          have ht0 : t = [] := by
            cases t with
            | nil => rfl
            | cons R2 t2 =>
                simp only [IsTab] at ht
                rw [h0] at hlt; simp at hlt; exact (ht.1 hlt).elim
          subst hR1; subst ht0
          refine ⟨by simp [IsCorner, sh], by simp [rmv, IsTab], by simp [rmv, sh, decAt],
            by simp [rmv, addAt], by simp [rmv], ⟨[m], by simp [rmv]⟩⟩
        · have hrm : rmv m (R :: t) = R.dropLast :: t := by simp [rmv, hmR, h0]
          rw [hrm]
          have hlR : R.length = R.dropLast.length + 1 := by
            conv_lhs => rw [hRe]
            simp
          refine ⟨⟨by simp [sh], ?_⟩, ?_, ?_, ?_, ?_, ⟨[m], by simp; exact hRe⟩⟩
          · simp only [sh, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]
            have := sh_getD0 t; simp only [sh] at this; rw [this]; lia
          · simp only [IsTab]
            refine ⟨h0, hp.sublist (List.dropLast_sublist R), ?_, ht⟩
            rw [dom_iff] at hD ⊢
            refine ⟨hlt, fun j hj => ?_⟩
            have := hD.2 j hj
            have e2 := gd_app_lt R.dropLast [m] j (by lia)
            rw [← hRe] at e2
            rw [e2] at this
            exact this
          · have : R.length ≠ 1 := by
              intro h1; rw [h1] at hlR
              exact h0 (List.eq_nil_of_length_eq_zero (by lia))
            simp [sh, decAt, this]
          · simp only [addAt]; rw [← hRe]
          · simp only [List.flatten_cons]
            conv_lhs => rw [hRe]
            simp only [List.append_assoc, List.singleton_append]
            exact List.perm_middle
      · have hmt : m ∈ t.flatten := by
          simp only [List.flatten_cons, List.mem_append] at hm
          exact hm.resolve_left hmR
        obtain ⟨c1, c2, c3, c4, c5, ⟨s, hs⟩⟩ :=
          remA m t ht htn hmt (fun z hz => hle z (by simp [List.mem_flatten] at hz ⊢; right; exact hz))
        have hro : rowOf m (R :: t) = rowOf m t + 1 := by simp [rowOf, hmR]
        have hrm : rmv m (R :: t) = R :: rmv m t := by simp [rmv, hmR]
        rw [hro, hrm]
        refine ⟨?_, ?_, ?_, ?_, ?_, ⟨[], by simp⟩⟩
        · simp only [sh, List.map_cons] at c1 ⊢; exact (corner_cons _ _ _).2 c1
        · simp only [IsTab]
          refine ⟨hR0, hp, ?_, c2⟩
          rw [hs] at hD; exact dom_prefix _ _ _ hD
        · simp only [sh, List.map_cons] at c3 ⊢; simp only [decAt, c3]
        · simp only [addAt, c4]
        · simp only [List.flatten_cons]
          exact (c5.append_left R).trans List.perm_middle

def getD0_le (a : ℕ) (l : List ℕ) (h : (a :: l).Pairwise (· ≥ ·)) : l.getD 0 0 ≤ a := by
  cases l with
  | nil => simp
  | cons b l => simp only [List.pairwise_cons] at h; simpa using h.1 b (by simp)

def addB (m : ℕ) : ∀ (T : List (List ℕ)) (lam : List ℕ) (r : ℕ), IsTab T →
    (∀ z ∈ T.flatten, z < m) → lam.Pairwise (· ≥ ·) → (∀ a ∈ lam, 0 < a) → IsCorner lam r →
    sh T = decAt lam r →
    IsTab (addAt m r T) ∧ sh (addAt m r T) = lam ∧ rowOf m (addAt m r T) = r ∧
      rmv m (addAt m r T) = T ∧ (addAt m r T).flatten.Perm (m :: T.flatten) ∧
      (addAt m r T).headD [] = (if r = 0 then T.headD [] ++ [m] else T.headD [])
  | T, [], r, _, _, _, _, hc, _ => by simp [IsCorner] at hc
  | [], a :: l, 0, _, _, hpart, hpos, hc, hs => by
      have ha : a = 1 ∧ l = [] := by
        by_cases h : a = 1
        · have : decAt (a :: l) 0 = l := by simp [decAt, h]
          rw [this] at hs; exact ⟨h, by simpa [sh] using hs.symm⟩
        · have : decAt (a :: l) 0 = (a - 1) :: l := by simp [decAt, h]
          rw [this] at hs; simp [sh] at hs
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨by simp [addAt, IsTab, Dom], by simp [addAt, sh], by simp [addAt, rowOf],
        by simp [addAt, rmv], by simp [addAt], by simp [addAt]⟩
  | R :: t, a :: l, 0, hT, hlt, hpart, hpos, hc, hs => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      have hRm : ∀ z ∈ R, z < m := fun z hz => hlt z (by simp [hz])
      have hdec : decAt (a :: l) 0 = if a = 1 then l else (a - 1) :: l := rfl
      have ha1 : a ≠ 1 := by
        intro h1
        rw [hdec, if_pos h1] at hs
        have h2 := hc.2
        rw [← hs] at h2
        have h3 : R.length < a := by simpa [sh] using h2
        exact hR0 (List.eq_nil_of_length_eq_zero (by lia))
      rw [hdec, if_neg ha1] at hs
      simp only [sh, List.map_cons, List.cons.injEq] at hs
      have hapos : 0 < a := hpos a (by simp)
      refine ⟨?_, ?_, by simp [addAt, rowOf], ?_, ?_, by simp [addAt]⟩
      · simp only [addAt, IsTab]
        refine ⟨by simp, ?_, dom_ext _ _ _ hD, ht⟩
        rw [List.pairwise_append]
        refine ⟨hp, by simp, fun u hu v hv => ?_⟩
        simp at hv; subst hv; exact hRm u hu
      · simp only [addAt, sh, List.map_cons, List.length_append, List.length_singleton]
        have := hs.1
        rw [hs.2]; congr 1; lia
      · have hmm : m ∈ R ++ [m] := by simp
        show rmv m ((R ++ [m]) :: t) = R :: t
        unfold rmv; rw [if_pos hmm, List.dropLast_concat, if_neg hR0]
      · simp only [addAt, List.flatten_cons, List.append_assoc, List.singleton_append]
        exact List.perm_middle
  | [], a :: l, r + 1, _, _, _, _, _, hs => by simp [sh, decAt] at hs
  | R :: t, a :: l, r + 1, hT, hlt, hpart, hpos, hc, hs => by
      simp only [IsTab] at hT
      obtain ⟨hR0, hp, hD, ht⟩ := hT
      have hRm : ∀ z ∈ R, z < m := fun z hz => hlt z (by simp [hz])
      simp only [sh, List.map_cons, decAt, List.cons.injEq] at hs
      have hc' := (corner_cons a l r).1 hc
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := addB m t l r ht
        (fun z hz => hlt z (by simp only [List.flatten_cons, List.mem_append]; right; exact hz))
        (List.pairwise_cons.1 hpart).2 (fun x hx => hpos x (by simp [hx])) hc' hs.2
      have hmR : m ∉ R := fun h => lt_irrefl m (hRm m h)
      refine ⟨?_, ?_, ?_, ?_, ?_, by simp [addAt]⟩
      · simp only [addAt, IsTab]
        refine ⟨hR0, hp, ?_, b1⟩
        rw [b6]
        split_ifs with hr0
        · rw [dom_iff] at hD ⊢
          have hlen : (t.headD []).length + 1 ≤ R.length := by
            have e1 := sh_getD0 (addAt m r t)
            rw [b2, b6, if_pos hr0, List.length_append, List.length_singleton] at e1
            have := getD0_le a l hpart
            have := hs.1
            lia
          refine ⟨by rw [List.length_append, List.length_singleton]; lia, fun j hj => ?_⟩
          rw [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
          · rw [gd_app_lt _ _ j hj']; exact hD.2 j hj'
          · rw [gd_mid _ [] m]; exact hRm _ (gd_mem R _ (by lia))
        · exact hD
      · simp only [addAt, sh, List.map_cons]; simp only [sh] at b2; rw [b2, hs.1]
      · simp [addAt, rowOf, hmR, b3]
      · simp [addAt, rmv, hmR, b4]
      · simp only [addAt, List.flatten_cons]
        exact (b5.append_left R).trans List.perm_middle

def tabs_rec (S : Finset ℕ) (hS : S.Nonempty) (lam : List ℕ) (hlam : lam.sum = S.card)
    (hpart : lam.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ lam, 0 < a) :
    (tabs S lam).card = ∑ r ∈ (Finset.range lam.length).filter (fun r => IsCorner lam r),
      (tabs (S.erase (S.max' hS)) (decAt lam r)).card := by
  set m := S.max' hS with hm
  have hmS : m ∈ S := S.max'_mem hS
  have hsum' : ∀ r, IsCorner lam r → (decAt lam r).sum = (S.erase m).card := by
    intro r hr
    have := sum_decAt lam r hr
    rw [Finset.card_erase_of_mem hmS]; lia
  rw [← Finset.card_sigma]
  apply Finset.card_nbij' (fun T => (⟨rowOf m T, rmv m T⟩ : Σ _ : ℕ, List (List ℕ)))
    (fun p => addAt m p.1 p.2)
  · intro T hT
    simp only [Finset.mem_coe] at hT ⊢
    rw [mem_tabs S lam hlam] at hT
    obtain ⟨h1, h2, h3⟩ := hT
    rw [mem_perms] at h3
    have hmT : m ∈ T.flatten := by rw [← List.mem_toFinset, h3.2]; exact hmS
    have hle : ∀ z ∈ T.flatten, z ≤ m := fun z hz =>
      S.le_max' z (by rw [← h3.2, List.mem_toFinset]; exact hz)
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := remA m T h1 h3.1 hmT hle
    rw [h2] at c1 c3
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨c1.1, c1⟩, ?_⟩
    rw [mem_tabs _ _ (hsum' _ c1), mem_perms]
    have hnd := c5.nodup_iff.1 h3.1
    refine ⟨c2, c3, (List.nodup_cons.1 hnd).2, ?_⟩
    have e1 := List.toFinset_eq_of_perm _ _ c5
    rw [h3.2, List.toFinset_cons] at e1
    rw [e1, Finset.erase_insert (by simpa using (List.nodup_cons.1 hnd).1)]
  · intro p hp
    obtain ⟨r, T'⟩ := p
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp ⊢
    obtain ⟨⟨-, hc⟩, hT'⟩ := hp
    rw [mem_tabs _ _ (hsum' _ hc), mem_perms] at hT'
    obtain ⟨h1, h2, h3, h4⟩ := hT'
    have hlt : ∀ z ∈ T'.flatten, z < m := by
      intro z hz
      have : z ∈ S.erase m := by rw [← h4, List.mem_toFinset]; exact hz
      rw [Finset.mem_erase] at this
      exact lt_of_le_of_ne (S.le_max' z this.2) this.1
    obtain ⟨b1, b2, -, -, b5, -⟩ := addB m T' lam r h1 hlt hpart hpos hc h2
    rw [mem_tabs S lam hlam, mem_perms]
    have hmn : m ∉ T'.flatten := fun h => lt_irrefl m (hlt m h)
    refine ⟨b1, b2, b5.nodup_iff.2 (List.nodup_cons.2 ⟨hmn, h3⟩), ?_⟩
    rw [List.toFinset_eq_of_perm _ _ b5, List.toFinset_cons, h4, Finset.insert_erase hmS]
  · intro T hT
    simp only [Finset.mem_coe] at hT
    rw [mem_tabs S lam hlam] at hT
    obtain ⟨h1, h2, h3⟩ := hT
    rw [mem_perms] at h3
    have hmT : m ∈ T.flatten := by rw [← List.mem_toFinset, h3.2]; exact hmS
    have hle : ∀ z ∈ T.flatten, z ≤ m := fun z hz =>
      S.le_max' z (by rw [← h3.2, List.mem_toFinset]; exact hz)
    exact (remA m T h1 h3.1 hmT hle).2.2.2.1
  · intro p hp
    obtain ⟨r, T'⟩ := p
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨-, hc⟩, hT'⟩ := hp
    rw [mem_tabs _ _ (hsum' _ hc), mem_perms] at hT'
    obtain ⟨h1, h2, h3, h4⟩ := hT'
    have hlt : ∀ z ∈ T'.flatten, z < m := by
      intro z hz
      have : z ∈ S.erase m := by rw [← h4, List.mem_toFinset]; exact hz
      rw [Finset.mem_erase] at this
      exact lt_of_le_of_ne (S.le_max' z this.2) this.1
    obtain ⟨-, -, b3, b4, -, -⟩ := addB m T' lam r h1 hlt hpart hpos hc h2
    simp only [b3, b4]

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def P_snoc (l : List ℕ) (x : ℕ) :
    insertionTableau (l ++ [x]) = schenstedInsert x (insertionTableau l) := by
  simp [insertionTableau, List.foldl_append]

def N_eq_sum (T' : List (List ℕ)) (hT : IsTab T') (hnd : T'.flatten.Nodup) (h0 : T' ≠ []) :
    ∃ (Tf : ℕ → List (List ℕ)) (xf : ℕ → ℕ),
      (∀ r, IsCorner (sh T') r → IsTab (Tf r) ∧ T'.flatten.Perm (xf r :: (Tf r).flatten) ∧
        sh (Tf r) = decAt (sh T') r) ∧
      N T' = ∑ r ∈ (Finset.range (sh T').length).filter (fun r => IsCorner (sh T') r), N (Tf r) := by
  have hrev := rev T' hT hnd
  choose! Tf xf hTf using hrev
  have hshape : ∀ r, IsCorner (sh T') r → sh (Tf r) = decAt (sh T') r := by
    intro r hr
    obtain ⟨a1, a2, a3, a4, -⟩ := hTf r hr
    have hn := a4.nodup_iff.1 hnd
    have := (fwd (Tf r) (xf r) a1 hn).2.2.2
    rw [a2, a3] at this; exact this.symm
  refine ⟨Tf, xf, fun r hr => ⟨(hTf r hr).1, (hTf r hr).2.2.2.1, hshape r hr⟩, ?_⟩
  unfold N
  set S' := T'.flatten.toFinset with hS'
  set s := (perms S').filter (fun l => insertionTableau l = T') with hs
  let g : List ℕ → ℕ := fun l => insRow (l.getLast?.getD 0) (insertionTableau l.dropLast)
  -- decomposition of members of s
  have hdec : ∀ l ∈ s, ∃ l0 x, l = l0 ++ [x] ∧ l0.Nodup ∧ x ∉ l0 ∧
      schenstedInsert x (insertionTableau l0) = T' ∧ g l = insRow x (insertionTableau l0) := by
    intro l hl
    rw [hs, Finset.mem_filter, mem_perms] at hl
    obtain ⟨⟨hln, -⟩, hP⟩ := hl
    have hne : l ≠ [] := by
      rintro rfl; apply h0; rw [← hP]; rfl
    refine ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
    have e := (List.dropLast_append_getLast hne).symm
    rw [e, List.nodup_append] at hln
    refine ⟨hln.1, fun h => hln.2.2 _ h _ (by simp) rfl, ?_, ?_⟩
    · rw [← P_snoc, ← e]; exact hP
    · simp only [g, List.getLast?_eq_some_getLast hne, Option.getD_some]
  have hC : ∀ l ∈ s, g l ∈ (Finset.range (sh T').length).filter (fun r => IsCorner (sh T') r) := by
    intro l hl
    obtain ⟨l0, x, -, hl0, hx, hP, hg⟩ := hdec l hl
    obtain ⟨i1, i2⟩ := isTab_insertionTableau l0 hl0
    have hn : (x :: (insertionTableau l0).flatten).Nodup :=
      List.nodup_cons.2 ⟨fun h => hx (i2.subset h), i2.nodup_iff.2 hl0⟩
    have hc := (fwd _ x i1 hn).2.2.1
    rw [hP, ← hg] at hc
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hc.1, hc⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (fun l hl => hC l hl)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_filter] at hr
  obtain ⟨a1, a2, a3, a4, -⟩ := hTf r hr.2
  have hnx := a4.nodup_iff.1 hnd
  have hxT : xf r ∉ (Tf r).flatten := (List.nodup_cons.1 hnx).1
  have hfib : ∀ l ∈ s.filter (fun l => g l = r), ∃ l0, l = l0 ++ [xf r] ∧ l0.Nodup ∧
      insertionTableau l0 = Tf r := by
    intro l hl
    rw [Finset.mem_filter] at hl
    obtain ⟨l0, x, rfl, hl0, hx, hP, hg⟩ := hdec _ hl.1
    obtain ⟨i1, -⟩ := isTab_insertionTableau l0 hl0
    obtain ⟨u1, u2⟩ := uniq _ _ x (xf r) i1 a1 (hP.trans a2.symm) (by rw [← hg, hl.2, a3])
    exact ⟨l0, by rw [u2], hl0, u1⟩
  apply Finset.card_nbij' (fun l => l.dropLast) (fun l0 => l0 ++ [xf r])
  · intro l hl
    obtain ⟨l0, rfl, hl0, hP⟩ := hfib l hl
    simp only [Finset.mem_coe, Finset.mem_filter, List.dropLast_concat]
    refine ⟨(mem_perms _ _).2 ⟨hl0, ?_⟩, hP⟩
    rw [← hP]
    exact (List.toFinset_eq_of_perm _ _ (isTab_insertionTableau l0 hl0).2).symm
  · intro l0 hl0
    rw [Finset.mem_coe, Finset.mem_filter, mem_perms] at hl0
    rw [Finset.mem_coe, Finset.mem_filter, hs, Finset.mem_filter, mem_perms]
    obtain ⟨⟨hn0, hf0⟩, hP⟩ := hl0
    have hx0 : xf r ∉ l0 := fun h => hxT (by
      rw [← List.mem_toFinset, ← hf0, List.mem_toFinset]; exact h)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hn0, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun e => hx0 (e ▸ ha)⟩
    · rw [hS', List.toFinset_eq_of_perm _ _ a4]
      ext z; simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      rw [← List.mem_toFinset (a := z) (l := l0), hf0, List.mem_toFinset]
      tauto
    · rw [P_snoc, hP, a2]
    · simp only [g, List.getLast?_concat, Option.getD_some, List.dropLast_concat, hP, a3]
  · intro l hl
    obtain ⟨l0, rfl, -, -⟩ := hfib l hl
    simp
  · intro l0 _
    simp

def sh_part : ∀ T : List (List ℕ), IsTab T →
    (sh T).Pairwise (· ≥ ·) ∧ (∀ a ∈ sh T, 0 < a) ∧ ∀ b ∈ sh T, b ≤ (T.headD []).length
  | [], _ => by simp [sh]
  | R :: t, hT => by
      simp only [IsTab] at hT
      obtain ⟨hR0, -, hD, ht⟩ := hT
      obtain ⟨p1, p2, p3⟩ := sh_part t ht
      have hl : (t.headD []).length ≤ R.length := hD.1
      have hR : 0 < R.length := List.length_pos_of_ne_nil hR0
      simp only [sh, List.map_cons] at p1 p2 p3 ⊢
      refine ⟨List.pairwise_cons.2 ⟨fun b hb => le_trans (p3 b hb) hl, p1⟩, ?_, ?_⟩
      · intro a ha; rcases List.mem_cons.1 ha with rfl | ha
        · exact hR
        · exact p2 a ha
      · intro b hb; rcases List.mem_cons.1 hb with rfl | hb
        · simp
        · simpa using le_trans (p3 b hb) hl

def RS_aux : ∀ (n : ℕ) (T : List (List ℕ)), T.flatten.length = n → IsTab T → T.flatten.Nodup →
    N T = (tabs T.flatten.toFinset (sh T)).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT hnd
    by_cases h0 : T = []
    · subst h0
      show N [] = (tabs ∅ []).card
      have hI : IsTab [] := trivial
      simp [N, tabs, perms, insertionTableau, split, sh, hI, Finset.filter_singleton]
    · obtain ⟨Tf, xf, hTf, hsum⟩ := N_eq_sum T hT hnd h0
      rw [hsum]
      set S := T.flatten.toFinset with hS
      have hScard : S.card = n := by rw [hS, List.toFinset_card_of_nodup hnd, hn]
      have hlam : (sh T).sum = S.card := by
        rw [hScard, ← hn, List.length_flatten]; rfl
      have hSne : S.Nonempty := by
        obtain ⟨R, t, rfl⟩ := List.exists_cons_of_ne_nil h0
        simp only [IsTab] at hT
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil R hT.1
        exact ⟨z, by rw [hS, List.mem_toFinset]; simp [hz]⟩
      obtain ⟨hp, hpos, -⟩ := sh_part T hT
      rw [tabs_rec S hSne (sh T) hlam hp hpos]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_filter] at hr
      obtain ⟨a1, a2, a3⟩ := hTf r hr.2
      have hnx := a2.nodup_iff.1 hnd
      have hlen : (Tf r).flatten.length + 1 = n := by
        rw [← hn, a2.length_eq]; simp
      rw [ih _ (by lia) (Tf r) rfl a1 (List.nodup_cons.1 hnx).2, a3]
      apply tabs_card_congr
      rw [List.toFinset_card_of_nodup (List.nodup_cons.1 hnx).2,
        Finset.card_erase_of_mem (S.max'_mem hSne)]
      lia

def RS_count (T : List (List ℕ)) (hT : IsTab T) (hnd : T.flatten.Nodup) :
    N T = (tabs T.flatten.toFinset (sh T)).card :=
  RS_aux _ T rfl hT hnd

end OMA.Aux82353
namespace OMA.Aux82353
open OMA.S_mo_82353

def filter_aux (p : ℕ → Bool) (a : ℕ) (ha : p a = false) :
    ∀ (l' : List ℕ), ∀ x ∈ List.permutations'Aux a l', x.filter p = l'.filter p := by
  intro l'
  induction l' with
  | nil => intro x hx; simp at hx; subst hx; simp [ha]
  | cons b l ih =>
    intro x hx
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · simp [List.filter_cons, ha]
    · rw [List.filter_cons, List.filter_cons, ih y hy]

def sum_aux (G : List ℕ → ℕ) (p : ℕ → Bool) (a : ℕ) (ha : p a = false) (l' : List ℕ) :
    ((List.permutations'Aux a l').map (fun x => G (x.filter p))).sum = (l'.length + 1) * G (l'.filter p) := by
  rw [List.map_congr_left (fun x hx => by rw [filter_aux p a ha l' x hx])]
  simp [List.length_permutations'Aux]

def sum_flatMap_map (xs : List (List ℕ)) (f : List ℕ → List (List ℕ)) (g : List ℕ → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

def LL : ℕ → List ℕ
  | 0 => []
  | N + 1 => (N + 1) :: LL N

def mem_LL (N x : ℕ) : x ∈ LL N ↔ 1 ≤ x ∧ x ≤ N := by
  induction N with
  | zero => simp [LL]; lia
  | succ N ih => simp only [LL, List.mem_cons, ih]; lia

def length_LL (N : ℕ) : (LL N).length = N := by
  induction N with
  | zero => simp [LL]
  | succ N ih => simp [LL, ih]

def nodup_LL (N : ℕ) : (LL N).Nodup := by
  induction N with
  | zero => simp [LL]
  | succ N ih => simp only [LL, List.nodup_cons, mem_LL]; exact ⟨by lia, ih⟩

def step_sum (G : List ℕ → ℕ) (k N : ℕ) (hk : k ≤ N) :
    ((List.permutations' (LL (N + 1))).map (fun l => G (l.filter (fun x => decide (x ≤ k))))).sum
      = (N + 1) * ((List.permutations' (LL N)).map (fun l => G (l.filter (fun x => decide (x ≤ k))))).sum := by
  simp only [LL, List.permutations']
  rw [sum_flatMap_map]
  rw [List.map_congr_left (fun x hx => by
    rw [sum_aux G _ (N+1) (by simp; lia) x, (List.mem_permutations'.mp hx).length_eq, length_LL])]
  rw [List.sum_map_mul_left]

def restrict_sum (G : List ℕ → ℕ) (k : ℕ) : ∀ N, k ≤ N →
    k.factorial * ((List.permutations' (LL N)).map (fun l => G (l.filter (fun x => decide (x ≤ k))))).sum
      = N.factorial * ((List.permutations' (LL k)).map G).sum := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    congr 1
    congr 1
    apply List.map_congr_left
    intro l hl
    rw [List.filter_eq_self.mpr]
    intro x hx
    have := (List.mem_permutations'.mp hl).subset hx
    rw [mem_LL] at this
    simp [this.2]
  | succ N hN ih =>
    rw [step_sum G k N hN, Nat.factorial_succ]
    rw [mul_assoc, ← ih]; ring

def perms_sum (G : List ℕ → ℕ) (N : ℕ) :
    ∑ l ∈ perms (Finset.Icc 1 N), G l = ((List.permutations' (LL N)).map G).sum := by
  unfold perms
  rw [List.sum_toFinset _ (List.nodup_permutations _ (Finset.sort_nodup _ _))]
  apply List.Perm.sum_eq
  apply List.Perm.map
  refine (List.permutations_perm_permutations' _).trans ?_
  apply List.perm_permutations'_iff.mpr
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) (nodup_LL N)
  ext x; simp [mem_LL]

def card_perms (S : Finset ℕ) : (perms S).card = S.card.factorial := by
  unfold perms
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.sort_nodup _ _)),
    List.length_permutations, Finset.length_sort]

def perm_sum (G : List ℕ → ℝ) (N : ℕ) :
    ∑ σ : Equiv.Perm (Fin N), G (List.ofFn fun i => (σ i : ℕ) + 1) = ∑ l ∈ perms (Finset.Icc 1 N), G l := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
      (List.ofFn fun i => (σ i : ℕ) + 1) ∈ perms (Finset.Icc 1 N) := by
    intro σ _
    rw [mem_perms]
    constructor
    · rw [List.nodup_ofFn]
      intro i j h
      exact σ.injective (Fin.ext (by simpa using h))
    · ext x
      simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_Icc]
      constructor
      · rintro ⟨i, rfl⟩; have := (σ i).isLt; lia
      · rintro ⟨h1, h2⟩
        refine ⟨σ.symm ⟨x - 1, by lia⟩, ?_⟩
        simp; lia
  have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin N) => List.ofFn fun i => (σ i : ℕ) + 1)
      ((Finset.univ : Finset (Equiv.Perm (Fin N))) : Set (Equiv.Perm (Fin N))) := by
    intro σ _ τ _ h
    have := List.ofFn_injective h
    ext i
    have := congrFun this i
    simp at this; lia
  apply Finset.sum_nbij _ hmaps hinj
  · apply Finset.surjOn_of_injOn_of_card_le _ (fun σ hσ => hmaps σ hσ) hinj
    rw [card_perms, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.card_Icc]; simp
  · intro _ _; rfl

def restr (k : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: T => if r.filter (fun x => decide (x ≤ k)) = [] then restr k T
      else r.filter (fun x => decide (x ≤ k)) :: restr k T

def rowInsert_big (k x : ℕ) (hx : k < x) : ∀ r : List ℕ,
    ((rowInsert x r).1.filter (fun x => decide (x ≤ k)) = r.filter (fun x => decide (x ≤ k))) ∧
      ∀ y, (rowInsert x r).2 = some y → k < y := by
  intro r
  induction r with
  | nil => simp [rowInsert]; lia
  | cons y r ih =>
    simp only [rowInsert]
    split_ifs with h
    · simp only [List.filter_cons, Option.some.injEq]
      refine ⟨?_, fun z hz => by lia⟩
      have h1 : ¬ x ≤ k := by lia
      have h2 : ¬ y ≤ k := by lia
      simp [h1, h2]
    · simp only [List.filter_cons]
      exact ⟨by rw [ih.1], ih.2⟩

def rowInsert_small (k x : ℕ) (hx : x ≤ k) : ∀ r : List ℕ, r.Pairwise (· < ·) →
    rowInsert x (r.filter (fun x => decide (x ≤ k))) =
      ((rowInsert x r).1.filter (fun x => decide (x ≤ k)), (rowInsert x r).2.filter (fun x => decide (x ≤ k))) := by
  intro r hr
  induction r with
  | nil => simp [rowInsert, hx]
  | cons y r ih =>
    rw [List.pairwise_cons] at hr
    by_cases hy : y ≤ k
    · simp only [List.filter_cons, hy, decide_true, if_true, rowInsert]
      split_ifs with h
      · simp [List.filter_cons, hx, hy, Option.filter]
      · rw [ih hr.2]; simp [List.filter_cons, hy]
    · have hnil : r.filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha; have := hr.1 a ha; simp; lia
      simp only [List.filter_cons, hy, decide_false, if_false, hnil, rowInsert]
      have hxy : x < y := by lia
      simp [hxy, List.filter_cons, hx, hnil, hy, Option.filter, rowInsert]

def rowInsert_fst_ne_nil (x : ℕ) (r : List ℕ) : (rowInsert x r).1 ≠ [] := by
  cases r with
  | nil => simp [rowInsert]
  | cons y r => simp only [rowInsert]; split_ifs <;> simp

def tab_big (k : ℕ) : ∀ (T : List (List ℕ)) (r : List ℕ), IsTab (r :: T) → (∀ y ∈ r, k < y) →
    ∀ s ∈ T, ∀ y ∈ s, k < y := by
  intro T
  induction T with
  | nil => intro r _ _ s hs; simp at hs
  | cons s T ih =>
    intro r hT hr s' hs' y hy
    obtain ⟨hr0, hrs, hdom, hT'⟩ := hT
    have hs0 : ∀ z ∈ s, k < z := by
      obtain ⟨hsne, hss, -, -⟩ := hT'
      obtain ⟨a, s1, rfl⟩ := List.exists_cons_of_ne_nil hsne
      obtain ⟨b, r1, rfl⟩ := List.exists_cons_of_ne_nil hr0
      have hab : b < a := by
        obtain ⟨-, h2⟩ := hdom
        simp at h2
        exact h2.1
      have hb := hr b (by simp)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · lia
      · have := List.rel_of_pairwise_cons hss hz; lia
    rcases List.mem_cons.mp hs' with rfl | hs'
    · exact hs0 y hy
    · exact ih s hT' hs0 s' hs' y hy

def restr_nil_of_big (k : ℕ) : ∀ T : List (List ℕ), (∀ s ∈ T, ∀ y ∈ s, k < y) → restr k T = [] := by
  intro T hT
  induction T with
  | nil => rfl
  | cons s T ih =>
    have h1 : s.filter (fun x => decide (x ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; have := hT s (by simp) a ha; simp; lia
    simp only [restr, h1, if_true]
    exact ih (fun s' hs' => hT s' (by simp [hs']))

def restr_big (k x : ℕ) (hx : k < x) : ∀ T : List (List ℕ),
    restr k (schenstedInsert x T) = restr k T := by
  intro T
  induction T generalizing x with
  | nil =>
    simp [schenstedInsert, restr]; lia
  | cons r T ih =>
    obtain ⟨h1, h2⟩ := rowInsert_big k x hx r
    simp only [schenstedInsert]
    rcases hri : rowInsert x r with ⟨r', b⟩
    rw [hri] at h1 h2
    simp only at h1 h2
    cases b with
    | none => simp only [restr, h1]
    | some y => simp only [restr, h1, ih y (h2 y rfl)]

def restr_small (k x : ℕ) (hx : x ≤ k) : ∀ T : List (List ℕ), IsTab T →
    restr k (schenstedInsert x T) = schenstedInsert x (restr k T) := by
  intro T
  induction T generalizing x with
  | nil => simp [schenstedInsert, restr, hx]
  | cons r T ih =>
    intro hT
    have hsort : r.Pairwise (· < ·) := hT.2.1
    have hR := rowInsert_small k x hx r hsort
    have hne := rowInsert_fst_ne_nil x (r.filter (fun x => decide (x ≤ k)))
    rcases hri : rowInsert x r with ⟨r', b⟩
    rw [hri] at hR
    simp only at hR
    rw [hR] at hne
    -- the restricted tail part
    have key : ∀ rest : List (List ℕ), (b.filter (fun x => decide (x ≤ k)) = none → restr k rest = restr k T) →
        (∀ y, b.filter (fun x => decide (x ≤ k)) = some y → restr k rest = schenstedInsert y (restr k T)) →
        restr k (r' :: rest) = schenstedInsert x (restr k (r :: T)) := by
      intro rest hn hs
      by_cases hrf : r.filter (fun x => decide (x ≤ k)) = []
      · have hbig : ∀ y ∈ r, k < y := by
          intro y hy; have := List.filter_eq_nil_iff.mp hrf y hy; simp at this; lia
        have hT0 := restr_nil_of_big k T (tab_big k T r hT hbig)
        simp only [restr, hrf, if_true, hT0]
        rw [hrf] at hR
        simp only [rowInsert] at hR
        have hr' : r'.filter (fun x => decide (x ≤ k)) = [x] := (Prod.mk.inj hR).1.symm
        have hb : b.filter (fun x => decide (x ≤ k)) = none := (Prod.mk.inj hR).2.symm
        rw [hn hb, hT0, hr']
        simp [schenstedInsert]
      · simp only [restr, hrf, if_false, hne, schenstedInsert, hR]
        cases hbf : b.filter (fun x => decide (x ≤ k)) with
        | none => simp only [hn hbf]
        | some y => simp only [hs y hbf]
    simp only [schenstedInsert, hri]
    cases b with
    | none => exact key T (fun _ => rfl) (fun y hy => by simp at hy)
    | some y =>
      apply key
      · intro hn
        have : k < y := by simp at hn; lia
        exact restr_big k y this T
      · intro z hz
        have hzy : z = y ∧ y ≤ k := by
          simp [Option.filter] at hz; exact ⟨hz.2.symm, hz.1⟩
        obtain ⟨rfl, hz⟩ := hzy
        exact ih z hz hT.2.2.2

def P_append (l : List ℕ) (x : ℕ) :
    insertionTableau (l ++ [x]) = schenstedInsert x (insertionTableau l) := by
  simp [insertionTableau, List.foldl_append]

def restr_P (k : ℕ) : ∀ l : List ℕ, l.Nodup →
    insertionTableau (l.filter (fun x => decide (x ≤ k))) = restr k (insertionTableau l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton l x ih =>
    intro hl
    have hl' : l.Nodup := (List.nodup_append.mp hl).1
    rw [List.filter_append, P_append]
    by_cases hx : x ≤ k
    · simp only [List.filter_cons, List.filter_nil, hx, decide_true, if_true]
      rw [P_append, ih hl', restr_small k x hx _ (isTab_insertionTableau l hl').1]
    · simp only [List.filter_cons, List.filter_nil, hx, decide_false, Bool.false_eq_true, if_false,
        List.append_nil]
      rw [ih hl', restr_big k x (by lia)]

def row_getD (k : ℕ) : ∀ (r : List ℕ), r.Pairwise (· < ·) → ∀ j,
    (r.filter (fun x => decide (x ≤ k))).getD j 0 = if r.getD j 0 ≤ k then r.getD j 0 else 0 := by
  intro r hr
  induction r with
  | nil => intro j; simp
  | cons y r ih =>
    rw [List.pairwise_cons] at hr
    intro j
    by_cases hy : y ≤ k
    · simp only [List.filter_cons, hy, decide_true, if_true]
      cases j with
      | zero => simp [hy]
      | succ j => simp only [List.getD_cons_succ]; exact ih hr.2 j
    · have hnil : r.filter (fun x => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha; have := hr.1 a ha; simp; lia
      simp only [List.filter_cons, hy, decide_false, hnil]
      cases j with
      | zero => simp [hy]
      | succ j =>
        simp only [List.getD_cons_succ, List.getD_nil]
        rw [List.getD_eq_getElem?_getD]
        cases h : r[j]? with
        | none => simp [h]
        | some z =>
          have hz : z ∈ r := List.mem_of_getElem? h
          have := hr.1 z hz
          have : ¬ z ≤ k := by lia
          simp [h, this]

def big_getD (k : ℕ) (r : List ℕ) (hr : ∀ y ∈ r, k < y) (j : ℕ) :
    (if r.getD j 0 ≤ k then r.getD j 0 else 0) = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : r[j]? with
  | none => simp
  | some z =>
    have := hr z (List.mem_of_getElem? h)
    have : ¬ z ≤ k := by lia
    simp [this]

def getD_mem {α : Type} (r : List α) (j : ℕ) (d : α) : r.getD j d ∈ r ∨ r.getD j d = d := by
  by_cases hj : j < r.length
  · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem _
  · right; exact List.getD_eq_default r d (by lia)

def big_getD2 (k : ℕ) (T : List (List ℕ)) (hT : ∀ s ∈ T, ∀ y ∈ s, k < y) (i j : ℕ) :
    (if (T.getD i []).getD j 0 ≤ k then (T.getD i []).getD j 0 else 0) = 0 := by
  apply big_getD
  intro y hy
  rcases getD_mem T i [] with h | h
  · exact hT _ h y hy
  · rw [h] at hy; simp at hy

def entry_restr (k : ℕ) : ∀ T : List (List ℕ), IsTab T → ∀ m n, 1 ≤ m →
    entry (restr k T) m n = if entry T m n ≤ k then entry T m n else 0 := by
  intro T
  induction T with
  | nil => intro _ m n _; simp [entry, restr]
  | cons r T ih =>
    intro hT m n hm
    by_cases hrf : r.filter (fun x => decide (x ≤ k)) = []
    · have hbig : ∀ y ∈ r, k < y := by
        intro y hy; have := List.filter_eq_nil_iff.mp hrf y hy; simp at this; lia
      have htb := tab_big k T r hT hbig
      simp only [restr, hrf, if_true, restr_nil_of_big k T htb]
      have e0 : entry [] m n = 0 := by simp [entry]
      rw [e0]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
      cases m' with
      | zero => simp only [entry, Nat.add_sub_cancel, List.getD_cons_zero]; rw [big_getD k r hbig]
      | succ m' =>
        simp only [entry, Nat.add_sub_cancel, List.getD_cons_succ]
        exact (big_getD2 k T htb m' (n - 1)).symm
    · simp only [restr, hrf, if_false]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
      cases m' with
      | zero =>
        simp only [entry, Nat.add_sub_cancel, List.getD_cons_zero]
        exact row_getD k r hT.2.1 _
      | succ m' =>
        have := ih hT.2.2.2 (m' + 1) n (by lia)
        simpa [entry] using this

def entry_mem (T : List (List ℕ)) (m n : ℕ) (h : entry T m n ≠ 0) : entry T m n ∈ T.flatten := by
  unfold entry at *
  rcases getD_mem (T.getD (m - 1) []) (n - 1) 0 with h1 | h1
  · rcases getD_mem T (m - 1) [] with h2 | h2
    · exact List.mem_flatten.mpr ⟨_, h2, h1⟩
    · rw [h2] at h1; simp at h1
  · exact absurd h1 h

def count_lt (e : ℕ) : ∀ N, ∑ k ∈ Finset.range N, (if k < e then (1 : ℝ) else 0) = (min N e : ℕ) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : N < e
    · rw [if_pos h, Nat.min_eq_left (by lia), Nat.min_eq_left (by lia)]; push_cast; ring
    · rw [if_neg h, Nat.min_eq_right (by lia), Nat.min_eq_right (by lia)]; ring

def entry_sum (e N : ℕ) (he : e ≤ N) :
    (e : ℝ) = ∑ k ∈ Finset.range N,
      ((if (if e ≤ k then e else 0) = 0 then (1 : ℝ) else 0) - (if e = 0 then (1 : ℝ) else 0)) := by
  by_cases h0 : e = 0
  · subst h0; simp
  · have : ∀ k, (if (if e ≤ k then e else 0) = 0 then (1 : ℝ) else 0) - (if e = 0 then (1 : ℝ) else 0)
        = if k < e then 1 else 0 := by
      intro k
      by_cases hk : e ≤ k
      · have : ¬ k < e := by lia
        simp [hk, h0, this]
      · have : k < e := by lia
        simp [hk, h0, this]
    simp only [this]
    rw [count_lt, Nat.min_eq_right he]

noncomputable def q (m n k : ℕ) : ℝ :=
  (((perms (Finset.Icc 1 k)).filter (fun l => entry (insertionTableau l) m n = 0)).card : ℝ) / (k.factorial : ℝ)

def card_eq_listsum (m n k : ℕ) :
    ((perms (Finset.Icc 1 k)).filter (fun l => entry (insertionTableau l) m n = 0)).card =
      ((List.permutations' (LL k)).map (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0)).sum := by
  rw [Finset.card_filter, perms_sum]

def avgP_eq (N m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    avgP N m n = ∑ k ∈ Finset.range N, (q m n k - q m n N) := by
  have hN : (N.factorial : ℝ) ≠ 0 := by positivity
  unfold avgP
  rw [show (∑ σ : Equiv.Perm (Fin N), (entry (tableauP N σ) m n : ℝ)) =
      ∑ σ : Equiv.Perm (Fin N), (fun l => (entry (insertionTableau l) m n : ℝ))
        (List.ofFn fun i => (σ i : ℕ) + 1) from rfl,
    perm_sum (fun l => (entry (insertionTableau l) m n : ℝ)) N]
  have step : ∀ l ∈ perms (Finset.Icc 1 N), (entry (insertionTableau l) m n : ℝ) =
      ∑ k ∈ Finset.range N, ((if entry (insertionTableau (l.filter (fun x => decide (x ≤ k)))) m n = 0
        then (1 : ℝ) else 0) - (if entry (insertionTableau l) m n = 0 then (1 : ℝ) else 0)) := by
    intro l hl
    rw [mem_perms] at hl
    have hT := isTab_insertionTableau l hl.1
    have he : entry (insertionTableau l) m n ≤ N := by
      by_cases h0 : entry (insertionTableau l) m n = 0
      · lia
      · have h1 := entry_mem _ m n h0
        have h2 : entry (insertionTableau l) m n ∈ l.toFinset := List.mem_toFinset.mpr (hT.2.subset h1)
        rw [hl.2, Finset.mem_Icc] at h2
        exact h2.2
    rw [entry_sum _ N he]
    apply Finset.sum_congr rfl
    intro k _
    rw [restr_P k l hl.1, entry_restr k _ hT.1 m n hm]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ l ∈ perms (Finset.Icc 1 N), (if entry (insertionTableau (l.filter (fun x => decide (x ≤ k)))) m n = 0
        then (1 : ℝ) else 0)
      = ((((List.permutations' (LL N)).map (fun l => (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0)
          (l.filter (fun x => decide (x ≤ k))))).sum : ℕ) : ℝ) := by
    rw [← perms_sum]; push_cast; rfl
  have h2 := restrict_sum (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0) k N (by lia)
  have h3 : ∑ l ∈ perms (Finset.Icc 1 N), (if entry (insertionTableau l) m n = 0 then (1 : ℝ) else 0)
      = (((perms (Finset.Icc 1 N)).filter (fun l => entry (insertionTableau l) m n = 0)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [h1, h3]
  unfold q
  rw [card_eq_listsum m n k]
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2' : ((((List.permutations' (LL N)).map (fun l => (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0)
          (l.filter (fun x => decide (x ≤ k))))).sum : ℕ) : ℝ) * (k.factorial : ℝ) =
      (N.factorial : ℝ) * (((List.permutations' (LL k)).map (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0)).sum : ℕ) := by
    exact_mod_cast (by rw [mul_comm]; exact h2)
  beta_reduce at h2'
  field_simp
  linear_combination h2'

end OMA.Aux82353

open Polynomial

namespace OMA.Aux82353
def coeffOnePlusXsq (m d : ℕ) : ((1 + X ^ 2 : ℤ[X]) ^ m).coeff d = if 2 ∣ d then (m.choose (d / 2) : ℤ) else 0 := by
  have h : ((1 + X ^ 2 : ℤ[X]) ^ m) = expand ℤ 2 ((1 + X) ^ m) := by
    simp [map_pow, map_add, expand_X]
  rw [h, coeff_expand (by norm_num), coeff_one_add_X_pow]

def coeffSplit (n s : ℕ) : ((1 + X : ℤ[X]) ^ (2 * n)).coeff (n + s) =
    ∑ a ∈ Finset.range (n + 1), (2 : ℤ) ^ a * (n.choose a : ℤ) * ((1 + X ^ 2 : ℤ[X]) ^ (n - a)).coeff (n + s - a) := by
  have h : (1 + X : ℤ[X]) ^ (2 * n) = (C 2 * X + (1 + X ^ 2)) ^ n := by
    rw [pow_mul]; congr 1; simp only [map_ofNat]; ring
  rw [h, add_pow, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : a ≤ n + s := by have := Finset.mem_range.mp ha; lia
  have : (C 2 * X) ^ a * (1 + X ^ 2 : ℤ[X]) ^ (n - a) * (n.choose a : ℤ[X]) =
      C ((2 : ℤ) ^ a * (n.choose a : ℤ)) * (X ^ a * (1 + X ^ 2) ^ (n - a)) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [this, coeff_C_mul, coeff_X_pow_mul', if_pos ha']


noncomputable def beta (m : ℕ) : ℤ := ((1 + X ^ 2 : ℤ[X]) ^ m).coeff m - ((1 + X ^ 2 : ℤ[X]) ^ m).coeff (m + 1)

def betaSum (n : ℕ) : ∑ a ∈ Finset.range (n + 1), (2 : ℤ) ^ a * (n.choose a : ℤ) * beta (n - a) = (catalan n : ℤ) := by
  have h0 := coeffSplit n 0
  have h1 := coeffSplit n 1
  rw [coeff_one_add_X_pow] at h0 h1
  have e : ∑ a ∈ Finset.range (n + 1), (2 : ℤ) ^ a * (n.choose a : ℤ) * beta (n - a)
      = ((2 * n).choose (n + 0) : ℤ) - ((2 * n).choose (n + 1) : ℤ) := by
    rw [h0, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' := Finset.mem_range.mp ha
    have e1 : n + 0 - a = n - a := by lia
    have e2 : n + 1 - a = n - a + 1 := by lia
    rw [e1, e2, beta]; ring
  rw [e, add_zero]
  have c1 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at c1
  have c2 := Nat.choose_succ_right_eq (2 * n) n
  have e3 : 2 * n - n = n := by lia
  rw [e3] at c2
  have c1' : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by exact_mod_cast c1
  have c2' : ((2 * n).choose (n + 1) : ℤ) * ((n : ℤ) + 1) = ((2 * n).choose n : ℤ) * n := by exact_mod_cast c2
  have hpos : ((n : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  linear_combination -c2' - c1'

def betaEven (k : ℕ) : beta (2 * k) = ((2 * k).choose k : ℤ) := by
  rw [beta, coeffOnePlusXsq, coeffOnePlusXsq, if_pos (dvd_mul_right 2 k), if_neg (by lia)]
  simp

def betaOdd (k : ℕ) : beta (2 * k + 1) = -((2 * k + 1).choose (k + 1) : ℤ) := by
  rw [beta, coeffOnePlusXsq, coeffOnePlusXsq, if_neg (by lia), if_pos (by lia)]
  have : (2 * k + 1 + 1) / 2 = k + 1 := by lia
  rw [this]; ring

def betaAbs (m : ℕ) : |(beta m : ℝ)| ≤ 2 ^ m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [betaEven]; push_cast
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow _ _
  · rw [betaOdd]; push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow _ _

noncomputable def fb (m : ℕ) : ℝ := (beta m : ℝ) / (m.factorial : ℝ)

def fbEven (k : ℕ) : fb (2 * k) = 1 / ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial k k
  rw [← two_mul] at h
  have h' : ((2 * k).choose k : ℝ) * k.factorial * k.factorial = (2 * k).factorial := by exact_mod_cast h
  have hC : ((2 * k).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  rw [fb, betaEven, ← h']
  push_cast
  field_simp

def fbOdd (k : ℕ) : fb (2 * k + 1) = -(1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial k (k + 1)
  have e : k + (k + 1) = 2 * k + 1 := by lia
  rw [e] at h
  have h' : ((2 * k + 1).choose (k + 1) : ℝ) * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
    exact_mod_cast h
  have hC : ((2 * k + 1).choose (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  rw [fb, betaOdd, ← h']
  push_cast
  field_simp

def hI0 : besselI 0 2 = ∑' k : ℕ, fb (2 * k) := by
  unfold besselI; congr 1; ext k; rw [fbEven]; norm_num

def hI1 : besselI 1 2 = ∑' k : ℕ, -fb (2 * k + 1) := by
  unfold besselI; congr 1; ext k; rw [fbOdd]; norm_num

def fbNormSummable : Summable (fun m => ‖fb m‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (Real.summable_pow_div_factorial 2)
  rw [Real.norm_eq_abs, fb, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m.factorial)]
  gcongr
  exact betaAbs m

def fbHasSum : HasSum fb (besselI 0 2 - besselI 1 2) := by
  have hs : Summable fb := fbNormSummable.of_norm
  have inj1 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simp at h; lia
  have inj2 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp at h; lia
  have he : HasSum (fun k => fb (2 * k)) (besselI 0 2) := by
    rw [hI0]; exact (hs.comp_injective inj1).hasSum
  have ho : HasSum (fun k => fb (2 * k + 1)) (-besselI 1 2) := by
    rw [hI1, tsum_neg, neg_neg]; exact (hs.comp_injective inj2).hasSum
  rw [sub_eq_add_neg]
  exact HasSum.even_add_odd he ho

def termId (n : ℕ) : ∑ a ∈ Finset.range (n + 1), (2 : ℝ) ^ a / (a.factorial : ℝ) * fb (n - a)
    = (catalan n : ℝ) / (n.factorial : ℝ) := by
  have hs := betaSum n
  have hs' : (∑ a ∈ Finset.range (n + 1), (2 : ℝ) ^ a * (n.choose a : ℝ) * (beta (n - a) : ℝ)) = (catalan n : ℝ) := by
    exact_mod_cast hs
  rw [← hs', Finset.sum_div]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : a ≤ n := by have := Finset.mem_range.mp ha; lia
  have hc : (n.choose a : ℝ) * a.factorial * (n - a).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
  rw [fb, ← hc]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - a).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos ha').ne'
  field_simp

def bessel_cat : HasSum (fun j : ℕ => (catalan j : ℝ) / (j.factorial : ℝ))
    (Real.exp 2 * (besselI 0 2 - besselI 1 2)) := by
  have hexp : HasSum (fun n : ℕ => (2 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 2) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 : ℝ)
  have hnE : Summable (fun n : ℕ => ‖(2 : ℝ) ^ n / (n.factorial : ℝ)‖) := by
    simpa only [Real.norm_eq_abs] using (Real.summable_pow_div_factorial 2).abs
  have hc := hasSum_sum_range_mul_of_summable_norm hnE fbNormSummable
  rw [hexp.tsum_eq, fbHasSum.tsum_eq] at hc
  have key : (fun n : ℕ => ∑ a ∈ Finset.range (n + 1), (2 : ℝ) ^ a / (a.factorial : ℝ) * fb (n - a))
      = fun j : ℕ => (catalan j : ℝ) / (j.factorial : ℝ) := funext termId
  rw [key] at hc
  exact hc

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353
end OMA.Aux82353


namespace OMA.Aux82353
open OMA.S_mo_82353

def cMemPerms {S : Finset ℕ} {l : List ℕ} : l ∈ perms S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [perms, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (Finset.sort_nodup _ _), (List.toFinset_eq_of_perm _ _ h).trans (Finset.sort_toFinset _ _)⟩
  · rintro ⟨nd, e⟩
    exact (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
      (fun a => by rw [Finset.mem_sort, ← e, List.mem_toFinset])

def cCardPerms (S : Finset ℕ) : (perms S).card = S.card.factorial := by
  rw [perms, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.sort_nodup _ _)),
    List.length_permutations, Finset.length_sort]

def cFlattenSplit (lam l : List ℕ) : (split lam l).flatten = l.take lam.sum := by
  induction lam generalizing l with
  | nil => simp [split]
  | cons a lam ih =>
    simp only [split, List.flatten_cons, ih, List.sum_cons]
    rw [List.take_add]

def split_sh (T : List (List ℕ)) : split (sh T) T.flatten = T := by
  induction T with
  | nil => simp [split, sh]
  | cons r T ih =>
    simp only [sh, List.map_cons, split, List.flatten_cons, List.take_left, List.drop_left]
    exact congrArg _ ih

def length_flatten_sh (T : List (List ℕ)) : T.flatten.length = (sh T).sum := by
  simp [sh, List.length_flatten]

def cMemTabs {S : Finset ℕ} {lam : List ℕ} {T : List (List ℕ)} (hsum : lam.sum = S.card) :
    T ∈ tabs S lam ↔ IsTab T ∧ sh T = lam ∧ T.flatten ∈ perms S := by
  rw [tabs, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, ht, hs⟩
    refine ⟨ht, hs, ?_⟩
    have hlen : l.length = S.card := by
      have := (cMemPerms.mp hl)
      rw [← this.2, List.toFinset_card_of_nodup this.1]
    rw [cFlattenSplit, hsum, ← hlen, List.take_length]
    exact hl
  · rintro ⟨ht, hs, hp⟩
    exact ⟨⟨T.flatten, hp, by rw [← hs, split_sh]⟩, ht, hs⟩

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def Lam (S : Finset ℕ) : Finset (List ℕ) := ((perms S).image insertionTableau).image sh

def flat_P {S : Finset ℕ} {l : List ℕ} (hl : l ∈ perms S) :
    IsTab (insertionTableau l) ∧ (insertionTableau l).flatten ∈ perms S := by
  have h := cMemPerms.mp hl
  have h2 := isTab_insertionTableau l h.1
  refine ⟨h2.1, cMemPerms.mpr ⟨h2.2.nodup_iff.mpr h.1, ?_⟩⟩
  rw [List.toFinset_eq_of_perm _ _ h2.2, h.2]

def sum_of_mem_Lam {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ Lam S) : lam.sum = S.card := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
  have := cMemPerms.mp (flat_P hl).2
  rw [← length_flatten_sh, ← this.2, List.toFinset_card_of_nodup this.1]

/-- every tableau in `tabs S lam` is an insertion tableau. -/
def tabs_sub_image {S : Finset ℕ} {lam : List ℕ} (hsum : lam.sum = S.card) {T : List (List ℕ)}
    (hT : T ∈ tabs S lam) : T ∈ (perms S).image insertionTableau := by
  obtain ⟨ht, hs, hp⟩ := (cMemTabs hsum).mp hT
  have hnd := (cMemPerms.mp hp)
  have hN := RS_count T ht hnd.1
  rw [hnd.2, hs] at hN
  have hpos : 0 < N T := by rw [hN]; exact Finset.card_pos.mpr ⟨T, hT⟩
  unfold N at hpos
  rw [hnd.2] at hpos
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hl
  exact Finset.mem_image.mpr ⟨l, hl.1, hl.2⟩

def image_filter_sh {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ Lam S) :
    ((perms S).image insertionTableau).filter (fun T => sh T = lam) = tabs S lam := by
  have hsum := sum_of_mem_Lam h
  ext T
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hs⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
    exact (cMemTabs hsum).mpr ⟨(flat_P hl).1, hs, (flat_P hl).2⟩
  · intro hT
    exact ⟨tabs_sub_image hsum hT, ((cMemTabs hsum).mp hT).2.1⟩

def fiber_card {S : Finset ℕ} {T : List (List ℕ)} (hT : T ∈ (perms S).image insertionTableau) :
    ((perms S).filter (fun l => insertionTableau l = T)).card = (tabs S (sh T)).card := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
  have h := flat_P hl
  have hnd := cMemPerms.mp h.2
  have hN := RS_count _ h.1 hnd.1
  unfold N at hN
  rw [hnd.2] at hN
  exact hN

def count_shape (S : Finset ℕ) (p : List ℕ → Prop) [DecidablePred p] :
    ((perms S).filter (fun l => p (sh (insertionTableau l)))).card =
      ∑ lam ∈ (Lam S).filter p, ((tabs S lam).card) ^ 2 := by
  set I := (perms S).image insertionTableau with hI
  have step1 : ((perms S).filter (fun l => p (sh (insertionTableau l)))).card =
      ∑ T ∈ I.filter (fun T => p (sh T)), ((perms S).filter (fun l => insertionTableau l = T)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := insertionTableau) (t := I.filter (fun T => p (sh T)))]
    · refine Finset.sum_congr rfl (fun T hT => ?_)
      congr 1
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; refine ⟨⟨a, ?_⟩, b⟩; rw [b]; exact (Finset.mem_filter.mp hT).2
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
      exact ⟨Finset.mem_image_of_mem _ hl.1, hl.2⟩
  rw [step1]
  have step2 : ∑ T ∈ I.filter (fun T => p (sh T)), ((perms S).filter (fun l => insertionTableau l = T)).card
      = ∑ T ∈ I.filter (fun T => p (sh T)), (tabs S (sh T)).card := by
    refine Finset.sum_congr rfl (fun T hT => ?_)
    exact fiber_card (Finset.mem_filter.mp hT).1
  rw [step2, Finset.sum_comp (fun lam => (tabs S lam).card) sh]
  have himg : (I.filter (fun T => p (sh T))).image sh = (Lam S).filter p := by
    ext x
    simp only [Lam, hI, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨⟨l, hl, rfl⟩, hp⟩, rfl⟩
      exact ⟨⟨_, ⟨l, hl, rfl⟩, rfl⟩, hp⟩
    · rintro ⟨⟨T, ⟨l, hl, rfl⟩, rfl⟩, hp⟩
      exact ⟨_, ⟨⟨l, hl, rfl⟩, hp⟩, rfl⟩
  rw [himg]
  refine Finset.sum_congr rfl (fun lam hlam => ?_)
  have hlam' := Finset.mem_filter.mp hlam
  rw [Finset.filter_filter]
  have : I.filter (fun T => p (sh T) ∧ sh T = lam) = I.filter (fun T => sh T = lam) := by
    ext T; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by rw [c]; exact hlam'.2, c⟩
  rw [this, hI, image_filter_sh hlam'.1, smul_eq_mul, sq]

def total_count (S : Finset ℕ) : ∑ lam ∈ Lam S, ((tabs S lam).card) ^ 2 = S.card.factorial := by
  have := count_shape S (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at this
  rw [← this, cCardPerms]

/-- outside `Lam S`, the tableau count vanishes. -/
def tabs_zero_of_not_mem {S : Finset ℕ} {lam : List ℕ} (hsum : lam.sum = S.card) (h : lam ∉ Lam S) :
    (tabs S lam).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  apply h
  exact Finset.mem_image.mpr ⟨T, tabs_sub_image hsum hT, ((cMemTabs hsum).mp hT).2.1⟩

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def Absent (m n : ℕ) (lam : List ℕ) : Prop := ¬ (m - 1 < lam.length ∧ n - 1 < lam.getD (m - 1) 0)

instance (m n : ℕ) : DecidablePred (Absent m n) := by
  intro lam; unfold Absent; infer_instance

def sh_getD (T : List (List ℕ)) (i : ℕ) : (sh T).getD i 0 = (T.getD i []).length := by
  have := List.getD_map (l := T) (n := i) (d := ([] : List ℕ)) List.length
  simpa [sh] using this

def entry_zero_iff (T : List (List ℕ)) (hpos : ∀ x ∈ T.flatten, 0 < x) (i j : ℕ) :
    entry T i j = 0 ↔ Absent i j (sh T) := by
  unfold Absent entry
  rw [sh_getD]
  have hl : (sh T).length = T.length := by simp [sh]
  rw [hl]
  by_cases h1 : i - 1 < T.length
  · by_cases h2 : j - 1 < (T.getD (i - 1) []).length
    · simp only [h1, h2, and_self, not_true_eq_false, iff_false]
      rw [List.getD_eq_getElem _ _ h2]
      apply Nat.pos_iff_ne_zero.mp
      apply hpos
      rw [List.mem_flatten]
      refine ⟨T.getD (i - 1) [], ?_, List.getElem_mem h2⟩
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    · simp only [h2, and_false, not_false_eq_true, iff_true]
      exact List.getD_eq_default _ _ (by lia)
  · simp only [h1, false_and, not_false_eq_true, iff_true]
    rw [List.getD_eq_default T [] (by lia)]
    simp

def q_eq (m n k : ℕ) : q m n k =
    ((∑ lam ∈ (Lam (Finset.Icc 1 k)).filter (Absent m n), ((tabs (Finset.Icc 1 k) lam).card) ^ 2 : ℕ) : ℝ)
      / (k.factorial : ℝ) := by
  unfold q
  rw [← count_shape]
  congr 3
  ext l
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hl, h⟩; refine ⟨hl, ?_⟩
    rwa [← entry_zero_iff]
    intro x hx
    have h2 := (flat_P hl).2
    have := cMemPerms.mp h2
    rw [← List.mem_toFinset, this.2] at hx
    exact (Finset.mem_Icc.mp hx).1
  · rintro ⟨hl, h⟩; refine ⟨hl, ?_⟩
    rwa [entry_zero_iff]
    intro x hx
    have h2 := (flat_P hl).2
    have := cMemPerms.mp h2
    rw [← List.mem_toFinset, this.2] at hx
    exact (Finset.mem_Icc.mp hx).1

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def isTab_sh (T : List (List ℕ)) (h : IsTab T) :
    (sh T).Pairwise (· ≥ ·) ∧ (∀ a ∈ sh T, 0 < a) ∧ ∀ a ∈ sh T, a ≤ (T.headD []).length := by
  induction T with
  | nil => simp [sh]
  | cons r T ih =>
    obtain ⟨hr, _, hdom, hT⟩ := h
    obtain ⟨ih1, ih2, ih3⟩ := ih hT
    have hb : ∀ a ∈ sh T, a ≤ r.length := fun a ha => (ih3 a ha).trans hdom.1
    simp only [sh, List.map_cons] at ih1 ih2 ih3 hb ⊢
    refine ⟨List.pairwise_cons.mpr ⟨fun a ha => hb a ha, ih1⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.length_pos_iff.mpr hr
      · exact ih2 a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · simpa using hb a ha

def part_of_mem_Lam {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ Lam S) :
    lam.Pairwise (· ≥ ·) ∧ (∀ a ∈ lam, 0 < a) ∧ lam.sum = S.card := by
  refine ⟨?_, ?_, sum_of_mem_Lam h⟩ <;>
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
    have := isTab_sh _ (flat_P hl).1
    first | exact this.1 | exact this.2.1

def sum_U {S : Finset ℕ} {A : List ℕ → Prop} [DecidablePred A] (U : Finset (List ℕ))
    (h1 : ∀ lam ∈ Lam S, A lam → lam ∈ U) (h2 : ∀ lam ∈ U, lam.sum = S.card ∧ A lam) :
    ∑ lam ∈ (Lam S).filter A, ((tabs S lam).card) ^ 2 = ∑ lam ∈ U, ((tabs S lam).card) ^ 2 := by
  apply Finset.sum_subset
  · intro lam hl
    have := Finset.mem_filter.mp hl
    exact h1 lam this.1 this.2
  · intro lam hU hn
    have hl : lam ∉ Lam S := fun h => hn (Finset.mem_filter.mpr ⟨h, (h2 lam hU).2⟩)
    rw [tabs_zero_of_not_mem (h2 lam hU).1 hl]; rfl

def tabs_nil {S : Finset ℕ} (h : S.card = 0) : (tabs S []).card = 1 := by
  rw [Finset.card_eq_zero.mp h]
  simp [tabs, perms, split, sh]
  rw [Finset.filter_singleton, if_pos ⟨trivial, rfl⟩]; rfl

def getD_rep (c i : ℕ) : (List.replicate c 1).getD i 0 = if i < c then 1 else 0 := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · exact List.getD_eq_default _ _ (by simp; lia)

def decAt_rep (c : ℕ) : decAt (List.replicate (c + 1) 1) c = List.replicate c 1 := by
  induction c with
  | zero => simp [decAt]
  | succ c ih =>
    rw [List.replicate_succ, decAt, ih, List.replicate_succ]

/-- one step of the corner recursion, with the erased set abstracted by its size -/
def rec_step {S : Finset ℕ} (hS : S.Nonempty) (lam : List ℕ) (hlam : lam.sum = S.card)
    (hpart : lam.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ lam, 0 < a) (g : ℕ → ℕ)
    (hg : ∀ r, IsCorner lam r → ∀ S' : Finset ℕ, S'.card + 1 = S.card → (tabs S' (decAt lam r)).card = g r) :
    (tabs S lam).card = ∑ r ∈ Finset.range lam.length, if IsCorner lam r then g r else 0 := by
  rw [tabs_rec S hS lam hlam hpart hpos, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with hc
  · apply hg r hc
    rw [Finset.card_erase_of_mem (S.max'_mem hS)]
    have := Finset.card_pos.mpr hS
    lia
  · rfl

def hook (a b : ℕ) : List ℕ := (a + 1) :: List.replicate b 1

def hook_part (a b : ℕ) : (hook a b).Pairwise (· ≥ ·) ∧ (∀ x ∈ hook a b, 0 < x) ∧
    (hook a b).sum = a + 1 + b := by
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩, fun x hx => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate hx]; lia
  · exact List.pairwise_replicate.mpr (Or.inr (le_refl 1))
  · rcases List.mem_cons.mp hx with rfl | hx
    · lia
    · rw [List.eq_of_mem_replicate hx]; lia
  · simp [hook, List.sum_replicate]

def hook_len (a b : ℕ) : (hook a b).length = b + 1 := by simp [hook]

def hook_corner0 (a b : ℕ) : IsCorner (hook a b) 0 ↔ (1 ≤ a ∨ b = 0) := by
  unfold IsCorner hook
  rcases b with _ | b
  · simp
  · simp only [List.getD_cons_succ, List.getD_cons_zero, getD_rep]
    rw [if_pos (by lia)]; simp; lia

def hook_corner_succ (a b s : ℕ) : IsCorner (hook a b) (s + 1) ↔ s + 1 = b := by
  unfold IsCorner hook
  simp only [List.length_cons, List.length_replicate, List.getD_cons_succ, getD_rep]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rw [if_pos (by lia), if_pos (by lia)] at h2; lia
  · intro h
    refine ⟨by lia, ?_⟩
    rw [if_neg (by lia), if_pos (by lia)]; lia

def gH (a b r : ℕ) : ℕ := if r = 0 then (a - 1 + b).choose b else (a + b - 1).choose (b - 1)

def tabs_hook (n : ℕ) : ∀ a b, a + b = n → ∀ S : Finset ℕ, S.card = a + 1 + b →
    (tabs S (hook a b)).card = (a + b).choose b := by
  induction n with
  | zero =>
    intro a b hab S hS
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by lia
    have hne : S.Nonempty := Finset.card_pos.mp (by lia)
    obtain ⟨h1, h2, h3⟩ := hook_part 0 0
    rw [rec_step hne _ (by rw [h3, hS]) h1 h2 (fun _ => 1)]
    · rw [hook_len, Finset.sum_range_one, if_pos ((hook_corner0 0 0).mpr (Or.inr rfl))]; rfl
    · intro r hr S' hS'
      have hr0 : r = 0 := by have := hr.1; rw [hook_len] at this; lia
      subst hr0
      simp only [hook, List.replicate_zero, decAt]
      exact tabs_nil (by lia)
  | succ n ih =>
    intro a b hab S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by lia)
    obtain ⟨h1, h2, h3⟩ := hook_part a b
    rw [rec_step hne _ (by rw [h3, hS]) h1 h2 (gH a b)]
    · rw [hook_len]
      rcases b with _ | b
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by lia⟩
        rw [Finset.sum_range_one, if_pos ((hook_corner0 _ 0).mpr (Or.inr rfl))]; simp [gH]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∑ k ∈ Finset.range b, (if IsCorner (hook a (b + 1)) (k + 1) then gH a (b + 1) (k + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro s hs
          have := Finset.mem_range.mp hs
          rw [if_neg (fun h => by have := (hook_corner_succ a (b + 1) s).mp h; lia)]
        rw [hmid, if_pos ((hook_corner_succ a (b + 1) b).mpr rfl)]
        simp only [gH, if_neg (show b + 1 ≠ 0 by lia), if_pos (show (0:ℕ) = 0 from rfl)]
        by_cases ha : 1 ≤ a
        · rw [if_pos ((hook_corner0 a (b + 1)).mpr (Or.inl ha))]
          obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by lia⟩
          simp only [Nat.add_sub_cancel, zero_add]
          rw [show a + 1 + (b + 1) - 1 = a + 1 + b by lia, show a + 1 + (b + 1) = (a + 1 + b) + 1 by lia,
            Nat.choose_succ_succ, show a + (b + 1) = a + 1 + b by lia]
          simp only [ite_true]
          ring
        · rw [if_neg (fun h => by have := (hook_corner0 a (b + 1)).mp h; lia)]
          obtain rfl : a = 0 := by lia
          simp
    · intro r hr S' hS'
      rcases b with _ | b
      · have hr0 : r = 0 := by
          have := hr.1; rw [hook_len] at this; lia
        subst hr0
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by lia⟩
        simp only [gH, if_pos rfl, hook, List.replicate_zero, decAt, if_neg (show a + 1 + 1 ≠ 1 by lia), Nat.add_sub_cancel]
        have := ih a 0 (by lia) S' (by lia)
        simpa [hook] using this
      · by_cases hr0 : r = 0
        · subst hr0
          have ha : 1 ≤ a := by
            have := (hook_corner0 a (b + 1)).mp hr; lia
          obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by lia⟩
          simp only [gH, if_pos rfl, hook, decAt, if_neg (show a + 1 + 1 ≠ 1 by lia), Nat.add_sub_cancel]
          exact ih a (b + 1) (by lia) S' (by lia)
        · rw [gH, if_neg hr0]
          obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by lia⟩
          have hsb : s = b := by have := (hook_corner_succ a (b + 1) s).mp hr; lia
          subst hsb
          simp only [hook, decAt]
          rw [decAt_rep]
          have := ih a s (by lia) S' (by lia)
          simpa [hook, show a + (s + 1) - 1 = a + s by lia] using this

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def hook_of_getD1 (lam : List ℕ) (hp : lam.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ lam, 0 < a)
    (hne : lam ≠ []) (h1 : lam.getD 1 0 ≤ 1) : lam = hook (lam.headD 0 - 1) (lam.length - 1) := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : 0 < x := hpos x (List.mem_cons_self ..)
  have hrest : ∀ y ∈ rest, y = 1 := by
    intro y hy
    have hy0 : 0 < y := hpos y (List.mem_cons_of_mem _ hy)
    obtain ⟨z, rest', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hy)
    have hz : z ≤ 1 := by simpa using h1
    rcases List.mem_cons.mp hy with rfl | hy'
    · lia
    · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 y hy'
      lia
  simp only [hook, List.headD_cons, List.length_cons, Nat.add_sub_cancel]
  rw [Nat.sub_add_cancel hx]
  congr 1
  exact List.eq_replicate_iff.mpr ⟨rfl, hrest⟩

def hook_absent22 (a b : ℕ) : Absent 2 2 (hook a b) := by
  unfold Absent hook
  rcases b with _ | b <;> simp [getD_rep]

def q_zero (m n : ℕ) : q m n 0 = 1 := by
  rw [q_eq]
  have : ∑ lam ∈ (Lam (Finset.Icc 1 0)).filter (Absent m n), ((tabs (Finset.Icc 1 0) lam).card) ^ 2 =
      ∑ lam ∈ ({[]} : Finset (List ℕ)), ((tabs (Finset.Icc 1 0) lam).card) ^ 2 := by
    apply sum_U
    · intro lam hl _
      have := (part_of_mem_Lam hl)
      have hs : lam.sum = 0 := by simpa using this.2.2
      have : lam = [] := by
        rcases lam with _ | ⟨x, l⟩
        · rfl
        · have := this.2.1 x (List.mem_cons_self ..); simp at hs; lia
      simp [this]
    · intro lam hl
      rw [Finset.mem_singleton.mp hl]
      simp [Absent]
  rw [this, Finset.sum_singleton, tabs_nil (by simp)]
  simp

def q11 (k : ℕ) : q 1 1 k = if k = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; rfl
  rw [if_neg (by lia), q_eq]
  have : ∑ lam ∈ (Lam (Finset.Icc 1 k)).filter (Absent 1 1), ((tabs (Finset.Icc 1 k) lam).card) ^ 2 =
      ∑ lam ∈ (∅ : Finset (List ℕ)), ((tabs (Finset.Icc 1 k) lam).card) ^ 2 := by
    apply sum_U
    · intro lam hl hA
      exfalso
      have hp := part_of_mem_Lam hl
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hp
      rcases lam with _ | ⟨x, l⟩
      · simp at hp; lia
      · apply hA
        have := hp.2.1 x (List.mem_cons_self ..)
        simp; lia
    · simp
  rw [this]; simp

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def q_U (m n k : ℕ) (U : Finset (List ℕ))
    (h1 : ∀ lam : List ℕ, lam.Pairwise (· ≥ ·) → (∀ a ∈ lam, 0 < a) → lam.sum = k → Absent m n lam → lam ∈ U)
    (h2 : ∀ lam ∈ U, lam.sum = k ∧ Absent m n lam) :
    q m n k = ((∑ lam ∈ U, ((tabs (Finset.Icc 1 k) lam).card) ^ 2 : ℕ) : ℝ) / (k.factorial : ℝ) := by
  rw [q_eq, sum_U U]
  · intro lam hl hA
    have hp := part_of_mem_Lam hl
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hp
    exact h1 lam hp.1 hp.2.1 hp.2.2 hA
  · intro lam hl
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact h2 lam hl

def getD1_le (lam : List ℕ) (hp : lam.Pairwise (· ≥ ·)) : lam.getD 1 0 ≤ lam.getD 0 0 := by
  rcases lam with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp
  · simp
  · simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)

def hook_sum_eq {a b k : ℕ} (h : (hook a b).sum = k) : a + 1 + b = k := by
  rw [(hook_part a b).2.2] at h; exact h

def tabs_hook' (a b k : ℕ) (h : a + 1 + b = k) :
    (tabs (Finset.Icc 1 k) (hook a b)).card = (a + b).choose b :=
  tabs_hook (a + b) a b rfl _ (by rw [Nat.card_Icc]; lia)

def q12 (k : ℕ) : q 1 2 k = 1 / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; simp
  rw [q_U 1 2 k {hook 0 (k - 1)}]
  · rw [Finset.sum_singleton, tabs_hook' 0 (k - 1) k (by lia)]
    simp
  · intro lam hp hpos hs hA
    have hne : lam ≠ [] := by rintro rfl; simp at hs; lia
    have h0 : lam.getD 0 0 ≤ 1 := by
      unfold Absent at hA
      have : 0 < lam.length := List.length_pos_iff.mpr hne
      simp only [Nat.sub_self, Nat.add_sub_cancel] at hA; lia
    have h1 := getD1_le lam hp
    have e := hook_of_getD1 lam hp hpos hne (by lia)
    have hh : lam.headD 0 = 1 := by
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := hpos x (List.mem_cons_self ..)
      simp at h0 ⊢; lia
    rw [hh] at e
    rw [e] at hs
    have := hook_sum_eq hs
    rw [Finset.mem_singleton, e]
    congr 1; lia
  · intro lam hl
    rw [Finset.mem_singleton.mp hl]
    refine ⟨by rw [(hook_part _ _).2.2]; lia, ?_⟩
    unfold Absent hook; simp

def q21 (k : ℕ) : q 2 1 k = 1 / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; simp
  rw [q_U 2 1 k {hook (k - 1) 0}]
  · rw [Finset.sum_singleton, tabs_hook' (k - 1) 0 k (by lia)]
    simp
  · intro lam hp hpos hs hA
    have hne : lam ≠ [] := by rintro rfl; simp at hs; lia
    have hlen : lam.length ≤ 1 := by
      unfold Absent at hA
      by_contra hc
      apply hA
      refine ⟨by lia, ?_⟩
      simp only [Nat.add_sub_cancel, Nat.sub_self]
      rw [List.getD_eq_getElem _ _ (by lia)]
      exact hpos _ (List.getElem_mem _)
    have e := hook_of_getD1 lam hp hpos hne (by rw [List.getD_eq_default _ _ (by lia)]; lia)
    rw [e] at hs ⊢
    have := hook_sum_eq hs
    rw [Finset.mem_singleton]
    have hl1 : lam.length - 1 = 0 := by lia
    rw [hl1]
    congr 1; lia
  · intro lam hl
    rw [Finset.mem_singleton.mp hl]
    refine ⟨by rw [(hook_part _ _).2.2]; lia, ?_⟩
    unfold Absent hook; simp

def hook_inj_b (k : ℕ) : Set.InjOn (fun b => hook (k - 1 - b) b) ↑(Finset.range k) := by
  intro b1 _ b2 _ h
  have := congrArg List.length h
  simp only [hook_len] at this
  lia

def q22 (k : ℕ) : q 2 2 k = (if k = 0 then 1 else ((2 * k - 2).choose (k - 1) : ℝ)) / k.factorial := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; simp
  rw [if_neg (by lia), q_U 2 2 k ((Finset.range k).image (fun b => hook (k - 1 - b) b))]
  · rw [Finset.sum_image (hook_inj_b k)]
    have : ∑ b ∈ Finset.range k, ((tabs (Finset.Icc 1 k) (hook (k - 1 - b) b)).card) ^ 2 =
        ∑ b ∈ Finset.range (k - 1 + 1), ((k - 1).choose b) ^ 2 := by
      rw [Nat.sub_add_cancel hk]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      have := Finset.mem_range.mp hb
      rw [tabs_hook' (k - 1 - b) b k (by lia), Nat.sub_add_cancel (by lia)]
    rw [this, Nat.sum_range_choose_sq, show 2 * (k - 1) = 2 * k - 2 by lia]
  · intro lam hp hpos hs hA
    have hne : lam ≠ [] := by rintro rfl; simp at hs; lia
    have hg : lam.getD 1 0 ≤ 1 := by
      unfold Absent at hA
      by_cases hl : 1 < lam.length
      · lia
      · rw [List.getD_eq_default _ _ (by lia)]; lia
    have e := hook_of_getD1 lam hp hpos hne hg
    rw [e] at hs
    have := hook_sum_eq hs
    rw [Finset.mem_image]
    refine ⟨lam.length - 1, Finset.mem_range.mpr (by lia), ?_⟩
    rw [e]; simp only [hook_len, Nat.add_sub_cancel]
    congr 1; lia
  · intro lam hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
    have := Finset.mem_range.mp hb
    exact ⟨by rw [(hook_part _ _).2.2]; lia, hook_absent22 _ _⟩

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

/-- `C(n,j) - C(n,j-1)` (ballot numbers), as an integer. -/
def E (n j : ℕ) : ℤ := (n.choose j : ℤ) - (if j = 0 then 0 else (n.choose (j - 1) : ℤ))

def rec_step' {S : Finset ℕ} (hS : S.Nonempty) (lam : List ℕ) (hlam : lam.sum = S.card)
    (hpart : lam.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ lam, 0 < a) :
    (tabs S lam).card = ∑ r ∈ Finset.range lam.length,
      if IsCorner lam r then (tabs (Finset.Icc 1 (S.card - 1)) (decAt lam r)).card else 0 := by
  apply rec_step hS lam hlam hpart hpos
  intro r _ S' hS'
  apply tabs_card_congr
  rw [Nat.card_Icc]; lia

def E_pascal (n j : ℕ) (hj : 1 ≤ j) : E (n + 1) j = E n j + E n (j - 1) := by
  unfold E
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  simp only [Nat.add_sub_cancel, if_neg (show j + 1 ≠ 0 by lia), Nat.choose_succ_succ]
  rcases j with _ | j
  · simp
  · simp only [if_neg (show j + 1 ≠ 0 by lia), Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast; ring

def E_mid (j : ℕ) (hj : 1 ≤ j) : E (2 * j - 1) j = 0 := by
  unfold E
  rw [if_neg (by lia)]
  have : (2 * j - 1).choose j = (2 * j - 1).choose (j - 1) := by
    rw [← Nat.choose_symm (by lia)]; congr 1; lia
  rw [this]; ring

/-- two-row shapes -/
def tr (j i : ℕ) : List ℕ := if j = 0 then [i] else [j + i, j]

/-- two-column shapes -/
def tc (j i : ℕ) : List ℕ := List.replicate j 2 ++ List.replicate i 1

def tr_part (j i : ℕ) (h : j ≠ 0 ∨ i ≠ 0) : (tr j i).Pairwise (· ≥ ·) ∧ (∀ x ∈ tr j i, 0 < x) ∧
    (tr j i).sum = 2 * j + i := by
  unfold tr
  split_ifs with hj
  · subst hj; simp; lia
  · simp; lia

def tabs_tr (n : ℕ) : ∀ j i, 2 * j + i = n → (j ≠ 0 ∨ i ≠ 0) → ∀ S : Finset ℕ, S.card = n →
    ((tabs S (tr j i)).card : ℤ) = E n j := by
  induction n with
  | zero => intro j i h hne; lia
  | succ n ih =>
    intro j i h hne S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by lia)
    obtain ⟨p1, p2, p3⟩ := tr_part j i hne
    by_cases hj : j = 0
    · subst hj
      have : tr 0 i = hook (i - 1) 0 := by simp [tr, hook]; lia
      rw [this, tabs_hook (i - 1) (i - 1) 0 (by lia) S (by lia)]
      simp [E]
    · rw [rec_step' hSne _ (by rw [p3, hS]; lia) p1 p2, hS, Nat.add_sub_cancel]
      have hlen : (tr j i).length = 2 := by simp [tr, hj]
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_one]
      have c1 : IsCorner (tr j i) 1 := by
        unfold IsCorner tr; simp [hj]; lia
      have c0 : IsCorner (tr j i) 0 ↔ i ≠ 0 := by
        unfold IsCorner tr; simp [hj]; lia
      rw [if_pos c1]
      have d1 : decAt (tr j i) 1 = tr (j - 1) (i + 1) := by
        unfold tr decAt
        rw [if_neg hj]
        by_cases hj1 : j = 1
        · subst hj1; simp [decAt]; lia
        · rw [if_neg (show j - 1 ≠ 0 by lia)]
          simp only [decAt, if_neg hj1]
          rw [show j - 1 + (i + 1) = j + i by lia]
      rw [d1]
      have IH1 := ih (j - 1) (i + 1) (by lia) (Or.inr (by lia)) (Finset.Icc 1 n) (by simp)
      push_cast
      rw [IH1]
      by_cases hi : i = 0
      · rw [if_neg (fun h => (c0.mp h) hi)]
        obtain rfl := hi
        rw [show n + 1 = 2 * j - 1 + 1 by lia, E_pascal _ _ (by lia), E_mid j (by lia),
          show 2 * j - 1 = n by lia]
        try ring
      · rw [if_pos (c0.mpr hi)]
        have d0 : decAt (tr j i) 0 = tr j (i - 1) := by
          rw [tr, tr, if_neg hj, if_neg hj]
          simp only [decAt]
          rw [if_neg (show j + i ≠ 1 by lia), show j + i - 1 = j + (i - 1) by lia]
        rw [d0]
        have IH0 := ih j (i - 1) (by lia) (Or.inl hj) (Finset.Icc 1 n) (by simp)
        push_cast
        rw [IH0, E_pascal n j (by lia)]

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def tc_len (j i : ℕ) : (tc j i).length = j + i := by simp [tc]

def getD_tc (j i r : ℕ) : (tc j i).getD r 0 = if r < j then 2 else if r < j + i then 1 else 0 := by
  induction j generalizing r with
  | zero =>
    simp only [tc, List.replicate_zero, List.nil_append, getD_rep]
    split_ifs <;> lia
  | succ j ih =>
    rcases r with _ | r
    · simp [tc, List.replicate_succ]
    · have := ih r
      simp only [tc, List.replicate_succ, List.cons_append, List.getD_cons_succ] at this ⊢
      rw [this]
      split_ifs <;> lia

def tc_corner (j i r : ℕ) : IsCorner (tc j i) r ↔ (1 ≤ j ∧ r + 1 = j) ∨ (1 ≤ i ∧ r + 1 = j + i) := by
  unfold IsCorner
  rw [tc_len, getD_tc, getD_tc]
  split_ifs <;> lia

def decAt_tc1 (j i : ℕ) : decAt (tc (j + 1) i) j = tc j (i + 1) := by
  induction j with
  | zero => simp [tc, decAt, List.replicate_succ]
  | succ j ih =>
    simp only [tc, List.replicate_succ, List.cons_append] at ih ⊢
    rw [decAt, ih]

def decAt_tc2 (j i : ℕ) : decAt (tc j (i + 1)) (j + i) = tc j i := by
  induction j with
  | zero => simp only [tc, List.replicate_zero, List.nil_append, zero_add]; exact decAt_rep i
  | succ j ih =>
    simp only [tc, List.replicate_succ, List.cons_append] at ih ⊢
    rw [show j + 1 + i = (j + i) + 1 by lia, decAt, ih]

def tc_part (j i : ℕ) : (tc j i).Pairwise (· ≥ ·) ∧ (∀ x ∈ tc j i, 0 < x) ∧
    (tc j i).sum = 2 * j + i := by
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr (le_refl 2)),
    List.pairwise_replicate.mpr (Or.inr (le_refl 1)), fun a ha b hb => ?_⟩, fun x hx => ?_, ?_⟩
  · rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]; lia
  · rcases List.mem_append.mp hx with h | h <;> rw [List.eq_of_mem_replicate h] <;> lia
  · simp [tc, List.sum_replicate]; lia

def tabs_tc (n : ℕ) : ∀ j i, 2 * j + i = n → ∀ S : Finset ℕ, S.card = n →
    ((tabs S (tc j i)).card : ℤ) = E n j := by
  induction n with
  | zero =>
    intro j i h S hS
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 0 := by lia
    simp only [tc, List.replicate_zero, List.append_nil]
    rw [tabs_nil hS]; simp [E]
  | succ n ih =>
    intro j i h S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by lia)
    obtain ⟨p1, p2, p3⟩ := tc_part j i
    by_cases hj : j = 0
    · subst hj
      have : tc 0 i = hook 0 (i - 1) := by
        simp only [tc, hook, List.replicate_zero, List.nil_append]
        rw [← List.replicate_succ, Nat.sub_add_cancel (by lia)]
      rw [this, tabs_hook (i - 1) 0 (i - 1) (by lia) S (by lia)]
      simp [E]
    · rw [rec_step' hSne _ (by rw [p3, hS]; lia) p1 p2, hS, Nat.add_sub_cancel, tc_len]
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
      have hA : ((tabs (Finset.Icc 1 n) (decAt (tc (j + 1) i) j)).card : ℤ) = E n j := by
        rw [decAt_tc1]; exact ih j (i + 1) (by lia) _ (by simp)
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single j]
        · rw [if_pos ((tc_corner _ _ _).mpr (Or.inl ⟨by lia, rfl⟩))]
          push_cast
          rw [hA, show n + 1 = 2 * (j + 1) - 1 + 1 by lia, E_pascal _ _ (by lia), E_mid (j + 1) (by lia),
            show 2 * (j + 1) - 1 = n by lia]
          simp
        · intro r _ hr
          rw [if_neg (fun h => by have := (tc_corner _ _ _).mp h; lia)]
        · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by lia⟩
        have hB : ((tabs (Finset.Icc 1 n) (decAt (tc (j + 1) (i + 1)) (j + 1 + i))).card : ℤ) = E n (j + 1) := by
          rw [decAt_tc2]; exact ih (j + 1) i (by lia) _ (by simp)
        rw [Finset.sum_eq_add j (j + 1 + i) (by lia)]
        · rw [if_pos ((tc_corner _ _ _).mpr (Or.inl ⟨by lia, rfl⟩)),
            if_pos ((tc_corner _ _ _).mpr (Or.inr ⟨by lia, by lia⟩))]
          push_cast
          rw [hA, hB, E_pascal n (j + 1) (by lia), Nat.add_sub_cancel]
          ring
        · intro r _ hr
          rw [if_neg (fun h => by have := (tc_corner _ _ _).mp h; lia)]
        · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h
        · intro h; exact absurd (Finset.mem_range.mpr (by lia)) h

def E_refl (n j : ℕ) (hj : j ≤ n + 1) : E n (n + 1 - j) = -E n j := by
  unfold E
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Nat.choose_succ_self]
  · rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · rw [if_neg (by lia), if_neg (by lia)]
      have e1 : n.choose (n + 1 - j) = n.choose (j - 1) := by
        rw [← Nat.choose_symm (by lia)]; congr 1; lia
      have e2 : n.choose (n + 1 - j - 1) = n.choose j := by
        rw [← Nat.choose_symm (by lia)]; congr 1; lia
      rw [e1, e2]; ring
    · obtain rfl : j = n + 1 := by lia
      simp [Nat.choose_succ_self]

def catDiff (n : ℕ) : ((2 * n).choose n : ℤ) - ((2 * n).choose (n + 1) : ℤ) = (catalan n : ℤ) := by
  have c1 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at c1
  have c2 := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by lia] at c2
  have c1' : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by exact_mod_cast c1
  have c2' : ((2 * n).choose (n + 1) : ℤ) * ((n : ℤ) + 1) = ((2 * n).choose n : ℤ) * n := by exact_mod_cast c2
  have hpos : ((n : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  linear_combination -c2' - c1'

def sumE_full (n : ℕ) : ∑ j ∈ Finset.range (n + 2), E n j ^ 2 = 2 * (catalan n : ℤ) := by
  have hD : ∀ j ∈ Finset.range (n + 2), (if j = 0 then 0 else (n.choose (j - 1) : ℤ)) = (n.choose (n + 1 - j) : ℤ) := by
    intro j hj
    have := Finset.mem_range.mp hj
    split_ifs with h
    · subst h; simp [Nat.choose_succ_self]
    · rw [← Nat.choose_symm (show j - 1 ≤ n by lia), show n - (j - 1) = n + 1 - j by lia]
  have s1 : ∑ j ∈ Finset.range (n + 2), (n.choose j : ℤ) ^ 2 = ((2 * n).choose n : ℤ) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    have := Nat.sum_range_choose_sq n
    simp only [zero_pow two_ne_zero, Nat.cast_zero, add_zero]
    exact_mod_cast this
  have s2 : ∑ j ∈ Finset.range (n + 2), (if j = 0 then 0 else (n.choose (j - 1) : ℤ)) ^ 2 = ((2 * n).choose n : ℤ) := by
    rw [Finset.sum_range_succ']
    have h' : ∀ j ∈ Finset.range (n + 1),
        (if j + 1 = 0 then (0 : ℤ) else (n.choose (j + 1 - 1) : ℤ)) ^ 2 = (n.choose j : ℤ) ^ 2 := by
      intro j _; rw [if_neg (by lia), Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl h', if_pos rfl, zero_pow two_ne_zero, add_zero]
    have := Nat.sum_range_choose_sq n
    exact_mod_cast this
  have s3 : ∑ j ∈ Finset.range (n + 2), (n.choose j : ℤ) * (if j = 0 then 0 else (n.choose (j - 1) : ℤ)) =
      ((2 * n).choose (n + 1) : ℤ) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hD j hj])]
    have := Nat.add_choose_eq n n (n + 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← two_mul] at this
    rw [this]; push_cast; rfl
  have : ∑ j ∈ Finset.range (n + 2), E n j ^ 2 = ∑ j ∈ Finset.range (n + 2), ((n.choose j : ℤ) ^ 2
      - 2 * ((n.choose j : ℤ) * (if j = 0 then 0 else (n.choose (j - 1) : ℤ)))
      + (if j = 0 then 0 else (n.choose (j - 1) : ℤ)) ^ 2) := by
    refine Finset.sum_congr rfl (fun j _ => ?_); unfold E; ring
  rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3, ← catDiff]
  ring

def sumE_half (n : ℕ) : ∑ j ∈ Finset.range (n / 2 + 1), E n j ^ 2 = (catalan n : ℤ) := by
  have hfull := sumE_full n
  set f : ℕ → ℤ := fun j => E n j ^ 2 with hf
  have hsplit : ∑ j ∈ Finset.range (n + 2), f j = ∑ j ∈ Finset.range (n + 2), (if 2 * j ≤ n then f j else 0)
      + ∑ j ∈ Finset.range (n + 2), (if 2 * j ≤ n then 0 else f j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> ring
  have hrefl : ∑ j ∈ Finset.range (n + 2), (if 2 * j ≤ n then 0 else f j)
      = ∑ j ∈ Finset.range (n + 2), (if 2 * j ≤ n then f j else 0) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have hsym : f (n + 2 - 1 - j) = f j := by
      simp only [hf]; rw [show n + 2 - 1 - j = n + 1 - j by lia, E_refl n j (by lia)]; ring
    rw [hsym]
    by_cases h1 : 2 * j ≤ n
    · rw [if_pos h1, if_neg (by lia)]
    · rw [if_neg h1]
      by_cases h2 : 2 * j = n + 1
      · have h0 : E n j = 0 := by
          have := E_refl n j (by lia)
          rw [show n + 1 - j = j by lia] at this; lia
        split_ifs <;> simp [hf, h0]
      · rw [if_pos (by lia)]
  have hres : ∑ j ∈ Finset.range (n + 2), (if 2 * j ≤ n then f j else 0) = ∑ j ∈ Finset.range (n / 2 + 1), f j := by
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; lia
  have : 2 * ∑ j ∈ Finset.range (n / 2 + 1), f j = 2 * (catalan n : ℤ) := by
    rw [← hfull, hsplit, hrefl, hres]; ring
  simpa [hf] using this

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def tc_of_le2 (lam : List ℕ) (hp : lam.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ lam, 0 < a)
    (h2 : ∀ a ∈ lam, a ≤ 2) : ∃ j i, lam = tc j i := by
  induction lam with
  | nil => exact ⟨0, 0, rfl⟩
  | cons x rest ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hp
    obtain ⟨j, i, hji⟩ := ih hr (fun a ha => hpos a (List.mem_cons_of_mem _ ha))
      (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
    have hx1 := hpos x (List.mem_cons_self ..)
    have hx2 := h2 x (List.mem_cons_self ..)
    by_cases hx2' : x = 2
    · subst hx2'
      exact ⟨j + 1, i, by rw [hji]; simp [tc, List.replicate_succ]⟩
    · obtain rfl : x = 1 := by lia
      have hj : j = 0 := by
        by_contra hj
        have hmem : 2 ∈ rest := by
          rw [hji]; exact List.mem_append_left _ (List.mem_replicate.mpr ⟨hj, rfl⟩)
        have := hx 2 hmem; lia
      subst hj
      exact ⟨0, i + 1, by rw [hji]; simp [tc, List.replicate_succ]⟩

def sumE_tc (k : ℕ) : (∑ j ∈ Finset.range (k / 2 + 1), ((tabs (Finset.Icc 1 k) (tc j (k - 2 * j))).card) ^ 2 : ℕ)
    = catalan k := by
  have : ((∑ j ∈ Finset.range (k / 2 + 1), ((tabs (Finset.Icc 1 k) (tc j (k - 2 * j))).card) ^ 2 : ℕ) : ℤ)
      = (catalan k : ℤ) := by
    push_cast
    rw [← sumE_half k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    rw [tabs_tc k j (k - 2 * j) (by lia) _ (by simp)]
  exact_mod_cast this

def sumE_tr (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range (k / 2 + 1), ((tabs (Finset.Icc 1 k) (tr j (k - 2 * j))).card) ^ 2 : ℕ) = catalan k := by
  have : ((∑ j ∈ Finset.range (k / 2 + 1), ((tabs (Finset.Icc 1 k) (tr j (k - 2 * j))).card) ^ 2 : ℕ) : ℤ)
      = (catalan k : ℤ) := by
    push_cast
    rw [← sumE_half k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    rw [tabs_tr k j (k - 2 * j) (by lia) (by lia) _ (by simp)]
  exact_mod_cast this

def q13 (k : ℕ) : q 1 3 k = (catalan k : ℝ) / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; simp
  rw [q_U 1 3 k ((Finset.range (k / 2 + 1)).image (fun j => tc j (k - 2 * j)))]
  · rw [Finset.sum_image, sumE_tc]
    intro j1 h1 j2 h2 h
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    have := congrArg List.length h
    simp only [tc_len] at this
    lia
  · intro lam hp hpos hs hA
    have hne : lam ≠ [] := by rintro rfl; simp at hs; lia
    have h0 : lam.getD 0 0 ≤ 2 := by
      unfold Absent at hA
      have : 0 < lam.length := List.length_pos_iff.mpr hne
      lia
    have hall : ∀ a ∈ lam, a ≤ 2 := by
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      intro a ha
      simp only [List.getD_cons_zero] at h0
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h0
      · have := (List.pairwise_cons.mp hp).1 a ha; lia
    obtain ⟨j, i, rfl⟩ := tc_of_le2 lam hp hpos hall
    rw [(tc_part j i).2.2] at hs
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_range.mpr (by lia), by congr 1; lia⟩
  · intro lam hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have := Finset.mem_range.mp hj
    refine ⟨by rw [(tc_part _ _).2.2]; lia, ?_⟩
    unfold Absent
    rw [getD_tc]
    split_ifs <;> lia

def q31 (k : ℕ) : q 3 1 k = (catalan k : ℝ) / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [q_zero]; simp
  rw [q_U 3 1 k ((Finset.range (k / 2 + 1)).image (fun j => tr j (k - 2 * j)))]
  · rw [Finset.sum_image, sumE_tr k hk]
    intro j1 h1 j2 h2 h
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    simp only [tr] at h
    split_ifs at h with ha hb hb <;> simp at h <;> lia
  · intro lam hp hpos hs hA
    have hlen : lam.length ≤ 2 := by
      unfold Absent at hA
      by_contra hc
      apply hA
      refine ⟨by lia, ?_⟩
      rw [List.getD_eq_getElem _ _ (by lia)]
      exact hpos _ (List.getElem_mem _)
    rw [Finset.mem_image]
    rcases lam with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp at hs; lia
    · refine ⟨0, Finset.mem_range.mpr (by lia), ?_⟩
      simp [tr]; simp at hs; lia
    · have hab := (List.pairwise_cons.mp hp).1 b (List.mem_cons_self ..)
      have hb := hpos b (by simp)
      simp at hs
      refine ⟨b, Finset.mem_range.mpr (by lia), ?_⟩
      simp only [tr, if_neg (show b ≠ 0 by lia)]
      congr 1; lia
    · simp at hlen
  · intro lam hl
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    have := Finset.mem_range.mp hj
    refine ⟨by rw [(tr_part _ _ (by lia)).2.2]; lia, ?_⟩
    unfold Absent tr
    split_ifs <;> simp

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353


def q_nonneg (m n k : ℕ) : 0 ≤ q m n k := by unfold q; positivity

def q_anti (m n k N : ℕ) (hm : 1 ≤ m) (hkN : k ≤ N) : q m n N ≤ q m n k := by
  have hle : ((perms (Finset.Icc 1 N)).filter (fun l => entry (insertionTableau l) m n = 0)).card ≤
      ((List.permutations' (LL N)).map (fun l => (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0)
          (l.filter (fun x => decide (x ≤ k))))).sum := by
    rw [Finset.card_filter, ← perms_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [mem_perms] at hl
    have hT := isTab_insertionTableau l hl.1
    by_cases h0 : entry (insertionTableau l) m n = 0
    · have : entry (insertionTableau (l.filter (fun x => decide (x ≤ k)))) m n = 0 := by
        rw [restr_P k l hl.1, entry_restr k _ hT.1 m n hm, h0]; simp
      simp [h0, this]
    · simp [h0]
  have h2 := restrict_sum (fun l => if entry (insertionTableau l) m n = 0 then 1 else 0) k N hkN
  have h3 : ((perms (Finset.Icc 1 N)).filter (fun l => entry (insertionTableau l) m n = 0)).card * k.factorial
      ≤ N.factorial * ((perms (Finset.Icc 1 k)).filter (fun l => entry (insertionTableau l) m n = 0)).card := by
    rw [card_eq_listsum m n k, ← h2, mul_comm]
    exact Nat.mul_le_mul_left _ hle
  unfold q
  have hk0 : (0 : ℝ) < k.factorial := by positivity
  have hN0 : (0 : ℝ) < N.factorial := by positivity
  rw [div_le_div_iff₀ hN0 hk0]
  exact_mod_cast (by linarith [h3] : _)

def nq_tendsto (f : ℕ → ℝ) (h0 : ∀ k, 0 ≤ f k) (hanti : ∀ k N, k ≤ N → f N ≤ f k) (hs : Summable f) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) * f N) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun N : ℕ => N / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun a ha => by lia⟩)
  have htail := (tendsto_sum_nat_add f).comp hdiv
  have hb : ∀ N : ℕ, (N : ℝ) * f N ≤ 2 * ∑' k, f (k + N / 2) := by
    intro N
    have h1 : ∑ k ∈ Finset.range (N - N / 2), f (k + N / 2) ≤ ∑' k, f (k + N / 2) :=
      ((summable_nat_add_iff (N / 2)).mpr hs).sum_le_tsum _ (fun k _ => h0 _)
    have h2 : ∑ k ∈ Finset.range (N - N / 2), f N ≤ ∑ k ∈ Finset.range (N - N / 2), f (k + N / 2) :=
      Finset.sum_le_sum (fun k hk => hanti _ _ (by rw [Finset.mem_range] at hk; lia))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by
      have : N ≤ 2 * (N - N / 2) := by lia
      exact_mod_cast this
    nlinarith [h0 N]
  apply squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg _) (h0 N)) hb
  simpa using htail.const_mul 2

def exp_one_hasSum : HasSum (fun k : ℕ => 1 / (k.factorial : ℝ)) (Real.exp 1) := by
  have := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at this
  simpa using this

def F22_hasSum : HasSum (fun k : ℕ => (if k = 0 then 1 else ((2*k-2).choose (k-1) : ℝ)) / k.factorial)
    (1 + Real.exp 2 * (besselI 0 2 - besselI 1 2)) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  have e2 : (1 + Real.exp 2 * (besselI 0 2 - besselI 1 2)) - ∑ i ∈ Finset.range 1,
      (if i = 0 then 1 else ((2*i-2).choose (i-1) : ℝ)) / i.factorial
      = Real.exp 2 * (besselI 0 2 - besselI 1 2) := by simp
  rw [e2]
  refine bessel_cat.congr_fun ?_
  intro n
  rw [if_neg (by lia), show 2 * (n + 1) - 2 = 2 * n by lia, show n + 1 - 1 = n by lia,
    ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end OMA.Aux82353
namespace OMA.Aux82353

def tail_term_le (c k L : ℕ) (hc : 1 ≤ c) (hL : k ≤ c * L) :
    (k.choose L : ℝ) / L.factorial ≤ (k.choose L : ℝ) * (Real.exp ((8:ℝ) ^ c) / (8:ℝ) ^ k) := by
  have h1 := Real.pow_div_factorial_le_exp (x := (8:ℝ) ^ c) (by positivity) L
  have h2 : (8:ℝ) ^ k ≤ ((8:ℝ) ^ c) ^ L := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hL
  have hf : (0:ℝ) < L.factorial := by positivity
  have h8 : (0:ℝ) < (8:ℝ) ^ k := by positivity
  rw [div_le_iff₀ hf] at h1
  rw [mul_div_assoc', le_div_iff₀ h8, div_mul_eq_mul_div, div_le_iff₀ hf]
  have hc0 : (0:ℝ) ≤ (k.choose L : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hc0]

def tail_summable (c : ℕ) (hc : 1 ≤ c) :
    Summable (fun k : ℕ => ∑ L ∈ (Finset.range (k+1)).filter (fun L => k ≤ c * L),
      ((k.choose L : ℝ) / L.factorial)) := by
  have hg : Summable (fun k : ℕ => Real.exp ((8:ℝ) ^ c) * ((1:ℝ)/4) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg (fun L _ => by positivity)) (fun k => ?_) hg
  calc ∑ L ∈ (Finset.range (k+1)).filter (fun L => k ≤ c * L), ((k.choose L : ℝ) / L.factorial)
      ≤ ∑ L ∈ (Finset.range (k+1)).filter (fun L => k ≤ c * L),
          (k.choose L : ℝ) * (Real.exp ((8:ℝ) ^ c) / (8:ℝ) ^ k) :=
        Finset.sum_le_sum (fun L hL => tail_term_le c k L hc (Finset.mem_filter.mp hL).2)
    _ ≤ ∑ L ∈ Finset.range (k+1), (k.choose L : ℝ) * (Real.exp ((8:ℝ) ^ c) / (8:ℝ) ^ k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.exp ((8:ℝ) ^ c) * ((1:ℝ)/4) ^ k := by
        rw [← Finset.sum_mul]
        have : (∑ L ∈ Finset.range (k+1), (k.choose L : ℝ)) = 2 ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [this, div_pow, one_pow, show (8:ℝ) ^ k = 2 ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
        field_simp

end OMA.Aux82353


namespace OMA.Aux82353
open OMA.S_mo_82353


end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def tl_card_perms (S : Finset ℕ) : (perms S).card = S.card.factorial := by
  rw [perms, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.sort_nodup _ _)),
    List.length_permutations, Finset.length_sort]

def tl_length_flatten_sh (T : List (List ℕ)) : T.flatten.length = (sh T).sum := by
  simp [sh, List.length_flatten]

def tl_flat_P {S : Finset ℕ} {l : List ℕ} (hl : l ∈ perms S) :
    IsTab (insertionTableau l) ∧ (insertionTableau l).flatten ∈ perms S := by
  have h := (mem_perms _ _).mp hl
  have h2 := isTab_insertionTableau l h.1
  refine ⟨h2.1, (mem_perms _ _).mpr ⟨h2.2.nodup_iff.mpr h.1, ?_⟩⟩
  rw [List.toFinset_eq_of_perm _ _ h2.2, h.2]

def tlLam (S : Finset ℕ) : Finset (List ℕ) := ((perms S).image insertionTableau).image sh

def tl_sum_of_mem_Lam {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ tlLam S) : lam.sum = S.card := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
  have := (mem_perms _ _).mp (tl_flat_P hl).2
  rw [← tl_length_flatten_sh, ← this.2, List.toFinset_card_of_nodup this.1]

def tl_tabs_sub_image {S : Finset ℕ} {lam : List ℕ} (hsum : lam.sum = S.card) {T : List (List ℕ)}
    (hT : T ∈ tabs S lam) : T ∈ (perms S).image insertionTableau := by
  obtain ⟨ht, hs, hp⟩ := (mem_tabs _ _ hsum _).mp hT
  have hnd := ((mem_perms _ _).mp hp)
  have hN := RS_count T ht hnd.1
  rw [hnd.2, hs] at hN
  have hpos : 0 < N T := by rw [hN]; exact Finset.card_pos.mpr ⟨T, hT⟩
  unfold N at hpos
  rw [hnd.2] at hpos
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hl
  exact Finset.mem_image.mpr ⟨l, hl.1, hl.2⟩

def tl_image_filter_sh {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ tlLam S) :
    ((perms S).image insertionTableau).filter (fun T => sh T = lam) = tabs S lam := by
  have hsum := tl_sum_of_mem_Lam h
  ext T
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hs⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
    exact (mem_tabs _ _ hsum _).mpr ⟨(tl_flat_P hl).1, hs, (tl_flat_P hl).2⟩
  · intro hT
    exact ⟨tl_tabs_sub_image hsum hT, ((mem_tabs _ _ hsum _).mp hT).2.1⟩

def tl_fiber_card {S : Finset ℕ} {T : List (List ℕ)} (hT : T ∈ (perms S).image insertionTableau) :
    ((perms S).filter (fun l => insertionTableau l = T)).card = (tabs S (sh T)).card := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
  have h := tl_flat_P hl
  have hnd := (mem_perms _ _).mp h.2
  have hN := RS_count _ h.1 hnd.1
  unfold N at hN
  rw [hnd.2] at hN
  exact hN

def tl_count_shape (S : Finset ℕ) (p : List ℕ → Prop) [DecidablePred p] :
    ((perms S).filter (fun l => p (sh (insertionTableau l)))).card =
      ∑ lam ∈ (tlLam S).filter p, ((tabs S lam).card) ^ 2 := by
  set I := (perms S).image insertionTableau with hI
  have step1 : ((perms S).filter (fun l => p (sh (insertionTableau l)))).card =
      ∑ T ∈ I.filter (fun T => p (sh T)), ((perms S).filter (fun l => insertionTableau l = T)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := insertionTableau) (t := I.filter (fun T => p (sh T)))]
    · refine Finset.sum_congr rfl (fun T hT => ?_)
      congr 1
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; refine ⟨⟨a, ?_⟩, b⟩; rw [b]; exact (Finset.mem_filter.mp hT).2
    · intro l hl
      simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
      exact ⟨Finset.mem_image_of_mem _ hl.1, hl.2⟩
  rw [step1]
  have step2 : ∑ T ∈ I.filter (fun T => p (sh T)), ((perms S).filter (fun l => insertionTableau l = T)).card
      = ∑ T ∈ I.filter (fun T => p (sh T)), (tabs S (sh T)).card := by
    refine Finset.sum_congr rfl (fun T hT => ?_)
    exact tl_fiber_card (Finset.mem_filter.mp hT).1
  rw [step2, Finset.sum_comp (fun lam => (tabs S lam).card) sh]
  have himg : (I.filter (fun T => p (sh T))).image sh = (tlLam S).filter p := by
    ext x
    simp only [tlLam, hI, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨T, ⟨⟨l, hl, rfl⟩, hp⟩, rfl⟩
      exact ⟨⟨_, ⟨l, hl, rfl⟩, rfl⟩, hp⟩
    · rintro ⟨⟨T, ⟨l, hl, rfl⟩, rfl⟩, hp⟩
      exact ⟨_, ⟨⟨l, hl, rfl⟩, hp⟩, rfl⟩
  rw [himg]
  refine Finset.sum_congr rfl (fun lam hlam => ?_)
  have hlam' := Finset.mem_filter.mp hlam
  rw [Finset.filter_filter]
  have : I.filter (fun T => p (sh T) ∧ sh T = lam) = I.filter (fun T => sh T = lam) := by
    ext T; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by rw [c]; exact hlam'.2, c⟩
  rw [this, hI, tl_image_filter_sh hlam'.1, smul_eq_mul, sq]

def tl_total_count (S : Finset ℕ) : ∑ lam ∈ tlLam S, ((tabs S lam).card) ^ 2 = S.card.factorial := by
  have := tl_count_shape S (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at this
  rw [← this, tl_card_perms]

/-- generic square-sum bound -/
def tl_gen (S S0 : Finset ℕ) (F : Finset (List ℕ)) (g : List ℕ → List ℕ) (c : ℕ)
    (hinj : ∀ x ∈ F, ∀ y ∈ F, g x = g y → x = y)
    (hsum : ∀ lam ∈ F, (g lam).sum = S0.card)
    (hb : ∀ lam ∈ F, (tabs S lam).card ≤ c * (tabs S0 (g lam)).card) :
    ∑ lam ∈ F, (tabs S lam).card ^ 2 ≤ c ^ 2 * S0.card.factorial := by
  calc ∑ lam ∈ F, (tabs S lam).card ^ 2 ≤ ∑ lam ∈ F, (c * (tabs S0 (g lam)).card) ^ 2 :=
        Finset.sum_le_sum (fun lam hl => Nat.pow_le_pow_left (hb lam hl) 2)
    _ = c ^ 2 * ∑ lam ∈ F, (tabs S0 (g lam)).card ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by rw [mul_pow])
    _ = c ^ 2 * ∑ mu ∈ F.image g, (tabs S0 mu).card ^ 2 := by rw [Finset.sum_image hinj]
    _ ≤ c ^ 2 * ∑ mu ∈ tlLam S0, (tabs S0 mu).card ^ 2 := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum_of_ne_zero
        intro mu hmu hne
        obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hmu
        have hs := hsum lam hlam
        have : (tabs S0 (g lam)).Nonempty := by
          rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero (fun h => hne (by rw [h]; rfl))
        obtain ⟨T, hT⟩ := this
        have hT' := tl_tabs_sub_image hs hT
        exact Finset.mem_image.mpr ⟨T, hT', ((mem_tabs _ _ hs _).mp hT).2.1⟩
    _ = c ^ 2 * S0.card.factorial := by rw [tl_total_count]

def tl_inc_eq (l1 l2 : List ℕ) (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (h : l1.toFinset = l2.toFinset) : l1 = l2 :=
  List.Perm.eq_of_sortedLE (h1.imp le_of_lt).sortedLE (h2.imp le_of_lt).sortedLE
    (List.perm_of_nodup_nodup_toFinset_eq h1.nodup h2.nodup h)

/-- toFinset of the tail part. -/
def tl_tf_sdiff (S : Finset ℕ) (a b : List ℕ) (hnd : (a ++ b).Nodup) (hS : (a ++ b).toFinset = S) :
    b.toFinset = S \ a.toFinset := by
  rw [← hS]; ext z
  simp only [List.mem_toFinset, Finset.mem_sdiff, List.toFinset_append, Finset.mem_union]
  rw [List.nodup_append] at hnd
  constructor
  · intro hz; exact ⟨Or.inr hz, fun ha => hnd.2.2 z ha z hz rfl⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact h1

def tl_row_bound (S : Finset ℕ) (lam : List ℕ) (hsum : lam.sum = S.card) (L : ℕ)
    (hL : lam.headD 0 = L) (S0 : Finset ℕ) (hS0 : S0.card = S.card - L) :
    (tabs S lam).card ≤ S.card.choose L * (tabs S0 lam.tail).card := by
  calc (tabs S lam).card
      ≤ ((S.powersetCard L).sigma (fun A => tabs (S \ A) lam.tail)).card := by
        apply Finset.card_le_card_of_injOn
          (fun T => (⟨(T.headD []).toFinset, T.tail⟩ : Σ _ : Finset ℕ, List (List ℕ)))
        · intro T hT
          simp only [Finset.mem_coe] at hT ⊢
          obtain ⟨h1, h2, h3⟩ := (mem_tabs _ _ hsum _).mp hT
          obtain ⟨hn, hf⟩ := (mem_perms _ _).mp h3
          rw [Finset.mem_sigma, Finset.mem_powersetCard]
          cases T with
          | nil =>
              subst h2
              simp only [List.headD_nil, List.toFinset_nil, Finset.empty_subset, Finset.card_empty,
                List.tail_nil, Finset.sdiff_empty, true_and]
              refine ⟨by simpa [sh] using hL, ?_⟩
              exact (mem_tabs _ _ hsum _).mpr ⟨trivial, rfl, (mem_perms _ _).mpr ⟨hn, hf⟩⟩
          | cons R t =>
              simp only [List.headD_cons, List.tail_cons]
              simp only [List.flatten_cons] at hn hf
              have hRn : R.Nodup := (List.nodup_append.1 hn).1
              have hRS : R.toFinset ⊆ S := by
                intro z hz; rw [← hf]; simp only [List.mem_toFinset] at hz ⊢
                exact List.mem_append.2 (Or.inl hz)
              have hRL : R.length = L := by
                rw [← hL, ← h2]; simp [sh]
              have hcard : R.toFinset.card = L := by rw [List.toFinset_card_of_nodup hRn, hRL]
              refine ⟨⟨hRS, hcard⟩, ?_⟩
              have hs2 : lam.tail.sum = (S \ R.toFinset).card := by
                rw [Finset.card_sdiff_of_subset hRS, hcard, ← hsum, ← h2]
                simp [sh]; lia
              rw [mem_tabs _ _ hs2, mem_perms]
              simp only [IsTab] at h1
              refine ⟨h1.2.2.2, by rw [← h2]; simp [sh], (List.nodup_append.1 hn).2.1,
                tl_tf_sdiff S R t.flatten hn hf⟩
        · intro T1 hT1 T2 hT2 he
          simp only [Finset.mem_coe] at hT1 hT2
          obtain ⟨a1, a2, -⟩ := (mem_tabs _ _ hsum _).mp hT1
          obtain ⟨b1, b2, -⟩ := (mem_tabs _ _ hsum _).mp hT2
          simp only [Sigma.mk.injEq, heq_eq_eq] at he
          cases T1 with
          | nil => cases T2 with
            | nil => rfl
            | cons R t => rw [← b2] at a2; simp [sh] at a2
          | cons R1 t1 => cases T2 with
            | nil => rw [← b2] at a2; simp [sh] at a2
            | cons R2 t2 =>
                simp only [List.headD_cons, List.tail_cons] at he
                simp only [IsTab] at a1 b1
                rw [tl_inc_eq R1 R2 a1.2.1 b1.2.1 he.1, he.2]
    _ = ∑ A ∈ S.powersetCard L, (tabs (S \ A) lam.tail).card := Finset.card_sigma _ _
    _ = ∑ A ∈ S.powersetCard L, (tabs S0 lam.tail).card := by
        refine Finset.sum_congr rfl (fun A hA => ?_)
        rw [Finset.mem_powersetCard] at hA
        apply tabs_card_congr
        rw [Finset.card_sdiff_of_subset hA.1, hA.2, hS0]
    _ = S.card.choose L * (tabs S0 lam.tail).card := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

def tl_part_of_mem_Lam {S : Finset ℕ} {lam : List ℕ} (h : lam ∈ tlLam S) :
    lam.Pairwise (· ≥ ·) ∧ (∀ a ∈ lam, 0 < a) := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hT
  have := sh_part _ (tl_flat_P hl).1
  exact ⟨this.1, this.2.1⟩

theorem tail_row (S : Finset ℕ) (L : ℕ) :
    ((perms S).filter (fun l => (sh (insertionTableau l)).headD 0 = L)).card ≤
      (S.card.choose L) ^ 2 * (S.card - L).factorial := by
  rw [tl_count_shape S (fun lam => lam.headD 0 = L)]
  have hS0 : (Finset.range (S.card - L)).card = S.card - L := Finset.card_range _
  rw [← hS0]
  apply tl_gen S (Finset.range (S.card - L)) _ List.tail
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have px := (tl_part_of_mem_Lam hx.1).2
    have py := (tl_part_of_mem_Lam hy.1).2
    cases x with
    | nil => cases y with
      | nil => rfl
      | cons b l => simp at hx hy; have := py b (by simp); lia
    | cons a l => cases y with
      | nil => simp at hx hy; have := px a (by simp); lia
      | cons b m => simp at hx hy hxy; rw [hxy]; congr 1; lia
  · intro lam hl
    rw [Finset.mem_filter] at hl
    have := tl_sum_of_mem_Lam hl.1
    rw [hS0, ← this, ← hl.2]
    cases lam <;> simp
  · intro lam hl
    rw [Finset.mem_filter] at hl
    exact tl_row_bound S lam (tl_sum_of_mem_Lam hl.1) L hl.2 _ hS0

end OMA.Aux82353


namespace OMA.Aux82353
open OMA.S_mo_82353

def colRm : List (List ℕ) → List (List ℕ)
  | [] => []
  | R :: t => if R.tail = [] then [] else R.tail :: colRm t

def cs : List ℕ → List ℕ
  | [] => []
  | a :: l => if a ≤ 1 then [] else (a - 1) :: cs l

def firstCol (T : List (List ℕ)) : List ℕ := T.map (fun R => R.headD 0)

def tl_tail_nil_iff (R : List ℕ) (h : R ≠ []) : R.tail = [] ↔ R.length ≤ 1 := by
  cases R with
  | nil => exact absurd rfl h
  | cons a r => cases r <;> simp

def tl_sh_colRm : ∀ T : List (List ℕ), IsTab T → sh (colRm T) = cs (sh T)
  | [], _ => rfl
  | R :: t, h => by
      simp only [IsTab] at h
      have e := tl_tail_nil_iff R h.1
      by_cases hR : R.tail = []
      · have h1 : R.length ≤ 1 := e.1 hR
        have c1 : colRm (R :: t) = [] := by simp [colRm, hR]
        have c2 : cs (sh (R :: t)) = [] := by simp [cs, sh, h1]
        rw [c1, c2]; rfl
      · have h1 : ¬ R.length ≤ 1 := fun h' => hR (e.2 h')
        have c1 : colRm (R :: t) = R.tail :: colRm t := by simp [colRm, hR]
        have c2 : cs (sh (R :: t)) = (R.length - 1) :: cs (sh t) := by simp [cs, sh, h1]
        rw [c1, c2]
        show R.tail.length :: sh (colRm t) = _
        rw [List.length_tail, tl_sh_colRm t h.2.2.2]

def tl_head_colRm (t : List (List ℕ)) :
    (colRm t).headD [] = [] ∨ (colRm t).headD [] = (t.headD []).tail := by
  cases t with
  | nil => left; rfl
  | cons R t =>
      by_cases hR : R.tail = []
      · left; simp [colRm, hR]
      · right; simp [colRm, hR]

def tl_gd_tail (l : List ℕ) (j : ℕ) : l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> simp

def tl_isTab_colRm : ∀ T : List (List ℕ), IsTab T → IsTab (colRm T)
  | [], _ => trivial
  | R :: t, h => by
      simp only [IsTab] at h
      by_cases hR : R.tail = []
      · rw [show colRm (R :: t) = [] by simp [colRm, hR]]; trivial
      · rw [show colRm (R :: t) = R.tail :: colRm t by simp [colRm, hR]]
        simp only [IsTab]
        refine ⟨hR, h.2.1.sublist (List.tail_sublist R), ?_, tl_isTab_colRm t h.2.2.2⟩
        rcases tl_head_colRm t with e | e <;> rw [e]
        · rw [dom_iff]; simp
        · have hD := (dom_iff _ _).1 h.2.2.1
          rw [dom_iff]
          refine ⟨by rw [List.length_tail, List.length_tail]; lia, fun j hj => ?_⟩
          rw [List.length_tail] at hj
          rw [tl_gd_tail, tl_gd_tail]; exact hD.2 (j + 1) (by lia)

def tl_below_one (R : List ℕ) (t : List (List ℕ)) (h : IsTab (R :: t)) (hR : R.length ≤ 1) :
    ∀ r ∈ t, r = [r.headD 0] := by
  obtain ⟨-, p2, p3⟩ := sh_part (R :: t) h
  intro r hr
  have hm : r.length ∈ sh (R :: t) := by simp only [sh, List.map_cons]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
  have a1 := p2 _ hm
  have a2 := p3 _ hm
  simp only [List.headD_cons] at a2
  cases r with
  | nil => simp at a1
  | cons x r => cases r with
    | nil => rfl
    | cons y r => simp at a2; lia

def tl_sing_eq : ∀ t : List (List ℕ), (∀ r ∈ t, r = [r.headD 0]) → t = (firstCol t).map (fun x => [x])
  | [], _ => rfl
  | R :: t, h => by
      have e := h R (by simp)
      have ih := tl_sing_eq t (fun r hr => h r (by simp [hr]))
      show R :: t = [R.headD 0] :: (firstCol t).map (fun x => [x])
      rw [← ih]; conv_lhs => rw [e]

def tl_flat_sing : ∀ t : List (List ℕ), (∀ r ∈ t, r = [r.headD 0]) → t.flatten = firstCol t
  | [], _ => rfl
  | R :: t, h => by
      have e := h R (by simp)
      have ih := tl_flat_sing t (fun r hr => h r (by simp [hr]))
      show R ++ t.flatten = R.headD 0 :: firstCol t
      rw [ih]; conv_lhs => rw [e]
      rfl

def tl_col_perm : ∀ T : List (List ℕ), IsTab T → T.flatten.Perm (firstCol T ++ (colRm T).flatten)
  | [], _ => by simp [firstCol, colRm]
  | R :: t, h => by
      have h' := h
      simp only [IsTab] at h'
      obtain ⟨a, R', rfl⟩ := List.exists_cons_of_ne_nil h'.1
      by_cases hR' : R' = []
      · subst hR'
        have hs := tl_flat_sing t (tl_below_one [a] t h (by simp))
        have c1 : colRm ([a] :: t) = [] := by simp [colRm]
        rw [c1]
        show ([a] ++ t.flatten).Perm ((a :: firstCol t) ++ [].flatten)
        rw [hs]; simp
      · have c1 : colRm ((a :: R') :: t) = R' :: colRm t := by simp [colRm, hR']
        rw [c1]
        have ih := tl_col_perm t h'.2.2.2
        show (a :: (R' ++ t.flatten)).Perm ((a :: firstCol t) ++ (R' ++ (colRm t).flatten))
        have hq : (R' ++ t.flatten).Perm (firstCol t ++ (R' ++ (colRm t).flatten)) :=
          (ih.append_left R').trans (perm_count fun z => by simp only [List.count_append]; lia)
        exact hq.cons a

def tl_hd (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

def tl_fc_inc : ∀ T : List (List ℕ), IsTab T →
    (firstCol T).Pairwise (· < ·) ∧ ∀ b ∈ firstCol T, (T.headD []).headD 0 ≤ b
  | [], _ => by simp [firstCol]
  | R :: t, h => by
      simp only [IsTab] at h
      obtain ⟨p1, p2⟩ := tl_fc_inc t h.2.2.2
      have key : ∀ b ∈ firstCol t, R.headD 0 < b := by
        intro b hb
        cases t with
        | nil => simp [firstCol] at hb
        | cons R2 t2 =>
            have hD := (dom_iff _ _).1 h.2.2.1
            have hT2 := h.2.2.2
            simp only [IsTab] at hT2
            simp only [List.headD_cons] at hD p2
            have h0 := hD.2 0 (List.length_pos_of_ne_nil hT2.1)
            rw [← tl_hd, ← tl_hd] at h0
            exact lt_of_lt_of_le h0 (p2 b hb)
      refine ⟨List.pairwise_cons.2 ⟨key, p1⟩, fun b hb => ?_⟩
      simp only [List.headD_cons]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_refl _
      · exact le_of_lt (key b hb)

def tl_col_inj : ∀ T1 T2 : List (List ℕ), IsTab T1 → IsTab T2 → firstCol T1 = firstCol T2 →
    colRm T1 = colRm T2 → T1 = T2
  | [], [], _, _, _, _ => rfl
  | [], R :: t, _, _, h, _ => by simp [firstCol] at h
  | R :: t, [], _, _, h, _ => by simp [firstCol] at h
  | R1 :: t1, R2 :: t2, h1, h2, hf, hc => by
      have h1' := h1; have h2' := h2
      simp only [IsTab] at h1' h2'
      obtain ⟨a1, R1', rfl⟩ := List.exists_cons_of_ne_nil h1'.1
      obtain ⟨a2, R2', rfl⟩ := List.exists_cons_of_ne_nil h2'.1
      simp only [firstCol, List.map_cons, List.cons.injEq, List.headD_cons] at hf
      by_cases e1 : R1' = []
      · have c1 : colRm ((a1 :: R1') :: t1) = [] := by simp [colRm, e1]
        have e2 : R2' = [] := by
          by_contra e2
          have c2 : colRm ((a2 :: R2') :: t2) = R2' :: colRm t2 := by simp [colRm, e2]
          rw [c1, c2] at hc; exact List.cons_ne_nil _ _ hc.symm
        subst e1; subst e2
        have s1 := tl_sing_eq t1 (tl_below_one [a1] t1 h1 (by simp))
        have s2 := tl_sing_eq t2 (tl_below_one [a2] t2 h2 (by simp))
        have hfc : firstCol t1 = firstCol t2 := hf.2
        rw [hf.1, s1, s2, hfc]
      · have e2 : R2' ≠ [] := by
          intro e2
          have c2 : colRm ((a2 :: R2') :: t2) = [] := by simp [colRm, e2]
          have c1 : colRm ((a1 :: R1') :: t1) = R1' :: colRm t1 := by simp [colRm, e1]
          rw [c1, c2] at hc; exact List.cons_ne_nil _ _ hc
        have c1 : colRm ((a1 :: R1') :: t1) = R1' :: colRm t1 := by simp [colRm, e1]
        have c2 : colRm ((a2 :: R2') :: t2) = R2' :: colRm t2 := by simp [colRm, e2]
        rw [c1, c2, List.cons.injEq] at hc
        have := tl_col_inj t1 t2 h1'.2.2.2 h2'.2.2.2 hf.2 hc.2
        rw [hf.1, hc.1, this]

def tl_cs_formula : ∀ lam : List ℕ, lam.Pairwise (· ≥ ·) → (∀ a ∈ lam, 0 < a) →
    lam = (cs lam).map (· + 1) ++ List.replicate (lam.length - (cs lam).length) 1
  | [], _, _ => rfl
  | a :: l, hp, hpos => by
      have ha := hpos a (by simp)
      by_cases h1 : a ≤ 1
      · have e : a = 1 := by lia
        subst e
        have hl : ∀ b ∈ l, b = 1 := fun b hb => by
          have := (List.pairwise_cons.1 hp).1 b hb
          have := hpos b (by simp [hb])
          lia
        have c : cs (1 :: l) = [] := by simp [cs]
        rw [c]
        simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero, List.length_cons]
        rw [List.replicate_succ]; congr 1
        exact List.eq_replicate_iff.2 ⟨rfl, hl⟩
      · have c : cs (a :: l) = (a - 1) :: cs l := by simp [cs, h1]
        rw [c]
        simp only [List.map_cons, List.cons_append, List.length_cons]
        have ih := tl_cs_formula l (List.pairwise_cons.1 hp).2 (fun b hb => hpos b (by simp [hb]))
        rw [Nat.add_sub_add_right, ← ih]
        congr 1; lia

def tl_col_bound (S : Finset ℕ) (lam : List ℕ) (hsum : lam.sum = S.card) (L : ℕ)
    (hL : lam.length = L) (S0 : Finset ℕ) (hS0 : S0.card = S.card - L) :
    (tabs S lam).card ≤ S.card.choose L * (tabs S0 (cs lam)).card := by
  calc (tabs S lam).card
      ≤ ((S.powersetCard L).sigma (fun A => tabs (S \ A) (cs lam))).card := by
        apply Finset.card_le_card_of_injOn
          (fun T => (⟨(firstCol T).toFinset, colRm T⟩ : Σ _ : Finset ℕ, List (List ℕ)))
        · intro T hT
          simp only [Finset.mem_coe] at hT ⊢
          obtain ⟨h1, h2, h3⟩ := (mem_tabs _ _ hsum _).mp hT
          obtain ⟨hn, hf⟩ := (mem_perms _ _).mp h3
          have hp := tl_col_perm T h1
          have hn2 := hp.nodup_iff.1 hn
          have hf2 : (firstCol T ++ (colRm T).flatten).toFinset = S := by
            rw [← List.toFinset_eq_of_perm _ _ hp, hf]
          have hfn : (firstCol T).Nodup := (List.nodup_append.1 hn2).1
          have hlen : (firstCol T).length = L := by
            rw [← hL, ← h2]; simp [firstCol, sh]
          have hAS : (firstCol T).toFinset ⊆ S := by
            intro z hz; rw [← hf2]; simp only [List.mem_toFinset] at hz ⊢
            exact List.mem_append.2 (Or.inl hz)
          have hcard : (firstCol T).toFinset.card = L := by
            rw [List.toFinset_card_of_nodup hfn, hlen]
          rw [Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨hAS, hcard⟩, ?_⟩
          have hk : T.flatten.length = S.card := by
            rw [← hf, List.toFinset_card_of_nodup hn]
          have hl2 := hp.length_eq
          rw [List.length_append, hlen] at hl2
          have hs2 : (cs lam).sum = (S \ (firstCol T).toFinset).card := by
            rw [Finset.card_sdiff_of_subset hAS, hcard, ← h2, ← tl_sh_colRm T h1,
              ← tl_length_flatten_sh]
            lia
          rw [mem_tabs _ _ hs2, mem_perms]
          refine ⟨tl_isTab_colRm T h1, by rw [tl_sh_colRm T h1, h2], (List.nodup_append.1 hn2).2.1,
            tl_tf_sdiff S _ _ hn2 hf2⟩
        · intro T1 hT1 T2 hT2 he
          simp only [Finset.mem_coe] at hT1 hT2
          obtain ⟨a1, -, -⟩ := (mem_tabs _ _ hsum _).mp hT1
          obtain ⟨b1, -, -⟩ := (mem_tabs _ _ hsum _).mp hT2
          simp only [Sigma.mk.injEq, heq_eq_eq] at he
          exact tl_col_inj T1 T2 a1 b1
            (tl_inc_eq _ _ (tl_fc_inc T1 a1).1 (tl_fc_inc T2 b1).1 he.1) he.2
    _ = ∑ A ∈ S.powersetCard L, (tabs (S \ A) (cs lam)).card := Finset.card_sigma _ _
    _ = ∑ A ∈ S.powersetCard L, (tabs S0 (cs lam)).card := by
        refine Finset.sum_congr rfl (fun A hA => ?_)
        rw [Finset.mem_powersetCard] at hA
        apply tabs_card_congr
        rw [Finset.card_sdiff_of_subset hA.1, hA.2, hS0]
    _ = S.card.choose L * (tabs S0 (cs lam)).card := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

theorem tail_col (S : Finset ℕ) (L : ℕ) :
    ((perms S).filter (fun l => (insertionTableau l).length = L)).card ≤
      (S.card.choose L) ^ 2 * (S.card - L).factorial := by
  have hfil : (perms S).filter (fun l => (insertionTableau l).length = L) =
      (perms S).filter (fun l => (sh (insertionTableau l)).length = L) :=
    Finset.filter_congr (fun l _ => by simp [sh])
  rw [hfil, tl_count_shape S (fun lam => lam.length = L)]
  have hS0 : (Finset.range (S.card - L)).card = S.card - L := Finset.card_range _
  rw [← hS0]
  apply tl_gen S (Finset.range (S.card - L)) _ cs
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have px := tl_part_of_mem_Lam hx.1
    have py := tl_part_of_mem_Lam hy.1
    calc x = (cs x).map (· + 1) ++ List.replicate (x.length - (cs x).length) 1 :=
          tl_cs_formula x px.1 px.2
      _ = (cs y).map (· + 1) ++ List.replicate (y.length - (cs y).length) 1 := by
          rw [hxy, hx.2, hy.2]
      _ = y := (tl_cs_formula y py.1 py.2).symm
  · intro lam hl
    rw [Finset.mem_filter] at hl
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hl.1
    obtain ⟨l, hlp, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1, h3⟩ := tl_flat_P hlp
    obtain ⟨hn, hf⟩ := (mem_perms _ _).mp h3
    have hp := tl_col_perm _ h1
    have hk : (insertionTableau l).flatten.length = S.card := by
      rw [← hf, List.toFinset_card_of_nodup hn]
    have hl2 := hp.length_eq
    have hlen : (firstCol (insertionTableau l)).length = L := by
      rw [← hl.2]; simp [firstCol, sh]
    rw [List.length_append, hlen] at hl2
    rw [hS0, ← tl_sh_colRm _ h1, ← tl_length_flatten_sh]
    lia
  · intro lam hl
    rw [Finset.mem_filter] at hl
    exact tl_col_bound S lam (tl_sum_of_mem_Lam hl.1) L hl.2 _ hS0

end OMA.Aux82353

namespace OMA.Aux82353
open OMA.S_mo_82353

def flat_len_sh : ∀ T : List (List ℕ), T.flatten.length = (sh T).sum
  | [] => rfl
  | r :: T => by simp [sh, List.flatten_cons, List.length_append]

def cells_bound (n : ℕ) (hn : 1 ≤ n) : ∀ (T : List (List ℕ)), IsTab T → (∀ x ∈ T.flatten, 0 < x) →
    ∀ (m H : ℕ), 1 ≤ m → (∀ r ∈ T, r.length ≤ H) → entry T m n = 0 →
    T.flatten.length ≤ (m - 1) * H + (n - 1) * T.length
  | [], _, _, m, H, _, _, _ => by simp
  | r :: T, hT, hpos, m, H, hm, hH, h0 => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by lia⟩
    cases m' with
    | zero =>
      have hr : r.length ≤ n - 1 := by
        by_contra hc
        have hlt : n - 1 < r.length := by lia
        have h1 : entry (r :: T) 1 n = r[n-1] := by
          simp only [entry, Nat.sub_self, List.getD_cons_zero]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have h2 := hpos r[n-1] (List.mem_flatten.mpr ⟨r, by simp, List.getElem_mem hlt⟩)
        lia
      have hall := (sh_part (r :: T) hT).2.2
      have hsum : (sh (r :: T)).sum ≤ (sh (r :: T)).length * (n - 1) := by
        apply List.sum_le_card_nsmul
        intro b hb
        have := hall b hb
        simp only [List.headD_cons] at this
        lia
      rw [flat_len_sh]
      simp only [sh, List.length_map] at hsum ⊢
      simp only [List.length_cons] at hsum ⊢
      nlinarith [hsum]
    | succ m' =>
      have hT' : IsTab T := hT.2.2.2
      have ih := cells_bound n hn T hT' (fun x hx => hpos x (by rw [List.flatten_cons]; exact List.mem_append_right _ hx))
        (m' + 1) H (by lia) (fun s hs => hH s (by simp [hs])) (by simpa [entry] using h0)
      have hr := hH r (by simp)
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have e1 : m' + 1 + 1 - 1 = (m' + 1 - 1) + 1 := by lia
      rw [e1]
      nlinarith [ih, hr]

def len_le_flat : ∀ T : List (List ℕ), IsTab T → T.length ≤ T.flatten.length
  | [], _ => by simp
  | r :: T, hT => by
    have := len_le_flat T hT.2.2.2
    have hr : r ≠ [] := hT.1
    have : 0 < r.length := List.length_pos_iff.mpr hr
    simp only [List.flatten_cons, List.length_append, List.length_cons]; lia

def head_le_flat (T : List (List ℕ)) : (sh T).headD 0 ≤ T.flatten.length := by
  cases T with
  | nil => simp [sh]
  | cons r T => simp [sh, List.flatten_cons]

def qsum_aux (m n k : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    q m n k ≤ 2 * ∑ L ∈ (Finset.range (k+1)).filter (fun L => k ≤ (2 * (m + n)) * L),
      ((k.choose L : ℝ) / L.factorial) := by
  set F := (Finset.range (k+1)).filter (fun L => k ≤ (2 * (m + n)) * L) with hF
  set S := Finset.Icc 1 k with hS
  have hSc : S.card = k := by simp [hS]
  have hpt : ∀ l ∈ perms S, (if entry (insertionTableau l) m n = 0 then 1 else 0) ≤
      ∑ L ∈ F, ((if (sh (insertionTableau l)).headD 0 = L then 1 else 0) +
        (if (insertionTableau l).length = L then 1 else 0)) := by
    intro l hl
    by_cases h0 : entry (insertionTableau l) m n = 0
    · rw [if_pos h0, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      rw [mem_perms] at hl
      obtain ⟨hT, hperm⟩ := isTab_insertionTableau l hl.1
      have hlen : (insertionTableau l).flatten.length = k := by
        rw [hperm.length_eq, ← List.toFinset_card_of_nodup hl.1, hl.2, hSc]
      have hpos : ∀ x ∈ (insertionTableau l).flatten, 0 < x := by
        intro x hx
        have : x ∈ l.toFinset := List.mem_toFinset.mpr (hperm.subset hx)
        rw [hl.2, hS, Finset.mem_Icc] at this; lia
      have hb := cells_bound n hn _ hT hpos m ((sh (insertionTableau l)).headD 0) hm
        (fun r hr => by
          have := (sh_part _ hT).2.2 r.length (List.mem_map_of_mem hr)
          cases hI : insertionTableau l with
          | nil => rw [hI] at hr; simp at hr
          | cons r0 T0 => rw [hI] at this; simpa [sh] using this) h0
      have h1 := len_le_flat _ hT
      have h2 := head_le_flat (insertionTableau l)
      rw [hlen] at hb h1 h2
      set a := (sh (insertionTableau l)).headD 0
      set b := (insertionTableau l).length
      have hor : k ≤ 2 * (m + n) * a ∨ k ≤ 2 * (m + n) * b := by
        have e1 : (m - 1) * a ≤ (m + n) * a := Nat.mul_le_mul_right _ (by lia)
        have e2 : (n - 1) * b ≤ (m + n) * b := Nat.mul_le_mul_right _ (by lia)
        have e3 : 2 * (m + n) * a = 2 * ((m + n) * a) := by ring
        have e4 : 2 * (m + n) * b = 2 * ((m + n) * b) := by ring
        rw [e3, e4]; lia
      rcases hor with h | h
      · have : a ∈ F := by rw [hF, Finset.mem_filter, Finset.mem_range]; exact ⟨by lia, h⟩
        rw [if_pos this]; lia
      · have : b ∈ F := by rw [hF, Finset.mem_filter, Finset.mem_range]; exact ⟨by lia, h⟩
        rw [if_pos this]; lia
    · rw [if_neg h0]; exact Nat.zero_le _
  have hc : ((perms S).filter (fun l => entry (insertionTableau l) m n = 0)).card ≤
      ∑ L ∈ F, 2 * ((k.choose L)^2 * (k - L).factorial) := by
    rw [Finset.card_filter]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro L _
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    have := tail_row S L
    have := tail_col S L
    rw [hSc] at *
    lia
  unfold q
  rw [← hS]
  have hk : (0:ℝ) < k.factorial := by positivity
  rw [div_le_iff₀ hk]
  have hc' : (((perms S).filter (fun l => entry (insertionTableau l) m n = 0)).card : ℝ) ≤
      ∑ L ∈ F, 2 * (((k.choose L : ℕ) : ℝ)^2 * ((k - L).factorial : ℝ)) := by exact_mod_cast hc
  refine hc'.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L hL
  have hLk : L ≤ k := by rw [hF, Finset.mem_filter, Finset.mem_range] at hL; lia
  have hfac := Nat.choose_mul_factorial_mul_factorial hLk
  have hfac' : ((k.choose L : ℕ) : ℝ) * (L.factorial : ℝ) * ((k - L).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hfac
  have hL0 : (L.factorial : ℝ) ≠ 0 := by positivity
  rw [← hfac']
  field_simp

def qsum_real : ∀ m n, 1 ≤ m → 1 ≤ n → Summable (q m n) := by
  intro m n hm hn
  refine Summable.of_nonneg_of_le (fun k => q_nonneg m n k) (fun k => qsum_aux m n k hm hn) ?_
  exact (tail_summable (2 * (m + n)) (by lia)).mul_left 2

end OMA.Aux82353

open OMA.Aux82353 in
theorem OMA.solution : type_of% @OMA.S_mo_82353.main := by
  refine ⟨fun m n => ∑' k, q m n k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n hm hn
    have hs := qsum_real m n hm hn
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 := nq_tendsto (q m n) (q_nonneg m n) (fun k N h => q_anti m n k N hm h) hs
    have : (fun N => OMA.S_mo_82353.avgP N m n) =
        fun N => (∑ k ∈ Finset.range N, q m n k) - (N : ℝ) * q m n N := by
      funext N
      rw [avgP_eq N m n hm hn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this]
    simpa using h1.sub h2
  · simp only [q11]; rw [tsum_ite_eq]
  · simp only [q12]; exact exp_one_hasSum.tsum_eq
  · simp only [q21]; exact exp_one_hasSum.tsum_eq
  · simp only [q22]; exact F22_hasSum.tsum_eq
  · simp only [q13, q22]; rw [F22_hasSum.tsum_eq, bessel_cat.tsum_eq]; ring
  · simp only [q31, q22]; rw [F22_hasSum.tsum_eq, bessel_cat.tsum_eq]; ring
