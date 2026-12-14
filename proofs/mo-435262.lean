import OMAStatements.S_mo_435262
import Mathlib

namespace OMA.W2667
open OMA.S_mo_435262

def ev (p : ℕ) {n : ℕ} (L : List (Fin n × ℕ)) (k : Fin n) : ZMod p :=
  (((L.map (fun e => if e.1 = k then e.2 else 0)).sum : ℕ) : ZMod p)

theorem ev_cons (p : ℕ) {n : ℕ} (e : Fin n × ℕ) (L : List (Fin n × ℕ)) (k : Fin n) :
    ev p (e :: L) k = (if e.1 = k then (e.2 : ZMod p) else 0) + ev p L k := by
  simp only [ev, List.map_cons, List.sum_cons, Nat.cast_add]
  split_ifs <;> simp

theorem ev_append (p : ℕ) {n : ℕ} (A B : List (Fin n × ℕ)) (k : Fin n) :
    ev p (A ++ B) k = ev p A k + ev p B k := by
  simp [ev, Nat.cast_add]

def scl {n : ℕ} (c : ℕ) (L : List (Fin n × ℕ)) : List (Fin n × ℕ) := L.map (fun e => (e.1, c * e.2))

theorem ev_scl (p : ℕ) {n : ℕ} (c : ℕ) (L : List (Fin n × ℕ)) (k : Fin n) :
    ev p (scl c L) k = (c : ZMod p) * ev p L k := by
  induction L with
  | nil => simp [scl, ev]
  | cons e L ih =>
    have h : scl c (e :: L) = (e.1, c * e.2) :: scl c L := rfl
    rw [h, ev_cons, ev_cons, ih]
    split_ifs <;> simp [mul_add]

def stpS {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ)) (i : Fin n) (L : List (Fin n × ℕ)) :
    List (Fin n × ℕ) :=
  L.flatMap (fun e => scl e.2 (row i e.1))

theorem ev_stpS (p : ℕ) {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ)) (i : Fin n)
    (L : List (Fin n × ℕ)) (k : Fin n) :
    ev p (stpS row i L) k = ∑ j, ev p L j * ev p (row i j) k := by
  induction L with
  | nil => simp [stpS, ev]
  | cons e L ih =>
    have h : stpS row i (e :: L) = scl e.2 (row i e.1) ++ stpS row i L := by simp [stpS]
    rw [h, ev_append, ev_scl, ih]
    simp only [ev_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

theorem ev_zero_of (p : ℕ) {n : ℕ} (L : List (Fin n × ℕ)) (h : ∀ e ∈ L, ev p L e.1 = 0) (k : Fin n) :
    ev p L k = 0 := by
  by_cases hk : ∃ e ∈ L, e.1 = k
  · obtain ⟨e, he, rfl⟩ := hk
    exact h e he
  · have h0 : (L.map (fun e => if e.1 = k then e.2 else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      rw [if_neg]
      intro h'
      exact hk ⟨e, he, h'⟩
    simp [ev, h0]

def wS {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ)) (w : List (Fin n)) (L : List (Fin n × ℕ)) :
    List (Fin n × ℕ) :=
  w.foldr (fun i acc => stpS row i acc) L

def jacL {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ)) (i j k : Fin n) : List (Fin n × ℕ) :=
  stpS row i (row j k) ++ (stpS row j (row k i) ++ stpS row k (row i j))

def mkRow (n : ℕ) (raw : List (List (List (ℕ × ℕ)))) (i j : Fin n) : List (Fin n × ℕ) :=
  ((raw.getD i.1 []).getD j.1 []).filterMap
    (fun e => if h : e.1 < n then some ((⟨e.1, h⟩ : Fin n), e.2) else none)

def toFin (n : ℕ) (h : 0 < n) (m : ℕ) : Fin n := ⟨m % n, Nat.mod_lt _ h⟩

theorem jac_of (p : ℕ) {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ))
    (h : ∀ i j k : Fin n, ∀ e ∈ jacL row i j k, ev p (jacL row i j k) e.1 = 0) (i j k l : Fin n) :
    ∑ m, ev p (row j k) m * ev p (row i m) l + ∑ m, ev p (row k i) m * ev p (row j m) l
      + ∑ m, ev p (row i j) m * ev p (row k m) l = 0 := by
  have h0 := ev_zero_of p _ (h i j k) l
  rw [jacL, ev_append, ev_append, ev_stpS, ev_stpS, ev_stpS] at h0
  rw [← h0]
  ring

theorem a2_of (p : ℕ) {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ))
    (h : ∀ i j : Fin n, ∀ e ∈ row i j ++ row j i, ev p (row i j ++ row j i) e.1 = 0) (i j k : Fin n) :
    ev p (row j i) k = - ev p (row i j) k := by
  have h0 := ev_zero_of p _ (h i j) k
  rw [ev_append] at h0
  exact eq_neg_of_add_eq_zero_right h0

theorem idl_of (p : ℕ) {n : ℕ} (row : Fin n → Fin n → List (Fin n × ℕ)) (Q : Fin n → Prop)
    (h : ∀ i j : Fin n, ¬ Q j → ∀ e ∈ row i j, ¬ Q e.1) (i j k : Fin n) (hj : ¬ Q j) (hk : Q k) :
    ev p (row i j) k = 0 := by
  have h0 : ((row i j).map (fun e => if e.1 = k then e.2 else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    rw [if_neg]
    intro h'
    exact h i j hj e he (h' ▸ hk)
  simp [ev, h0]

section KK
variable {p n : ℕ} (sc : Fin n → Fin n → Fin n → ZMod p) (K : Type) [Field K] [Algebra (ZMod p) K]

theorem br_apply (x y : Fin n → K) (k : Fin n) :
    chevalleyBracket p n sc K x y k
      = ∑ i, ∑ j, x i * y j * algebraMap (ZMod p) K (sc i j k) := rfl

theorem br_add_left (x₁ x₂ y : Fin n → K) :
    chevalleyBracket p n sc K (x₁ + x₂) y
      = chevalleyBracket p n sc K x₁ y + chevalleyBracket p n sc K x₂ y := by
  funext k
  simp only [br_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem br_add_right (x y₁ y₂ : Fin n → K) :
    chevalleyBracket p n sc K x (y₁ + y₂)
      = chevalleyBracket p n sc K x y₁ + chevalleyBracket p n sc K x y₂ := by
  funext k
  simp only [br_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem br_smul_left (c : K) (x y : Fin n → K) :
    chevalleyBracket p n sc K (c • x) y = c • chevalleyBracket p n sc K x y := by
  funext k
  simp only [br_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem br_smul_right (c : K) (x y : Fin n → K) :
    chevalleyBracket p n sc K x (c • y) = c • chevalleyBracket p n sc K x y := by
  funext k
  simp only [br_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem br_self (h1 : ∀ i k, sc i i k = 0) (h2 : ∀ i j k, sc j i k = - sc i j k) (x : Fin n → K) :
    chevalleyBracket p n sc K x x = 0 := by
  funext k
  simp only [br_apply, Pi.zero_apply]
  let g : Fin n → Fin n → K :=
    fun i j => if i < j then x i * x j * algebraMap (ZMod p) K (sc i j k) else 0
  have hf : ∀ i j, x i * x j * algebraMap (ZMod p) K (sc i j k) = g i j - g j i := by
    intro i j
    simp only [g]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · subst h; simp [h1]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, h2 j i k, map_neg]; ring
  simp only [hf, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

theorem br_antisymm (h2 : ∀ i j k, sc j i k = - sc i j k) (x y : Fin n → K) :
    chevalleyBracket p n sc K x y = - chevalleyBracket p n sc K y x := by
  funext k
  simp only [br_apply, Pi.neg_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2 i j k, map_neg]; ring

theorem br3 (x y z : Fin n → K) (l : Fin n) :
    chevalleyBracket p n sc K x (chevalleyBracket p n sc K y z) l
      = ∑ i, ∑ j, ∑ k, x i * y j * z k * algebraMap (ZMod p) K (∑ m, sc j k m * sc i m l) := by
  simp only [br_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring

theorem rot1 (F : Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ i, ∑ j, ∑ k, F j k i := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, F j k i := Finset.sum_comm

theorem rot2 (F : Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ i, ∑ j, ∑ k, F k i j := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, F k i j := Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem br_jacobi
    (hJ : ∀ i j k l, ∑ m, sc j k m * sc i m l + ∑ m, sc k i m * sc j m l
      + ∑ m, sc i j m * sc k m l = 0) (x y z : Fin n → K) :
    chevalleyBracket p n sc K x (chevalleyBracket p n sc K y z)
      + chevalleyBracket p n sc K y (chevalleyBracket p n sc K z x)
      + chevalleyBracket p n sc K z (chevalleyBracket p n sc K x y) = 0 := by
  funext l
  simp only [Pi.add_apply, Pi.zero_apply, br3]
  have e2 := rot1 K (fun a b c => y a * z b * x c * algebraMap (ZMod p) K (∑ m, sc b c m * sc a m l))
  have e3 := rot2 K (fun a b c => z a * x b * y c * algebraMap (ZMod p) K (∑ m, sc b c m * sc a m l))
  beta_reduce at e2 e3
  rw [e2, e3]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  apply Finset.sum_eq_zero; intro k _
  have h := congrArg (algebraMap (ZMod p) K) (hJ i j k l)
  rw [map_add, map_add, map_zero] at h
  linear_combination (x i * y j * z k) * h

def eB (i : Fin n) : Fin n → K := fun j => if j = i then 1 else 0

theorem br_eB_left (i : Fin n) (x : Fin n → K) (k : Fin n) :
    chevalleyBracket p n sc K (eB K i) x k = ∑ j, x j * algebraMap (ZMod p) K (sc i j k) := by
  rw [br_apply, Finset.sum_eq_single i]
  · simp [eB]
  · intro b _ hb; simp [eB, hb]
  · simp

theorem br_eB_right (c : Fin n) (x : Fin n → K) (k : Fin n) :
    chevalleyBracket p n sc K x (eB K c) k = ∑ i, x i * algebraMap (ZMod p) K (sc i c k) := by
  rw [br_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [eB]
  · intro b _ hb; simp [eB, hb]
  · simp

def actK (w : List (Fin n)) (x : Fin n → K) : Fin n → K :=
  w.foldr (fun i acc => chevalleyBracket p n sc K (eB K i) acc) x

theorem actK_eq (row : Fin n → Fin n → List (Fin n × ℕ))
    (hsc : ∀ i j k, sc i j k = ev p (row i j) k) (w : List (Fin n)) (x : Fin n → K) :
    actK sc K w x
      = fun l => ∑ b, x b * algebraMap (ZMod p) K (ev p (wS row w [(b, 1)]) l) := by
  induction w with
  | nil =>
    funext l
    have h : ∀ b : Fin n, ev p (wS row [] [(b, 1)]) l = if b = l then 1 else 0 := by
      intro b; simp [wS, ev]
    simp only [h]
    rw [Finset.sum_eq_single l]
    · simp [actK]
    · intro b _ hb; simp [hb]
    · simp
  | cons i w ih =>
    funext l
    have h1 : actK sc K (i :: w) x = chevalleyBracket p n sc K (eB K i) (actK sc K w x) := rfl
    rw [h1, br_eB_left, ih]
    have h2 : ∀ b, wS row (i :: w) [(b, 1)] = stpS row i (wS row w [(b, 1)]) := fun b => rfl
    simp only [h2, ev_stpS, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, ← hsc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring

def cSub (Q : Fin n → Prop) : Set (Fin n → K) := {x | ∀ i, Q i → x i = 0}

theorem eB_mem (Q : Fin n → Prop) (i : Fin n) (hi : ¬ Q i) : eB K i ∈ cSub K Q := by
  intro j hj
  simp only [eB]
  rw [if_neg]
  rintro rfl
  exact hi hj

theorem actK_mem (Q : Fin n → Prop) (J : Set (Fin n → K))
    (hJ : IsSubIdeal K (chevalleyBracket p n sc K) (cSub K Q) J) (w : List (Fin n))
    (hw : ∀ i ∈ w, ¬ Q i) (x : Fin n → K) (hx : x ∈ J) : actK sc K w x ∈ J := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    exact hJ.2.2.2.2 _ (eB_mem K Q i (hw i (by simp))) _
      (ih (fun j hj => hw j (by simp [hj])))

theorem simple_of [Fact p.Prime] (row : Fin n → Fin n → List (Fin n × ℕ))
    (hsc : ∀ i j k, sc i j k = ev p (row i j) k) (Q : Fin n → Prop) (t0 : Fin n)
    (iso gen : Fin n → List (Fin n))
    (h1 : ∀ a, ¬ Q a → ∀ i ∈ iso a, ¬ Q i) (h1' : ∀ a, ¬ Q a → ∀ i ∈ gen a, ¬ Q i)
    (h2 : ∀ a b, ¬ Q a → ¬ Q b → ∀ l,
      ev p (wS row (iso a) [(b, 1)]) l = if b = a ∧ l = t0 then 1 else 0)
    (h3 : ∀ k, ¬ Q k → ∀ l, ev p (wS row (gen k) [(t0, 1)]) l = if l = k then 1 else 0)
    (J : Set (Fin n → K)) (hJ : IsSubIdeal K (chevalleyBracket p n sc K) (cSub K Q) J) :
    J = {0} ∨ J = cSub K Q := by
  by_cases hne : ∃ x ∈ J, x ≠ 0
  · right
    obtain ⟨x, hxJ, hx0⟩ := hne
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra h
      exact hx0 (funext fun i => by
        by_contra h'
        exact h ⟨i, h'⟩)
    have hQa : ¬ Q a := fun h => ha (hJ.1 hxJ a h)
    have e1 : actK sc K (iso a) x = x a • eB K t0 := by
      rw [actK_eq sc K row hsc]
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, eB]
      rw [Finset.sum_eq_single a]
      · rw [h2 a a hQa hQa l]
        by_cases hl : l = t0 <;> simp [hl]
      · intro b _ hb
        by_cases hQb : Q b
        · rw [hJ.1 hxJ b hQb, zero_mul]
        · rw [h2 a b hQa hQb l]; simp [hb]
      · simp
    have m1 : eB K t0 ∈ J := by
      have h := hJ.2.2.2.1 (x a)⁻¹ _ (actK_mem sc K Q J hJ (iso a) (h1 a hQa) x hxJ)
      rw [e1, smul_smul, inv_mul_cancel₀ ha, one_smul] at h
      exact h
    have m2 : ∀ k, ¬ Q k → eB K k ∈ J := by
      intro k hk
      have e2 : actK sc K (gen k) (eB K t0) = eB K k := by
        rw [actK_eq sc K row hsc]
        funext l
        rw [Finset.sum_eq_single t0]
        · rw [h3 k hk l]
          by_cases hl : l = k <;> simp [eB, hl]
        · intro b _ hb; simp [eB, hb]
        · simp
      rw [← e2]
      exact actK_mem sc K Q J hJ (gen k) (h1' k hk) _ m1
    apply Set.Subset.antisymm hJ.1
    intro y hy
    have hy' : y = ∑ k, y k • eB K k := by
      funext l
      simp [Finset.sum_apply, eB]
    rw [hy']
    apply Finset.sum_induction _ (· ∈ J) (fun a b ha hb => hJ.2.2.1 a ha b hb) hJ.2.1
    intro k _
    by_cases hk : Q k
    · rw [hy k hk, zero_smul]; exact hJ.2.1
    · exact hJ.2.2.2.1 _ _ (m2 k hk)
  · left
    ext x
    constructor
    · intro hx
      by_contra h'
      exact hne ⟨x, hx, h'⟩
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hJ.2.1

theorem ideal_of (Q : Fin n → Prop) (hid : ∀ i j k, ¬ Q j → Q k → sc i j k = 0) :
    IsLieIdeal K (chevalleyBracket p n sc K) (cSub K Q) := by
  unfold IsLieIdeal IsSubIdeal
  refine ⟨Set.subset_univ _, fun i _ => rfl, fun x hx y hy i hi => by simp [hx i hi, hy i hi],
    fun c x hx i hi => by simp [hx i hi], ?_⟩
  intro x _ y hy k hk
  rw [br_apply]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  by_cases hj : Q j
  · rw [hy j hj]; simp
  · rw [hid i j k hj hk]; simp

theorem cen_of (Q : Fin n → Prop) (cen : Fin n → List (Fin n × Fin n × ℕ))
    (h1 : ∀ a, Q a → ∀ t ∈ cen a, ¬ Q t.1)
    (h2 : ∀ a, Q a → ∀ b,
      ((cen a).map (fun t => (t.2.2 : ZMod p) * sc b t.1 t.2.1)).sum = if b = a then 1 else 0)
    (x : Fin n → K) (hx : ∀ s ∈ cSub K Q, chevalleyBracket p n sc K x s = 0) : x ∈ cSub K Q := by
  intro a ha
  have key : ∀ L : List (Fin n × Fin n × ℕ), (∀ t ∈ L, ¬ Q t.1) →
      ∑ b, x b * algebraMap (ZMod p) K
        ((L.map (fun t => (t.2.2 : ZMod p) * sc b t.1 t.2.1)).sum) = 0 := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons t L ih =>
      intro hL
      have e := congrFun (hx (eB K t.1) (eB_mem K Q t.1 (hL t (by simp)))) t.2.1
      rw [br_eB_right] at e
      have ih' := ih (fun s hs => hL s (by simp [hs]))
      simp only [List.map_cons, List.sum_cons, map_add, map_mul, mul_add, Finset.sum_add_distrib]
      rw [ih', add_zero]
      have h3 : ∑ b, x b * (algebraMap (ZMod p) K (t.2.2 : ZMod p)
            * algebraMap (ZMod p) K (sc b t.1 t.2.1))
          = algebraMap (ZMod p) K (t.2.2 : ZMod p)
            * ∑ b, x b * algebraMap (ZMod p) K (sc b t.1 t.2.1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [h3, e]
      simp
  have h := key (cen a) (h1 a ha)
  simp only [h2 a ha] at h
  rw [Finset.sum_eq_single a] at h
  · simpa using h
  · intro b _ hb; simp [hb]
  · simp

theorem ideals_of (Q : Fin n → Prop) (f : (Fin n → K) → (Fin n → K))
    (fadd : ∀ x y, f (x + y) = f x + f y) (fsmul : ∀ (c : K) x, f (c • x) = c • f x)
    (fbr : ∀ x y, f (chevalleyBracket p n sc K x y) = chevalleyBracket p n sc K (f x) (f y))
    (fker : {x | f x = 0} = cSub K Q) (frange : Set.range f = cSub K Q)
    (hanti : ∀ x y, chevalleyBracket p n sc K x y = - chevalleyBracket p n sc K y x)
    (hI : IsLieIdeal K (chevalleyBracket p n sc K) (cSub K Q))
    (hS : ∀ J, IsSubIdeal K (chevalleyBracket p n sc K) (cSub K Q) J → J = {0} ∨ J = cSub K Q)
    (hC : ∀ x, (∀ s ∈ cSub K Q, chevalleyBracket p n sc K x s = 0) → x ∈ cSub K Q)
    (J : Set (Fin n → K)) (hJ : IsLieIdeal K (chevalleyBracket p n sc K) J) :
    J = {0} ∨ J = cSub K Q ∨ J = Set.univ := by
  unfold IsLieIdeal IsSubIdeal at hJ hI
  obtain ⟨-, hJ0, hJa, hJs, hJb⟩ := hJ
  obtain ⟨-, hI0, hIa, hIs, hIb⟩ := hI
  have hJ' : IsSubIdeal K (chevalleyBracket p n sc K) (cSub K Q) (J ∩ cSub K Q) := by
    unfold IsSubIdeal
    exact ⟨Set.inter_subset_right, ⟨hJ0, hI0⟩,
      fun x hx y hy => ⟨hJa x hx.1 y hy.1, hIa x hx.2 y hy.2⟩,
      fun c x hx => ⟨hJs c x hx.1, hIs c x hx.2⟩,
      fun x _ y hy => ⟨hJb x (Set.mem_univ x) y hy.1, hIb x (Set.mem_univ x) y hy.2⟩⟩
  by_cases hsub : J ⊆ cSub K Q
  · have h0 : J ∩ cSub K Q = J := Set.inter_eq_left.mpr hsub
    rcases hS _ hJ' with h | h
    · left; rw [← h0]; exact h
    · right; left; rw [← h0]; exact h
  · right; right
    obtain ⟨x0, hx0J, hx0⟩ := Set.not_subset.mp hsub
    have f0 : f 0 = 0 := by
      have h := fadd 0 0
      simpa using h
    have hD : IsSubIdeal K (chevalleyBracket p n sc K) (cSub K Q) (f '' J) := by
      unfold IsSubIdeal
      refine ⟨?_, ⟨0, hJ0, f0⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨y, -, rfl⟩
        rw [← frange]; exact Set.mem_range_self y
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a + b, hJa a ha b hb, fadd a b⟩
      · rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, hJs c a ha, fsmul c a⟩
      · rintro s hs _ ⟨j, hj, rfl⟩
        rw [← frange] at hs
        obtain ⟨g, rfl⟩ := hs
        exact ⟨chevalleyBracket p n sc K g j, hJb g (Set.mem_univ g) j hj, fbr g j⟩
    have hfx0 : f x0 ≠ 0 := fun h => hx0 (by rw [← fker]; exact h)
    have hDeq : f '' J = cSub K Q := by
      rcases hS _ hD with h | h
      · exfalso
        apply hfx0
        have hm : f x0 ∈ f '' J := ⟨x0, hx0J, rfl⟩
        rw [h] at hm
        exact hm
      · exact h
    rcases hS _ hJ' with h | h
    · exfalso
      apply hx0
      apply hC
      intro s hs
      have m : chevalleyBracket p n sc K x0 s ∈ J ∩ cSub K Q := by
        refine ⟨?_, hIb x0 (Set.mem_univ x0) s hs⟩
        rw [hanti x0 s]
        have h5 := hJs (-1) _ (hJb s (Set.mem_univ s) x0 hx0J)
        rwa [neg_one_smul] at h5
      rw [h] at m
      exact m
    · have hIJ : cSub K Q ⊆ J := by
        rw [← h]; exact Set.inter_subset_left
      ext g
      simp only [Set.mem_univ, iff_true]
      have hm : f g ∈ f '' J := by
        rw [hDeq, ← frange]; exact Set.mem_range_self g
      obtain ⟨j, hj, hfj⟩ := hm
      have hk : g - j ∈ cSub K Q := by
        rw [← fker]
        show f (g - j) = 0
        have h6 := fadd (g - j) j
        rw [sub_add_cancel, ← hfj] at h6
        simpa using h6
      have h7 := hJa _ (hIJ hk) _ hj
      rwa [sub_add_cancel] at h7

theorem aut_of (Q : Fin n → Prop)
    (hcls : ∀ J, IsLieIdeal K (chevalleyBracket p n sc K) J →
      J = {0} ∨ J = cSub K Q ∨ J = Set.univ)
    (hI : IsLieIdeal K (chevalleyBracket p n sc K) (cSub K Q))
    (i0 j0 : Fin n) (hi0 : ¬ Q i0) (hj0 : Q j0)
    (φ : (Fin n → K) → (Fin n → K)) (hφ : IsLieAut K (chevalleyBracket p n sc K) φ)
    (x : Fin n → K) : x ∈ cSub K Q ↔ φ x ∈ cSub K Q := by
  unfold IsLieAut IsLieEndo at hφ
  obtain ⟨⟨padd, psmul, pbr⟩, pinj, psurj⟩ := hφ
  have p0 : φ 0 = 0 := by
    have h := padd 0 0
    simpa using h
  have hIm : IsLieIdeal K (chevalleyBracket p n sc K) (φ '' cSub K Q) := by
    unfold IsLieIdeal IsSubIdeal at hI ⊢
    obtain ⟨-, hI0, hIa, hIs, hIb⟩ := hI
    refine ⟨Set.subset_univ _, ⟨0, hI0, p0⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, hIa a ha b hb, padd a b⟩
    · rintro c _ ⟨a, ha, rfl⟩
      exact ⟨c • a, hIs c a ha, psmul c a⟩
    · rintro g - _ ⟨s, hs, rfl⟩
      obtain ⟨g', rfl⟩ := psurj g
      exact ⟨chevalleyBracket p n sc K g' s, hIb g' (Set.mem_univ g') s hs, pbr g' s⟩
  have hEq : φ '' cSub K Q = cSub K Q := by
    rcases hcls _ hIm with h | h | h
    · exfalso
      have m : φ (eB K i0) ∈ φ '' cSub K Q := ⟨_, eB_mem K Q i0 hi0, rfl⟩
      rw [h] at m
      have h8 := pinj (m.trans p0.symm)
      have h9 := congrFun h8 i0
      simp [eB] at h9
    · exact h
    · exfalso
      have m : φ (eB K j0) ∈ φ '' cSub K Q := by rw [h]; exact Set.mem_univ _
      obtain ⟨s, hs, hse⟩ := m
      have h8 := pinj hse
      rw [h8] at hs
      have h9 := hs j0 hj0
      simp [eB] at h9
  constructor
  · intro hx; rw [← hEq]; exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← hEq] at hx
    obtain ⟨s, hs, hse⟩ := hx
    rw [← pinj hse]; exact hs

theorem nil_of (Q : Fin n → Prop)
    (hn : ∀ i j k l, ¬ Q i → ¬ Q j → ¬ Q k → ∑ m, sc j k m * sc i m l = 0)
    (x : Fin n → K) (hx : x ∈ cSub K Q) (y : Fin n → K) (hy : y ∈ cSub K Q)
    (z : Fin n → K) (hz : z ∈ cSub K Q) :
    chevalleyBracket p n sc K x (chevalleyBracket p n sc K y z) = 0 := by
  funext l
  rw [br3]
  simp only [Pi.zero_apply]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  apply Finset.sum_eq_zero; intro k _
  by_cases hi : Q i
  · rw [hx i hi]; simp
  by_cases hj : Q j
  · rw [hy j hj]; simp
  by_cases hk : Q k
  · rw [hz k hk]; simp
  rw [hn i j k l hi hj hk]; simp

theorem nonab_of (Q : Fin n → Prop) (i j k : Fin n) (hi : ¬ Q i) (hj : ¬ Q j)
    (h : sc i j k = 1) :
    ∃ x ∈ cSub K Q, ∃ y ∈ cSub K Q, chevalleyBracket p n sc K x y ≠ 0 := by
  refine ⟨eB K i, eB_mem K Q i hi, eB K j, eB_mem K Q j hj, fun h0 => ?_⟩
  have h1 := congrFun h0 k
  rw [br_eB_left, Finset.sum_eq_single j] at h1
  · simp [eB, h] at h1
  · intro b _ hb; simp [eB, hb]
  · simp

section DS
variable (Q : Fin n → Prop) (f : (Fin n → K) → (Fin n → K)) (d : Fin n → ZMod p)
  (pi sg : Fin n → Fin n)
  (hf : ∀ x l, f x l = algebraMap (ZMod p) K (d l) * x (pi l))
include hf

theorem ds_add (x y : Fin n → K) : f (x + y) = f x + f y := by
  funext l; simp only [hf, Pi.add_apply, mul_add]

theorem ds_smul (c : K) (x : Fin n → K) : f (c • x) = c • f x := by
  funext l; simp only [hf, Pi.smul_apply, smul_eq_mul]; ring

theorem ds_sq (c1 : ∀ l, Q l → d l = 0) (c2 : ∀ l, d l ≠ 0 → Q (pi l)) (x : Fin n → K) :
    f (f x) = 0 := by
  funext l
  rw [hf, hf]
  by_cases h : d l = 0
  · simp [h]
  · rw [c1 _ (c2 l h)]; simp

theorem ds_ker [Fact p.Prime] (c2 : ∀ l, d l ≠ 0 → Q (pi l))
    (c3 : ∀ j, Q j → pi (sg j) = j ∧ d (sg j) ≠ 0) : {x | f x = 0} = cSub K Q := by
  ext x
  constructor
  · intro hx j hj
    have h := congrFun hx (sg j)
    rw [hf, (c3 j hj).1] at h
    simp only [Pi.zero_apply] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd ((map_eq_zero _).mp h) (c3 j hj).2
    · exact h
  · intro hx
    funext l
    rw [hf]
    by_cases h : d l = 0
    · simp [h]
    · rw [hx _ (c2 l h)]; simp

theorem ds_range [Fact p.Prime] (c1 : ∀ l, Q l → d l = 0)
    (c4 : ∀ l, ¬ Q l → d l ≠ 0 ∧ sg (pi l) = l) : Set.range f = cSub K Q := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ l hl
    rw [hf, c1 l hl]; simp
  · intro hy
    refine ⟨fun j => (algebraMap (ZMod p) K (d (sg j)))⁻¹ * y (sg j), ?_⟩
    funext l
    simp only [hf]
    by_cases hl : Q l
    · rw [c1 l hl, hy l hl]; simp
    · obtain ⟨h1, h3⟩ := c4 l hl
      rw [h3, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact (map_ne_zero _).mpr h1

theorem ds_fix (c1 : ∀ l, Q l → d l = 0) (c2 : ∀ l, d l ≠ 0 → Q (pi l)) (θ : K ≃+* K)
    (x : Fin n → K) (h : f (fun i => θ (x i)) = x) : x = 0 := by
  have hx : x ∈ cSub K Q := by
    intro l hl
    rw [← h, hf, c1 l hl]; simp
  rw [← h]
  funext l
  rw [hf]
  by_cases hd : d l = 0
  · simp [hd]
  · simp only [Pi.zero_apply]
    rw [hx _ (c2 l hd)]; simp

theorem ds_reidx (D' : Fin n → ZMod p)
    (cz : ∀ i a, (if i = pi a then d a else 0) = (if a = sg i then D' i else 0))
    (x : Fin n → K) (h : Fin n → K) :
    ∑ a, algebraMap (ZMod p) K (d a) * x (pi a) * h a
      = ∑ i, x i * algebraMap (ZMod p) K (D' i) * h (sg i) := by
  have e1 : ∀ a, algebraMap (ZMod p) K (d a) * x (pi a) * h a
      = ∑ i, (if i = pi a then x i * algebraMap (ZMod p) K (d a) * h a else 0) := by
    intro a
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : ∀ a, (if i = pi a then x i * algebraMap (ZMod p) K (d a) * h a else 0)
      = (if a = sg i then x i * algebraMap (ZMod p) K (D' i) * h a else 0) := by
    intro a
    have hz := cz i a
    by_cases h1 : i = pi a <;> by_cases h2 : a = sg i
    · rw [if_pos h1, if_pos h2] at hz
      rw [if_pos h1, if_pos h2, hz]
    · rw [if_pos h1, if_neg h2] at hz
      rw [if_pos h1, if_neg h2, hz]; simp
    · rw [if_neg h1, if_pos h2] at hz
      rw [if_neg h1, if_pos h2, ← hz]; simp
    · rw [if_neg h1, if_neg h2]
  simp only [e2]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

theorem ds_br (D' : Fin n → ZMod p)
    (cz : ∀ i a, (if i = pi a then d a else 0) = (if a = sg i then D' i else 0))
    (c5 : ∀ i j l, d l * sc i j (pi l) = D' i * D' j * sc (sg i) (sg j) l)
    (x y : Fin n → K) :
    f (chevalleyBracket p n sc K x y) = chevalleyBracket p n sc K (f x) (f y) := by
  funext l
  calc f (chevalleyBracket p n sc K x y) l
      = algebraMap (ZMod p) K (d l)
          * ∑ i, ∑ j, x i * y j * algebraMap (ZMod p) K (sc i j (pi l)) := by
        rw [hf]; rfl
    _ = ∑ i, ∑ j, x i * y j * (algebraMap (ZMod p) K (D' i) * algebraMap (ZMod p) K (D' j)
          * algebraMap (ZMod p) K (sc (sg i) (sg j) l)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h5 := congrArg (algebraMap (ZMod p) K) (c5 i j l)
        simp only [map_mul] at h5
        linear_combination (x i * y j) * h5
    _ = ∑ i, x i * algebraMap (ZMod p) K (D' i)
          * ∑ j, y j * algebraMap (ZMod p) K (D' j) * algebraMap (ZMod p) K (sc (sg i) (sg j) l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, x i * algebraMap (ZMod p) K (D' i)
          * ∑ b, algebraMap (ZMod p) K (d b) * y (pi b) * algebraMap (ZMod p) K (sc (sg i) b l) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ds_reidx K f d pi sg hf D' cz y (fun b => algebraMap (ZMod p) K (sc (sg i) b l))]
    _ = ∑ a, algebraMap (ZMod p) K (d a) * x (pi a)
          * ∑ b, algebraMap (ZMod p) K (d b) * y (pi b) * algebraMap (ZMod p) K (sc a b l) :=
        (ds_reidx K f d pi sg hf D' cz x
          (fun a => ∑ b, algebraMap (ZMod p) K (d b) * y (pi b) * algebraMap (ZMod p) K (sc a b l))).symm
    _ = chevalleyBracket p n sc K (f x) (f y) l := by
        rw [br_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hf, hf]; ring

end DS
end KK
def rawB : List (List (List (ℕ × ℕ))) := [
  [[], [(9, 1)], [], [], [], [(2, 1)], [], [(3, 1)], [(0, 1)], []],
  [[(9, 1)], [], [], [], [(3, 1)], [], [(2, 1)], [], [(1, 1)], []],
  [[], [], [], [(9, 1)], [(0, 1)], [], [], [(1, 1)], [(2, 1)], []],
  [[], [], [(9, 1)], [], [], [(1, 1)], [(0, 1)], [], [(3, 1)], []],
  [[], [(3, 1)], [(0, 1)], [], [], [(8, 1)], [], [], [], []],
  [[(2, 1)], [], [], [(1, 1)], [(8, 1)], [], [], [], [], []],
  [[], [(2, 1)], [], [(0, 1)], [], [], [], [(8, 1), (9, 1)], [], []],
  [[(3, 1)], [], [(1, 1)], [], [], [], [(8, 1), (9, 1)], [], [], []],
  [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [], []]]

def rowB : Fin 10 → Fin 10 → List (Fin 10 × ℕ) := mkRow 10 rawB

theorem hscB : b2SC = fun i j k => ev 2 (rowB i j) k := by
  funext i j k
  revert i j k
  decide +kernel

abbrev QB : Fin 10 → Prop := fun i => 4 ≤ i.1 ∧ i.1 < 9

def dB : Fin 10 → ZMod 2 := fun l => ((([1, 1, 1, 1, 0, 0, 0, 0, 0, 1] : List ℕ).getD l.1 0 : ℕ) : ZMod 2)

def DB : Fin 10 → ZMod 2 := fun l => ((([0, 0, 0, 0, 1, 1, 1, 1, 1, 0] : List ℕ).getD l.1 0 : ℕ) : ZMod 2)

def piB : Fin 10 → Fin 10 := fun l => toFin 10 (by decide) (([6, 7, 4, 5, 0, 0, 0, 0, 0, 8] : List ℕ).getD l.1 0)

def sgB : Fin 10 → Fin 10 := fun l => toFin 10 (by decide) (([0, 0, 0, 0, 2, 3, 0, 1, 9, 0] : List ℕ).getD l.1 0)

theorem cA1B : ∀ i k : Fin 10, ev 2 (rowB i i) k = 0 := by
  decide +kernel

theorem cA2B : ∀ i j : Fin 10, ∀ e ∈ rowB i j ++ rowB j i, ev 2 (rowB i j ++ rowB j i) e.1 = 0 := by
  decide +kernel

theorem cJB : ∀ i j k : Fin 10, ∀ e ∈ jacL rowB i j k, ev 2 (jacL rowB i j k) e.1 = 0 := by
  decide +kernel

theorem cIDB : ∀ i j : Fin 10, ¬ QB j → ∀ e ∈ rowB i j, ¬ QB e.1 := by
  decide +kernel

theorem c1B : ∀ l : Fin 10, QB l → dB l = 0 := by
  decide +kernel

theorem c2B : ∀ l : Fin 10, dB l ≠ 0 → QB (piB l) := by
  decide +kernel

theorem c3B : ∀ j : Fin 10, QB j → piB (sgB j) = j ∧ dB (sgB j) ≠ 0 := by
  decide +kernel

theorem c4B : ∀ l : Fin 10, ¬ QB l → dB l ≠ 0 ∧ sgB (piB l) = l := by
  decide +kernel

theorem czB : ∀ i a : Fin 10, (if i = piB a then dB a else 0) = (if a = sgB i then DB i else 0) := by
  decide +kernel

theorem c5B : ∀ i j l : Fin 10, dB l * ev 2 (rowB i j) (piB l) = DB i * DB j * ev 2 (rowB (sgB i) (sgB j)) l := by
  decide +kernel

theorem cNAB : ¬ QB 0 ∧ ¬ QB 1 ∧ ev 2 (rowB 0 1) 9 = 1 := by
  decide +kernel

theorem cNilB : ∀ i j k l : Fin 10, ¬ QB i → ¬ QB j → ¬ QB k → ∑ m, ev 2 (rowB j k) m * ev 2 (rowB i m) l = 0 := by
  decide +kernel

def rawG : List (List (List (ℕ × ℕ))) := [
  [[], [(2, 2)], [], [(12, 1)], [], [(4, 1)], [(1, 1)], [], [], [], [(5, 2)], [], [(0, 1)], [(0, 1)]],
  [[(2, 1)], [], [], [], [(12, 1)], [(3, 2)], [], [], [], [(0, 1)], [], [(5, 1)], [(1, 1)], [(1, 2)]],
  [[], [], [], [(1, 1)], [(0, 2)], [(12, 2)], [], [], [], [], [(3, 1)], [(4, 2)], [(2, 2)], []],
  [[(12, 2)], [], [(1, 2)], [], [(5, 1)], [], [], [(2, 1)], [], [(4, 2)], [], [], [(3, 2)], [(3, 2)]],
  [[], [(12, 2)], [(0, 1)], [(5, 2)], [], [], [(3, 2)], [], [(2, 2)], [], [], [], [(4, 2)], [(4, 1)]],
  [[(4, 2)], [(3, 1)], [(12, 1)], [], [], [], [], [(0, 2)], [(1, 1)], [], [], [], [(5, 1)], []],
  [[(1, 2)], [], [], [], [(3, 1)], [], [], [(8, 1)], [], [(13, 1)], [], [(10, 2)], [], [(6, 1)]],
  [[], [], [], [(2, 2)], [], [(0, 1)], [(8, 2)], [], [], [], [(12, 1), (13, 1)], [(9, 1)], [], [(7, 1)]],
  [[], [], [], [], [(2, 1)], [(1, 2)], [], [], [], [(7, 2)], [(6, 1)], [(12, 1), (13, 2)], [], [(8, 2)]],
  [[], [(0, 2)], [], [(4, 1)], [], [], [(13, 2)], [], [(7, 1)], [], [(11, 2)], [], [], [(9, 2)]],
  [[(5, 1)], [], [(3, 2)], [], [], [], [], [(12, 2), (13, 2)], [(6, 2)], [(11, 1)], [], [], [], [(10, 2)]],
  [[], [(5, 2)], [(4, 1)], [], [], [], [(10, 1)], [(9, 2)], [(12, 2), (13, 1)], [], [], [], [], [(11, 1)]],
  [[(0, 2)], [(1, 2)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 2)], [], [], [], [], [], [], [], []],
  [[(0, 2)], [(1, 1)], [], [(3, 1)], [(4, 2)], [], [(6, 2)], [(7, 2)], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 2)], [], []]]

def rowG : Fin 14 → Fin 14 → List (Fin 14 × ℕ) := mkRow 14 rawG

theorem hscG : g2SC = fun i j k => ev 3 (rowG i j) k := by
  funext i j k
  revert i j k
  decide +kernel

abbrev QG : Fin 14 → Prop := fun i => 6 ≤ i.1 ∧ i.1 ≠ 12

def dG : Fin 14 → ZMod 3 := fun l => ((([1, 1, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1, 0] : List ℕ).getD l.1 0 : ℕ) : ZMod 3)

def DG : Fin 14 → ZMod 3 := fun l => ((([0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2, 0, 1] : List ℕ).getD l.1 0 : ℕ) : ZMod 3)

def piG : Fin 14 → Fin 14 := fun l => toFin 14 (by decide) (([6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 0, 13, 0] : List ℕ).getD l.1 0)

def sgG : Fin 14 → Fin 14 := fun l => toFin 14 (by decide) (([0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0, 12] : List ℕ).getD l.1 0)

theorem cA1G : ∀ i k : Fin 14, ev 3 (rowG i i) k = 0 := by
  decide +kernel

theorem cA2G : ∀ i j : Fin 14, ∀ e ∈ rowG i j ++ rowG j i, ev 3 (rowG i j ++ rowG j i) e.1 = 0 := by
  decide +kernel

theorem cJG : ∀ i j k : Fin 14, ∀ e ∈ jacL rowG i j k, ev 3 (jacL rowG i j k) e.1 = 0 := by
  decide +kernel

theorem cIDG : ∀ i j : Fin 14, ¬ QG j → ∀ e ∈ rowG i j, ¬ QG e.1 := by
  decide +kernel

theorem c1G : ∀ l : Fin 14, QG l → dG l = 0 := by
  decide +kernel

theorem c2G : ∀ l : Fin 14, dG l ≠ 0 → QG (piG l) := by
  decide +kernel

theorem c3G : ∀ j : Fin 14, QG j → piG (sgG j) = j ∧ dG (sgG j) ≠ 0 := by
  decide +kernel

theorem c4G : ∀ l : Fin 14, ¬ QG l → dG l ≠ 0 ∧ sgG (piG l) = l := by
  decide +kernel

theorem czG : ∀ i a : Fin 14, (if i = piG a then dG a else 0) = (if a = sgG i then DG i else 0) := by
  decide +kernel

theorem c5G : ∀ i j l : Fin 14, dG l * ev 3 (rowG i j) (piG l) = DG i * DG j * ev 3 (rowG (sgG i) (sgG j)) l := by
  decide +kernel

theorem cNAG : ¬ QG 0 ∧ ¬ QG 3 ∧ ev 3 (rowG 0 3) 12 = 1 := by
  decide +kernel

def isoG : Fin 14 → List (Fin 14) := fun a => ((([[0, 0, 3, 3], [0, 1, 4, 4], [0, 1, 0, 5, 5], [0, 0], [12, 4, 0, 1, 1], [4, 2, 2], [], [], [], [], [], [], [0, 0, 3, 3, 0], []] : List (List ℕ)).getD a.1 []).map (toFin 14 (by decide)))

def genG : Fin 14 → List (Fin 14) := fun a => ((([[], [12, 3, 1], [1], [3, 3], [4, 3], [5, 5, 1], [], [], [], [], [], [], [5, 1], []] : List (List ℕ)).getD a.1 []).map (toFin 14 (by decide)))

def cenG : Fin 14 → List (Fin 14 × Fin 14 × ℕ) := fun a => ((([[], [], [], [], [], [], [(4, 3, 1)], [(5, 0, 1)], [(4, 2, 1)], [(3, 4, 1)], [(0, 5, 1)], [(2, 4, 1)], [], [(0, 0, 1), (1, 1, 2)]] : List (List (ℕ × ℕ × ℕ))).getD a.1 []).map (fun t => (toFin 14 (by decide) t.1, toFin 14 (by decide) t.2.1, t.2.2)))

theorem w1G : ∀ a : Fin 14, ¬ QG a → ∀ i ∈ isoG a, ¬ QG i := by
  decide +kernel

theorem w1'G : ∀ a : Fin 14, ¬ QG a → ∀ i ∈ genG a, ¬ QG i := by
  decide +kernel

theorem w2G : ∀ a b : Fin 14, ¬ QG a → ¬ QG b → ∀ l, ev 3 (wS rowG (isoG a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  decide +kernel

theorem w3G : ∀ k : Fin 14, ¬ QG k → ∀ l, ev 3 (wS rowG (genG k) [(0, 1)]) l = if l = k then 1 else 0 := by
  decide +kernel

theorem ce1G : ∀ a : Fin 14, QG a → ∀ t ∈ cenG a, ¬ QG t.1 := by
  decide +kernel

theorem ce2G : ∀ a : Fin 14, QG a → ∀ b, ((cenG a).map (fun t => (t.2.2 : ZMod 3) * ev 3 (rowG b t.1) t.2.1)).sum = if b = a then 1 else 0 := by
  decide +kernel

theorem cQG : ¬ QG 0 ∧ QG 6 := by
  decide +kernel

def rawF : List (List (List (ℕ × ℕ))) := [
  [[], [(50, 1)], [], [], [], [], [], [], [], [(8, 1)], [], [(10, 1)], [], [(12, 1)], [], [(14, 1)], [], [(16, 1)], [], [(18, 1)], [], [(20, 1)], [], [(22, 1)], [], [(2, 1)], [], [(3, 1)], [], [(4, 1)], [], [(5, 1)], [], [(6, 1)], [], [(7, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 1)]],
  [[(50, 1)], [], [], [], [], [], [], [], [(9, 1)], [], [(11, 1)], [], [(13, 1)], [], [(15, 1)], [], [(17, 1)], [], [(19, 1)], [], [(21, 1)], [], [(23, 1)], [], [(2, 1)], [], [(3, 1)], [], [(4, 1)], [], [(5, 1)], [], [(6, 1)], [], [(7, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(1, 1)]],
  [[], [], [], [(50, 1)], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [], [], [(12, 1)], [(13, 1)], [], [], [(16, 1)], [(17, 1)], [], [], [(20, 1)], [(21, 1)], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [(5, 1)], [], [(6, 1)], [], [(7, 1)], [], [], [], [], [(2, 1)], [], [], [(2, 1)]],
  [[], [], [(50, 1)], [], [], [], [], [], [(10, 1)], [(11, 1)], [], [], [(14, 1)], [(15, 1)], [], [], [(18, 1)], [(19, 1)], [], [], [(22, 1)], [(23, 1)], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [(5, 1)], [], [(6, 1)], [], [(7, 1)], [], [], [], [], [], [(3, 1)], [], [], [(3, 1)]],
  [[], [], [], [], [], [(50, 1)], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [], [], [], [], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(2, 1)], [(3, 1)], [], [], [], [], [], [(6, 1)], [], [(7, 1)], [(4, 1)], [(4, 1)], [], [(4, 1)]],
  [[], [], [], [], [(50, 1)], [], [], [], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [], [], [], [], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(2, 1)], [(3, 1)], [], [], [], [], [], [], [(6, 1)], [], [(7, 1)], [], [(5, 1)], [(5, 1)], [], [(5, 1)]],
  [[], [], [], [], [], [], [], [(50, 1)], [], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [], [], [], [], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(2, 1)], [(3, 1)], [], [], [(4, 1)], [(5, 1)], [], [(6, 1)], [], [(6, 1)]],
  [[], [], [], [], [], [], [(50, 1)], [], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(2, 1)], [(3, 1)], [], [], [(4, 1)], [(5, 1)], [], [], [], [(7, 1)], [], [(7, 1)]],
  [[], [(9, 1)], [], [(10, 1)], [], [(12, 1)], [], [(16, 1)], [], [], [], [], [], [], [], [(6, 1)], [], [], [], [(4, 1)], [], [(2, 1)], [(0, 1)], [(50, 1), (51, 1)], [], [], [], [(11, 1)], [], [], [], [(13, 1)], [], [], [], [(17, 1)], [], [], [], [(14, 1)], [], [], [], [(18, 1)], [], [], [], [(20, 1)], [], [], [(8, 1)], [(8, 1)]],
  [[(8, 1)], [], [], [(11, 1)], [], [(13, 1)], [], [(17, 1)], [], [], [], [], [], [], [(6, 1)], [], [], [], [(4, 1)], [], [(2, 1)], [], [(51, 1)], [(1, 1)], [], [], [(10, 1)], [], [], [], [(12, 1)], [], [], [], [(16, 1)], [], [], [], [], [(15, 1)], [], [], [], [(19, 1)], [], [], [], [(21, 1)], [], [], [(9, 1)], []],
  [[], [(11, 1)], [(8, 1)], [], [], [(14, 1)], [], [(18, 1)], [], [], [], [], [], [(6, 1)], [], [], [], [(4, 1)], [], [], [(0, 1)], [(51, 1)], [], [(3, 1)], [], [(9, 1)], [], [], [], [], [], [(15, 1)], [], [], [], [(19, 1)], [], [], [(12, 1)], [], [], [], [(16, 1)], [], [], [], [], [(22, 1)], [(10, 1)], [], [(10, 1)], []],
  [[(10, 1)], [], [(9, 1)], [], [], [(15, 1)], [], [(19, 1)], [], [], [], [], [(6, 1)], [], [], [], [(4, 1)], [], [], [], [(50, 1), (51, 1)], [(1, 1)], [(3, 1)], [], [(8, 1)], [], [], [], [], [], [(14, 1)], [], [], [], [(18, 1)], [], [], [], [(13, 1)], [], [], [], [(17, 1)], [], [], [], [], [(23, 1)], [(11, 1)], [], [(11, 1)], [(11, 1)]],
  [[], [(13, 1)], [], [(14, 1)], [(8, 1)], [], [], [(20, 1)], [], [], [], [(6, 1)], [], [], [], [], [], [(2, 1)], [(0, 1)], [(51, 1)], [], [], [], [(5, 1)], [], [], [], [(15, 1)], [], [(9, 1)], [], [], [], [], [], [(21, 1)], [], [(10, 1)], [], [], [], [], [], [(22, 1)], [], [], [(16, 1)], [], [(12, 1)], [(12, 1)], [(12, 1)], []],
  [[(12, 1)], [], [], [(15, 1)], [(9, 1)], [], [], [(21, 1)], [], [], [(6, 1)], [], [], [], [], [], [(2, 1)], [], [(50, 1), (51, 1)], [(1, 1)], [], [], [(5, 1)], [], [], [], [(14, 1)], [], [(8, 1)], [], [], [], [], [], [(20, 1)], [], [], [(11, 1)], [], [], [], [], [], [(23, 1)], [], [], [(17, 1)], [], [(13, 1)], [(13, 1)], [(13, 1)], [(13, 1)]],
  [[], [(15, 1)], [(12, 1)], [], [(10, 1)], [], [], [(22, 1)], [], [(6, 1)], [], [], [], [], [], [], [(0, 1)], [(50, 1), (51, 1)], [], [(3, 1)], [], [(5, 1)], [], [], [], [(13, 1)], [], [], [], [(11, 1)], [], [], [], [], [], [(23, 1)], [(8, 1)], [], [], [], [], [], [(20, 1)], [], [], [], [(18, 1)], [], [], [(14, 1)], [(14, 1)], [(14, 1)]],
  [[(14, 1)], [], [(13, 1)], [], [(11, 1)], [], [], [(23, 1)], [(6, 1)], [], [], [], [], [], [], [], [(51, 1)], [(1, 1)], [(3, 1)], [], [(5, 1)], [], [], [], [(12, 1)], [], [], [], [(10, 1)], [], [], [], [], [], [(22, 1)], [], [(9, 1)], [], [], [], [], [], [(21, 1)], [], [], [], [(19, 1)], [], [], [(15, 1)], [(15, 1)], []],
  [[], [(17, 1)], [], [(18, 1)], [], [(20, 1)], [(8, 1)], [], [], [], [], [(4, 1)], [], [(2, 1)], [(0, 1)], [(51, 1)], [], [], [], [], [], [], [], [(7, 1)], [], [], [], [(19, 1)], [], [], [], [(21, 1)], [], [(9, 1)], [], [], [], [], [], [(22, 1)], [], [(10, 1)], [], [], [], [(12, 1)], [], [], [], [(16, 1)], [(16, 1)], []],
  [[(16, 1)], [], [], [(19, 1)], [], [(21, 1)], [(9, 1)], [], [], [], [(4, 1)], [], [(2, 1)], [], [(50, 1), (51, 1)], [(1, 1)], [], [], [], [], [], [], [(7, 1)], [], [], [], [(18, 1)], [], [], [], [(20, 1)], [], [(8, 1)], [], [], [], [], [], [], [(23, 1)], [], [(11, 1)], [], [], [], [(13, 1)], [], [], [], [(17, 1)], [(17, 1)], [(17, 1)]],
  [[], [(19, 1)], [(16, 1)], [], [], [(22, 1)], [(10, 1)], [], [], [(4, 1)], [], [], [(0, 1)], [(50, 1), (51, 1)], [], [(3, 1)], [], [], [], [], [], [(7, 1)], [], [], [], [(17, 1)], [], [], [], [], [], [(23, 1)], [], [(11, 1)], [], [], [], [], [(20, 1)], [], [(8, 1)], [], [], [], [], [(14, 1)], [], [], [(18, 1)], [(18, 1)], [(18, 1)], [(18, 1)]],
  [[(18, 1)], [], [(17, 1)], [], [], [(23, 1)], [(11, 1)], [], [(4, 1)], [], [], [], [(51, 1)], [(1, 1)], [(3, 1)], [], [], [], [], [], [(7, 1)], [], [], [], [(16, 1)], [], [], [], [], [], [(22, 1)], [], [(10, 1)], [], [], [], [], [], [(21, 1)], [], [(9, 1)], [], [], [], [], [(15, 1)], [], [], [(19, 1)], [(19, 1)], [(19, 1)], []],
  [[], [(21, 1)], [], [(22, 1)], [(16, 1)], [], [(12, 1)], [], [], [(2, 1)], [(0, 1)], [(50, 1), (51, 1)], [], [], [], [(5, 1)], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(23, 1)], [], [(17, 1)], [], [], [], [(13, 1)], [], [], [], [(18, 1)], [], [], [], [(14, 1)], [], [], [(8, 1)], [], [], [], [(20, 1)], [], [(20, 1)], [(20, 1)]],
  [[(20, 1)], [], [], [(23, 1)], [(17, 1)], [], [(13, 1)], [], [(2, 1)], [], [(51, 1)], [(1, 1)], [], [], [(5, 1)], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(22, 1)], [], [(16, 1)], [], [], [], [(12, 1)], [], [], [], [], [(19, 1)], [], [], [], [(15, 1)], [], [], [(9, 1)], [], [], [], [(21, 1)], [], [(21, 1)], []],
  [[], [(23, 1)], [(20, 1)], [], [(18, 1)], [], [(14, 1)], [], [(0, 1)], [(51, 1)], [], [(3, 1)], [], [(5, 1)], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(21, 1)], [], [], [], [(19, 1)], [], [], [], [(15, 1)], [], [], [(16, 1)], [], [], [], [(12, 1)], [], [], [], [(10, 1)], [], [], [], [], [], [(22, 1)], []],
  [[(22, 1)], [], [(21, 1)], [], [(19, 1)], [], [(15, 1)], [], [(50, 1), (51, 1)], [(1, 1)], [(3, 1)], [], [(5, 1)], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(20, 1)], [], [], [], [(18, 1)], [], [], [], [(14, 1)], [], [], [], [(17, 1)], [], [], [], [(13, 1)], [], [], [], [(11, 1)], [], [], [], [], [], [(23, 1)], [(23, 1)]],
  [[], [(2, 1)], [], [(0, 1)], [], [], [], [], [], [], [], [(8, 1)], [], [], [], [(12, 1)], [], [], [], [(16, 1)], [], [], [], [(20, 1)], [], [], [], [(49, 1), (51, 1)], [], [(36, 1)], [], [(38, 1)], [], [(40, 1)], [], [(42, 1)], [], [(28, 1)], [], [(30, 1)], [], [(32, 1)], [], [(34, 1)], [], [], [], [], [(24, 1)], [], [], []],
  [[(2, 1)], [], [], [(1, 1)], [], [], [], [], [], [], [(9, 1)], [], [], [], [(13, 1)], [], [], [], [(17, 1)], [], [], [], [(21, 1)], [], [], [], [(49, 1), (50, 1), (51, 1)], [], [(36, 1)], [], [(38, 1)], [], [(40, 1)], [], [(42, 1)], [], [], [(29, 1)], [], [(31, 1)], [], [(33, 1)], [], [(35, 1)], [], [], [], [], [(25, 1)], [], [], []],
  [[], [(3, 1)], [(0, 1)], [], [], [], [], [], [], [(10, 1)], [], [], [], [(14, 1)], [], [], [], [(18, 1)], [], [], [], [(22, 1)], [], [], [], [(49, 1), (50, 1), (51, 1)], [], [], [], [(37, 1)], [], [(39, 1)], [], [(41, 1)], [], [(43, 1)], [(28, 1)], [], [(30, 1)], [], [(32, 1)], [], [(34, 1)], [], [], [], [], [], [(26, 1)], [], [], []],
  [[(3, 1)], [], [(1, 1)], [], [], [], [], [], [(11, 1)], [], [], [], [(15, 1)], [], [], [], [(19, 1)], [], [], [], [(23, 1)], [], [], [], [(49, 1), (51, 1)], [], [], [], [(37, 1)], [], [(39, 1)], [], [(41, 1)], [], [(43, 1)], [], [(29, 1)], [], [(31, 1)], [], [(33, 1)], [], [(35, 1)], [], [], [], [], [], [(27, 1)], [], [], []],
  [[], [(4, 1)], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [(8, 1)], [], [(10, 1)], [], [], [], [], [], [(16, 1)], [], [(18, 1)], [], [(36, 1)], [], [(37, 1)], [], [], [], [(48, 1), (49, 1), (51, 1)], [], [(44, 1)], [], [(46, 1)], [], [], [(24, 1)], [(26, 1)], [], [], [], [], [], [(32, 1)], [], [(34, 1)], [(28, 1)], [(28, 1)], [], []],
  [[(4, 1)], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [(9, 1)], [], [(11, 1)], [], [], [], [], [], [(17, 1)], [], [(19, 1)], [], [(36, 1)], [], [(37, 1)], [], [], [], [(48, 1), (49, 1), (50, 1), (51, 1)], [], [(44, 1)], [], [(46, 1)], [], [], [], [(25, 1)], [(27, 1)], [], [], [], [], [], [(33, 1)], [], [(35, 1)], [(29, 1)], [(29, 1)], [], []],
  [[], [(5, 1)], [], [], [(0, 1)], [], [], [], [], [(12, 1)], [], [(14, 1)], [], [], [], [], [], [(20, 1)], [], [(22, 1)], [], [], [], [], [], [(38, 1)], [], [(39, 1)], [], [(48, 1), (49, 1), (50, 1), (51, 1)], [], [], [], [(45, 1)], [], [(47, 1)], [(24, 1)], [(26, 1)], [], [], [], [], [], [], [(32, 1)], [], [(34, 1)], [], [(30, 1)], [(30, 1)], [], []],
  [[(5, 1)], [], [], [], [(1, 1)], [], [], [], [(13, 1)], [], [(15, 1)], [], [], [], [], [], [(21, 1)], [], [(23, 1)], [], [], [], [], [], [(38, 1)], [], [(39, 1)], [], [(48, 1), (49, 1), (51, 1)], [], [], [], [(45, 1)], [], [(47, 1)], [], [(25, 1)], [(27, 1)], [], [], [], [], [], [], [(33, 1)], [], [(35, 1)], [], [(31, 1)], [(31, 1)], [], []],
  [[], [(6, 1)], [], [], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [], [], [(8, 1)], [], [(10, 1)], [], [(12, 1)], [], [(14, 1)], [], [(40, 1)], [], [(41, 1)], [], [(44, 1)], [], [(45, 1)], [], [], [], [(48, 1), (51, 1)], [], [], [], [], [], [], [(24, 1)], [(26, 1)], [], [], [(28, 1)], [(30, 1)], [], [(32, 1)], [], []],
  [[(6, 1)], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [], [(9, 1)], [], [(11, 1)], [], [(13, 1)], [], [(15, 1)], [], [(40, 1)], [], [(41, 1)], [], [(44, 1)], [], [(45, 1)], [], [], [], [(48, 1), (50, 1), (51, 1)], [], [], [], [], [], [], [], [(25, 1)], [(27, 1)], [], [], [(29, 1)], [(31, 1)], [], [(33, 1)], [], []],
  [[], [(7, 1)], [], [], [], [], [(0, 1)], [], [], [(16, 1)], [], [(18, 1)], [], [(20, 1)], [], [(22, 1)], [], [], [], [], [], [], [], [], [], [(42, 1)], [], [(43, 1)], [], [(46, 1)], [], [(47, 1)], [], [(48, 1), (50, 1), (51, 1)], [], [], [], [], [], [], [(24, 1)], [(26, 1)], [], [], [(28, 1)], [(30, 1)], [], [], [], [(34, 1)], [], []],
  [[(7, 1)], [], [], [], [], [], [(1, 1)], [], [(17, 1)], [], [(19, 1)], [], [(21, 1)], [], [(23, 1)], [], [], [], [], [], [], [], [], [], [(42, 1)], [], [(43, 1)], [], [(46, 1)], [], [(47, 1)], [], [(48, 1), (51, 1)], [], [], [], [], [], [], [], [(25, 1)], [(27, 1)], [], [], [(29, 1)], [(31, 1)], [], [], [], [(35, 1)], [], []],
  [[], [], [], [(4, 1)], [], [(2, 1)], [], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [], [], [], [], [], [], [(16, 1)], [(17, 1)], [], [], [(28, 1)], [(29, 1)], [], [], [(24, 1)], [(25, 1)], [], [], [], [], [], [], [], [(48, 1), (50, 1)], [], [(44, 1)], [], [(46, 1)], [], [(40, 1)], [], [(42, 1)], [], [(36, 1)], [], []],
  [[], [], [(4, 1)], [], [], [(3, 1)], [], [], [], [], [], [], [(10, 1)], [(11, 1)], [], [], [], [], [], [], [(18, 1)], [(19, 1)], [], [], [(28, 1)], [(29, 1)], [], [], [], [], [(26, 1)], [(27, 1)], [], [], [], [], [], [], [(48, 1)], [], [(44, 1)], [], [(46, 1)], [], [], [(41, 1)], [], [(43, 1)], [], [(37, 1)], [], []],
  [[], [], [], [(5, 1)], [(2, 1)], [], [], [], [], [], [(12, 1)], [(13, 1)], [], [], [], [], [], [], [(20, 1)], [(21, 1)], [], [], [], [], [], [], [(30, 1)], [(31, 1)], [(24, 1)], [(25, 1)], [], [], [], [], [], [], [], [(48, 1)], [], [], [], [(45, 1)], [], [(47, 1)], [(40, 1)], [], [(42, 1)], [], [], [(38, 1)], [], []],
  [[], [], [(5, 1)], [], [(3, 1)], [], [], [], [(14, 1)], [(15, 1)], [], [], [], [], [], [], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [(30, 1)], [(31, 1)], [], [], [(26, 1)], [(27, 1)], [], [], [], [], [], [], [(48, 1), (50, 1)], [], [], [], [(45, 1)], [], [(47, 1)], [], [(41, 1)], [], [(43, 1)], [], [], [(39, 1)], [], []],
  [[], [], [], [(6, 1)], [], [], [], [(2, 1)], [], [], [], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [], [], [(12, 1)], [(13, 1)], [], [], [(32, 1)], [(33, 1)], [], [], [], [], [], [], [(24, 1)], [(25, 1)], [], [(44, 1)], [], [(45, 1)], [], [], [], [(48, 1), (49, 1), (50, 1)], [], [], [(36, 1)], [(38, 1)], [(40, 1)], [(40, 1)], [], []],
  [[], [], [(6, 1)], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], [(10, 1)], [(11, 1)], [], [], [(14, 1)], [(15, 1)], [], [], [(32, 1)], [(33, 1)], [], [], [], [], [], [], [], [], [(26, 1)], [(27, 1)], [(44, 1)], [], [(45, 1)], [], [], [], [(48, 1), (49, 1)], [], [], [], [(37, 1)], [(39, 1)], [(41, 1)], [(41, 1)], [], []],
  [[], [], [], [(7, 1)], [], [], [(2, 1)], [], [], [], [(16, 1)], [(17, 1)], [], [], [(20, 1)], [(21, 1)], [], [], [], [], [], [], [], [], [], [], [(34, 1)], [(35, 1)], [], [], [], [], [(24, 1)], [(25, 1)], [], [], [], [(46, 1)], [], [(47, 1)], [], [(48, 1), (49, 1)], [], [], [(36, 1)], [(38, 1)], [], [], [(42, 1)], [(42, 1)], [], []],
  [[], [], [(7, 1)], [], [], [], [(3, 1)], [], [(18, 1)], [(19, 1)], [], [], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [], [], [], [], [(34, 1)], [(35, 1)], [], [], [], [], [], [], [(26, 1)], [(27, 1)], [], [], [(46, 1)], [], [(47, 1)], [], [(48, 1), (49, 1), (50, 1)], [], [], [], [(37, 1)], [(39, 1)], [], [], [(43, 1)], [(43, 1)], [], []],
  [[], [], [], [], [], [(6, 1)], [], [(4, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [], [], [], [], [], [], [(32, 1)], [(33, 1)], [], [], [(28, 1)], [(29, 1)], [], [], [(40, 1)], [(41, 1)], [], [], [(36, 1)], [(37, 1)], [], [], [], [(49, 1), (50, 1)], [(44, 1)], [], [], []],
  [[], [], [], [], [(6, 1)], [], [], [(5, 1)], [], [], [], [], [], [], [], [], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [], [], [], [], [], [], [], [], [(32, 1)], [(33, 1)], [], [], [], [], [(30, 1)], [(31, 1)], [(40, 1)], [(41, 1)], [], [], [], [], [(38, 1)], [(39, 1)], [], [], [(49, 1)], [], [(45, 1)], [], [], []],
  [[], [], [], [], [], [(7, 1)], [(4, 1)], [], [], [], [], [], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(34, 1)], [(35, 1)], [(28, 1)], [(29, 1)], [], [], [], [], [(42, 1)], [(43, 1)], [(36, 1)], [(37, 1)], [], [], [], [(49, 1)], [], [], [(46, 1)], [], [], []],
  [[], [], [], [], [(7, 1)], [], [(5, 1)], [], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(34, 1)], [(35, 1)], [], [], [(30, 1)], [(31, 1)], [], [], [(42, 1)], [(43, 1)], [], [], [(38, 1)], [(39, 1)], [], [], [(49, 1), (50, 1)], [], [], [], [(47, 1)], [], [], []],
  [[], [], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [], [], [], [], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [], [], [], [], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [], [], [(24, 1)], [(25, 1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [], [], [], [], [], [], [], [], [(40, 1)], [(41, 1)], [(42, 1)], [(43, 1)], [(44, 1)], [(45, 1)], [(46, 1)], [(47, 1)], [], [], [], []],
  [[], [], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [], [], [], [], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [], [], [], [], [], [], [], [], [(28, 1)], [(29, 1)], [(30, 1)], [(31, 1)], [(32, 1)], [(33, 1)], [(34, 1)], [(35, 1)], [(36, 1)], [(37, 1)], [(38, 1)], [(39, 1)], [(40, 1)], [(41, 1)], [(42, 1)], [(43, 1)], [], [], [], [], [], [], [], []],
  [[], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(12, 1)], [(13, 1)], [(14, 1)], [(15, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], [(22, 1)], [(23, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
  [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [], [], [(11, 1)], [], [(13, 1)], [(14, 1)], [], [], [(17, 1)], [(18, 1)], [], [(20, 1)], [], [], [(23, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

def rowF : Fin 52 → Fin 52 → List (Fin 52 × ℕ) := mkRow 52 rawF

theorem hscqF_0 : ∀ i : Fin 52, 0 ≤ i.1 → i.1 < 4 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_4 : ∀ i : Fin 52, 4 ≤ i.1 → i.1 < 8 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_8 : ∀ i : Fin 52, 8 ≤ i.1 → i.1 < 12 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_12 : ∀ i : Fin 52, 12 ≤ i.1 → i.1 < 16 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_16 : ∀ i : Fin 52, 16 ≤ i.1 → i.1 < 20 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_20 : ∀ i : Fin 52, 20 ≤ i.1 → i.1 < 24 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_24 : ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 28 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_28 : ∀ i : Fin 52, 28 ≤ i.1 → i.1 < 32 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_32 : ∀ i : Fin 52, 32 ≤ i.1 → i.1 < 36 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_36 : ∀ i : Fin 52, 36 ≤ i.1 → i.1 < 40 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_40 : ∀ i : Fin 52, 40 ≤ i.1 → i.1 < 44 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_44 : ∀ i : Fin 52, 44 ≤ i.1 → i.1 < 48 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF_48 : ∀ i : Fin 52, 48 ≤ i.1 → i.1 < 52 → ∀ j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  decide +kernel

theorem hscqF : ∀ i j k : Fin 52, f4SC i j k = ev 2 (rowF i j) k := by
  intro i
  have hv := i.2
  by_cases h0 : i.1 < 4
  · exact hscqF_0 i (by omega) h0
  by_cases h4 : i.1 < 8
  · exact hscqF_4 i (by omega) h4
  by_cases h8 : i.1 < 12
  · exact hscqF_8 i (by omega) h8
  by_cases h12 : i.1 < 16
  · exact hscqF_12 i (by omega) h12
  by_cases h16 : i.1 < 20
  · exact hscqF_16 i (by omega) h16
  by_cases h20 : i.1 < 24
  · exact hscqF_20 i (by omega) h20
  by_cases h24 : i.1 < 28
  · exact hscqF_24 i (by omega) h24
  by_cases h28 : i.1 < 32
  · exact hscqF_28 i (by omega) h28
  by_cases h32 : i.1 < 36
  · exact hscqF_32 i (by omega) h32
  by_cases h36 : i.1 < 40
  · exact hscqF_36 i (by omega) h36
  by_cases h40 : i.1 < 44
  · exact hscqF_40 i (by omega) h40
  by_cases h44 : i.1 < 48
  · exact hscqF_44 i (by omega) h44
  exact hscqF_48 i (by omega) (by omega)

theorem hscF : f4SC = fun i j k => ev 2 (rowF i j) k := by
  funext i j k
  exact hscqF i j k

abbrev QF : Fin 52 → Prop := fun i => 24 ≤ i.1 ∧ i.1 < 50

def dF : Fin 52 → ZMod 2 := fun l => ((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] : List ℕ).getD l.1 0 : ℕ) : ZMod 2)

def DF : Fin 52 → ZMod 2 := fun l => ((([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List ℕ).getD l.1 0 : ℕ) : ZMod 2)

def piF : Fin 52 → Fin 52 := fun l => toFin 52 (by decide) (([24, 27, 26, 25, 44, 47, 46, 45, 28, 37, 36, 29, 34, 43, 42, 35, 32, 41, 40, 33, 30, 39, 38, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 48] : List ℕ).getD l.1 0)

def sgF : Fin 52 → Fin 52 := fun l => toFin 52 (by decide) (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 8, 11, 20, 23, 16, 19, 12, 15, 10, 9, 22, 21, 18, 17, 14, 13, 4, 7, 6, 5, 51, 50, 0, 0] : List ℕ).getD l.1 0)

theorem cA1F : ∀ i k : Fin 52, ev 2 (rowF i i) k = 0 := by
  decide +kernel

theorem cA2F : ∀ i j : Fin 52, ∀ e ∈ rowF i j ++ rowF j i, ev 2 (rowF i j ++ rowF j i) e.1 = 0 := by
  decide +kernel

theorem cJF_0 : ∀ i : Fin 52, 0 ≤ i.1 → i.1 < 1 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_1 : ∀ i : Fin 52, 1 ≤ i.1 → i.1 < 2 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_2 : ∀ i : Fin 52, 2 ≤ i.1 → i.1 < 3 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_3 : ∀ i : Fin 52, 3 ≤ i.1 → i.1 < 4 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_4 : ∀ i : Fin 52, 4 ≤ i.1 → i.1 < 5 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_5 : ∀ i : Fin 52, 5 ≤ i.1 → i.1 < 6 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_6 : ∀ i : Fin 52, 6 ≤ i.1 → i.1 < 7 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_7 : ∀ i : Fin 52, 7 ≤ i.1 → i.1 < 8 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_8 : ∀ i : Fin 52, 8 ≤ i.1 → i.1 < 9 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_9 : ∀ i : Fin 52, 9 ≤ i.1 → i.1 < 10 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_10 : ∀ i : Fin 52, 10 ≤ i.1 → i.1 < 11 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_11 : ∀ i : Fin 52, 11 ≤ i.1 → i.1 < 12 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_12 : ∀ i : Fin 52, 12 ≤ i.1 → i.1 < 13 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_13 : ∀ i : Fin 52, 13 ≤ i.1 → i.1 < 14 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_14 : ∀ i : Fin 52, 14 ≤ i.1 → i.1 < 15 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_15 : ∀ i : Fin 52, 15 ≤ i.1 → i.1 < 16 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_16 : ∀ i : Fin 52, 16 ≤ i.1 → i.1 < 17 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_17 : ∀ i : Fin 52, 17 ≤ i.1 → i.1 < 18 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_18 : ∀ i : Fin 52, 18 ≤ i.1 → i.1 < 19 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_19 : ∀ i : Fin 52, 19 ≤ i.1 → i.1 < 20 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_20 : ∀ i : Fin 52, 20 ≤ i.1 → i.1 < 21 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_21 : ∀ i : Fin 52, 21 ≤ i.1 → i.1 < 22 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_22 : ∀ i : Fin 52, 22 ≤ i.1 → i.1 < 23 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_23 : ∀ i : Fin 52, 23 ≤ i.1 → i.1 < 24 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_24 : ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 25 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_25 : ∀ i : Fin 52, 25 ≤ i.1 → i.1 < 26 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_26 : ∀ i : Fin 52, 26 ≤ i.1 → i.1 < 27 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_27 : ∀ i : Fin 52, 27 ≤ i.1 → i.1 < 28 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_28 : ∀ i : Fin 52, 28 ≤ i.1 → i.1 < 29 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_29 : ∀ i : Fin 52, 29 ≤ i.1 → i.1 < 30 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_30 : ∀ i : Fin 52, 30 ≤ i.1 → i.1 < 31 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_31 : ∀ i : Fin 52, 31 ≤ i.1 → i.1 < 32 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_32 : ∀ i : Fin 52, 32 ≤ i.1 → i.1 < 33 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_33 : ∀ i : Fin 52, 33 ≤ i.1 → i.1 < 34 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_34 : ∀ i : Fin 52, 34 ≤ i.1 → i.1 < 35 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_35 : ∀ i : Fin 52, 35 ≤ i.1 → i.1 < 36 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_36 : ∀ i : Fin 52, 36 ≤ i.1 → i.1 < 37 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_37 : ∀ i : Fin 52, 37 ≤ i.1 → i.1 < 38 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_38 : ∀ i : Fin 52, 38 ≤ i.1 → i.1 < 39 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_39 : ∀ i : Fin 52, 39 ≤ i.1 → i.1 < 40 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_40 : ∀ i : Fin 52, 40 ≤ i.1 → i.1 < 41 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_41 : ∀ i : Fin 52, 41 ≤ i.1 → i.1 < 42 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_42 : ∀ i : Fin 52, 42 ≤ i.1 → i.1 < 43 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_43 : ∀ i : Fin 52, 43 ≤ i.1 → i.1 < 44 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_44 : ∀ i : Fin 52, 44 ≤ i.1 → i.1 < 45 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_45 : ∀ i : Fin 52, 45 ≤ i.1 → i.1 < 46 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_46 : ∀ i : Fin 52, 46 ≤ i.1 → i.1 < 47 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_47 : ∀ i : Fin 52, 47 ≤ i.1 → i.1 < 48 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_48 : ∀ i : Fin 52, 48 ≤ i.1 → i.1 < 49 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_49 : ∀ i : Fin 52, 49 ≤ i.1 → i.1 < 50 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_50 : ∀ i : Fin 52, 50 ≤ i.1 → i.1 < 51 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF_51 : ∀ i : Fin 52, 51 ≤ i.1 → i.1 < 52 → ∀ j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  decide +kernel

theorem cJF : ∀ i j k : Fin 52, ∀ e ∈ jacL rowF i j k, ev 2 (jacL rowF i j k) e.1 = 0 := by
  intro i
  have hv := i.2
  by_cases h0 : i.1 < 1
  · exact cJF_0 i (by omega) h0
  by_cases h1 : i.1 < 2
  · exact cJF_1 i (by omega) h1
  by_cases h2 : i.1 < 3
  · exact cJF_2 i (by omega) h2
  by_cases h3 : i.1 < 4
  · exact cJF_3 i (by omega) h3
  by_cases h4 : i.1 < 5
  · exact cJF_4 i (by omega) h4
  by_cases h5 : i.1 < 6
  · exact cJF_5 i (by omega) h5
  by_cases h6 : i.1 < 7
  · exact cJF_6 i (by omega) h6
  by_cases h7 : i.1 < 8
  · exact cJF_7 i (by omega) h7
  by_cases h8 : i.1 < 9
  · exact cJF_8 i (by omega) h8
  by_cases h9 : i.1 < 10
  · exact cJF_9 i (by omega) h9
  by_cases h10 : i.1 < 11
  · exact cJF_10 i (by omega) h10
  by_cases h11 : i.1 < 12
  · exact cJF_11 i (by omega) h11
  by_cases h12 : i.1 < 13
  · exact cJF_12 i (by omega) h12
  by_cases h13 : i.1 < 14
  · exact cJF_13 i (by omega) h13
  by_cases h14 : i.1 < 15
  · exact cJF_14 i (by omega) h14
  by_cases h15 : i.1 < 16
  · exact cJF_15 i (by omega) h15
  by_cases h16 : i.1 < 17
  · exact cJF_16 i (by omega) h16
  by_cases h17 : i.1 < 18
  · exact cJF_17 i (by omega) h17
  by_cases h18 : i.1 < 19
  · exact cJF_18 i (by omega) h18
  by_cases h19 : i.1 < 20
  · exact cJF_19 i (by omega) h19
  by_cases h20 : i.1 < 21
  · exact cJF_20 i (by omega) h20
  by_cases h21 : i.1 < 22
  · exact cJF_21 i (by omega) h21
  by_cases h22 : i.1 < 23
  · exact cJF_22 i (by omega) h22
  by_cases h23 : i.1 < 24
  · exact cJF_23 i (by omega) h23
  by_cases h24 : i.1 < 25
  · exact cJF_24 i (by omega) h24
  by_cases h25 : i.1 < 26
  · exact cJF_25 i (by omega) h25
  by_cases h26 : i.1 < 27
  · exact cJF_26 i (by omega) h26
  by_cases h27 : i.1 < 28
  · exact cJF_27 i (by omega) h27
  by_cases h28 : i.1 < 29
  · exact cJF_28 i (by omega) h28
  by_cases h29 : i.1 < 30
  · exact cJF_29 i (by omega) h29
  by_cases h30 : i.1 < 31
  · exact cJF_30 i (by omega) h30
  by_cases h31 : i.1 < 32
  · exact cJF_31 i (by omega) h31
  by_cases h32 : i.1 < 33
  · exact cJF_32 i (by omega) h32
  by_cases h33 : i.1 < 34
  · exact cJF_33 i (by omega) h33
  by_cases h34 : i.1 < 35
  · exact cJF_34 i (by omega) h34
  by_cases h35 : i.1 < 36
  · exact cJF_35 i (by omega) h35
  by_cases h36 : i.1 < 37
  · exact cJF_36 i (by omega) h36
  by_cases h37 : i.1 < 38
  · exact cJF_37 i (by omega) h37
  by_cases h38 : i.1 < 39
  · exact cJF_38 i (by omega) h38
  by_cases h39 : i.1 < 40
  · exact cJF_39 i (by omega) h39
  by_cases h40 : i.1 < 41
  · exact cJF_40 i (by omega) h40
  by_cases h41 : i.1 < 42
  · exact cJF_41 i (by omega) h41
  by_cases h42 : i.1 < 43
  · exact cJF_42 i (by omega) h42
  by_cases h43 : i.1 < 44
  · exact cJF_43 i (by omega) h43
  by_cases h44 : i.1 < 45
  · exact cJF_44 i (by omega) h44
  by_cases h45 : i.1 < 46
  · exact cJF_45 i (by omega) h45
  by_cases h46 : i.1 < 47
  · exact cJF_46 i (by omega) h46
  by_cases h47 : i.1 < 48
  · exact cJF_47 i (by omega) h47
  by_cases h48 : i.1 < 49
  · exact cJF_48 i (by omega) h48
  by_cases h49 : i.1 < 50
  · exact cJF_49 i (by omega) h49
  by_cases h50 : i.1 < 51
  · exact cJF_50 i (by omega) h50
  exact cJF_51 i (by omega) (by omega)

theorem cIDF : ∀ i j : Fin 52, ¬ QF j → ∀ e ∈ rowF i j, ¬ QF e.1 := by
  decide +kernel

theorem c1F : ∀ l : Fin 52, QF l → dF l = 0 := by
  decide +kernel

theorem c2F : ∀ l : Fin 52, dF l ≠ 0 → QF (piF l) := by
  decide +kernel

theorem c3F : ∀ j : Fin 52, QF j → piF (sgF j) = j ∧ dF (sgF j) ≠ 0 := by
  decide +kernel

theorem c4F : ∀ l : Fin 52, ¬ QF l → dF l ≠ 0 ∧ sgF (piF l) = l := by
  decide +kernel

theorem czF : ∀ i a : Fin 52, (if i = piF a then dF a else 0) = (if a = sgF i then DF i else 0) := by
  decide +kernel

theorem c5F_0 : ∀ i : Fin 52, 0 ≤ i.1 → i.1 < 4 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_4 : ∀ i : Fin 52, 4 ≤ i.1 → i.1 < 8 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_8 : ∀ i : Fin 52, 8 ≤ i.1 → i.1 < 12 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_12 : ∀ i : Fin 52, 12 ≤ i.1 → i.1 < 16 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_16 : ∀ i : Fin 52, 16 ≤ i.1 → i.1 < 20 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_20 : ∀ i : Fin 52, 20 ≤ i.1 → i.1 < 24 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_24 : ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 28 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_28 : ∀ i : Fin 52, 28 ≤ i.1 → i.1 < 32 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_32 : ∀ i : Fin 52, 32 ≤ i.1 → i.1 < 36 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_36 : ∀ i : Fin 52, 36 ≤ i.1 → i.1 < 40 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_40 : ∀ i : Fin 52, 40 ≤ i.1 → i.1 < 44 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_44 : ∀ i : Fin 52, 44 ≤ i.1 → i.1 < 48 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F_48 : ∀ i : Fin 52, 48 ≤ i.1 → i.1 < 52 → ∀ j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  decide +kernel

theorem c5F : ∀ i j l : Fin 52, dF l * ev 2 (rowF i j) (piF l) = DF i * DF j * ev 2 (rowF (sgF i) (sgF j)) l := by
  intro i
  have hv := i.2
  by_cases h0 : i.1 < 4
  · exact c5F_0 i (by omega) h0
  by_cases h4 : i.1 < 8
  · exact c5F_4 i (by omega) h4
  by_cases h8 : i.1 < 12
  · exact c5F_8 i (by omega) h8
  by_cases h12 : i.1 < 16
  · exact c5F_12 i (by omega) h12
  by_cases h16 : i.1 < 20
  · exact c5F_16 i (by omega) h16
  by_cases h20 : i.1 < 24
  · exact c5F_20 i (by omega) h20
  by_cases h24 : i.1 < 28
  · exact c5F_24 i (by omega) h24
  by_cases h28 : i.1 < 32
  · exact c5F_28 i (by omega) h28
  by_cases h32 : i.1 < 36
  · exact c5F_32 i (by omega) h32
  by_cases h36 : i.1 < 40
  · exact c5F_36 i (by omega) h36
  by_cases h40 : i.1 < 44
  · exact c5F_40 i (by omega) h40
  by_cases h44 : i.1 < 48
  · exact c5F_44 i (by omega) h44
  exact c5F_48 i (by omega) (by omega)

theorem cNAF : ¬ QF 0 ∧ ¬ QF 1 ∧ ev 2 (rowF 0 1) 50 = 1 := by
  decide +kernel

def isoF : Fin 52 → List (Fin 52) := fun a => ((([[20, 0, 3, 9, 1], [20, 3, 8, 0], [20, 0, 1, 10, 3], [22, 0, 1, 8, 2], [18, 0, 1, 12, 5], [22, 0, 1, 8, 4], [14, 0, 1, 16, 7], [22, 0, 1, 8, 6], [22, 8, 0, 21, 3, 1], [20, 3, 0], [22, 10, 20, 2, 1], [22, 10, 21, 2, 0], [22, 8, 0, 17, 3, 1], [16, 3, 0], [22, 10, 16, 2, 1], [22, 10, 17, 2, 0], [22, 8, 0, 13, 3, 1], [12, 3, 0], [22, 10, 12, 2, 1], [22, 10, 13, 2, 0], [22, 8, 0, 9, 3, 1], [8, 3, 0], [22, 10, 8, 2, 1], [22, 10, 9, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [20, 3, 0, 9], [22, 50, 8, 1, 0]] : List (List ℕ)).getD a.1 []).map (toFin 52 (by decide)))

def genF : Fin 52 → List (Fin 52) := fun a => ((([[], [23, 9, 1], [21, 9], [23, 11], [19, 9], [23, 13], [15, 9], [23, 17], [9], [9, 1], [11], [11, 1], [13], [13, 1], [15], [15, 1], [17], [17, 1], [19], [19, 1], [21], [21, 1], [23], [23, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [21, 11]] : List (List ℕ)).getD a.1 []).map (toFin 52 (by decide)))

def cenF : Fin 52 → List (Fin 52 × Fin 52 × ℕ) := fun a => ((([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(1, 2, 1)], [(0, 2, 1)], [(1, 3, 1)], [(0, 3, 1)], [(1, 4, 1)], [(0, 4, 1)], [(1, 5, 1)], [(0, 5, 1)], [(1, 6, 1)], [(0, 6, 1)], [(1, 7, 1)], [(0, 7, 1)], [(3, 4, 1)], [(2, 4, 1)], [(3, 5, 1)], [(2, 5, 1)], [(3, 6, 1)], [(2, 6, 1)], [(3, 7, 1)], [(2, 7, 1)], [(5, 6, 1)], [(4, 6, 1)], [(5, 7, 1)], [(4, 7, 1)], [(0, 0, 1), (2, 2, 1)], [(0, 0, 1), (6, 6, 1)], [], []] : List (List (ℕ × ℕ × ℕ))).getD a.1 []).map (fun t => (toFin 52 (by decide) t.1, toFin 52 (by decide) t.2.1, t.2.2)))

theorem w1F : ∀ a : Fin 52, ¬ QF a → ∀ i ∈ isoF a, ¬ QF i := by
  decide +kernel

theorem w1'F : ∀ a : Fin 52, ¬ QF a → ∀ i ∈ genF a, ¬ QF i := by
  decide +kernel

theorem w2F_0 : ∀ a : Fin 52, 0 ≤ a.1 → a.1 < 13 → ∀ b : Fin 52, ¬ QF a → ¬ QF b → ∀ l, ev 2 (wS rowF (isoF a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  decide +kernel

theorem w2F_13 : ∀ a : Fin 52, 13 ≤ a.1 → a.1 < 26 → ∀ b : Fin 52, ¬ QF a → ¬ QF b → ∀ l, ev 2 (wS rowF (isoF a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  decide +kernel

theorem w2F_26 : ∀ a : Fin 52, 26 ≤ a.1 → a.1 < 39 → ∀ b : Fin 52, ¬ QF a → ¬ QF b → ∀ l, ev 2 (wS rowF (isoF a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  decide +kernel

theorem w2F_39 : ∀ a : Fin 52, 39 ≤ a.1 → a.1 < 52 → ∀ b : Fin 52, ¬ QF a → ¬ QF b → ∀ l, ev 2 (wS rowF (isoF a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  decide +kernel

theorem w2F : ∀ a b : Fin 52, ¬ QF a → ¬ QF b → ∀ l, ev 2 (wS rowF (isoF a) [(b, 1)]) l = if b = a ∧ l = 0 then 1 else 0 := by
  intro a
  have hv := a.2
  by_cases h0 : a.1 < 13
  · exact w2F_0 a (by omega) h0
  by_cases h13 : a.1 < 26
  · exact w2F_13 a (by omega) h13
  by_cases h26 : a.1 < 39
  · exact w2F_26 a (by omega) h26
  exact w2F_39 a (by omega) (by omega)

theorem w3F : ∀ k : Fin 52, ¬ QF k → ∀ l, ev 2 (wS rowF (genF k) [(0, 1)]) l = if l = k then 1 else 0 := by
  decide +kernel

theorem ce1F : ∀ a : Fin 52, QF a → ∀ t ∈ cenF a, ¬ QF t.1 := by
  decide +kernel

theorem ce2F : ∀ a : Fin 52, QF a → ∀ b, ((cenF a).map (fun t => (t.2.2 : ZMod 2) * ev 2 (rowF b t.1) t.2.1)).sum = if b = a then 1 else 0 := by
  decide +kernel

theorem cQF : ¬ QF 0 ∧ QF 24 := by
  decide +kernel


theorem cSubB (K : Type) [Field K] : shortIdealB2 K = cSub K QB := by
  ext x
  constructor
  · intro hx
    obtain ⟨h4, h5, h6, h7, h8⟩ : x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 := hx
    intro i hi
    fin_cases i
    all_goals first | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact absurd hi (by decide)
  · intro h
    exact (show x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0 from
      ⟨h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)⟩)

theorem cSubG (K : Type) [Field K] : shortIdealG2 K = cSub K QG := by
  ext x
  constructor
  · intro h i hi
    have hi' : 6 ≤ i.1 ∧ i.1 ≠ 12 := hi
    exact h i hi'.1 hi'.2
  · intro h i h1 h2
    exact h i (And.intro h1 h2 : 6 ≤ i.1 ∧ i.1 ≠ 12)

theorem cSubF (K : Type) [Field K] : shortIdealF4 K = cSub K QF := by
  ext x
  constructor
  · intro h i hi
    have hi' : 24 ≤ i.1 ∧ i.1 < 50 := hi
    exact h i hi'.1 hi'.2
  · intro h i h1 h2
    exact h i (And.intro h1 h2 : 24 ≤ i.1 ∧ i.1 < 50)

theorem formB (K : Type) [Field K] [Algebra (ZMod 2) K] (x : Fin 10 → K) (l : Fin 10) :
    dSigmaB2 K x l = algebraMap (ZMod 2) K (dB l) * x (piB l) := by
  have key : (dB l = 1 ∧ dSigmaB2 K x l = x (piB l)) ∨ (dB l = 0 ∧ dSigmaB2 K x l = 0) := by
    fin_cases l
    all_goals first | exact Or.inl ⟨by decide, rfl⟩ | exact Or.inr ⟨by decide, rfl⟩
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, map_one, one_mul]
  · rw [h1, h2, map_zero, zero_mul]

theorem formG (K : Type) [Field K] [Algebra (ZMod 3) K] (x : Fin 14 → K) (l : Fin 14) :
    dSigmaG2 K x l = algebraMap (ZMod 3) K (dG l) * x (piG l) := by
  have key : (dG l = 1 ∧ dSigmaG2 K x l = x (piG l)) ∨ (dG l = 0 ∧ dSigmaG2 K x l = 0)
      ∨ (dG l = -1 ∧ dSigmaG2 K x l = - x (piG l)) := by
    fin_cases l
    all_goals first | exact Or.inl ⟨by decide, rfl⟩ | exact Or.inr (Or.inl ⟨by decide, rfl⟩) | exact Or.inr (Or.inr ⟨by decide, rfl⟩)
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, map_one, one_mul]
  · rw [h1, h2, map_zero, zero_mul]
  · rw [h1, h2, map_neg, map_one, neg_one_mul]

theorem fF1 : ∀ l : Fin 24, ∀ j : Fin 48,
    (24 ≤ j.1 ∧ f4PiLongToShort (f4Roots j) = f4Roots ⟨l.1, by omega⟩)
      ↔ j.1 = (piF ⟨l.1, by omega⟩).1 := by
  decide +kernel

theorem fF2 : ∀ l : Fin 52, (l.1 < 24 → dF l = 1 ∧ (piF l).1 < 48)
    ∧ (l.1 = 50 → dF l = 1 ∧ piF l = 49) ∧ (l.1 = 51 → dF l = 1 ∧ piF l = 48)
    ∧ (¬ l.1 < 24 → l.1 ≠ 50 → l.1 ≠ 51 → dF l = 0) := by
  decide +kernel

theorem formF (K : Type) [Field K] [Algebra (ZMod 2) K] (x : Fin 52 → K) (l : Fin 52) :
    dSigmaF4 K x l = algebraMap (ZMod 2) K (dF l) * x (piF l) := by
  obtain ⟨g1, g2, g3, g4⟩ := fF2 l
  unfold dSigmaF4
  by_cases hk : l.1 < 24
  · rw [dif_pos hk, (g1 hk).1, map_one, one_mul]
    have key := fF1 ⟨l.1, hk⟩
    rw [Finset.sum_eq_single (⟨(piF l).1, (g1 hk).2⟩ : Fin 48)]
    · rw [if_pos ((key _).mpr rfl)]
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext ((key j).mp h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hk]
    by_cases h50 : l.1 = 50
    · rw [if_pos h50, (g2 h50).1, (g2 h50).2, map_one, one_mul]
    · rw [if_neg h50]
      by_cases h51 : l.1 = 51
      · rw [if_pos h51, (g3 h51).1, (g3 h51).2, map_one, one_mul]
      · rw [if_neg h51, g4 hk h50 h51, map_zero, zero_mul]

theorem mainB (K : Type) [Field K] [Algebra (ZMod 2) K] :
    IsLieBracket K (bracketB2 K) ∧
      IsLieEndo K (bracketB2 K) (dSigmaB2 K) ∧
      (∀ x, dSigmaB2 K (dSigmaB2 K x) = 0) ∧
      {x | dSigmaB2 K x = 0} = shortIdealB2 K ∧
      Set.range (dSigmaB2 K) = shortIdealB2 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 10 → K), dSigmaB2 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketB2 K) (shortIdealB2 K) ∧
      (∃ x ∈ shortIdealB2 K, ∃ y ∈ shortIdealB2 K, bracketB2 K x y ≠ 0) ∧
      (∀ x ∈ shortIdealB2 K, ∀ y ∈ shortIdealB2 K, ∀ z ∈ shortIdealB2 K,
        bracketB2 K x (bracketB2 K y z) = 0) := by
  have hbr : bracketB2 K = chevalleyBracket 2 10 (fun i j k => ev 2 (rowB i j) k) K := by
    unfold bracketB2
    rw [hscB]
  rw [hbr, cSubB K]
  unfold IsLieBracket IsLieEndo
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨⟨br_add_left _ K, br_smul_left _ K, br_add_right _ K, br_smul_right _ K,
      br_self _ K cA1B (a2_of 2 rowB cA2B), br_jacobi _ K (jac_of 2 rowB cJB)⟩,
    ⟨ds_add K (dSigmaB2 K) dB piB (formB K), ds_smul K (dSigmaB2 K) dB piB (formB K),
      ds_br _ K (dSigmaB2 K) dB piB sgB (formB K) DB czB c5B⟩,
    ds_sq K QB (dSigmaB2 K) dB piB (formB K) c1B c2B,
    ds_ker K QB (dSigmaB2 K) dB piB sgB (formB K) c2B c3B,
    ds_range K QB (dSigmaB2 K) dB piB sgB (formB K) c1B c4B,
    ds_fix K QB (dSigmaB2 K) dB piB (formB K) c1B c2B,
    ideal_of _ K QB (idl_of 2 rowB QB cIDB),
    nonab_of _ K QB 0 1 9 cNAB.1 cNAB.2.1 cNAB.2.2,
    nil_of _ K QB cNilB⟩

theorem mainG (K : Type) [Field K] [Algebra (ZMod 3) K] :
    IsLieBracket K (bracketG2 K) ∧
      IsLieEndo K (bracketG2 K) (dSigmaG2 K) ∧
      (∀ x, dSigmaG2 K (dSigmaG2 K x) = 0) ∧
      {x | dSigmaG2 K x = 0} = shortIdealG2 K ∧
      Set.range (dSigmaG2 K) = shortIdealG2 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 14 → K), dSigmaG2 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketG2 K) (shortIdealG2 K) ∧
      (∃ x ∈ shortIdealG2 K, ∃ y ∈ shortIdealG2 K, bracketG2 K x y ≠ 0) ∧
      (∀ J, IsSubIdeal K (bracketG2 K) (shortIdealG2 K) J → J = {0} ∨ J = shortIdealG2 K) ∧
      (∀ J, IsLieIdeal K (bracketG2 K) J → J = {0} ∨ J = shortIdealG2 K ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut K (bracketG2 K) φ → ∀ x, x ∈ shortIdealG2 K ↔ φ x ∈ shortIdealG2 K) := by
  have hbr : bracketG2 K = chevalleyBracket 3 14 (fun i j k => ev 3 (rowG i j) k) K := by
    unfold bracketG2
    rw [hscG]
  rw [hbr, cSubG K]
  unfold IsLieBracket IsLieEndo
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsc : ∀ i j k : Fin 14, (fun i j k => ev 3 (rowG i j) k) i j k = ev 3 (rowG i j) k :=
    fun _ _ _ => rfl
  have fadd := ds_add K (dSigmaG2 K) dG piG (formG K)
  have fsmul := ds_smul K (dSigmaG2 K) dG piG (formG K)
  have fbr := ds_br (fun i j k => ev 3 (rowG i j) k) K (dSigmaG2 K) dG piG sgG (formG K)
    DG czG c5G
  have fker := ds_ker K QG (dSigmaG2 K) dG piG sgG (formG K) c2G c3G
  have frange := ds_range K QG (dSigmaG2 K) dG piG sgG (formG K) c1G c4G
  have hI := ideal_of (fun i j k => ev 3 (rowG i j) k) K QG (idl_of 3 rowG QG cIDG)
  have hS := simple_of (fun i j k => ev 3 (rowG i j) k) K rowG hsc QG 0 isoG genG
    w1G w1'G w2G w3G
  have hcls := ideals_of (fun i j k => ev 3 (rowG i j) k) K QG (dSigmaG2 K) fadd fsmul fbr
    fker frange (br_antisymm _ K (a2_of 3 rowG cA2G)) hI hS (cen_of _ K QG cenG ce1G ce2G)
  exact ⟨⟨br_add_left _ K, br_smul_left _ K, br_add_right _ K, br_smul_right _ K,
      br_self _ K cA1G (a2_of 3 rowG cA2G), br_jacobi _ K (jac_of 3 rowG cJG)⟩,
    ⟨fadd, fsmul, fbr⟩,
    ds_sq K QG (dSigmaG2 K) dG piG (formG K) c1G c2G,
    fker, frange,
    ds_fix K QG (dSigmaG2 K) dG piG (formG K) c1G c2G,
    hI,
    nonab_of _ K QG 0 3 12 cNAG.1 cNAG.2.1 cNAG.2.2,
    hS, hcls,
    aut_of _ K QG hcls hI 0 6 cQG.1 cQG.2⟩

theorem mainF (K : Type) [Field K] [Algebra (ZMod 2) K] :
    IsLieBracket K (bracketF4 K) ∧
      IsLieEndo K (bracketF4 K) (dSigmaF4 K) ∧
      (∀ x, dSigmaF4 K (dSigmaF4 K x) = 0) ∧
      {x | dSigmaF4 K x = 0} = shortIdealF4 K ∧
      Set.range (dSigmaF4 K) = shortIdealF4 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 52 → K), dSigmaF4 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketF4 K) (shortIdealF4 K) ∧
      (∃ x ∈ shortIdealF4 K, ∃ y ∈ shortIdealF4 K, bracketF4 K x y ≠ 0) ∧
      (∀ J, IsSubIdeal K (bracketF4 K) (shortIdealF4 K) J → J = {0} ∨ J = shortIdealF4 K) ∧
      (∀ J, IsLieIdeal K (bracketF4 K) J → J = {0} ∨ J = shortIdealF4 K ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut K (bracketF4 K) φ → ∀ x, x ∈ shortIdealF4 K ↔ φ x ∈ shortIdealF4 K) := by
  have hbr : bracketF4 K = chevalleyBracket 2 52 (fun i j k => ev 2 (rowF i j) k) K := by
    unfold bracketF4
    rw [hscF]
  rw [hbr, cSubF K]
  unfold IsLieBracket IsLieEndo
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsc : ∀ i j k : Fin 52, (fun i j k => ev 2 (rowF i j) k) i j k = ev 2 (rowF i j) k :=
    fun _ _ _ => rfl
  have fadd := ds_add K (dSigmaF4 K) dF piF (formF K)
  have fsmul := ds_smul K (dSigmaF4 K) dF piF (formF K)
  have fbr := ds_br (fun i j k => ev 2 (rowF i j) k) K (dSigmaF4 K) dF piF sgF (formF K)
    DF czF c5F
  have fker := ds_ker K QF (dSigmaF4 K) dF piF sgF (formF K) c2F c3F
  have frange := ds_range K QF (dSigmaF4 K) dF piF sgF (formF K) c1F c4F
  have hI := ideal_of (fun i j k => ev 2 (rowF i j) k) K QF (idl_of 2 rowF QF cIDF)
  have hS := simple_of (fun i j k => ev 2 (rowF i j) k) K rowF hsc QF 0 isoF genF
    w1F w1'F w2F w3F
  have hcls := ideals_of (fun i j k => ev 2 (rowF i j) k) K QF (dSigmaF4 K) fadd fsmul fbr
    fker frange (br_antisymm _ K (a2_of 2 rowF cA2F)) hI hS (cen_of _ K QF cenF ce1F ce2F)
  exact ⟨⟨br_add_left _ K, br_smul_left _ K, br_add_right _ K, br_smul_right _ K,
      br_self _ K cA1F (a2_of 2 rowF cA2F), br_jacobi _ K (jac_of 2 rowF cJF)⟩,
    ⟨fadd, fsmul, fbr⟩,
    ds_sq K QF (dSigmaF4 K) dF piF (formF K) c1F c2F,
    fker, frange,
    ds_fix K QF (dSigmaF4 K) dF piF (formF K) c1F c2F,
    hI,
    nonab_of _ K QF 0 1 50 cNAF.1 cNAF.2.1 cNAF.2.2,
    hS, hcls,
    aut_of _ K QF hcls hI 0 24 cQF.1 cQF.2⟩

end OMA.W2667

theorem OMA.solution : type_of% @OMA.S_mo_435262.main :=
  ⟨fun K _ _ => OMA.W2667.mainB K, fun L _ _ => OMA.W2667.mainG L, fun K _ _ => OMA.W2667.mainF K⟩
