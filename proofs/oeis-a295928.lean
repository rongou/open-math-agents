import OMAStatements.S_oeis_a295928

/-
A295928. The asymptotic formula was recorded by Juliette Schabanel.
The prior mathematical result is due to Andrew Elvey Price, Juliette Schabanel
and Paul Thévenin, arXiv 2607.18901, Theorem 1.

For n positive, count_bases converts the greedy problem to a recursive class.
Enumerating the least cut in each direction gives eq_total, eq_one and eq_two.
The three equations have nonnegative summands. After division by n factorial,
a weighted sum P of the three sequences captures the growing component.
The other two combinations Q and R are smaller by a factor of order 1/√n.
The remaining scalar error in the logarithmic increments is summable.
-/

/-
A point has three nonnegative coordinates of sum n−1. An offset p represents
the triangle of points above p, with side n−wt p. Good describes sets built
from points by joining two triangles whose sides add to that of their hull.
Good.restrict proves that a subtriangle contains at most its side in seeds
and that equality gives a recursively generated set inside that triangle.
-/

namespace Fill
open Finset
open Classical
noncomputable section

abbrev Dir := Fin 3
abbrev V := Dir → ℕ
abbrev Seeds := Finset V

def wt (p : V) := p 0 + p 1 + p 2
def ray (i : Dir) (a : ℕ) : V := fun j => if j = i then a else 0

@[simp] lemma wt_zero : wt 0 = 0 := rfl
@[simp] lemma ray_here (i : Dir) (a : ℕ) : ray i a i = a := by simp [ray]
lemma ray_off {i j : Dir} (h : i ≠ j) (a : ℕ) : ray i a j = 0 := by
  simp [ray, Ne.symm h]
@[simp] lemma wt_ray (i : Dir) (a : ℕ) : wt (ray i a) = a := by
  fin_cases i <;> simp [wt, ray]
@[simp] lemma ray_zero (i : Dir) : ray i 0 = 0 := by ext; simp [ray]
@[simp] lemma wt_add (p q : V) : wt (p + q) = wt p + wt q := by
  simp only [wt, Pi.add_apply]; omega
lemma wt_mono {p q : V} (h : p ≤ q) : wt p ≤ wt q :=
  Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)
lemma eq_wt {p q : V} (h : p ≤ q) (e : wt q ≤ wt p) : p = q := by
  have h0 : p 0 ≤ q 0 := h 0
  have h1 : p 1 ≤ q 1 := h 1
  have h2 : p 2 ≤ q 2 := h 2
  unfold wt at e
  have h0' : p 0 = q 0 := by omega
  have h1' : p 1 = q 1 := by omega
  have h2' : p 2 = q 2 := by omega
  funext i
  fin_cases i
  · exact h0'
  · exact h1'
  · exact h2'
lemma wt_lattice (p q : V) : wt (p ⊓ q) + wt (p ⊔ q) = wt p + wt q := by
  simp only [wt, Pi.inf_apply, Pi.sup_apply]
  omega
lemma coord (p : V) (i : Dir) : p i ≤ wt p := by
  fin_cases i <;> simp [wt] <;> omega
lemma ray_le {i : Dir} {a : ℕ} {p : V} : ray i a ≤ p ↔ a ≤ p i := by
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hji : j = i
    · subst j; simpa using h
    · simp [ray, hji]

lemma wt_perm {i j k : Dir} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : V) :
    wt p = p i + p j + p k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [wt] <;> omega

lemma dir_ext {i j k : Dir} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {p q : V} (hi : p i = q i) (hj : p j = q j) (hk : p k = q k) : p = q := by
  funext l
  have : l = i ∨ l = j ∨ l = k := by
    unfold Dir at *
    omega
  rcases this with rfl | rfl | rfl <;> assumption

lemma inf_ray {i : Dir} {a : ℕ} {p : V} (h : p i = 0) :
    ray i a ⊓ p = 0 := by
  funext j
  by_cases e : j = i
  · subst j; simp [h]
  · simp [ray, e]

lemma inf_add (p q o : V) : (o + p) ⊓ (o + q) = o + (p ⊓ q) := by
  ext i
  simp only [Pi.inf_apply, Pi.add_apply]; omega

lemma sup_add (p q o : V) : (o + p) ⊔ (o + q) = o + (p ⊔ q) := by
  ext i
  simp only [Pi.sup_apply, Pi.add_apply]; omega

def Above (p : V) (S : Seeds) := ∀ x ∈ S, p ≤ x
def Level (n : ℕ) (S : Seeds) := ∀ x ∈ S, wt x + 1 = n

inductive Good (n : ℕ) : V → Seeds → Prop
  | point (p : V) (h : wt p + 1 = n) : Good n p {p}
  | join {p q : V} {A B : Seeds} (ha : Good n p A) (hb : Good n q B)
      (h : wt (p ⊔ q) = n) : Good n (p ⊓ q) (A ∪ B)

variable {n : ℕ} {p q : V} {S : Seeds}

lemma Good.above (h : Good n p S) : Above p S := by
  induction h with
  | point => simp [Above]
  | join _ _ _ ia ib =>
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact le_trans inf_le_left (ia x hx)
    · exact le_trans inf_le_right (ib x hx)

lemma Good.level (h : Good n p S) : Level n S := by
  induction h with
  | point _ e => simpa [Level] using e
  | join _ _ _ ia ib =>
    intro x hx
    exact (mem_union.mp hx).elim (ia x) (ib x)

lemma Good.nonempty (h : Good n p S) : S.Nonempty := by
  induction h with
  | point => simp
  | join _ _ _ ia _ => exact ia.mono subset_union_left

lemma Good.small (h : Good n p S) : wt p < n := by
  obtain ⟨x, hx⟩ := h.nonempty
  have := wt_mono (h.above x hx)
  have := h.level x hx
  omega

lemma disj {A B : Seeds} (ha : Good n p A) (hb : Good n q B)
    (e : wt (p ⊔ q) = n) : Disjoint A B := by
  apply disjoint_left.mpr
  intro x hx hy
  have := wt_mono (sup_le (ha.above x hx) (hb.above x hy))
  have := ha.level x hx
  omega

lemma Good.size (h : Good n p S) : S.card + wt p = n := by
  induction h with
  | point _ e => rw [card_singleton]; omega
  | @join p q A B ha hb e ia ib =>
    rw [card_union_of_disjoint (disj ha hb e)]
    have := wt_lattice p q
    omega

lemma Good.restrict (h : Good n p S) {T : Seeds} {r : V} (ht : T ⊆ S)
    (hne : T.Nonempty) (hr : Above r T) :
    T.card + wt r ≤ n ∧ (T.card + wt r = n → Good n r T) := by
  induction h generalizing T r with
  | point p e =>
    have eq : T = {p} := eq_of_subset_of_card_le ht (by
      rw [card_singleton]; exact card_pos.mpr hne)
    subst T
    have hp := hr p (mem_singleton_self _)
    have := wt_mono hp
    rw [card_singleton]
    refine ⟨by omega, fun d => ?_⟩
    rw [eq_wt hp (by omega)]
    exact .point _ e
  | @join p q A B ha hb e ia ib =>
    by_cases h1 : T ⊆ A
    · exact ia h1 hne hr
    by_cases h2 : T ⊆ B
    · exact ib h2 hne hr
    have both {A B : Seeds} (ht : T ⊆ A ∪ B) (h2 : ¬ T ⊆ B) : (T ∩ A).Nonempty := by
      obtain ⟨x, hx, hy⟩ := not_subset.mp h2
      exact ⟨x, mem_inter.mpr ⟨hx, (mem_union.mp (ht hx)).resolve_right hy⟩⟩
    have ua := ia inter_subset_right (both ht h2) (r := p ⊔ r) (by
      intro x hx
      exact sup_le (ha.above x (mem_inter.mp hx).2) (hr x (mem_inter.mp hx).1))
    have ub := ib inter_subset_right (both (union_comm A B ▸ ht) h1) (r := q ⊔ r) (by
      intro x hx
      exact sup_le (hb.above x (mem_inter.mp hx).2) (hr x (mem_inter.mp hx).1))
    have un : T ∩ A ∪ T ∩ B = T := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr ht]
    have cs := card_union_of_disjoint ((disj ha hb e).mono
      (show T ∩ A ⊆ A from inter_subset_right) (show T ∩ B ⊆ B from inter_subset_right))
    rw [un] at cs
    have ri : r ≤ (p ⊔ r) ⊓ (q ⊔ r) := le_inf le_sup_right le_sup_right
    have rs : p ⊔ q ≤ (p ⊔ r) ⊔ (q ⊔ r) :=
      sup_le_sup le_sup_left le_sup_left
    have := wt_mono ri
    have := wt_mono rs
    have := wt_lattice (p ⊔ r) (q ⊔ r)
    have ca := ua.1
    have cb := ub.1
    refine ⟨by omega, fun d => ?_⟩
    have g := Good.join (ua.2 (by omega)) (ub.2 (by omega)) (by omega)
    rwa [un, ← eq_wt ri (by omega)] at g

lemma Good.valid (h : Good n p S) {r : V} (hr : Above r S) : r ≤ p := by
  have h' : Above (r ⊔ p) S := fun x hx => sup_le (hr x hx) (h.above x hx)
  have := (h.restrict Subset.rfl h.nonempty h').1
  have := h.size
  exact le_trans le_sup_left (le_of_eq (eq_wt (show p ≤ r ⊔ p from le_sup_right)
    (by omega)).symm)

end
end Fill

/-
A tight join fills its hull. If a point is missing from both triangles,
two of its coordinates are deficient relative to the maximum of the offsets.
Moving one unit from the surplus coordinate to either deficient coordinate
gives the two neighbors used in the induction.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n : ℕ} {p q : V} {S : Seeds}

lemma third (i j : Dir) : ∃ k : Dir, i ≠ k ∧ j ≠ k := by
  revert i j
  decide

lemma lt_at {p q : V} (h : ¬ p ≤ q) : ∃ i, q i < p i := by
  by_contra! hx
  exact h hx

def Stable (n : ℕ) (C : V → Prop) : Prop :=
  ∀ u : V, wt u + 2 = n → ∀ i j : Dir, i ≠ j →
    C (u + ray i 1) → C (u + ray j 1) → ∀ k, C (u + ray k 1)

def Spans (n : ℕ) (S : Seeds) : Prop :=
  ∀ C : V → Prop, Stable n C → (∀ x ∈ S, C x) → ∀ x, wt x + 1 = n → C x

lemma merge_full {C : V → Prop} (hc : Stable n C) (he : wt (p ⊔ q) = n)
    (hp : ∀ x : V, wt x + 1 = n → p ≤ x → C x)
    (hq : ∀ x : V, wt x + 1 = n → q ≤ x → C x) :
    ∀ x : V, wt x + 1 = n → p ⊓ q ≤ x → C x := by
  intro x
  let t := p ⊔ q
  generalize e : wt (x ⊔ t) = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    intro hx hr
    by_cases h : p ≤ x
    · exact hp x hx h
    by_cases g : q ≤ x
    · exact hq x hx g
    obtain ⟨i, hi⟩ := lt_at h
    obtain ⟨j, hj⟩ := lt_at g
    have hij : i ≠ j := by
      rintro rfl
      have ha := hr i
      simp only [Pi.inf_apply] at ha
      omega
    have ai : x i < t i := lt_of_lt_of_le hi ((show p ≤ t from le_sup_left) i)
    have aj : x j < t j := lt_of_lt_of_le hj ((show q ≤ t from le_sup_right) j)
    obtain ⟨k, hik, hjk⟩ := third i j
    have ak : t k < x k := by
      change wt t = n at he
      rw [wt_perm hij hik hjk] at hx he
      omega
    let u : V := fun l => x l - ray k 1 l
    have ux : u + ray k 1 = x := by
      funext l
      by_cases h : l = k
      · subst l; simp [u]; omega
      · simp [u, ray, h]
    have hu : wt u + 2 = n := by
      rw [← ux, wt_add, wt_ray] at hx
      omega
    have lu : p ⊓ q ≤ u := by
      intro l
      by_cases h : l = k
      · subst l
        have a : (p ⊓ q) k ≤ t k := (show p ⊓ q ≤ t from
          le_trans inf_le_left le_sup_left) k
        simp only [u, ray_here]
        omega
      · simpa [u, ray, h] using hr l
    have small (l : Dir) (h : x l < t l) : wt ((u + ray l 1) ⊔ t) < m := by
      have nlk : l ≠ k := by rintro rfl; omega
      have hsub : (u + ray l 1) ⊔ t ≤ x ⊔ t := by
        apply sup_le _ le_sup_right
        intro d
        simp only [Pi.add_apply, Pi.sup_apply, u, ray]
        split_ifs with h1 h2 <;> subst_vars <;> omega
      by_contra! z
      have eq := congrFun (eq_wt hsub (by omega)) k
      simp only [Pi.add_apply, Pi.sup_apply, u, ray_here, ray_off nlk] at eq
      omega
    have prev (l : Dir) (h : x l < t l) : C (u + ray l 1) := by
      apply ih _ (small l h) _ rfl
      · rw [wt_add, wt_ray]; omega
      · exact le_trans lu (fun d => Nat.le_add_right _ _)
    exact ux ▸ hc u hu i j hij (prev i ai) (prev j aj) k

lemma Good.fill (h : Good n p S) {C : V → Prop} (hc : Stable n C)
    (hs : ∀ x ∈ S, C x) : ∀ x, wt x + 1 = n → p ≤ x → C x := by
  induction h with
  | point p h =>
    intro x hx hl
    rw [← eq_wt hl (by omega)]
    exact hs _ (mem_singleton_self _)
  | join _ _ e ia ib =>
    exact merge_full hc e (ia (fun x hx => hs x (mem_union_left _ hx)))
      (ib (fun x hx => hs x (mem_union_right _ hx)))

lemma Good.spans (h : Good n 0 S) : Spans n S :=
  fun _ hc hs x hx => h.fill hc hs x hx (fun _ => Nat.zero_le _)

end
end Fill

/-
Conversely, start with one triangle per seed and merge any pair whose
maximum offset has weight at most n. The total side length never increases.
A separated cover is stable. Spanning forces the final cover to consist of
the entire triangle, so each merge preserved total side length.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n : ℕ} {S P : Seeds} {p q : V}

def Covered (P : Seeds) (x : V) := ∃ p ∈ P, p ≤ x
def Sep (n : ℕ) (P : Seeds) := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → n < wt (p ⊔ q)

lemma Sep.stable (h : Sep n P) : Stable n (Covered P) := by
  rintro u hu i j hij ⟨p,hp,ip⟩ ⟨q,hq,jq⟩ k
  have eq : p = q := by
    by_contra hn
    have l : p ⊔ q ≤ u + ray i 1 + ray j 1 := by
      apply sup_le
      · exact le_trans ip (fun a => Nat.le_add_right _ _)
      · rw [add_right_comm]
        exact le_trans jq (fun a => Nat.le_add_right _ _)
    have l' := wt_mono l
    simp only [wt_add, wt_ray] at l'
    exact (h p hp q hq hn).not_ge (by omega)
  subst q
  refine ⟨p,hp,?_⟩
  intro l
  refine le_trans (b := u l) ?_ (Nat.le_add_right _ _)
  by_cases e : l = i
  · subst l; simpa only [Pi.add_apply, ray_off (Ne.symm hij), Nat.add_zero] using jq i
  · simpa only [Pi.add_apply, ray_off (Ne.symm e), Nat.add_zero] using ip l

lemma Sep.zero (h : Sep n P) (full : ∀ x, wt x + 1 = n → Covered P x)
    (hp : p ∈ P) (small : wt p < n) : p = 0 := by
  by_contra hn
  have lt : ¬ p ≤ 0 := fun le => hn (le_antisymm le (fun _ => Nat.zero_le _))
  obtain ⟨i, hi⟩ := lt_at lt
  change 0 < p i at hi
  obtain ⟨j, hij, _⟩ := third i i
  let v : V := fun k => p k - ray i 1 k
  have hv : v + ray i 1 = p := by
    funext k
    by_cases e : k = i
    · subst k; simp [v]; omega
    · simp [v, ray, e]
  have hw := congrArg wt hv
  rw [wt_add, wt_ray] at hw
  let x := v + ray j (n - wt p)
  have hx : wt x + 1 = n := by simp only [x, wt_add, wt_ray]; omega
  obtain ⟨q,hq,lq⟩ := full x hx
  have ne : p ≠ q := by
    rintro rfl
    have := lq i
    simp only [x, v, Pi.add_apply, ray_here, ray_off (Ne.symm hij)] at this
    omega
  have le : p ⊔ q ≤ p + ray j (n - wt p) := by
    apply sup_le (fun _ => Nat.le_add_right _ _)
    exact le_trans lq (fun k => Nat.add_le_add_right (Nat.sub_le _ _) _)
  have l := wt_mono le
  rw [wt_add, wt_ray] at l
  have := h p hp q hq ne
  omega

def cost (n : ℕ) (P : Seeds) := ∑ p ∈ P, (n - wt p)

structure Cover (n : ℕ) (S P : Seeds) : Prop where
  small : ∀ p ∈ P, wt p < n
  incl : ∀ x ∈ S, Covered P x
  bound : cost n P ≤ n
  valid : cost n P = n → ∀ p ∈ P, ∃ T ⊆ S, Good n p T

lemma Cover.step (h : Cover n S P) (hs : ¬ Sep n P) :
    ∃ Q : Seeds, Q.card < P.card ∧ Cover n S Q := by
  unfold Sep at hs
  push Not at hs
  obtain ⟨p,hp,q,hq,ne,e⟩ := hs
  let R := (P.erase p).erase q
  let o := p ⊓ q
  let Q := insert o R
  have sp := h.small p hp
  have sq := h.small q hq
  have so : wt o < n := lt_of_le_of_lt (wt_mono inf_le_left) sp
  have hr : R ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hqp := mem_erase.mpr ⟨Ne.symm ne, hq⟩
  have cr : R.card + 2 = P.card := by
    have := card_erase_add_one hp
    have := card_erase_add_one hqp
    unfold R; omega
  have cp : cost n P = cost n R + (n - wt q) + (n - wt p) := by
    unfold cost R
    rw [sum_erase_add _ _ hqp, sum_erase_add _ _ hp]
  have cq : cost n Q ≤ cost n R + (n - wt o) := by
    unfold cost Q
    by_cases ho : o ∈ R
    · rw [insert_eq_of_mem ho]; omega
    · rw [sum_insert ho, Nat.add_comm]
  have lat : wt o + wt (p ⊔ q) = wt p + wt q := wt_lattice p q
  have bn := h.bound
  refine ⟨Q, ?_, ?_, ?_, by omega, ?_⟩
  · have hh : Q.card ≤ R.card + 1 := card_insert_le _ _
    omega
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact so
    · exact h.small _ (hr ha)
  · intro x hx
    obtain ⟨r, hpr, l⟩ := h.incl _ hx
    by_cases rp : r = p
    · subst r; exact ⟨o, mem_insert_self _ _, le_trans inf_le_left l⟩
    by_cases rq : r = q
    · subst r; exact ⟨o, mem_insert_self _ _, le_trans inf_le_right l⟩
    exact ⟨r, mem_insert_of_mem (mem_erase.mpr ⟨rq, mem_erase.mpr ⟨rp,hpr⟩⟩), l⟩
  · intro eq a ha
    have prev := h.valid (by omega)
    rcases mem_insert.mp ha with he | ha
    · subst a
      obtain ⟨A,sa,ga⟩ := prev p hp
      obtain ⟨B,sb,gb⟩ := prev q hq
      exact ⟨A ∪ B, union_subset sa sb, .join ga gb (by omega)⟩
    · exact prev a (hr ha)

lemma Cover.finish (h : Cover n S P) (ss : Spans n S) (sz : S.card = n)
    (hn : 0 < n) : Good n 0 S := by
  generalize ec : P.card = m
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    by_cases sep : Sep n P
    · have full := ss _ sep.stable h.incl
      obtain ⟨x,hx⟩ := card_pos.mp (show S.card > 0 by omega)
      obtain ⟨p,hp,_⟩ := h.incl x hx
      have ep : P = {0} := by
        ext v
        rw [mem_singleton]
        exact ⟨fun hv => sep.zero full hv (h.small _ hv), fun e => by
          rw [e, ← sep.zero full hp (h.small _ hp)]; exact hp⟩
      subst P
      obtain ⟨T,st,gt⟩ := h.valid (by simp [cost]) 0 (mem_singleton_self _)
      have cs := gt.size
      rw [wt_zero] at cs
      rwa [eq_of_subset_of_card_le st (by omega)] at gt
    · obtain ⟨Q,hq,hc⟩ := h.step sep
      exact ih Q.card (by omega) hc rfl

lemma of_spans (h : Level n S) (sz : S.card = n) (ss : Spans n S)
    (hn : 0 < n) : Good n 0 S := by
  have hc : Cover n S S := by
    refine ⟨fun p hp => by have := h p hp; omega, fun p hp => ⟨p,hp,le_rfl⟩, ?_, ?_⟩
    · have e : cost n S = ∑ _ ∈ S, 1 := by
        apply sum_congr rfl
        intro p hp
        have := h p hp
        omega
      simp [e, sz]
    · intro _ p hp
      exact ⟨{p}, singleton_subset_iff.mpr hp, .point _ (h p hp)⟩
  exact hc.finish ss sz hn

end
end Fill

/-
The coordinates of row i, column k are n−i, k−1 and i−k.
The three points obtained by adding a unit to one common offset give
exactly the primitive triangles of the fixed statement.
-/

namespace Fill
open Finset OMA.S_oeis_a295928
open Classical
noncomputable section

abbrev Cell := ℕ × ℕ
abbrev Mat := Finset Cell
def encode (n : ℕ) (x : Cell) : V :=
  fun i => if i = 0 then n - x.1 else if i = 1 then x.2 - 1 else x.1 - x.2
def decode (p : V) : Cell := (p 1 + p 2 + 1, p 1 + 1)

variable {n : ℕ} {x y : Cell} {p q u : V} {A T : Mat}
lemma board_iff : x ∈ board n ↔ 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ n := by
  simp only [board, mem_biUnion, mem_range, mem_image, mem_Icc]
  constructor
  · rintro ⟨i,hi,k,⟨hl,hr⟩,rfl⟩
    dsimp; omega
  · rintro ⟨h1,h2,h3⟩
    exact ⟨x.1 - 1, by omega, x.2, ⟨by omega, by omega⟩, Prod.ext (by dsimp; omega) rfl⟩

lemma enc_wt (hx : x ∈ board n) : wt (encode n x) + 1 = n := by
  rw [board_iff] at hx
  simp [wt, encode]; omega

lemma dec_mem (hp : wt p + 1 = n) : decode p ∈ board n := by
  rw [board_iff]; unfold wt at hp; simp only [decode]; omega

lemma enc_dec (hp : wt p + 1 = n) : encode n (decode p) = p := by
  unfold wt at hp
  apply dir_ext (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    <;> simp [encode, decode]; omega

lemma dec_enc (hx : x ∈ board n) : decode (encode n x) = x := by
  rw [board_iff] at hx
  apply Prod.ext <;> simp [encode, decode] <;> omega

lemma enc_inj : Set.InjOn (encode n) ↑(board n) := by
  intro x hx y hy h
  simpa only [dec_enc (show x ∈ board n from hx), dec_enc (show y ∈ board n from hy)]
    using congrArg decode h

def node (u : V) (i : Dir) := decode (u + ray i 1)
def edge (u : V) : Mat := univ.image (node u)

lemma mem_edge : x ∈ edge u ↔ ∃ i, node u i = x := by simp [edge]
lemma node_mem (u : V) (i : Dir) : node u i ∈ edge u := mem_edge.mpr ⟨i,rfl⟩
lemma node_wt (h : wt u + 2 = n) (i : Dir) : wt (u + ray i 1) + 1 = n := by
  rw [wt_add, wt_ray]; omega
lemma node_inj (u : V) : Function.Injective (node u) := by
  intro i j hij
  by_contra ne
  have e := congrArg (encode (wt u + 2)) hij
  unfold node at e
  rw [enc_dec (node_wt rfl i), enc_dec (node_wt rfl j)] at e
  have := congrFun e j
  simp only [Pi.add_apply, ray_here, ray_off ne] at this
  omega

lemma edge_card (u : V) : (edge u).card = 3 := by
  rw [edge, card_image_of_injective _ (node_inj u)]
  decide

lemma edge_eq (u : V) : edge u =
    insert (u 1 + u 2 + 2, u 1 + 1)
      (insert (u 1 + u 2 + 2, u 1 + 2) ({(u 1 + u 2 + 1, u 1 + 1)} : Mat)) := by
  have n0 : node u 0 = (u 1 + u 2 + 1, u 1 + 1) := by simp [node, decode, ray]
  have n1 : node u 1 = (u 1 + u 2 + 2, u 1 + 2) := by
    apply Prod.ext <;> simp [node, decode, ray]; omega
  have n2 : node u 2 = (u 1 + u 2 + 2, u 1 + 1) := by
    apply Prod.ext <;> simp [node, decode, ray]; omega
  ext z
  rw [mem_edge, mem_insert, mem_insert, mem_singleton, ← n0, ← n1, ← n2]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma triangle_iff : T ∈ triangles n ↔ ∃ u, wt u + 2 = n ∧ edge u = T := by
  unfold triangles
  constructor
  · intro ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    rw [mem_Icc] at hi hk
    let v : V := fun j => if j = 0 then n - i else if j = 1 then k - 1 else i - k - 1
    have hv : wt v + 2 = n := by simp [wt, v]; omega
    refine ⟨v,hv,?_⟩
    have he : v 1 + v 2 + 2 = i := by simp [v]; omega
    have hf : v 1 + 1 = k := by simp [v]; omega
    rw [edge_eq, he, show v 1 + v 2 + 1 = i - 1 by omega, show v 1 + 2 = k + 1 by omega, hf]
  · rintro ⟨v,hv,rfl⟩
    unfold wt at hv
    refine mem_image.mpr ⟨(v 1 + v 2 + 2, v 1 + 1),?_,?_⟩
    · exact mem_biUnion.mpr ⟨v 1 + v 2 + 2, mem_Icc.mpr ⟨by omega,by omega⟩,
        mem_image.mpr ⟨v 1 + 1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩⟩
    · rw [edge_eq]; rfl

lemma triangle_sub (ht : T ∈ triangles n) : T ⊆ board n := by
  obtain ⟨v,hv,rfl⟩ := triangle_iff.mp ht
  intro z hz
  obtain ⟨i,rfl⟩ := mem_edge.mp hz
  exact dec_mem (node_wt hv i)

end
end Fill

/-
Every step stays inside every stable superset. Conversely, a spanning set
can stop growing only when the whole board is present.
-/

namespace Fill
open Finset OMA.S_oeis_a295928
open Classical
noncomputable section

variable {n : ℕ} {A T : Mat} {C : V → Prop}

lemma one_move (n : ℕ) (A : Mat) :
    (greedy n A = A ∧ ∀ T ∈ triangles n, (A ∩ T).card ≠ 2) ∨
    (∃ T ∈ triangles n, (A ∩ T).card = 2 ∧ greedy n A = A ∪ T) := by
  unfold greedy
  split
  next t e =>
    exact Or.inr ⟨t, mem_toList.mp (List.mem_of_find?_eq_some e),
      by have hh := List.find?_some e; exact of_decide_eq_true hh,rfl⟩
  next e =>
    refine Or.inl ⟨rfl,fun T ht h => ?_⟩
    exact List.find?_eq_none.mp e T (mem_toList.mpr ht) (decide_eq_true h)

lemma greedy_upper (h : Stable n C) (ha : ∀ x ∈ A, C (encode n x)) :
    ∀ x ∈ greedy n A, C (encode n x) := by
  rcases one_move n A with ⟨e,_⟩ | ⟨T,ht,hc,e⟩
  · rwa [e]
  obtain ⟨u,hu,rfl⟩ := triangle_iff.mp ht
  have big : 1 < (A ∩ edge u).card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp big
  obtain ⟨ax,ex⟩ := mem_inter.mp hx
  obtain ⟨ay,ey⟩ := mem_inter.mp hy
  obtain ⟨i,rfl⟩ := mem_edge.mp ex
  obtain ⟨j,rfl⟩ := mem_edge.mp ey
  have hi := ha _ ax
  have hj := ha _ ay
  unfold node at hi hj
  rw [enc_dec (node_wt hu i)] at hi
  rw [enc_dec (node_wt hu j)] at hj
  rw [e]
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact ha _ hz
  obtain ⟨k,rfl⟩ := mem_edge.mp hz
  rw [node, enc_dec (node_wt hu k)]
  exact h u hu i j (fun eq => hxy (congrArg (node u) eq)) hi hj k

lemma closure_upper (h : Stable n C) (ha : ∀ x ∈ A, C (encode n x)) (r : ℕ) :
    ∀ x ∈ OMA.S_oeis_a295928.closure n r A, C (encode n x) := by
  induction r generalizing A with
  | zero => exact ha
  | succ r ih => exact ih (greedy_upper h ha)

lemma stable_no_move (h : ∀ T ∈ triangles n, (A ∩ T).card ≠ 2) :
    Stable n (fun p => decode p ∈ A) := by
  intro u hu i j ne hi hj k
  have ht := h (edge u) (triangle_iff.mpr ⟨u,hu,rfl⟩)
  have small : 1 < (A ∩ edge u).card :=
    one_lt_card.mpr ⟨node u i, mem_inter.mpr ⟨hi,node_mem _ _⟩, node u j,
      mem_inter.mpr ⟨hj,node_mem _ _⟩, (node_inj u).ne ne⟩
  have eq : A ∩ edge u = edge u := eq_of_subset_of_card_le inter_subset_right
    (by rw [edge_card]; omega)
  exact (mem_inter.mp (show node u k ∈ A ∩ edge u from eq.symm ▸ node_mem u k)).1

lemma reach (ha : A ⊆ board n) (h : Spans n (A.image (encode n)))
    (r : ℕ) (hr : (board n).card ≤ A.card + r) : OMA.S_oeis_a295928.closure n r A = board n := by
  induction r generalizing A with
  | zero =>
    rw [OMA.S_oeis_a295928.closure]; exact eq_of_subset_of_card_le ha (by omega)
  | succ r ih =>
    rw [OMA.S_oeis_a295928.closure]
    rcases one_move n A with ⟨e,stop⟩ | ⟨T,ht,hc,e⟩
    · have he : A = board n := by
        apply Subset.antisymm ha
        have full := h _ (stable_no_move stop) (by
          intro p hp
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
          simpa only [dec_enc (ha hx)])
        intro x hx
        simpa only [dec_enc hx] using full _ (enc_wt hx)
      rw [e]
      exact ih ha h (by rw [he]; omega)
    · rw [e]
      have gt : A.card < (A ∪ T).card := by
        have ct : T.card = 3 := by
          obtain ⟨u,_,rfl⟩ := triangle_iff.mp ht
          exact edge_card u
        have := card_union_add_card_inter A T
        omega
      apply ih (union_subset ha (triangle_sub ht)) _ (by omega)
      exact fun C hs ini => h C hs (fun _ hy => ini _ (image_mono (encode n) subset_union_left hy))

lemma basis_iff (hn : 0 < n) (ha : A ⊆ board n) :
    Good n 0 (A.image (encode n)) ↔
    A.card = n ∧ OMA.S_oeis_a295928.closure n (board n).card A = board n := by
  have sz : (A.image (encode n)).card = A.card :=
    card_image_of_injOn (enc_inj.mono ha)
  constructor
  · intro g
    have := g.size
    rw [sz, wt_zero, Nat.add_zero] at this
    exact ⟨this,reach ha g.spans _ (by omega)⟩
  · rintro ⟨card,full⟩
    refine of_spans ?_ (sz.trans card) ?_ hn
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact enc_wt (ha hx)
    · intro C h ini p hp
      have last := closure_upper h (A := A)
        (fun x hx => ini _ (mem_image_of_mem _ hx)) (board n).card
      rw [full] at last
      simpa only [enc_dec hp] using last _ (dec_mem hp)

def bases (n : ℕ) : Finset Seeds :=
  ((board n).image (encode n)).powerset.filter (Good n 0)

lemma mem_bases {S : Seeds} : S ∈ bases n ↔ Good n 0 S := by
  rw [bases, mem_filter, mem_powerset]
  refine ⟨And.right, fun g => ⟨?_,g⟩⟩
  intro x hx
  have hw := g.level x hx
  exact mem_image.mpr ⟨decode x,dec_mem hw,enc_dec hw⟩

lemma count_bases (hn : 0 < n) : a n = (bases n).card := by
  apply card_bij (fun A _ => A.image (encode n))
  · intro A ha
    rw [mem_filter, mem_powerset] at ha
    exact mem_bases.mpr ((basis_iff hn ha.1).mpr ha.2)
  · intro A ha B hb e
    rw [mem_filter, mem_powerset] at ha hb
    have inv (D : Mat) (hd : D ⊆ board n) : (D.image (encode n)).image decode = D := by
      rw [image_image]
      exact image_congr (g := id) (fun _ hx => dec_enc (hd hx)) |>.trans image_id
    exact (inv _ ha.1).symm.trans ((congrArg (image decode) e).trans (inv _ hb.1))
  · intro S hs
    have g := mem_bases.mp hs
    have sub : S.image decode ⊆ board n := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact dec_mem (g.level p hp)
    have e : (S.image decode).image (encode n) = S := by
      rw [image_image]
      exact image_congr (g := id) (fun _ hx => enc_dec (g.level _ hx)) |>.trans image_id
    refine ⟨S.image decode,mem_filter.mpr ⟨mem_powerset.mpr sub,(basis_iff hn sub).mp ?_⟩,e⟩
    rwa [e]

end
end Fill

/-
An i-block is a saturated triangle of b seeds such that all remaining seeds
are at least b layers higher in coordinate i. The whole basis is allowed.
Width is the size of the smallest block. A basis is an atom in direction i
when the smallest block is the entire basis.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n : ℕ} {i j : Dir} {S B D : Seeds} {p q : V}

structure Block (n : ℕ) (i : Dir) (S B : Seeds) : Prop where
  sub : B ⊆ S
  data : ∃ q, Good n q B ∧ ∀ x ∈ S, x ∉ B → q i + B.card ≤ x i

def width (n : ℕ) (i : Dir) (S : Seeds) : ℕ :=
  if h : ∃ k : ℕ, ∃ B, Block n i S B ∧ B.card = k then Nat.find h else 0

def Atom (n : ℕ) (i : Dir) (S : Seeds) := width n i S = S.card

lemma Good.whole (h : Good n p S) (i : Dir) : Block n i S S :=
  ⟨Subset.rfl,p,h,fun _ hx hn => (hn hx).elim⟩

lemma Good.first (h : Good n p S) (i : Dir) :
    ∃ B, Block n i S B ∧ B.card = width n i S := by
  have e : ∃ k : ℕ, ∃ B, Block n i S B ∧ B.card = k := ⟨_,_,h.whole i,rfl⟩
  rw [width,dif_pos e]
  exact Nat.find_spec e

lemma Block.minimal (h : Block n i S B) : width n i S ≤ B.card := by
  have e : ∃ k : ℕ, ∃ B, Block n i S B ∧ B.card = k := ⟨_,_,h,rfl⟩
  rw [width,dif_pos e]
  exact Nat.find_min' e ⟨_,h,rfl⟩

lemma Good.width_le (h : Good n p S) (i : Dir) : width n i S ≤ S.card :=
  (h.whole i).minimal

lemma Good.width_pos (h : Good n p S) (i : Dir) : 0 < width n i S := by
  obtain ⟨B,b,eq⟩ := h.first i
  obtain ⟨q,g,_⟩ := b.data
  exact eq ▸ card_pos.mpr g.nonempty

lemma Block.axis (h : Block n i S B) (g : Good n p S) (b : Good n q B) :
    q i = p i := by
  obtain ⟨u,gu,hi⟩ := h.data
  have hu : u = q := le_antisymm (b.valid gu.above) (gu.valid b.above)
  subst u
  apply le_antisymm
  · have a : Above (ray i (q i)) S := by
      intro x hx
      rw [ray_le]
      by_cases e : x ∈ B
      · exact b.above x e i
      · exact (Nat.le_add_right _ _).trans (hi x hx e)
    exact ray_le.mp (g.valid a)
  · exact b.valid (fun _ hx => g.above _ (h.sub hx)) i

lemma Block.high (h : Block n i S B) (g : Good n p S) {x : V} (hx : x ∈ S) (hn : x ∉ B) :
    p i + B.card ≤ x i := by
  obtain ⟨q,b,a⟩ := h.data
  rw [← h.axis g b]
  exact a x hx hn

lemma Good.max_coord (b : Good n q B) (i : Dir) {x : V} (hx : x ∈ B) :
    x i < q i + B.card := by
  obtain ⟨j,hij,_⟩ := third i i
  obtain ⟨k,hik,hjk⟩ := third i j
  have hxw := b.level x hx
  have hqw := b.size
  rw [wt_perm hij hik hjk] at hxw hqw
  have mj : q j ≤ x j := b.above x hx j
  have mk : q k ≤ x k := b.above x hx k
  omega

lemma Block.low (h : Block n i S B) (g : Good n p S) {x : V} (hx : x ∈ B) :
    x i < p i + B.card := by
  obtain ⟨q,b,_⟩ := h.data
  rw [← h.axis g b]
  exact b.max_coord i hx

lemma Block.mono (h : Block n i S B) (g : Good n p S) (d : Block n i S D)
    (e : B.card ≤ D.card) : B ⊆ D := by
  intro x hx
  by_contra hn
  have := h.low g hx
  have := d.high g (h.sub hx) hn
  omega

lemma Block.trans (h : Block n i S B) (d : Block n i B D) : Block n i S D := by
  obtain ⟨q,b,a⟩ := h.data
  obtain ⟨r,c,t⟩ := d.data
  refine ⟨d.sub.trans h.sub, r,c,?_⟩
  intro x hx hn
  by_cases e : x ∈ B
  · exact t x e hn
  · rw [d.axis b c]
    exact le_trans (Nat.add_le_add_left (card_le_card d.sub) _) (a x hx e)

lemma Block.shrink (h : Block n i S D) (ds : D ⊆ B) (bs : B ⊆ S) : Block n i B D := by
  obtain ⟨q,g,a⟩ := h.data
  exact ⟨ds,q,g,fun x hx => a x (bs hx)⟩

lemma Block.first_iff (h : Block n i S B) (g : Good n p S) :
    B.card = width n i S ↔ Atom n i B := by
  obtain ⟨q,b,_⟩ := h.data
  constructor
  · intro e
    obtain ⟨D,d,ed⟩ := b.first i
    exact le_antisymm (b.width_le _) (by rw [e,← ed]; exact (h.trans d).minimal)
  · intro a
    obtain ⟨D,d,ed⟩ := g.first i
    have ds := d.mono g h (ed.le.trans h.minimal)
    have := (d.shrink ds h.sub).minimal
    unfold Atom at a
    exact le_antisymm (by omega) h.minimal

lemma Block.unique (h : Block n i S B) (g : Good n p S) (d : Block n i S D)
    (e : B.card = D.card) : B = D := eq_of_subset_of_card_le (h.mono g d e.le) e.ge

lemma Block.rest (h : Block n i S B) (g : Good n p S) (lt : B.card < S.card) :
    Good n (p + ray i B.card) (S \ B) := by
  have cs := card_sdiff_of_subset h.sub
  have hs : (S \ B).Nonempty := card_pos.mp (by omega)
  apply (g.restrict sdiff_subset hs (r := p + ray i B.card) ?_).2
  · have := g.size
    rw [wt_add,wt_ray]; omega
  · intro x hx k
    obtain ⟨xl,xn⟩ := mem_sdiff.mp hx
    by_cases e : k = i
    · subst k; simpa only [Pi.add_apply,ray_here] using h.high g xl xn
    · simpa only [Pi.add_apply,ray_off (Ne.symm e),Nat.add_zero] using g.above _ xl k

lemma pure_ray (p q : V) (h : p ⊓ q = 0) :
    (∃ i, p = ray i (wt p)) ∨ (∃ j, q = ray j (wt q)) := by
  have h0 : min (p 0) (q 0) = 0 := congrFun h 0
  have h1 : min (p 1) (q 1) = 0 := congrFun h 1
  have h2 : min (p 2) (q 2) = 0 := congrFun h 2
  have a (r : V) (i : Dir) (e : r i = wt r) : ∃ j, r = ray j (wt r) := by
    exact ⟨i,(eq_wt (ray_le.mpr e.ge) (wt_ray _ _).ge).symm⟩
  by_contra! no
  obtain ⟨hp,hq⟩ := no
  have f (r : V) (d : ∀ i, r ≠ ray i (wt r)) (i : Dir) : r i ≠ wt r :=
    fun e => (a r i e).elim d
  have := f p hp 0
  have := f p hp 1
  have := f p hp 2
  have := f q hq 0
  have := f q hq 1
  have := f q hq 2
  unfold wt at *
  omega

lemma axis_cut {A : Seeds} (ga : Good n p A) (gb : Good n q B) (hm : p ⊓ q = 0)
    (he : wt (p ⊔ q) = n) (hr : p = ray i (wt p)) : width n i (A ∪ B) < (A ∪ B).card := by
  have es : wt p = B.card := by
    have t := wt_lattice p q
    rw [hm,wt_zero] at t
    have := gb.size
    omega
  have pi : p i = B.card := by
    exact (congrFun hr i).trans ((ray_here i _).trans es)
  have qi : q i = 0 := by
    have d : min (p i) (q i) = 0 := congrFun hm i
    have := card_pos.mpr gb.nonempty
    omega
  have cut : Block n i (A ∪ B) B := by
    refine ⟨subset_union_right,q,gb,?_⟩
    intro x hx hn
    rw [qi,zero_add,← pi]
    exact ga.above x ((mem_union.mp hx).resolve_right hn) i
  apply lt_of_le_of_lt cut.minimal
  rw [card_union_of_disjoint (disj ga gb he)]
  have := card_pos.mpr ga.nonempty
  omega

lemma Good.has_cut (g : Good n 0 S) (big : 1 < S.card) : ∃ i, width n i S < S.card := by
  generalize ho : (0 : V) = o at g
  cases g with
  | point => simp at big
  | @join p q A B ga gb he =>
    rcases pure_ray p q ho.symm with ⟨i,h⟩ | ⟨i,h⟩
    · exact ⟨i,axis_cut ga gb ho.symm he h⟩
    · rw [union_comm]
      exact ⟨i,axis_cut gb ga ((inf_comm q p).trans ho.symm)
        (by rw [sup_comm]; exact he) h⟩

end
end Fill

/-
Intersecting proper blocks in distinct directions must cover the basis
by sparsity in the remaining corner. This forces a smaller block in the
second direction. Thus the least proper blocks are disjoint. The side test
then counts exactly which offsets prevent a cut on another axis.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n : ℕ} {i j : Dir} {S B D : Seeds} {p q : V}

lemma Block.disjoint_min (h : Block n i S B) (g : Good n p S) (lt : B.card < S.card)
    (ne : i ≠ j) (d : Block n j S D) (ed : D.card = width n j S) (ld : D.card < S.card) :
    Disjoint B D := by
  by_contra no
  have cp : 0 < (B ∩ D).card := card_pos.mpr (by
    rw [disjoint_left] at no
    push Not at no
    obtain ⟨x,hx,hy⟩ := no
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
  have cs := card_union_add_card_inter B D
  have cg := g.size
  have cov : S ⊆ B ∪ D := by
    by_contra hn
    have hn' := sdiff_nonempty.mpr hn
    have cu := card_sdiff_of_subset (union_subset h.sub d.sub)
    let r := p + ray i B.card + ray j D.card
    have lr : Above r (S \ (B ∪ D)) := by
      intro x hx k
      obtain ⟨hs,hu⟩ := mem_sdiff.mp hx
      have hi := h.high g hs (fun e => hu (mem_union_left _ e))
      have hj := d.high g hs (fun e => hu (mem_union_right _ e))
      by_cases ki : k = i
      · subst k; simpa only [r, Pi.add_apply,ray_here,ray_off (Ne.symm ne),Nat.add_zero] using hi
      by_cases kj : k = j
      · subst k; simpa only [r, Pi.add_apply,ray_here,ray_off ne,Nat.add_zero] using hj
      · simpa only [r, Pi.add_apply,ray_off (Ne.symm ki),ray_off (Ne.symm kj),Nat.add_zero]
          using g.above x hs k
    have cr := (g.restrict sdiff_subset hn' lr).1
    simp only [r, wt_add, wt_ray] at cr
    omega
  have ueq := Subset.antisymm (union_subset h.sub d.sub) cov
  rw [ueq] at cs
  obtain ⟨q,b,_⟩ := h.data
  have pq : p ≤ q := b.valid (fun x hx => g.above x (h.sub hx))
  have qu : q ≤ p + ray j D.card := by
    apply (d.rest g ld).valid
    intro x hx
    obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
    exact b.above x ((mem_union.mp (cov xs)).resolve_right xd)
  have fixed (l : Dir) (hjl : j ≠ l) : q l = p l := by
    apply le_antisymm _ (pq l)
    simpa only [Pi.add_apply,ray_off hjl,Nat.add_zero] using qu l
  have csd := card_sdiff_of_subset h.sub
  have qj : q j = p j + (S \ B).card := by
    obtain ⟨k,hik,hjk⟩ := third i j
    have cb := b.size
    rw [wt_perm ne hik hjk] at cg cb
    rw [fixed i (Ne.symm ne),fixed k hjk] at cb
    omega
  have cut : Block n j S (S \ B) := by
    refine ⟨sdiff_subset,_,h.rest g lt,?_⟩
    intro x hx hn
    have mem : x ∈ B := by by_contra e; exact hn (mem_sdiff.mpr ⟨hx,e⟩)
    rw [Pi.add_apply,ray_off ne,Nat.add_zero,← qj]
    exact b.above x mem j
  have := cut.minimal
  omega

lemma Good.width_add (g : Good n p S) (ne : i ≠ j)
    (hi : width n i S < S.card) (hj : width n j S < S.card) :
    width n i S + width n j S ≤ S.card := by
  obtain ⟨B,h,eb⟩ := g.first i
  obtain ⟨D,d,ed⟩ := g.first j
  have dis := h.disjoint_min g (by omega) ne d ed (by omega)
  have cs := card_le_card (union_subset h.sub d.sub)
  rwa [card_union_of_disjoint dis, eb, ed] at cs

lemma Block.side_test (h : Block n i S B) (g : Good n p S) (lt : B.card < S.card)
    (b : Good n q B) (ne : i ≠ j) :
    Atom n j S ↔ q j < p j + width n j (S \ B) := by
  have a := h.rest g lt
  have ej : (p + ray i B.card) j = p j := by rw [Pi.add_apply,ray_off ne,Nat.add_zero]
  constructor
  · intro atom
    by_contra! ge
    obtain ⟨D,d,ed⟩ := a.first j
    obtain ⟨r,rd,hr⟩ := d.data
    have dr : Block n j S D := by
      refine ⟨d.sub.trans sdiff_subset,r,rd,?_⟩
      intro x hx hn
      by_cases mem : x ∈ B
      · rw [d.axis a rd,ej,ed]
        exact le_trans ge (b.above _ mem j)
      · exact hr x (mem_sdiff.mpr ⟨hx,mem⟩) hn
    have := dr.minimal
    have := card_le_card d.sub
    have := card_sdiff_of_subset h.sub
    have := card_pos.mpr b.nonempty
    unfold Atom at atom
    omega
  · intro small
    by_contra notAtom
    obtain ⟨D,d,ed⟩ := g.first j
    have ld : D.card < S.card := by
      have := g.width_le j
      unfold Atom at notAtom
      omega
    have dis := h.disjoint_min g lt ne d ed ld
    have ds := subset_sdiff.mpr ⟨d.sub,dis.symm⟩
    have w := (d.shrink ds sdiff_subset).minimal
    have high : ray j (p j + D.card) ≤ q := by
      apply b.valid
      intro x hx
      exact ray_le.mpr (d.high g (h.sub hx) (disjoint_left.mp dis hx))
    have := ray_le.mp high
    omega

end
end Fill

/-
Translation preserves the recursive class and its least block sizes.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n m : ℕ} {i : Dir} {S B : Seeds} {p q r : V}

def shift (r : V) (S : Seeds) := S.image (r + ·)

lemma plus_inj (r : V) : Function.Injective (r + ·) := by
  intro u v e
  funext j
  exact Nat.add_left_cancel (congrFun e j)

lemma shift_inj (r : V) : Function.Injective (shift r) := image_injective (plus_inj r)

@[simp] lemma shift_card (r : V) (S : Seeds) : (shift r S).card = S.card :=
  card_image_of_injective _ (plus_inj r)

@[simp] lemma mem_shift {x : V} : r + x ∈ shift r S ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    exact (plus_inj _ eq) ▸ hz
  · exact fun hx => mem_image_of_mem _ hx

lemma Good.lift (g : Good m p S) (e : wt r + m = n) :
    Good n (r + p) (shift r S) := by
  induction g with
  | point x h =>
    rw [shift,image_singleton]
    exact .point _ (by rw [wt_add]; omega)
  | join _ _ h ia ib =>
    rw [← inf_add,shift,image_union]
    exact .join ia ib (by rw [sup_add,wt_add,h,e])

lemma Good.unlift (g : Good n p S) (le : r ≤ p) (e : wt r + m = n) :
    ∃ q T, p = r + q ∧ S = shift r T ∧ Good m q T := by
  induction g with
  | point x h =>
    let y : V := fun i => x i - r i
    have ey : x = r + y := by
      funext d
      exact (Nat.add_sub_of_le (le d)).symm
    refine ⟨y,{y},ey,by rw [shift, image_singleton,← ey],.point _ ?_⟩
    rw [ey,wt_add] at h
    omega
  | @join p q A D ga gd h ia id =>
    obtain ⟨v,T,rfl,rfl,gv⟩ := ia (le_trans le inf_le_left)
    obtain ⟨w,U,rfl,rfl,gw⟩ := id (le_trans le inf_le_right)
    rw [sup_add,wt_add] at h
    exact ⟨_,_,inf_add v w r,by simp only [shift, image_union],.join gv gw (by omega)⟩

lemma Good.origin (g : Good n r S) (e : wt r + m = n) :
    ∃ A, Good m 0 A ∧ shift r A = S := by
  obtain ⟨q,T,eq,et,gt⟩ := g.unlift le_rfl e
  have z : q = 0 := plus_inj r (eq.symm.trans (add_zero r).symm)
  exact ⟨T,z ▸ gt,et.symm⟩

lemma Block.lift (h : Block m i S B) (e : wt r + m = n) :
    Block n i (shift r S) (shift r B) := by
  obtain ⟨q,g,d⟩ := h.data
  refine ⟨image_mono _ h.sub,_,g.lift e,?_⟩
  intro x hx hn
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have := d _ hy (fun hb => hn (mem_shift.mpr hb))
  rw [shift_card, Pi.add_apply,Pi.add_apply]
  omega

lemma Block.unlift (h : Block n i (shift r S) B) (e : wt r + m = n) :
    ∃ D, Block m i S D ∧ B = shift r D := by
  obtain ⟨q,g,d⟩ := h.data
  have rq : r ≤ q := by
    apply g.valid
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (h.sub hx)
    exact fun k => Nat.le_add_right _ _
  obtain ⟨v,D,rfl,rfl,gv⟩ := g.unlift rq e
  have sub : D ⊆ S := (image_subset_image_iff (plus_inj r)).mp h.sub
  refine ⟨D,⟨sub,v,gv,?_⟩,rfl⟩
  intro x hx hn
  have hh := d (r+x) (mem_shift.mpr hx) (mt mem_shift.mp hn)
  rw [shift_card, Pi.add_apply,Pi.add_apply] at hh
  omega

lemma Good.width_shift (g : Good m p S) (e : wt r + m = n) (i : Dir) :
    width n i (shift r S) = width m i S := by
  obtain ⟨B,hb,eb⟩ := g.first i
  obtain ⟨D,hd,ed⟩ := (g.lift e).first i
  obtain ⟨U,hu,rfl⟩ := hd.unlift e
  have a := (hb.lift e).minimal
  rw [shift_card] at ed a
  have := hu.minimal
  omega

lemma Good.atom_shift (g : Good m p S) (e : wt r + m = n) (i : Dir) :
    Atom n i (shift r S) ↔ Atom m i S := by
  rw [Atom,Atom,g.width_shift e,shift_card]

end
end Fill

/-
A basis of least width b in direction i is specified uniquely by its
i-atom of size b, a core of size m, and a position from 0 through m.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {n m b s t : ℕ} {i : Dir} {S B A B' A' : Seeds} {p q r : V}

lemma Good.card_zero (g : Good n 0 S) : S.card = n := by simpa using g.size

def atoms (i : Dir) (n : ℕ) := (bases n).filter (Atom n i)

lemma mem_atoms : B ∈ atoms i b ↔ Good b 0 B ∧ Atom b i B := by
  rw [atoms,mem_filter,mem_bases]

structure Axes where
  i : Dir
  j : Dir
  k : Dir
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Axes

variable (f : Axes)

def off (m s : ℕ) := ray f.j s + ray f.k (m-s)

@[simp] lemma off_i (m s : ℕ) : f.off m s f.i = 0 := by
  simp only [off,Pi.add_apply,ray_off f.ij.symm,ray_off f.ik.symm,Nat.add_zero]

@[simp] lemma off_j (m s : ℕ) : f.off m s f.j = s := by
  simp only [off,Pi.add_apply,ray_here,ray_off f.jk.symm,Nat.add_zero]

@[simp] lemma off_k (m s : ℕ) : f.off m s f.k = m - s := by
  simp only [off,Pi.add_apply,ray_off f.jk,ray_here,Nat.zero_add]

lemma off_wt (hs : s ≤ m) : wt (f.off m s) = m := by
  rw [off,wt_add,wt_ray,wt_ray]; omega

lemma off_rep (hi : p f.i = 0) (hw : wt p = m) :
    ∃ s ≤ m, f.off m s = p := by
  refine ⟨p f.j,(coord _ _).trans hw.le,?_⟩
  rw [wt_perm f.ij f.ik f.jk] at hw
  apply dir_ext f.ij f.ik f.jk
  · rw [off_i,hi]
  · rw [off_j]
  · rw [off_k]; omega

def glue (b m : ℕ) (B A : Seeds) (s : ℕ) :=
  shift (ray f.i b) A ∪ shift (f.off m s) B

lemma built (e : b + m = n) (hb : B ∈ atoms f.i b) (ha : A ∈ bases m)
    (hs : s ≤ m) :
    let U := f.glue b m B A s
    let L := shift (f.off m s) B
    Good n 0 U ∧ Block n f.i U L ∧ width n f.i U = b ∧
      Good n (f.off m s) L ∧ U \ L = shift (ray f.i b) A := by
  obtain ⟨gb,ab⟩ := mem_atoms.mp hb
  have ga := mem_bases.mp ha
  have el : wt (f.off m s) + b = n := by rw [off_wt _ hs]; omega
  have eu : wt (ray f.i b) + m = n := by rw [wt_ray,e]
  have gl := gb.lift el
  have gu := ga.lift eu
  rw [add_zero] at gl gu
  have hi : ray f.i b ⊓ f.off m s = 0 := inf_ray (f.off_i _ _)
  have hu : wt (ray f.i b ⊔ f.off m s) = n := by
    have := wt_lattice (ray f.i b) (f.off m s)
    rw [hi,wt_zero,wt_ray,off_wt _ hs] at this
    omega
  have g := Good.join gu gl hu
  rw [hi] at g
  have block : Block n f.i (f.glue b m B A s) (shift (f.off m s) B) := by
    refine ⟨subset_union_right,_,gl,?_⟩
    intro x hx hn
    rw [off_i,zero_add,shift_card,gb.card_zero]
    exact ray_le.mp (gu.above x ((mem_union.mp hx).resolve_right hn))
  have w := (block.first_iff g).mpr ((gb.atom_shift el _).mpr ab)
  rw [shift_card,gb.card_zero] at w
  exact ⟨g,block,w.symm,gl,union_sdiff_cancel_right (disj gu gl hu)⟩

lemma glue_side (e : b + m = n) (hm : 0 < m) (hb : B ∈ atoms f.i b)
    (ha : A ∈ bases m) (hs : s ≤ m) {l : Dir} (h : f.i ≠ l) :
    Atom n l (f.glue b m B A s) ↔ f.off m s l < width m l A := by
  obtain ⟨g,bl,w,gl,u⟩ := f.built e hb ha hs
  have sz : (shift (f.off m s) B).card < (f.glue b m B A s).card := by
    rw [shift_card,(mem_atoms.mp hb).1.card_zero,g.card_zero]; omega
  have eu : wt (ray f.i b) + m = n := by rw [wt_ray,e]
  rw [bl.side_test g sz gl h,u,(mem_bases.mp ha).width_shift eu,Pi.zero_apply,Nat.zero_add]

lemma glue_inj (e : b + m = n) (hb : B ∈ atoms f.i b) (ha : A ∈ bases m) (hs : s ≤ m)
    (hb' : B' ∈ atoms f.i b) (ha' : A' ∈ bases m) (ht : t ≤ m)
    (eq : f.glue b m B A s = f.glue b m B' A' t) : B = B' ∧ A = A' ∧ s = t := by
  obtain ⟨g,h,_,gl,u⟩ := f.built e hb ha hs
  obtain ⟨_,h',_,gl',u'⟩ := f.built e hb' ha' ht
  rw [← eq] at h' u'
  have be := h.unique g h' (by
    rw [shift_card,shift_card,(mem_atoms.mp hb).1.card_zero,(mem_atoms.mp hb').1.card_zero])
  rw [be] at gl u
  have oe := le_antisymm (gl'.valid gl.above) (gl.valid gl'.above)
  have st : s = t := by simpa only [off_j] using congrFun oe f.j
  subst t
  exact ⟨shift_inj _ be,shift_inj _ (u.symm.trans u'),rfl⟩

lemma glue_surj (e : b + m = n) (hm : 0 < m) (g : Good n 0 S)
    (w : width n f.i S = b) :
    ∃ B ∈ atoms f.i b, ∃ A ∈ bases m, ∃ s ≤ m, f.glue b m B A s = S := by
  obtain ⟨D,bd,ed⟩ := g.first f.i
  obtain ⟨q,gq,_⟩ := bd.data
  have ce : D.card = b := ed.trans w
  have eq : wt q + b = n := by have := gq.size; omega
  have eu : wt (ray f.i b) + m = n := by rw [wt_ray,e]
  have gu := bd.rest g (by rw [g.card_zero]; omega)
  rw [zero_add,ce] at gu
  obtain ⟨B,gb,eb⟩ := gq.origin eq
  obtain ⟨A,ga,ea⟩ := gu.origin eu
  obtain ⟨s,hs,es⟩ := f.off_rep (bd.axis g gq) (show wt q = m by omega)
  have ab := (bd.first_iff g).mp ed
  have a : Atom b f.i B := (gb.atom_shift eq _).mp (eb.symm ▸ ab)
  refine ⟨B,mem_atoms.mpr ⟨gb,a⟩,A,mem_bases.mpr ga,s,hs,?_⟩
  rw [glue,es,ea,eb,sdiff_union_of_subset bd.sub]

end Axes
end
end Fill

/-
Use real-valued counts. Each convolution involves only positive indices.
The contribution lemma transfers a weighted sum through the cut bijection.
-/
namespace Fill
open Finset
open Classical
noncomputable section

abbrev SeqR := ℕ → ℝ
def conv (u v : SeqR) (n : ℕ) := ∑ k ∈ Ico 1 n, u k * v (n-k)
def total (n : ℕ) : ℝ := (bases n).card
def single (i : Dir) (n : ℕ) : ℝ := (atoms i n).card
def widths (i : Dir) (n : ℕ) : ℝ := ∑ S ∈ bases n, (width n i S : ℝ)
def pair (i j : Dir) (n : ℕ) : ℝ :=
  ∑ S ∈ bases n, if Atom n i S ∧ Atom n j S then 1 else 0
def weighted (i j : Dir) (n : ℕ) : ℝ :=
  ∑ S ∈ bases n, if Atom n i S ∧ ¬ Atom n j S then (width n j S : ℝ) - 1 else 0

lemma conv_swap (u v w : SeqR) : conv u (conv v w) = conv v (conv u w) := by
  funext n
  have ex (u v : SeqR) : conv u (conv v w) n =
      ∑ k ∈ Ico 1 n, ∑ m ∈ Ico 1 n,
        if k + m < n then u k * (v m * w (n - (k + m))) else 0 := by
    unfold conv
    apply sum_congr rfl
    intro k hk
    rw [← sum_filter,show (Ico 1 n).filter (fun m => k + m < n) = Ico 1 (n-k) by
      ext m; simp only [mem_filter,mem_Ico]; omega,mul_sum]
    simp only [Nat.sub_sub]
  rw [ex,ex v u,sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro m _
  rw [Nat.add_comm m k,mul_left_comm]

lemma conv_add (u v w : SeqR) :
    conv u (fun n => v n + w n) = fun n => conv u v n + conv u w n := by
  funext n
  simp only [conv,mul_add,sum_add_distrib]

lemma conv_scale (a : ℝ) (u v : SeqR) :
    conv u (fun n => a * v n) = fun n => a * conv u v n := by
  funext n
  unfold conv
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma conv_eq_at {u v w z : SeqR} {n : ℕ}
    (h : ∀ k, 0 < k → k < n → u k = w k)
    (j : ∀ k, 0 < k → k < n → v k = z k) : conv u v n = conv w z n := by
  apply sum_congr rfl
  intro k hk
  rw [mem_Ico] at hk
  rw [h k (by omega) (by omega),j (n-k) (by omega) (by omega)]

namespace Axes

variable (f : Axes)

lemma sum_glue {n b m : ℕ} (e : b + m = n) (hm : 0 < m) (F : Seeds → ℝ) :
    (∑ S ∈ bases n, if width n f.i S = b then F S else 0) =
    ∑ B ∈ atoms f.i b, ∑ A ∈ bases m, ∑ s ∈ range (m+1), F (f.glue b m B A s) := by
  rw [← sum_filter]
  let D := atoms f.i b ×ˢ (bases m ×ˢ range (m+1))
  let G := fun t : Seeds × Seeds × ℕ => f.glue b m t.1 t.2.1 t.2.2
  have mem (u : Seeds × Seeds × ℕ) :
      u ∈ D ↔ u.1 ∈ atoms f.i b ∧ u.2.1 ∈ bases m ∧ u.2.2 ≤ m := by
    simp only [D,mem_product,mem_range,Nat.lt_succ_iff]
  symm
  calc
    _ = ∑ u ∈ D, F (G u) := by simp only [D,G,sum_product]
    _ = _ := by
      apply sum_bij (fun u _ => G u)
      · intro u hu
        obtain ⟨hb,ha,hs⟩ := (mem u).mp hu
        obtain ⟨g,_,w,_⟩ := f.built e hb ha hs
        exact mem_filter.mpr ⟨mem_bases.mpr g,w⟩
      · intro u hu v hv eq
        obtain ⟨hb,ha,hs⟩ := (mem u).mp hu
        obtain ⟨hb',ha',hs'⟩ := (mem v).mp hv
        obtain ⟨eb,ea,es⟩ := f.glue_inj e hb ha hs hb' ha' hs' eq
        exact Prod.ext eb (Prod.ext ea es)
      · intro S h
        obtain ⟨hs,w⟩ := mem_filter.mp h
        obtain ⟨B,hb,A,ha,s,hs,eq⟩ := f.glue_surj e hm (mem_bases.mp hs) w
        exact ⟨(B,A,s),(mem _).mpr ⟨hb,ha,hs⟩,eq⟩
      · intros; rfl

lemma proper_sum (n : ℕ) (F : Seeds → ℝ) :
    (∑ S ∈ bases n, if Atom n f.i S then 0 else F S) =
    ∑ b ∈ Ico 1 n, ∑ B ∈ atoms f.i b, ∑ A ∈ bases (n-b),
      ∑ s ∈ range (n-b+1), F (f.glue b (n-b) B A s) := by
  calc
    _ = ∑ S ∈ bases n, ∑ b ∈ Ico 1 n, if width n f.i S = b then F S else 0 := by
      apply sum_congr rfl
      intro S hs
      have g := mem_bases.mp hs
      have a := g.width_le f.i
      have d := g.width_pos f.i
      have c := g.card_zero
      simp only [sum_ite_eq,mem_Ico,Atom]
      by_cases a1 : width n f.i S = S.card
      · have a2 : ¬(1 ≤ width n f.i S ∧ width n f.i S < n) := by omega
        simp [a1, c]
      · have a2 : 1 ≤ width n f.i S ∧ width n f.i S < n := by omega
        simp [a1, a2]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [mem_Ico] at hb
      exact f.sum_glue (by omega) (by omega) F

lemma contribution (n : ℕ) (F : Seeds → ℝ) (u : SeqR) (h : ℕ → Seeds → ℝ)
    (test : ∀ b m, b + m = n → 0 < m →
      ∀ B ∈ atoms f.i b, ∀ A ∈ bases m,
        (∑ s ∈ range (m+1), F (f.glue b m B A s)) = u b * h m A) :
    (∑ S ∈ bases n, if Atom n f.i S then 0 else F S) =
    conv (fun b => u b * single f.i b) (fun m => ∑ A ∈ bases m, h m A) n := by
  rw [f.proper_sum]
  apply sum_congr rfl
  intro b hb
  rw [mem_Ico] at hb
  let m := n-b
  calc
    _ = ∑ _B ∈ atoms f.i b, ∑ A ∈ bases m, u b * h m A := by
      apply sum_congr rfl
      intro B hB
      exact sum_congr rfl (test b m (by unfold m; omega) (by unfold m; omega) B hB)
    _ = _ := by simp only [← mul_sum,sum_const,nsmul_eq_mul,single]; ring

end Axes
end
end Fill

/-
A core of size m allows m+1 positions. If a second direction must be
indivisible, the number of allowed positions is its width on the core.
Summing widths and interchanging the two cut sizes gives eq_one.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {i j : Dir} {n : ℕ}

lemma axes_from (i : Dir) : ∃ f : Axes, f.i = i := by
  obtain ⟨j,hij,_⟩ := third i i
  obtain ⟨k,hik,hjk⟩ := third i j
  exact ⟨⟨i,j,k,hij,hik,hjk⟩,rfl⟩

lemma axes_two (ne : i ≠ j) : ∃ f : Axes, f.i = i ∧ f.j = j := by
  obtain ⟨k,hik,hjk⟩ := third i j
  exact ⟨⟨i,j,k,ne,hik,hjk⟩,rfl,rfl⟩

def slots (n : ℕ) : ℝ := ((n : ℝ) + 1) * total n
def times (u : SeqR) (n : ℕ) : ℝ := (n : ℝ) * u n
def less (u : SeqR) (n : ℕ) : ℝ := ((n : ℝ) - 1) * u n

lemma single_sum (i : Dir) (n : ℕ) :
    single i n = ∑ S ∈ bases n, if Atom n i S then 1 else 0 := by
  rw [sum_boole]; rfl

lemma total_sum (n : ℕ) : total n = ∑ _S ∈ bases n, (1 : ℝ) := by
  simp [total]

lemma slot_sum (n : ℕ) : (∑ _A ∈ bases n, ((n : ℝ)+1)) = slots n := by
  rw [sum_const,nsmul_eq_mul,slots,total,mul_comm]

lemma total_split (i : Dir) (n : ℕ) :
    total n = single i n + conv (single i) slots n := by
  obtain ⟨f,rfl⟩ := axes_from i
  have h := f.contribution n (fun _ => 1) (fun _ => 1) (fun m _ => (m : ℝ)+1)
    (by intros; simp)
  simp only [one_mul, slot_sum] at h
  rw [total_sum,single_sum,← h,← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases t : Atom n f.i S <;> simp [t]

lemma single_eq (i j : Dir) : single i = single j := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : conv (single i) slots n = conv (single j) slots n :=
      conv_eq_at (fun k _ h => ih k h) (fun _ _ _ => rfl)
    linarith [total_split i n,total_split j n]

lemma widths_split (i : Dir) :
    widths i = fun n => times (single i) n + conv (times (single i)) slots n := by
  funext n
  obtain ⟨f,rfl⟩ := axes_from i
  have h := f.contribution n (fun S => (width n f.i S : ℝ)) (fun k => k)
    (fun m _ => (m : ℝ)+1) (by
      intro b m e hm B hb A ha
      calc
        _ = ∑ _s ∈ range (m+1), (b : ℝ) := by
          apply sum_congr rfl
          intro s hs
          rw [(f.built e hb ha (Nat.lt_succ_iff.mp (mem_range.mp hs))).2.2.1]
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_comm])
  simp only [slot_sum] at h
  change widths f.i n = (n : ℝ) * single f.i n +
    conv (fun b => (b : ℝ) * single f.i b) slots n
  rw [widths,single_sum,← h,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  by_cases a : Atom n f.i S
  · have e : width n f.i S = n := a.trans (mem_bases.mp hs).card_zero
    simp [a,e]
  · simp [a]

lemma width_slots {m d : ℕ} (h : d ≤ m) :
    (∑ s ∈ range (m+1), if s < d then (1 : ℝ) else 0) = d := by
  rw [sum_boole,show (range (m+1)).filter (fun s => s < d) = range d by
    ext s; simp only [mem_filter,mem_range]; omega,card_range]

lemma second_split (ne : i ≠ j) (n : ℕ) (u : SeqR) :
    (∑ S ∈ bases n, if Atom n i S then 0 else
      if Atom n j S then u (width n i S) else 0) =
      conv (fun b => u b * single i b) (widths j) n := by
  obtain ⟨f,rfl,rfl⟩ := axes_two ne
  apply f.contribution n _ u (fun m A => width m f.j A)
  intro b m e hm B hb A ha
  have g := mem_bases.mp ha
  have w : width m f.j A ≤ m := (g.width_le _).trans g.card_zero.le
  rw [← width_slots w,mul_sum]
  apply sum_congr rfl
  intro s hs
  have sm := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have side := f.glue_side e hm hb ha sm f.ij
  rw [Axes.off_j] at side
  have size := (f.built e hb ha sm).2.2.1
  simp only [side,size,mul_ite,mul_one,mul_zero]

lemma pair_split (ne : i ≠ j) (n : ℕ) :
    single j n = pair i j n + conv (single i) (widths j) n := by
  have h := second_split ne n (fun _ => 1)
  simp only [one_mul] at h
  rw [single_sum,pair,← h,← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases a : Atom n i S <;> by_cases b : Atom n j S <;> simp [a,b]

lemma weighted_split (ne : i ≠ j) :
    weighted i j = conv (less (single j)) (widths i) := by
  funext n
  have h := second_split ne.symm n (fun k => (k : ℝ)-1)
  unfold less
  rw [weighted,← h]
  apply sum_congr rfl
  intro S _
  by_cases a : Atom n i S <;> by_cases b : Atom n j S <;> simp [a,b]

def oneCount := single 0
def twoCount := pair 0 1
def headCount := widths 0

lemma single_std (i : Dir) : single i = oneCount := single_eq _ _
lemma width_std (i : Dir) : widths i = headCount := by
  rw [headCount,widths_split i,widths_split 0,single_eq i 0]

lemma pair_std (ne : i ≠ j) : pair i j = twoCount := by
  funext n
  have h := pair_split ne n
  have h' := pair_split (i := 0) (j := 1) (by decide) n
  rw [single_std i,single_std j,width_std] at h
  rw [single_std 0,single_std 1,width_std] at h'
  unfold twoCount
  linarith

lemma eq_total : total = fun n => oneCount n + conv oneCount slots n := by
  funext n
  exact total_split 0 n

lemma eq_one_conv : conv oneCount headCount = conv (times oneCount) total := by
  have h : headCount = fun n =>
      times oneCount n + conv (times oneCount) slots n := widths_split 0
  rw [h,conv_add,conv_swap oneCount (times oneCount),eq_total,conv_add]
  have comm (u v : SeqR) : conv u v = conv v u := by
    funext n
    apply sum_bij (fun b _ => n-b)
    · intro b hb; rw [mem_Ico] at *; omega
    · intro b hb c hc e; rw [mem_Ico] at hb hc; omega
    · intro b hb; rw [mem_Ico] at hb
      exact ⟨n-b,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro b hb; rw [mem_Ico] at hb
      rw [Nat.sub_sub_self (by omega : b ≤ n),mul_comm]
  rw [comm oneCount (times oneCount)]

lemma eq_one (n : ℕ) :
    oneCount n = twoCount n + conv (times oneCount) total n := by
  have h := pair_split (i := 0) (j := 1) (by decide) n
  rw [single_std 0,single_std 1,width_std,eq_one_conv] at h
  exact h

end
end Fill

/-
With two forbidden cuts, the legal positions are an open interval.
If both cuts exist in the core their widths add to at most m and the
interval is empty. In all other cases its size gives places_formula.
The three counting sequences all start at 1 for side 1.
-/

namespace Fill
open Finset
open Classical
noncomputable section

variable {i j : Dir} {n : ℕ} {S : Seeds}

def places (i j : Dir) (n : ℕ) (S : Seeds) : ℝ :=
  ∑ s ∈ range (n+1), if s < width n i S ∧ n-s < width n j S then 1 else 0

lemma places_formula (ne : i ≠ j) (g : Good n 0 S) :
    places i j n S =
      ((n : ℝ)-1) * (if Atom n i S ∧ Atom n j S then 1 else 0) +
      (if Atom n i S ∧ ¬ Atom n j S then (width n j S : ℝ)-1 else 0) +
      (if Atom n j S ∧ ¬ Atom n i S then (width n i S : ℝ)-1 else 0) := by
  have ci := g.width_le i
  have cj := g.width_le j
  have ai := g.width_pos i
  have aj := g.width_pos j
  have sz := g.card_zero
  have fil : (range (n+1)).filter (fun s => s < width n i S ∧ n-s < width n j S) =
      Ioo (n-width n j S) (width n i S) := by
    ext s
    simp only [mem_filter,mem_range,mem_Ioo]
    omega
  rw [places,sum_boole,fil,Nat.card_Ioo]
  by_cases hi : Atom n i S
  · have ei : width n i S = n := hi.trans sz
    rw [ei,Nat.sub_sub_self (by omega : width n j S ≤ n),Nat.cast_sub aj,Nat.cast_one]
    by_cases hj : Atom n j S
    · have ej : width n j S = n := hj.trans sz
      simp [hi,hj,ej]
    · simp [hi,hj]
  · by_cases hj : Atom n j S
    · have ej : width n j S = n := hj.trans sz
      rw [ej,Nat.sub_self,Nat.sub_zero,Nat.cast_sub ai,Nat.cast_one]
      simp [hi,hj]
    · have b := g.width_add ne (by unfold Atom at hi; omega) (by unfold Atom at hj; omega)
      rw [show width n i S - (n-width n j S) - 1 = 0 by omega]
      simp [hi,hj]

lemma places_sum (ne : i ≠ j) (n : ℕ) :
    (∑ S ∈ bases n, places i j n S) =
    less (pair i j) n + weighted i j n + weighted j i n := by
  rw [less,pair,weighted,weighted,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun _ h => places_formula ne (mem_bases.mp h))

lemma Axes.all_cuts (f : Axes) (hn : 1 < n) :
    pair f.j f.k n = conv (single f.i) (fun m => ∑ A ∈ bases m, places f.j f.k m A) n := by
  let F : Seeds → ℝ := fun S => if Atom n f.j S ∧ Atom n f.k S then 1 else 0
  have eq : pair f.j f.k n = ∑ S ∈ bases n, if Atom n f.i S then 0 else F S := by
    apply sum_congr rfl
    intro S hs
    by_cases a : Atom n f.i S
    · have g := mem_bases.mp hs
      obtain ⟨l,h⟩ := g.has_cut (by rw [g.card_zero]; exact hn)
      have no : ¬(Atom n f.j S ∧ Atom n f.k S) := by
        rintro ⟨b,c⟩
        have hl : l = f.i ∨ l = f.j ∨ l = f.k := by
          have := f.ij
          have := f.ik
          have := f.jk
          unfold Dir at *
          omega
        unfold Atom at a b c
        rcases hl with rfl | rfl | rfl <;> omega
      simp [no,a]
    · simp [a,F]
  rw [eq]
  have e := f.contribution n F (fun _ => 1) (places f.j f.k) (by
    intro b m e hm B hb A ha
    rw [one_mul,places]
    apply sum_congr rfl
    intro s hs
    have sm := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have sj := f.glue_side e hm hb ha sm f.ij
    have sk := f.glue_side e hm hb ha sm f.ik
    rw [off_j] at sj
    rw [off_k] at sk
    simp only [F,sj,sk])
  simpa only [one_mul] using e

def gap (n : ℕ) := oneCount n - twoCount n

lemma eq_gap : gap = conv oneCount headCount := by
  rw [eq_one_conv]
  funext n
  exact sub_eq_of_eq_add' (eq_one n)

lemma weighted_std (ne : i ≠ j) :
    weighted i j = conv (less oneCount) headCount := by
  rw [weighted_split ne,single_std,width_std]

lemma eq_two (hn : 1 < n) :
    twoCount n = conv oneCount (less twoCount) n + 2 * conv (less oneCount) gap n := by
  let f : Axes := ⟨2,0,1,by decide,by decide,by decide⟩
  have h := f.all_cuts hn
  have h' : (fun m => ∑ A ∈ bases m, places f.j f.k m A) =
      (fun m => less twoCount m + 2 * conv (less oneCount) headCount m) := by
    funext m
    rw [places_sum f.jk,pair_std f.jk,weighted_std f.jk,weighted_std f.jk.symm]
    ring
  rw [h',pair_std f.jk,single_std,conv_add,conv_scale,
    conv_swap oneCount (less oneCount),← eq_gap] at h
  exact h

lemma total_one : total 1 = 1 := by
  have e : bases 1 = {{0}} := by
    ext S
    rw [mem_bases,mem_singleton]
    constructor
    · intro g
      have sub : S ⊆ {0} := by
        intro x hx
        rw [mem_singleton]
        have := g.level _ hx
        exact (eq_wt (show 0 ≤ x from fun _ => Nat.zero_le _) (by rw [wt_zero]; omega)).symm
      exact eq_of_subset_of_card_le sub (by rw [card_singleton,g.card_zero])
    · rintro rfl
      exact .point _ rfl
  simp [total,e]

lemma one_one : oneCount 1 = 1 := by
  have h := congrFun eq_total 1
  simpa [total_one,conv] using h.symm

lemma two_one : twoCount 1 = 1 := by
  simpa [conv,one_one] using (eq_one 1).symm

lemma gap_one : gap 1 = 0 := by rw [gap,one_one,two_one,sub_self]

lemma total_nonneg (n : ℕ) : 0 ≤ total n := Nat.cast_nonneg _
lemma one_nonneg (n : ℕ) : 0 ≤ oneCount n := Nat.cast_nonneg _

lemma one_le_total (n : ℕ) : oneCount n ≤ total n := by
  unfold oneCount single total atoms
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

lemma two_nonneg (n : ℕ) : 0 ≤ twoCount n := by
  unfold twoCount pair
  apply sum_nonneg
  intro _ _
  split <;> simp

lemma two_le_one (n : ℕ) : twoCount n ≤ oneCount n := by
  rw [oneCount,single_sum,twoCount,pair]
  apply sum_le_sum
  intro S _
  by_cases h : Atom n 0 S <;> simp [h]
  split <;> simp

lemma gap_nonneg (n : ℕ) : 0 ≤ gap n := sub_nonneg.mpr (two_le_one n)
lemma gap_le_one (n : ℕ) : gap n ≤ oneCount n := sub_le_self _ (two_nonneg n)

end
end Fill

/-
Divide each sequence by n factorial to obtain X, Y and Z.
Terms with one singleton piece control the preceding values.
-/
namespace Fill
open Finset Filter
noncomputable section

variable {n m k : ℕ}

lemma conv_two (u v : SeqR) : conv u v 2 = u 1 * v 1 := by
  rw [conv,show Ico 1 2 = ({1} : Finset ℕ) by decide,sum_singleton]

lemma conv_three (u v : SeqR) : conv u v 3 = u 1 * v 2 + u 2 * v 1 := by
  rw [conv,show Ico 1 3 = ({1,2} : Finset ℕ) by decide,sum_insert (by decide),sum_singleton]

lemma two_two : twoCount 2 = 0 := by
  rw [eq_two (by decide),conv_two,conv_two]
  norm_num [less]

lemma one_two : oneCount 2 = 1 := by
  rw [eq_one,conv_two,two_two]
  norm_num [times,one_one,total_one]

lemma total_two : total 2 = 3 := by
  rw [congrFun eq_total 2,conv_two]
  norm_num [slots,one_two,one_one,total_one]

lemma two_three : twoCount 3 = 0 := by
  rw [eq_two (by decide),conv_three,conv_three]
  norm_num [less,two_two,gap_one]

lemma one_three : oneCount 3 = 5 := by
  rw [eq_one,conv_three,two_three]
  norm_num [times,one_one,one_two,total_one,total_two]

lemma total_three : total 3 = 16 := by
  rw [congrFun eq_total 3,conv_three]
  norm_num [slots,one_two,one_one,one_three,total_one,total_two]

lemma gap_two : gap 2 = 1 := by rw [gap,one_two,two_two,sub_zero]
lemma gap_three : gap 3 = 5 := by rw [gap,one_three,two_three,sub_zero]

def fac (n : ℕ) : ℝ := n.factorial
def X (n : ℕ) := total n / fac n
def Y (n : ℕ) := oneCount n / fac n
def Z (n : ℕ) := twoCount n / fac n

lemma fac_pos (n : ℕ) : 0 < fac n := Nat.cast_pos.mpr (Nat.factorial_pos _)
lemma fac_succ (n : ℕ) : fac (n+1) = ((n : ℝ)+1) * fac n := by
  rw [fac,fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
lemma fac_pred (h : 0 < n) : fac n = n * fac (n-1) := by
  cases n with
  | zero => omega
  | succ n => rw [fac_succ,Nat.cast_succ,Nat.succ_sub_one]

lemma X_nn (n : ℕ) : 0 ≤ X n := div_nonneg (total_nonneg n) (fac_pos _).le
lemma Y_nn (n : ℕ) : 0 ≤ Y n := div_nonneg (one_nonneg n) (fac_pos _).le
lemma Z_nn (n : ℕ) : 0 ≤ Z n := div_nonneg (two_nonneg n) (fac_pos _).le
lemma total_X (n : ℕ) : total n = X n * fac n := (div_mul_cancel₀ _ (fac_pos n).ne').symm
lemma one_Y (n : ℕ) : oneCount n = Y n * fac n := (div_mul_cancel₀ _ (fac_pos n).ne').symm
lemma two_Z (n : ℕ) : twoCount n = Z n * fac n := (div_mul_cancel₀ _ (fac_pos n).ne').symm

lemma term_le {u v : SeqR} (hu : ∀ j, 0 < j → 0 ≤ u j) (hv : ∀ j, 0 < j → 0 ≤ v j)
    (e : k + m = n) (hk : 0 < k) (hm : 0 < m) : u k * v m ≤ conv u v n := by
  have h : u k * v (n-k) ≤ conv u v n := by
    unfold conv
    apply single_le_sum _ (mem_Ico.mpr (show 1 ≤ k ∧ k < n by omega))
    intro j hj
    rw [mem_Ico] at hj
    exact mul_nonneg (hu _ (by omega)) (hv _ (by omega))
  rwa [show n-k = m by omega] at h

lemma slots_nn (m : ℕ) : 0 ≤ slots m :=
  mul_nonneg (by positivity) (total_nonneg _)

lemma less_nn {u : SeqR} (h : ∀ k, 0 ≤ u k) (m : ℕ) (hm : 0 < m) : 0 ≤ less u m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_nonneg (sub_nonneg.mpr hm') (h m)

lemma X_step (hn : 0 < n) : X n ≤ X (n+1) := by
  have h := term_le (u := oneCount) (v := slots) (fun k _ => one_nonneg k)
    (fun m _ => slots_nn m) (show 1 + n = n+1 by omega) (by decide) hn
  rw [one_one,one_mul,slots] at h
  have hh : ((n : ℝ)+1) * total n ≤ total (n+1) := by
    rw [congrFun eq_total (n+1)]
    exact h.trans (le_add_of_nonneg_left (one_nonneg _))
  rw [X,X,div_le_div_iff₀ (fac_pos _) (fac_pos _),fac_succ]
  linarith only [mul_le_mul_of_nonneg_right hh (fac_pos n).le]

lemma X_mono (hm : 0 < m) (hmn : m ≤ n) : X m ≤ X n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (X_step (by omega))

lemma X_pos (hn : 0 < n) : 0 < X n := by
  apply lt_of_lt_of_le _ (X_mono (by decide : 0 < 1) hn)
  rw [X,total_one]; exact div_pos one_pos (fac_pos _)

lemma Y_step (hn : 1 ≤ n) : Y n ≤ 2 * Y (n+1) := by
  have h := term_le (u := times oneCount) (v := total)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (one_nonneg _))
    (fun m _ => total_nonneg m) (show n + 1 = n + 1 from rfl) hn (by decide)
  rw [times,total_one,mul_one] at h
  have hh : (n : ℝ) * oneCount n ≤ oneCount (n+1) := by
    rw [eq_one (n+1)]
    exact h.trans (le_add_of_nonneg_left (two_nonneg _))
  have e : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Y,Y,← mul_div_assoc,div_le_div_iff₀ (fac_pos _) (fac_pos _),fac_succ]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fac_pos n).le
  nlinarith [one_nonneg n]

lemma Z_step (hn : 3 ≤ n) : Z n ≤ 2 * Z (n+1) := by
  have h := term_le (u := oneCount) (v := less twoCount)
    (fun k _ => one_nonneg k) (less_nn two_nonneg)
    (show 1 + n = n+1 by omega) (by decide) (by omega)
  rw [one_one,one_mul,less] at h
  have hh : ((n : ℝ)-1) * twoCount n ≤ twoCount (n+1) := by
    rw [eq_two (by omega : 1 < n+1)]
    apply h.trans
    apply le_add_of_nonneg_right
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro k hk
    rw [mem_Ico] at hk
    exact mul_nonneg (less_nn one_nonneg _ (by omega)) (gap_nonneg _)
  have e : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Z,Z,← mul_div_assoc,div_le_div_iff₀ (fac_pos _) (fac_pos _),fac_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fac_pos n).le
  nlinarith [two_nonneg n]

end
end Fill

/-
An upper bound by all seed subsets suffices for the convolution tails.
The exponential series bounds the balanced case by a geometric sequence
with ratio exp(2)/8. For n ≥ 2k and k ≥ 4 the quantity n⁴ (n−k)! / n!
decreases in n. Summing over the smaller part gives tail_bound.
-/

namespace Fill
open Classical Finset Filter Real OMA.S_oeis_a295928
noncomputable section

variable {n k m : ℕ}

lemma board_size (k : ℕ) : (board k).card * 2 ≤ (k+1)*k := by
  have h : (board k).card ≤ ∑ j ∈ range k, (j+1) := by
    unfold board
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro j _
    refine card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  have hh := sum_range_id_mul_two (k+1)
  rw [sum_range_succ', Nat.add_zero,Nat.add_sub_cancel] at hh
  exact (Nat.mul_le_mul_right 2 h).trans hh.le

lemma total_upper (k : ℕ) :
    total k * fac k ≤ ((2*((k : ℝ)+1))^2/8)^k := by
  let U := (board k).image (encode k)
  have sub : bases k ⊆ U.powersetCard k := by
    intro S hs
    have sz := (mem_bases.mp hs).card_zero
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp hs).1,sz⟩
  have inc : total k ≤ (U.card.choose k : ℝ) := by
    rw [total,← card_powersetCard]
    exact Nat.cast_le.mpr (card_le_card sub)
  have le : (U.card : ℝ) * 2 ≤ ((k : ℝ)+1)*k := by
    exact_mod_cast (Nat.mul_le_mul_right 2 (show U.card ≤ (board k).card from card_image_le)).trans
      (board_size k)
  have bound : (U.card : ℝ) ≤ (2*((k : ℝ)+1))^2/8 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ (U.card : ℝ)^k := (le_div_iff₀ (fac_pos k)).mp (inc.trans (Nat.choose_le_pow_div _ _))
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) bound k

def rho : ℝ := exp 2 / 8

lemma rho_pos : 0 < rho := by unfold rho; positivity

lemma rho_lt : rho < 1 := by
  have he : exp 1 < 11 / 4 := lt_trans exp_one_lt_d9 (by norm_num)
  unfold rho
  rw [show (2 : ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [exp_pos 1]

lemma middle_base (k : ℕ) :
    total k * fac k / fac (2*k) ≤ exp 2 * rho^k := by
  let x : ℝ := 2*((k : ℝ)+1)
  have hp := Real.pow_div_factorial_le_exp x (by unfold x; positivity) (2*k)
  have ex : exp x = exp 2 * (exp 2)^k := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold x; ring
  rw [ex,pow_mul] at hp
  calc
    _ ≤ (x^2/8)^k / fac (2*k) :=
      div_le_div_of_nonneg_right (total_upper k) (fac_pos _).le
    _ = ((x^2)^k / fac (2*k)) / 8^k := by rw [div_pow,div_right_comm]
    _ ≤ exp 2 * (exp 2)^k / 8^k := div_le_div_of_nonneg_right hp (by positivity)
    _ = _ := by rw [rho,div_pow,mul_div_assoc]

def falling (k n : ℕ) := (n : ℝ)^4 * fac (n-k) / fac n

lemma falling_step (hk : 4 ≤ k) (kn : k ≤ n) : falling k (n+1) ≤ falling k n := by
  have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have a : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have key : ((n : ℝ)+1)^4 * ((n : ℝ)-k+1) ≤ (n : ℝ)^4*((n : ℝ)+1) := by
    calc
      _ ≤ ((n : ℝ)+1)^4 * ((n : ℝ)-3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        linarith only [show 0 ≤ (n : ℝ)^3 by positivity,
          show 0 ≤ (n : ℝ)^2 by positivity,a]
  rw [falling,falling,div_le_div_iff₀ (fac_pos _) (fac_pos _),
    show n+1-k = n-k+1 by omega, fac_succ (n-k),fac_succ n,Nat.cast_add,Nat.cast_one,Nat.cast_sub kn]
  linarith only [mul_le_mul_of_nonneg_right key (mul_nonneg (fac_pos (n-k)).le (fac_pos n).le)]

def major (k : ℕ) : ℝ := (2:ℝ)^4 * exp 2 * ((k:ℝ)^4 * rho^k)
lemma major_nn (k : ℕ) : 0 ≤ major k := by
  have := rho_pos
  unfold major; positivity

lemma major_sum : Summable major := by
  have r : ‖rho‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos rho_pos]; exact rho_lt
  exact (summable_pow_mul_geometric_of_norm_lt_one 4 r).mul_left _

lemma middle_le (hk : 4 ≤ k) (le : 2*k ≤ n) :
    (n : ℝ)^4 * (total k * fac (n-k) / fac n) ≤ major k := by
  have step : falling k n ≤ falling k (2*k) := by
    induction n, le using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (falling_step hk (by omega)).trans ih
  calc
    _ = total k * falling k n := by unfold falling; ring
    _ ≤ total k * falling k (2*k) := mul_le_mul_of_nonneg_left step (total_nonneg _)
    _ = (2*(k : ℝ))^4 * (total k * fac k / fac (2*k)) := by
      rw [falling,show 2*k-k = k by omega,Nat.cast_mul,Nat.cast_ofNat]; ring
    _ ≤ (2*(k : ℝ))^4 * (exp 2 * rho^k) :=
      mul_le_mul_of_nonneg_left (middle_base k) (by positivity)
    _ = major k := by unfold major; ring

lemma middle_prod (hk : 4 ≤ k) (hm : 4 ≤ n-k) :
    (n : ℝ)^4 * (total k * total (n-k) / fac n) ≤ (major k + major (n-k)) * X n := by
  have aux (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) (e : a+b = n) :
      (n : ℝ)^4 * (total a * total b / fac n) ≤ major a * X n := by
    calc
      _ = ((n : ℝ)^4 * (total a * fac (n-a) / fac n)) * X b := by
        rw [show n-a = b by omega,total_X b]; ring
      _ ≤ major a * X b := mul_le_mul_of_nonneg_right (middle_le ha (by omega)) (X_nn _)
      _ ≤ major a * X n := mul_le_mul_of_nonneg_left (X_mono (by omega) (by omega)) (major_nn _)
  rw [add_mul]
  rcases le_total k (n-k) with h | h
  · exact le_add_of_le_of_nonneg (aux _ _ hk h (by omega)) (mul_nonneg (major_nn _) (X_nn n))
  · rw [mul_comm (total k)]
    exact le_add_of_nonneg_of_le (mul_nonneg (major_nn _) (X_nn n)) (aux _ _ hm h (by omega))

def tailSum (n : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ k ∈ Ico 4 (n-3), F k (n-k) / fac n
def tailC : ℝ := 2 * ∑' k, major k

lemma tailC_nn : 0 ≤ tailC := mul_nonneg (by norm_num) (tsum_nonneg major_nn)

lemma tail_bound (n : ℕ) :
    (n : ℝ)^4 * tailSum n (fun k m => total k * total m) ≤ tailC * X n := by
  have flip : ∑ k ∈ Ico 4 (n-3), major (n-k) = ∑ k ∈ Ico 4 (n-3), major k := by
    apply sum_bij (fun k _ => n-k)
    · intro k hk; rw [mem_Ico] at *; omega
    · intro k hk j hj e; rw [mem_Ico] at hk hj; omega
    · intro k hk; rw [mem_Ico] at hk
      exact ⟨n-k,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros; rfl
  have le : ∑ k ∈ Ico 4 (n-3), major k ≤ ∑' k, major k :=
    major_sum.sum_le_tsum _ (fun j _ => major_nn j)
  rw [tailSum,mul_sum]
  calc
    _ ≤ ∑ k ∈ Ico 4 (n-3), (major k + major (n-k)) * X n := by
      apply sum_le_sum
      intro k hk
      rw [mem_Ico] at hk
      exact middle_prod hk.1 (by omega)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,flip,tailC,two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add le le) (X_nn _)

end
end Fill

/-
Separate the three smallest and three largest cut sizes exactly.
D, K and J are the factorial ratios for one, two and three steps.
-/

namespace Fill
open Finset Filter
noncomputable section

variable {n : ℕ}

def D (n : ℕ) : ℝ := (n : ℝ)⁻¹
def K (n : ℕ) := D n * D (n-1)
def J (n : ℕ) := K n * D (n-2)

lemma D_id (hn : 0 < n) : (n : ℝ) * D n = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
lemma K_id (hn : 1 < n) : ((n : ℝ)-1) * K n = D n := by
  have h := D_id (show 0 < n-1 by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h
  rw [K,mul_left_comm,h,mul_one]
lemma J_id (hn : 2 < n) : ((n : ℝ)-2) * J n = K n := by
  have h := D_id (show 0 < n-2 by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at h
  rw [J,mul_left_comm,h,mul_one]

lemma fac_D (hn : 0 < n) : fac (n-1) = D n * fac n := by
  rw [fac_pred hn,mul_left_comm,← mul_assoc,D_id hn,one_mul]
lemma fac_K (hn : 1 < n) : fac (n-2) = K n * fac n := by
  have h := fac_D (show 0 < n-1 by omega)
  rw [Nat.sub_sub,fac_D (show 0 < n by omega)] at h
  rw [h,K,mul_assoc,mul_left_comm (D n)]
lemma fac_J (hn : 2 < n) : fac (n-3) = J n * fac n := by
  have h := fac_D (show 0 < n-2 by omega)
  rw [Nat.sub_sub,fac_K (show 1 < n by omega)] at h
  rw [h,J,mul_assoc,mul_left_comm (K n)]

def tx (k m : ℕ) := oneCount k * slots m
def ty (k m : ℕ) := times oneCount k * total m
def tz (k m : ℕ) := oneCount k * less twoCount m + 2 * (less oneCount k * gap m)

def sumNorm (n : ℕ) (F : ℕ → ℕ → ℝ) := (∑ k ∈ Ico 1 n, F k (n-k)) / fac n

lemma X_sum (n : ℕ) : X n = Y n + sumNorm n tx := by
  rw [X,congrFun eq_total n,add_div]
  rfl
lemma Y_sum (n : ℕ) : Y n = Z n + sumNorm n ty := by
  rw [Y,eq_one,add_div]
  rfl
lemma Z_sum (hn : 1 < n) : Z n = sumNorm n tz := by
  rw [Z,eq_two hn,sumNorm]
  simp only [tz,sum_add_distrib,← mul_sum,conv]

lemma split_six (hn : 7 ≤ n) (F : ℕ → ℕ → ℝ) :
    sumNorm n F =
    (F 1 (n-1) + F 2 (n-2) + F 3 (n-3) + F (n-1) 1 + F (n-2) 2 + F (n-3) 3) / fac n
    + tailSum n F := by
  let g := fun k => F k (n-k)
  have small : ∑ k ∈ Ico 1 4, g k = F 1 (n-1) + F 2 (n-2) + F 3 (n-3) := by
    rw [show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,← add_assoc]
  have large : ∑ k ∈ Ico (n-3) n, g k = F (n-1) 1 + F (n-2) 2 + F (n-3) 3 := by
    have e : Ico (n-3) n = ({n-1,n-2,n-3} : Finset ℕ) := by
      ext k; simp only [mem_Ico,mem_insert,mem_singleton]; omega
    rw [e,sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega),sum_singleton,← add_assoc]
    simp only [g,Nat.sub_sub_self (show 1 ≤ n by omega),
      Nat.sub_sub_self (show 2 ≤ n by omega),Nat.sub_sub_self (show 3 ≤ n by omega)]
  rw [sumNorm,← sum_Ico_consecutive g (by decide : 1 ≤ 4) (by omega : 4 ≤ n),
    ← sum_Ico_consecutive g (by omega : 4 ≤ n-3) (by omega : n-3 ≤ n),small,large,
    tailSum]
  simp only [div_eq_mul_inv,← sum_mul]
  unfold g
  ring

lemma X_end (hn : 7 ≤ n) :
    X n = Y n + X (n-1) + D n * X (n-2) + 2 * D n * Y (n-1) +
    9 * K n * Y (n-2) + 5 * K n * X (n-3) + 64 * J n * Y (n-3) + tailSum n tx := by
  rw [X_sum,split_six hn]
  have nf := (fac_pos n).ne'
  simp only [tx,slots,one_one,one_two,one_three,total_one,total_two,total_three,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_one,Nat.cast_ofNat]
  rw [total_X (n-1), total_X (n-2), total_X (n-3),one_Y (n-1),one_Y (n-2),one_Y (n-3),
    fac_D (by omega : 0 < n), fac_K (by omega : 1 < n), fac_J (by omega : 2 < n)]
  field_simp
  linear_combination
    (X (n-1)) * (D_id (by omega : 0 < n)) +
    (X (n-2)) * (K_id (by omega : 1 < n)) +
    (5 * X (n-3)) * (J_id (by omega : 2 < n))

lemma Y_end (hn : 7 ≤ n) :
    Y n = Z n + D n * X (n-1) + 2 * K n * X (n-2) + 15 * J n * X (n-3) +
    (1-D n)*Y (n-1) + 3*(D n-K n)*Y (n-2) + 16*(K n-J n)*Y (n-3) + tailSum n ty := by
  rw [Y_sum,split_six hn]
  have nf := (fac_pos n).ne'
  simp only [ty,times,one_one,one_two,one_three,total_one,total_two,total_three,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_one,Nat.cast_ofNat]
  rw [total_X (n-1), total_X (n-2), total_X (n-3),one_Y (n-1),one_Y (n-2),one_Y (n-3),
    fac_D (by omega : 0 < n), fac_K (by omega : 1 < n), fac_J (by omega : 2 < n)]
  field_simp
  linear_combination
    (Y (n-1)) * (D_id (by omega : 0 < n)) +
    (3 * Y (n-2)) * (K_id (by omega : 1 < n)) +
    (16 * Y (n-3)) * (J_id (by omega : 2 < n))

set_option maxHeartbeats 800000 in
lemma Z_end (hn : 7 ≤ n) :
    Z n = (1-2*D n)*Z (n-1) + D n*Z (n-2) + 2*D n*Y (n-2) +
    K n*(-2*Y (n-2)-4*Z (n-2)+5*Z (n-3)+10*Y (n-3))-30*J n*Z (n-3)+tailSum n tz := by
  rw [Z_sum (by omega),split_six hn]
  have nf := (fac_pos n).ne'
  simp only [tz,less,one_one,one_two,one_three,two_one,two_two,two_three,gap_one,gap_two,gap_three,
    Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_one,Nat.cast_ofNat,
    sub_self,zero_mul,mul_zero,add_zero]
  unfold gap
  rw [two_Z (n-1),two_Z (n-2),two_Z (n-3),one_Y (n-2),one_Y (n-3),
    fac_D (by omega : 0 < n), fac_K (by omega : 1 < n), fac_J (by omega : 2 < n)]
  field_simp
  linear_combination
    (Z (n-1) * fac n) * (D_id (by omega : 0 < n)) +
    ((Z (n-2)+2*Y (n-2)) * fac n) * (K_id (by omega : 1 < n)) +
    ((5*Z (n-3)+10*Y (n-3)) * fac n) * (J_id (by omega : 2 < n))

end
end Fill

/-
Set t = 1/√n. Scale the components by 1, √n and n and form the
positive combination P with weights 1, √3 and 1.
-/

namespace Fill
open Filter Real
noncomputable section

variable {n : ℕ}

def t (n : ℕ) := (√(n : ℝ))⁻¹
def lam : ℝ := √3
def y (n : ℕ) := √(n : ℝ) * Y n
def z (n : ℕ) := (n : ℝ) * Z n
def P (n : ℕ) := X n + lam * y n + z n

lemma lam_sq : lam^2 = 3 := sq_sqrt (by norm_num)
lemma lam_pos : 0 < lam := by unfold lam; positivity
lemma lam_ge : 1 ≤ lam := by nlinarith [lam_sq,lam_pos]
lemma t_nn (n : ℕ) : 0 ≤ t n := by unfold t; positivity
lemma t_pos (hn : 0 < n) : 0 < t n := by unfold t; positivity
lemma t_sq (n : ℕ) : t n ^ 2 = D n := by rw [t,inv_pow,sq_sqrt (Nat.cast_nonneg _),D]
lemma t_cancel (hn : 0 < n) : √(n : ℝ) * t n = 1 := mul_inv_cancel₀ (by positivity)
lemma t_n (hn : 0 < n) : (n : ℝ) * t n ^ 2 = 1 := by rw [t_sq,D_id hn]
lemma t_le (hn : 0 < n) : t n ≤ 1 := by
  have a : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have b : 1 ≤ √(n : ℝ) := by simpa using Real.sqrt_le_sqrt a
  rw [t]
  exact inv_le_one_of_one_le₀ b

lemma t_pred (hn : 2 ≤ n) : t (n-1) ≤ 2 * t n := by
  have a : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ≤ 4 * (↑(n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num),show √(4 : ℝ) = 2 from by
    simpa only [show (2:ℝ)^2=4 by norm_num] using Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)] at h'
  have pn : 0 < n := by omega
  have pm : 0 < n-1 := by omega
  rw [t,t,← one_div,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma y_nn (n : ℕ) : 0 ≤ y n := mul_nonneg (sqrt_nonneg _) (Y_nn _)
lemma z_nn (n : ℕ) : 0 ≤ z n := mul_nonneg (Nat.cast_nonneg _) (Z_nn _)

lemma XP (n : ℕ) : X n ≤ P n := by
  unfold P
  linarith [mul_nonneg lam_pos.le (y_nn n),z_nn n]
lemma yP (n : ℕ) : y n ≤ P n := by
  unfold P
  linarith [mul_le_mul_of_nonneg_right lam_ge (y_nn n),X_nn n,z_nn n]
lemma zP (n : ℕ) : z n ≤ P n := by
  unfold P
  linarith [mul_nonneg lam_pos.le (y_nn n),X_nn n]
lemma P_nn (n : ℕ) : 0 ≤ P n := (X_nn _).trans (XP _)
lemma P_pos (hn : 0 < n) : 0 < P n := (X_pos hn).trans_le (XP n)
lemma Y_t (hn : 0 < n) : Y n = t n * y n := by
  rw [y,mul_left_comm,← mul_assoc,t_cancel hn,one_mul]
lemma Z_D (hn : 0 < n) : Z n = D n * z n := by
  rw [z,mul_left_comm,← mul_assoc,D_id hn,one_mul]

lemma P_pred (hn : 4 ≤ n) : P (n-1) ≤ 2 * P n := by
  have a : 3 ≤ n-1 := by omega
  have hx := X_mono (by omega : 0 < n-1) (by omega : n-1 ≤ n)
  have hy := Y_step (show 1 ≤ n-1 by omega)
  have hz := Z_step a
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hy hz
  have h : (↑(n-1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have yy : y (n-1) ≤ 2*y n := by
    rw [y,y,mul_left_comm (2:ℝ)]
    exact mul_le_mul (sqrt_le_sqrt h) hy (Y_nn _) (sqrt_nonneg _)
  have zz : z (n-1) ≤ 2*z n := by
    rw [z,z,mul_left_comm (2:ℝ)]
    exact mul_le_mul h hz (Z_nn _) (Nat.cast_nonneg _)
  unfold P
  linarith [X_nn n,mul_le_mul_of_nonneg_left yy lam_pos.le]

lemma pred_event {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) :
    ∀ᶠ n in atTop, p (n-1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨m+1,fun n hn => hm _ (by omega)⟩

lemma t_zero : Tendsto t atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

end
end Fill

/-
Err d denotes an eventual bound by a constant times P t^d.
Tiny d omits the P factor. Bounds on neighboring indices allow shifts.
-/

namespace Fill
open Filter Real
noncomputable section

def Bound (w : SeqR) (d : ℕ) (f : SeqR) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, |f n| ≤ c * t n ^ d * |w n|

abbrev Err (d : ℕ) (f : SeqR) := Bound P d f
abbrev Tiny (d : ℕ) (f : SeqR) := Bound (fun _ => 1) d f

variable {w f g : SeqR} {d k : ℕ}

lemma err_iff : Err d f ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, |f n| ≤ c * t n ^ d * P n := by
  simp only [Err,Bound,abs_of_nonneg (P_nn _)]

lemma tiny_iff : Tiny d f ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, |f n| ≤ c * t n ^ d := by
  simp only [Tiny,Bound,abs_one,mul_one]

lemma Bound.change (h : Bound w d f) (e : ∀ᶠ n in atTop, f n = g n) : Bound w d g := by
  obtain ⟨c,hc,u⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [e,u] with n he hu
  rwa [← he]

lemma Bound.same (h : Bound w d f) (e : ∀ n, f n = g n) : Bound w d g :=
  h.change (Eventually.of_forall e)

lemma Bound.down (h : Bound w d f) (l : k ≤ d) : Bound w k f := by
  obtain ⟨c,hc,u⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [u,eventually_ge_atTop 1] with n hu hn
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (t_nn _) (t_le hn) l) hc) (abs_nonneg _))

lemma Bound.add (h : Bound w d f) (j : Bound w d g) : Bound w d (fun n => f n + g n) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := j
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [hf,hg] with n u v
  rw [add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add u v)

lemma Bound.neg (h : Bound w d f) : Bound w d (fun n => - f n) := by
  obtain ⟨c,hc,u⟩ := h
  exact ⟨c,hc,by simpa only [abs_neg]⟩

lemma Bound.sub (h : Bound w d f) (j : Bound w d g) : Bound w d (fun n => f n - g n) :=
  (h.add j.neg).same (fun _ => (sub_eq_add_neg ..).symm)

lemma Bound.scale (h : Bound w d f) (a : ℝ) : Bound w d (fun n => a * f n) := by
  obtain ⟨b,hb,hg⟩ := h
  refine ⟨|a| * b,mul_nonneg (abs_nonneg _) hb,?_⟩
  filter_upwards [hg] with n v
  simp only [abs_mul,mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left v (abs_nonneg a)

lemma Bound.byTiny (h : Bound w d f) (j : Tiny k g) : Bound w (k+d) (fun n => g n * f n) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := tiny_iff.mp j
  refine ⟨b*a,mul_nonneg hb ha,?_⟩
  filter_upwards [hf,hg] with n u v
  rw [abs_mul,pow_add]
  have nn := t_nn n
  exact (mul_le_mul v u (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma Bound.sqrt (h : Bound w (d+1) f) :
    Bound w d (fun n => Real.sqrt n * f n) := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with n u hn
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg _)).trans_eq
  rw [pow_succ]
  linear_combination (a * t n ^ d * |w n|) * (t_cancel hn)

lemma Bound.index (h : Bound w (d+2) f) : Bound w d (fun n => n * f n) := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with n u hn
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans_eq
  rw [pow_add]
  linear_combination (a * t n ^ d * |w n|) * (t_n hn)

lemma Bound.prev (h : Bound w d f) (step : ∀ᶠ n in atTop, |w (n-1)| ≤ 2 * |w n|) :
    Bound w d (fun n => f (n-1)) := by
  obtain ⟨a,ha,hf⟩ := h
  refine ⟨a*2^d*2,by positivity,?_⟩
  filter_upwards [pred_event hf,step,eventually_ge_atTop 2] with n u v hn
  apply u.trans
  calc
    _ ≤ a * (2*t n)^d * (2 * |w n|) := by
      have nt := t_nn n
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (t_nn _) (t_pred hn) d) ha) v (abs_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma Err.back (h : Err d f) : Err d (fun n => f (n-1)) := by
  apply h.prev
  filter_upwards [eventually_ge_atTop 4] with n hn
  simpa only [abs_of_nonneg (P_nn _)] using P_pred hn

lemma Tiny.back (h : Tiny d f) : Tiny d (fun n => f (n-1)) := by
  apply h.prev
  exact Eventually.of_forall (fun _ => by norm_num)

lemma t_bound : Tiny 1 t := by
  apply tiny_iff.mpr
  exact ⟨1,one_pos.le,Eventually.of_forall (fun n => by simp [abs_of_nonneg (t_nn n)])⟩
lemma D_bound : Tiny 2 D := by
  apply tiny_iff.mpr
  exact ⟨1,one_pos.le,Eventually.of_forall (fun n => by rw [← t_sq,one_mul,abs_of_nonneg (sq_nonneg _)])⟩
lemma K_bound : Tiny 4 K := D_bound.back.byTiny D_bound
lemma J_bound : Tiny 6 J := D_bound.back.back.byTiny K_bound

lemma X_bound : Err 0 X := by
  refine err_iff.mpr ⟨1,one_pos.le,Eventually.of_forall (fun n => ?_)⟩
  simpa only [pow_zero,one_mul,abs_of_nonneg (X_nn _)] using XP n
lemma y_bound : Err 0 y := by
  refine err_iff.mpr ⟨1,one_pos.le,Eventually.of_forall (fun n => ?_)⟩
  simpa only [pow_zero,one_mul,abs_of_nonneg (y_nn _)] using yP n
lemma z_bound : Err 0 z := by
  refine err_iff.mpr ⟨1,one_pos.le,Eventually.of_forall (fun n => ?_)⟩
  simpa only [pow_zero,one_mul,abs_of_nonneg (z_nn _)] using zP n
lemma Y_bound : Err 1 Y := by
  apply (y_bound.byTiny t_bound).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Y_t hn).symm
lemma Z_bound : Err 2 Z := by
  apply (z_bound.byTiny D_bound).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Z_D hn).symm

end
end Fill

/-
The three weighted middle sums all have error of order P t⁶.
-/

namespace Fill
open Finset Filter
noncomputable section

def Controlled (F : ℕ → ℕ → ℝ) := ∀ k m : ℕ, 4 ≤ k → 4 ≤ m →
  0 ≤ F k m ∧ F k m ≤ 3*((k:ℝ)+m)*(total k * total m)

lemma tx_control : Controlled tx := by
  intro k m hk hm
  have a : (4:ℝ) ≤ k := by exact_mod_cast hk
  have b : (4:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨mul_nonneg (one_nonneg _) (slots_nn _),?_⟩
  rw [tx,slots,mul_left_comm]
  apply mul_le_mul (by linarith)
  · exact mul_le_mul_of_nonneg_right (one_le_total _) (total_nonneg _)
  · exact mul_nonneg (one_nonneg _) (total_nonneg _)
  · positivity

lemma ty_control : Controlled ty := by
  intro k m hk hm
  have a : (4:ℝ) ≤ k := by exact_mod_cast hk
  have b : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [ty,times,mul_assoc]
  have nn := mul_nonneg (one_nonneg k) (total_nonneg m)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) nn,?_⟩
  exact mul_le_mul (by linarith)
    (mul_le_mul_of_nonneg_right (one_le_total _) (total_nonneg _)) nn (by positivity)

lemma tz_control : Controlled tz := by
  intro k m hk hm
  have a : (4:ℝ) ≤ k := by exact_mod_cast hk
  have b : (4:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨add_nonneg (mul_nonneg (one_nonneg _) (less_nn two_nonneg m (by omega)))
    (mul_nonneg (by norm_num) (mul_nonneg (less_nn one_nonneg k (by omega)) (gap_nonneg _))),?_⟩
  have h1 : oneCount k * less twoCount m ≤ ((k:ℝ)+m) * (total k * total m) := by
    rw [less,mul_left_comm]
    exact mul_le_mul (by linarith)
      (mul_le_mul (one_le_total _) ((two_le_one _).trans (one_le_total _))
        (two_nonneg _) (total_nonneg _)) (mul_nonneg (one_nonneg _) (two_nonneg _)) (by positivity)
  have h2 : less oneCount k * gap m ≤ ((k:ℝ)+m) * (total k * total m) := by
    rw [less,mul_assoc]
    exact mul_le_mul (by linarith)
      (mul_le_mul (one_le_total _) ((gap_le_one _).trans (one_le_total _))
        (gap_nonneg _) (total_nonneg _)) (mul_nonneg (one_nonneg _) (gap_nonneg _)) (by positivity)
  unfold tz
  linarith only [h1,h2]

lemma tail_err {F : ℕ → ℕ → ℝ} (h : Controlled F) :
    Err 6 (fun n => tailSum n F) := by
  refine err_iff.mpr ⟨3*tailC,mul_nonneg (by norm_num) tailC_nn,?_⟩
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hnn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hnn
  have nn : 0 ≤ tailSum n F := by
    apply sum_nonneg
    intro k hk
    rw [mem_Ico] at hk
    exact div_nonneg (h k (n-k) hk.1 (by omega)).1 (fac_pos _).le
  have le : tailSum n F ≤ 3*(n:ℝ) * tailSum n (fun k m => total k * total m) := by
    unfold tailSum
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    have a := (h k (n-k) hk.1 (by omega)).2
    rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : k ≤ n)] at a
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right a (fac_pos _).le
  have thick : (n:ℝ)^3 * tailSum n F ≤ 3*tailC * P n := by
    have mid := (tail_bound n).trans (mul_le_mul_of_nonneg_left (XP n) tailC_nn)
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (n:ℝ)^3 by positivity),mid]
  rw [abs_of_nonneg nn,show 6 = 2*3 from rfl,pow_mul,t_sq,D,inv_pow]
  calc
    _ ≤ ((n:ℝ)^3)⁻¹ * (3*tailC * P n) := (le_inv_mul_iff₀ (by positivity)).mpr thick
    _ = _ := by ring

lemma tx_err : Err 6 (fun n => tailSum n tx) := tail_err tx_control
lemma ty_err : Err 6 (fun n => tailSum n ty) := tail_err ty_control
lemma tz_err : Err 6 (fun n => tailSum n tz) := tail_err tz_control

end
end Fill

/-
Use the six endpoints to express the previous counts in terms of
the current ones. Retain the extra terms required by the different scales.
-/

namespace Fill
open Filter Real
noncomputable section

lemma X_raw : Err 3 (fun n => X n - X (n-1) - Y n - D n * X (n-2)) := by
  have a := (Y_bound.back.byTiny D_bound).scale 2
  have b := ((Y_bound.back.back.byTiny K_bound).scale 9).down (show 3 ≤ 5 by decide)
  have c := ((X_bound.back.back.back.byTiny K_bound).scale 5).down (show 3 ≤ 4 by decide)
  have d := ((Y_bound.back.back.back.byTiny J_bound).scale 64).down (show 3 ≤ 7 by decide)
  apply ((((a.add b).add c).add d).add (tx_err.down (by decide))).change
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [X_end hn]
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma Y_raw : Err 4 (fun n => Y n - Y (n-1) - Z n - D n * X (n-1)
    + D n * Y (n-1) - 3*D n * Y (n-2)) := by
  have a := (X_bound.back.back.byTiny K_bound).scale 2
  have b := ((X_bound.back.back.back.byTiny J_bound).scale 15).down (show 4 ≤ 6 by decide)
  have c := ((Y_bound.back.back.byTiny K_bound).scale 3).down (show 4 ≤ 5 by decide)
  have d := ((Y_bound.back.back.back.byTiny K_bound).scale 16).down (show 4 ≤ 5 by decide)
  have e := ((Y_bound.back.back.back.byTiny J_bound).scale 16).down (show 4 ≤ 7 by decide)
  apply (((((a.add b).sub c).add d).sub e).add (ty_err.down (by decide))).change
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [Y_end hn]
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma Z_raw : Err 5 (fun n => Z n - Z (n-1) + 2*D n * Z (n-1) -
    D n * Z (n-2) - 2*D n * Y (n-2)) := by
  have a := (Y_bound.back.back.byTiny K_bound).scale (-2)
  have b := ((Z_bound.back.back.byTiny K_bound).scale 4).down (show 5 ≤ 6 by decide)
  have c := ((Z_bound.back.back.back.byTiny K_bound).scale 5).down (show 5 ≤ 6 by decide)
  have d := (Y_bound.back.back.back.byTiny K_bound).scale 10
  have e := ((Z_bound.back.back.back.byTiny J_bound).scale 30).down (show 5 ≤ 8 by decide)
  apply (((((a.sub b).add c).add d).sub e).add (tz_err.down (by decide))).change
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [Z_end hn]
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma X_cut : Err 2 (fun n => X n - X (n-1) - Y n) := by
  apply ((X_raw.down (show 2 ≤ 3 by decide)).add (X_bound.back.back.byTiny D_bound)).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma diff_X : Err 1 (fun n => X n - X (n-1)) := by
  apply ((X_cut.down (show 1 ≤ 2 by decide)).add Y_bound).same
  intro n; ring

lemma diff_Y : Err 2 (fun n => Y n - Y (n-1)) := by
  have a := (Y_raw.down (show 2 ≤ 4 by decide)).add Z_bound
  have b := (a.add (X_bound.back.byTiny D_bound)).sub
    ((Y_bound.back.byTiny D_bound).down (by decide))
  apply (b.add (((Y_bound.back.back.byTiny D_bound).scale 3).down (by decide))).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma diff_Z : Err 3 (fun n => Z n - Z (n-1)) := by
  have a := (Z_raw.down (show 3 ≤ 5 by decide)).sub
    (((Z_bound.back.byTiny D_bound).scale 2).down (by decide))
  have b := a.add ((Z_bound.back.back.byTiny D_bound).down (by decide))
  apply (b.add ((Y_bound.back.back.byTiny D_bound).scale 2)).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma X_pred : Err 3 (fun n => X n - X (n-1) - Y n - D n * X n) := by
  apply (X_raw.sub ((diff_X.add diff_X.back).byTiny D_bound)).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma Y_pred : Err 4 (fun n => Y n - Y (n-1) - Z n - D n * X n - D n * Y n) := by
  have a := (X_cut.add (diff_Y.scale 2)).add (diff_Y.back.scale 3)
  apply (Y_raw.sub (a.byTiny D_bound)).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma Y_cut : Err 3 (fun n => Y n - Y (n-1) - Z n - D n * X n) := by
  apply ((Y_pred.down (show 3 ≤ 4 by decide)).add (Y_bound.byTiny D_bound)).same
  intro n; ring

lemma D_diff : Tiny 4 (fun n => D (n-1) - D n) := by
  apply K_bound.change
  filter_upwards [eventually_ge_atTop 2] with n hn
  have a : (n:ℝ) * K n = D (n-1) := by
    rw [K,← mul_assoc,D_id (by omega),one_mul]
  linarith only [a,K_id (by omega : 1 < n)]

lemma Y_twice : Err 3 (fun n => Y n - Y (n-2) - 2*Z n - 2*D n * X n) := by
  have a := (Y_cut.add Y_cut.back).sub diff_Z
  have b := a.sub (diff_X.byTiny D_bound)
  apply (b.add ((X_bound.back.byTiny D_diff).down (by decide))).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

lemma Z_pred : Err 5 (fun n => Z n - Z (n-1) + 5*D n * Z n -
    2*D n * Y n + 4*D n^2 * X n) := by
  have a := (diff_Z.sub diff_Z.back).sub (Y_twice.scale 2)
  apply (Z_raw.add (a.byTiny D_bound)).same
  intro n
  simp only [Nat.sub_sub,Nat.reduceAdd]
  ring

end
end Fill

/-
After rescaling, all three backward differences have error of order P t³.
-/

namespace Fill
open Filter Real
noncomputable section

variable {n : ℕ}

def rootRatio (n : ℕ) := √(↑(n-1 : ℕ) : ℝ) * t n

lemma root_sq (hn : 0 < n) : rootRatio n ^ 2 = 1 - D n := by
  rw [rootRatio,mul_pow,sq_sqrt (Nat.cast_nonneg _),t_sq,
    Nat.cast_sub hn,Nat.cast_one,sub_mul,D_id hn,one_mul]

lemma root_nn (n : ℕ) : 0 ≤ rootRatio n := mul_nonneg (sqrt_nonneg _) (t_nn n)

lemma root_gap (hn : 0 < n) : 0 ≤ 1 - rootRatio n ∧ 1 - rootRatio n ≤ D n := by
  have h := root_sq hn
  have nn : 0 ≤ D n := by rw [← t_sq]; exact sq_nonneg _
  have x := root_nn n
  have l : rootRatio n ≤ 1 := by nlinarith
  exact ⟨by linarith,by nlinarith⟩

lemma root_linear : Tiny 2 (fun n => 1 - rootRatio n) := by
  refine tiny_iff.mpr ⟨1,one_pos.le,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (root_gap hn).1,one_mul,t_sq]
  exact (root_gap hn).2

lemma root_quad : Tiny 4 (fun n => 1 - rootRatio n - D n/2) := by
  apply ((root_linear.byTiny root_linear).scale (1/2)).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  linarith only [root_sq hn]

lemma sqrt_D (hn : 0 < n) : √(n:ℝ) * D n = t n := by
  rw [← t_sq,sq,← mul_assoc,t_cancel hn,one_mul]

lemma root_prev (hn : 0 < n) :
    rootRatio n * (√(n:ℝ) * Y (n-1)) = y (n-1) := by
  rw [rootRatio,y,mul_assoc,mul_left_comm (t n),← mul_assoc (√(n:ℝ)),t_cancel hn,one_mul]

lemma X_trans : Err 3 (fun n => X n - X (n-1) - t n * y n - D n * X n) := by
  apply X_pred.change
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Y_t hn]

lemma y_pre : Err 3 (fun n => y n - √(n:ℝ) * Y (n-1) -
    t n * (X n + z n) - D n * y n) := by
  apply (Y_pred.sqrt (d := 3)).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Z_D hn,y]
  linear_combination -(z n + X n) * sqrt_D hn

lemma y_trans : Err 3 (fun n => y n - y (n-1) - t n * (X n + z n) - (3/2)*D n*y n) := by
  have a := (Y_bound.back.sqrt (d := 0)).byTiny root_quad
  have b := ((diff_Y.sqrt (d := 1)).byTiny D_bound).scale (1/2)
  apply ((y_pre.add (a.down (by decide))).sub b).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← root_prev hn,y]
  ring

lemma z_trans : Err 3 (fun n => z n - z (n-1) - 2*t n * y n + 4*D n*(X n+z n)) := by
  apply ((Z_pred.index (d := 3)).sub diff_Z).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Y_t hn,z,z,Nat.cast_sub hn,Nat.cast_one]
  linear_combination (Z n - 2*t n*y n + 4*D n*X n) * D_id hn

end
end Fill

/-
Q and R correspond to the other two first-order eigenvalues, −√3 and 0.
Compare their increments with those of t P. This gives the relative
error of order t needed to retain the second-order coefficient 13/12
in the backward ratio of P.
-/

namespace Fill
open Filter Real
noncomputable section

def Q (n : ℕ) := X n - lam * y n + z n
def R (n : ℕ) := 2 * X n - z n

lemma dim_identity (n : ℕ) : P n + Q n + 2 * R n = 6 * X n := by
  unfold P Q R
  ring

lemma p_second : Err 3 (fun n => P n - P (n-1) - lam*t n*P n +
    D n*((13/12)*P n + (31/12)*Q n - R n/3)) := by
  apply ((X_trans.add (y_trans.scale lam)).add z_trans).same
  intro n
  unfold P Q R
  linear_combination (t n * y n) * lam_sq

lemma X_lin : Err 2 (fun n => X n - X (n-1) - t n * y n) := by
  apply ((X_trans.down (show 2 ≤ 3 by decide)).add (X_bound.byTiny D_bound)).same
  intro n; ring

lemma y_lin : Err 2 (fun n => y n - y (n-1) - t n * (X n + z n)) := by
  apply ((y_trans.down (show 2 ≤ 3 by decide)).add ((y_bound.byTiny D_bound).scale (3/2))).same
  intro n; ring

lemma z_lin : Err 2 (fun n => z n - z (n-1) - 2*t n * y n) := by
  apply ((z_trans.down (show 2 ≤ 3 by decide)).sub
    (((X_bound.add z_bound).byTiny D_bound).scale 4)).same
  intro n; ring

lemma p_first : Err 2 (fun n => P n - P (n-1) - lam*t n*P n) := by
  apply ((X_lin.add (y_lin.scale lam)).add z_lin).same
  intro n
  unfold P
  linear_combination (t n * y n) * lam_sq

lemma q_first : Err 2 (fun n => Q n - Q (n-1) + lam*t n*Q n) := by
  apply ((X_lin.sub (y_lin.scale lam)).add z_lin).same
  intro n
  unfold Q
  linear_combination (t n * y n) * lam_sq

lemma r_first : Err 2 (fun n => R n - R (n-1)) := by
  apply ((X_lin.scale 2).sub z_lin).same
  intro n; unfold R; ring

lemma lam_gt : 1 < lam := by nlinarith [lam_sq,lam_pos]

lemma p_growth : ∀ᶠ n in atTop, P (n-1) ≤ (1-t n) * P n := by
  obtain ⟨c,_,e⟩ := err_iff.mp p_first
  have lt : ∀ᶠ n in atTop, c * t n < lam - 1 := by
    have z : Tendsto (fun n => c * t n) atTop (nhds 0) := by
      simpa using t_zero.const_mul c
    exact z.eventually_lt_const (sub_pos.mpr lam_gt)
  filter_upwards [e,lt] with n h q
  linarith only [(abs_le.mp h).1, (abs_le.mp h).2,
    mul_le_mul_of_nonneg_right q.le (mul_nonneg (t_nn n) (P_nn n))]

lemma t_pre_mul {n : ℕ} (hn : 2 ≤ n) : rootRatio n * t (n-1) = t n := by
  rw [rootRatio,mul_right_comm,t_cancel (by omega : 0 < n-1),one_mul]

lemma tp_growth : ∀ᶠ n in atTop, t (n-1) * P (n-1) ≤
    t n * P n - (1/2) * t n ^ 2 * P n := by
  filter_upwards [p_growth,eventually_ge_atTop 2,t_zero.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with n pg hn small
  have h : t (n-1) - t n ≤ (1/2) * t n ^ 2 := by
    calc
      _ = (1-rootRatio n)*t (n-1) := by rw [sub_mul,t_pre_mul hn,one_mul]
      _ ≤ D n * (2*t n) :=
        mul_le_mul (root_gap (by omega : 0 < n)).2 (t_pred hn) (t_nn _) (by rw [← t_sq]; positivity)
      _ ≤ _ := by
        rw [← t_sq]
        exact (mul_le_mul_of_nonneg_left (show 2*t n ≤ 1/2 by linarith)
          (sq_nonneg (t n))).trans_eq (mul_comm _ _)
  have ht : t n ≤ t (n-1) := by
    have a := (root_gap (by omega : 0 < n)).1
    linarith only [mul_nonneg a (t_nn (n-1)),t_pre_mul hn]
  have eq : t (n-1)*(1-t n) ≤ t n - (1/2)*t n^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right ht (t_nn n)]
  calc
    _ ≤ t (n-1)*((1-t n)*P n) := mul_le_mul_of_nonneg_left pg (t_nn _)
    _ ≤ _ := by rw [← mul_assoc,← sub_mul]; exact mul_le_mul_of_nonneg_right eq (P_nn _)

lemma contract_err (f : SeqR) {c : ℝ} (hc : 0 ≤ c)
    (h : Err 2 (fun n => f n - f (n-1) + c*t n*f n)) : Err 1 f := by
  obtain ⟨a,ha,ea⟩ := err_iff.mp h
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ea.and tp_growth)
  let u := m+1
  have hu : 0 < u := by unfold u; omega
  let b := 2*a + |f u| / (t u * P u)
  have bu : 0 < t u * P u := mul_pos (t_pos hu) (P_pos hu)
  have ba : 2*a ≤ b := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) bu.le)
  have bn : 0 ≤ b := by linarith
  refine err_iff.mpr ⟨b,bn,eventually_atTop.mpr ⟨u,?_⟩⟩
  intro n hn
  simp only [pow_one]
  induction n,hn using Nat.le_induction with
  | base =>
    rw [mul_assoc]
    apply (div_le_iff₀ bu).mp
    exact le_add_of_nonneg_left (by positivity)
  | succ n hn ih =>
    obtain ⟨e,g⟩ := hm (n+1) (by unfold u at *; omega)
    rw [Nat.add_sub_cancel] at e g
    have ls : |f (n+1)| ≤ |f n| + a * t (n+1)^2 * P (n+1) := by
      let r := c*t (n+1)
      have rn : 0 ≤ r := mul_nonneg hc (t_nn _)
      calc
        _ ≤ |(1+r)*f (n+1)| := by
          rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1+r)]
          exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
        _ = |f n + (f (n+1) - f n + c*t (n+1)*f (n+1))| := by unfold r; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl e)
    linarith only [ls,ih,mul_le_mul_of_nonneg_left g bn,
      mul_le_mul_of_nonneg_right ba (mul_nonneg (sq_nonneg (t (n+1))) (P_nn (n+1)))]

lemma q_err : Err 1 Q := contract_err Q lam_pos.le q_first
lemma r_err : Err 1 R := by
  apply contract_err R (le_refl (0:ℝ))
  simpa only [zero_mul,add_zero] using r_first

lemma p_err : Err 3 (fun n => P (n-1) -
    (1 - lam * t n + (13/12)*D n) * P n) := by
  have e := ((q_err.scale (31/12)).sub (r_err.scale (1/3))).byTiny D_bound
  apply (e.sub p_second).same
  intro n; ring

end
end Fill

/-
Taking logarithms changes the forward coefficient to 3/2 − 13/12 = 5/12.
Subtract the square root and logarithmic growth to leave a cubic error.
-/

namespace Fill
open Filter Real Finset
noncomputable section

variable {n d : ℕ} {f : SeqR}

lemma Err.relative (h : Err d f) : Tiny d (fun n => f n / P n) := by
  obtain ⟨c,hc,u⟩ := err_iff.mp h
  refine tiny_iff.mpr ⟨c,hc,?_⟩
  filter_upwards [u,eventually_ge_atTop 1] with n v hn
  rw [abs_div,abs_of_nonneg (P_nn n)]
  exact (div_le_iff₀ (P_pos hn)).mpr v

lemma Tiny.vanish (h : Tiny 1 f) : Tendsto f atTop (nhds 0) := by
  obtain ⟨c,_,u⟩ := tiny_iff.mp h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) u
  simpa using t_zero.const_mul c

lemma Tiny.logEstimate (h : Tiny 1 f) :
    Tiny 3 (fun n => f n + (f n)^2/2 + log (1-f n)) := by
  have ev := (tendsto_zero_iff_abs_tendsto_zero f).mp h.vanish
  obtain ⟨c,hc,u⟩ := tiny_iff.mp h
  refine tiny_iff.mpr ⟨2*c^3,by positivity,?_⟩
  filter_upwards [u,ev.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n v small
  change |f n| < 1/2 at small
  have b := Real.abs_log_sub_add_sum_range_le (show |f n| < 1 by linarith) 2
  norm_num [sum_range_succ] at b
  apply b.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - |f n|)]
  have a := pow_le_pow_left₀ (abs_nonneg _) v 3
  have m := mul_le_mul_of_nonneg_left small.le (show 0 ≤ (c*t n)^3 by
    have := t_nn n; positivity)
  linarith only [a,m]

def dropP (n : ℕ) := 1 - P (n-1) / P n

lemma drop_err : Tiny 3 (fun n => dropP n - lam*t n + (13/12)*D n) := by
  apply p_err.relative.neg.change
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := (P_pos hn).ne'
  rw [dropP]
  field_simp
  ring

lemma drop_main : Tiny 2 (fun n => dropP n - lam*t n) := by
  apply ((drop_err.down (show 2 ≤ 3 by decide)).sub (D_bound.scale (13/12))).same
  intro n; ring

lemma drop_bound : Tiny 1 dropP := by
  apply ((drop_main.down (show 1 ≤ 2 by decide)).add (t_bound.scale lam)).same
  intro n; ring

lemma drop_square : Tiny 3 (fun n => (dropP n)^2 - 3*D n) := by
  apply (drop_main.byTiny (drop_bound.add (t_bound.scale lam))).same
  intro n
  rw [← t_sq]
  linear_combination -t n ^ 2 * lam_sq

lemma log_P : Tiny 3 (fun n =>
    log (P n) - log (P (n-1)) - lam*t n - (5/12)*D n) := by
  apply ((drop_err.add (drop_square.scale (1/2))).sub drop_bound.logEstimate).change
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : log (1 - dropP n) = log (P (n-1)) - log (P n) := by
    rw [dropP,sub_sub_cancel,Real.log_div (P_pos (by omega : 0 < n-1)).ne'
      (P_pos (by omega : 0 < n)).ne']
  rw [h]
  ring

lemma log_index : Tiny 3 (fun n =>
    log (n:ℝ) - log (↑(n-1 : ℕ) : ℝ) - D n) := by
  have a := ((D_bound.byTiny D_bound).scale (1/2)).down (show 3 ≤ 4 by decide)
  apply (a.sub (Tiny.logEstimate (D_bound.down (show 1 ≤ 2 by decide)))).change
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (↑(n-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have e : 1-D n = (↑(n-1 : ℕ):ℝ) / n := by
    rw [D,Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self hp.ne',one_div]
  rw [e,Real.log_div hq.ne' hp.ne']
  ring

lemma root_scale (n : ℕ) : √(12 * (n:ℝ)) = 2*lam*√(n:ℝ) := by
  have eq : √(12:ℝ) = 2*lam := by
    have h : (2*lam)^2 = 12 := by rw [mul_pow,lam_sq]; norm_num
    rw [← h,Real.sqrt_sq (mul_nonneg (by norm_num) lam_pos.le)]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12),eq]

lemma sqrt_inc : Tiny 3 (fun n =>
    √(12*(n:ℝ)) - √(12*(↑(n-1 : ℕ):ℝ)) - lam*t n) := by
  apply ((root_quad.sqrt (d := 3)).scale (2*lam)).change
  filter_upwards [eventually_ge_atTop 1] with n hn
  have r : √(n:ℝ)*rootRatio n = √(↑(n-1 : ℕ):ℝ) := by
    rw [rootRatio,mul_left_comm,t_cancel hn,mul_one]
  rw [root_scale, root_scale]
  linear_combination -2*lam*r - lam*(sqrt_D hn)

def adjusted (n : ℕ) := log (P n) - √(12*(n:ℝ)) - log (n:ℝ) * (5/12)

lemma adjusted_err : Tiny 3 (fun n => adjusted n - adjusted (n-1)) := by
  apply ((log_P.sub sqrt_inc).sub (log_index.scale (5/12))).same
  intro n
  unfold adjusted
  ring

end
end Fill

/-
The cubic errors are summable. Exponentiation gives a positive limit
for the adjusted P, and the exact identity relating P, Q and R to X
contributes the factor 1/6. Only positive indices enter this limit.
-/

namespace Fill
open Filter Real Finset OMA.S_oeis_a295928
noncomputable section

lemma t_cube_sum : Summable (fun n => t n ^ 3) := by
  have h : Summable (fun n : ℕ => ((n : ℝ)^((1/2:ℝ)*(↑(3:ℕ) : ℝ)))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  apply h.congr
  intro n
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.sqrt_eq_rpow,t,inv_pow]

lemma Tiny.sums {f : SeqR} (h : Tiny 3 f) : Summable f := by
  obtain ⟨c,_,b⟩ := tiny_iff.mp h
  apply Summable.of_norm_bounded_eventually (t_cube_sum.mul_left c)
  rw [Nat.cofinite_eq_atTop]
  simpa only [Real.norm_eq_abs] using b

lemma adjusted_limit : ∃ L : ℝ, Tendsto adjusted atTop (nhds L) := by
  let u := fun n : ℕ => adjusted n - adjusted (n-1)
  have hs : Summable u := Tiny.sums adjusted_err
  have ht := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨(∑' n, u n) + adjusted 0,?_⟩
  apply (ht.add_const (adjusted 0)).congr'
  filter_upwards with n
  change (∑ k ∈ range (n+1), u k) + adjusted 0 = adjusted n
  rw [sum_range_succ']
  simp only [u,Nat.add_sub_cancel,sub_self,add_zero,sum_range_sub,sub_add_cancel]

lemma ratio_limit : Tendsto (fun n => X n / P n) atTop (nhds (1/6 : ℝ)) := by
  have hq := q_err.relative.vanish
  have hr := r_err.relative.vanish
  have h := ((hq.add_const 1).add (hr.const_mul 2)).div_const 6
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp := (P_pos hn).ne'
  field_simp
  linarith only [dim_identity n]

lemma normalization (n : ℕ) (hn : 0 < n) :
    X n / P n * exp (adjusted n) =
    (a n : ℝ) / ((n.factorial : ℝ) * exp (√(12*(n:ℝ))) * Real.rpow n ((5:ℝ)/12)) := by
  have hp := P_pos hn
  have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have pw : Real.rpow (n:ℝ) ((5:ℝ)/12) = exp (log (n:ℝ) * (5/12)) :=
    Real.rpow_def_of_pos pn _
  rw [adjusted,exp_sub,exp_sub,exp_log hp,pw,X,fac,total,← count_bases hn]
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma result :
    ∃ c : ℝ, 0 < c ∧
      Tendsto
        (fun n : ℕ =>
          (a n : ℝ) /
            ((n.factorial : ℝ) * Real.exp (Real.sqrt (12 * (n : ℝ))) *
              Real.rpow (n : ℝ) ((5 : ℝ) / 12)))
        atTop (nhds c) := by
  obtain ⟨L,hL⟩ := adjusted_limit
  have he : Tendsto (fun n => exp (adjusted n)) atTop (nhds (exp L)) :=
    (Real.continuous_exp.tendsto L).comp hL
  refine ⟨(1/6)*exp L,by positivity,?_⟩
  apply (ratio_limit.mul he).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact normalization n hn

end
end Fill

theorem OMA.solution : type_of% @OMA.S_oeis_a295928.main := Fill.result
