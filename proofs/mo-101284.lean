import OMAStatements.S_mo_101284
import Mathlib
namespace OMA.Aux101284
open OMA.S_mo_101284

abbrev G := lamplighter

def S (x : Configuration) : Finset ℤ := insert 0 (insert x.2 x.1)

theorem S_ne (x : Configuration) : (S x).Nonempty := Finset.insert_nonempty _ _

def r (x : Configuration) : ℤ := (S x).max' (S_ne x)
def l (x : Configuration) : ℤ := (S x).min' (S_ne x)
def F (x : Configuration) : ℤ := 2 * (r x - l x) - |x.2|

theorem mem_S {x : Configuration} {i : ℤ} : i ∈ S x ↔ i = 0 ∨ i = x.2 ∨ i ∈ x.1 := by
  simp [S]

theorem le_r {x : Configuration} {i : ℤ} (h : i ∈ S x) : i ≤ r x := Finset.le_max' _ _ h
theorem l_le {x : Configuration} {i : ℤ} (h : i ∈ S x) : l x ≤ i := Finset.min'_le _ _ h
theorem r_le {x : Configuration} {m : ℤ} (h : ∀ i ∈ S x, i ≤ m) : r x ≤ m :=
  Finset.max'_le _ _ _ h
theorem le_l {x : Configuration} {m : ℤ} (h : ∀ i ∈ S x, m ≤ i) : m ≤ l x :=
  Finset.le_min' _ _ _ h

theorem zero_le_r (x : Configuration) : 0 ≤ r x := le_r (mem_S.2 (Or.inl rfl))
theorem c_le_r (x : Configuration) : x.2 ≤ r x := le_r (mem_S.2 (Or.inr (Or.inl rfl)))
theorem l_le_zero (x : Configuration) : l x ≤ 0 := l_le (mem_S.2 (Or.inl rfl))
theorem l_le_c (x : Configuration) : l x ≤ x.2 := l_le (mem_S.2 (Or.inr (Or.inl rfl)))
theorem A_le_r {x : Configuration} {i : ℤ} (h : i ∈ x.1) : i ≤ r x :=
  le_r (mem_S.2 (Or.inr (Or.inr h)))
theorem l_le_A {x : Configuration} {i : ℤ} (h : i ∈ x.1) : l x ≤ i :=
  l_le (mem_S.2 (Or.inr (Or.inr h)))

/-- a rightward step x → y -/
def RStep (x y : Configuration) : Prop :=
  y.2 = x.2 + 1 ∧ ∀ i : ℤ, i ≠ x.2 → i ≠ y.2 → (i ∈ x.1 ↔ i ∈ y.1)

theorem step_r {x y : Configuration} (h : RStep x y) :
    r y = r x ∨ (r x = x.2 ∧ r y = x.2 + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hy : x.2 + 1 ≤ r y := h1 ▸ c_le_r y
  have a1 : r x ≤ r y := by
    apply r_le
    intro i hi
    rcases mem_S.1 hi with rfl | rfl | hi
    · exact zero_le_r y
    · omega
    · by_cases e1 : i = x.2
      · omega
      by_cases e2 : i = y.2
      · rw [e2]; exact c_le_r y
      exact A_le_r ((h2 i e1 e2).1 hi)
  have a2 : r y ≤ max (r x) (x.2 + 1) := by
    apply r_le
    intro i hi
    rcases mem_S.1 hi with rfl | rfl | hi
    · exact le_max_of_le_left (zero_le_r x)
    · rw [h1]; exact le_max_right _ _
    · by_cases e1 : i = x.2
      · rw [e1]; exact le_max_of_le_left (c_le_r x)
      by_cases e2 : i = y.2
      · rw [e2, h1]; exact le_max_right _ _
      exact le_max_of_le_left (A_le_r ((h2 i e1 e2).2 hi))
  have := c_le_r x
  rcases le_total (r x) (x.2 + 1) with h3 | h3
  · rw [max_eq_right h3] at a2
    by_cases e : r y = r x
    · exact Or.inl e
    · right; omega
  · rw [max_eq_left h3] at a2
    exact Or.inl (le_antisymm a2 a1)

theorem step_l {x y : Configuration} (h : RStep x y) :
    l y = l x ∨ (l x = x.2 ∧ l y = x.2 + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hy : l y ≤ x.2 + 1 := h1 ▸ l_le_c y
  have a1 : l x ≤ l y := by
    apply le_l
    intro i hi
    rcases mem_S.1 hi with rfl | rfl | hi
    · exact l_le_zero x
    · have := l_le_c x; omega
    · by_cases e1 : i = x.2
      · rw [e1]; exact l_le_c x
      by_cases e2 : i = y.2
      · have := l_le_c x; omega
      exact l_le_A ((h2 i e1 e2).2 hi)
  have a2 : min (l y) x.2 ≤ l x := by
    apply le_l
    intro i hi
    rcases mem_S.1 hi with rfl | rfl | hi
    · exact min_le_of_left_le (l_le_zero y)
    · exact min_le_right _ _
    · by_cases e1 : i = x.2
      · rw [e1]; exact min_le_right _ _
      by_cases e2 : i = y.2
      · rw [e2]; exact min_le_of_left_le (l_le_c y)
      exact min_le_of_left_le (l_le_A ((h2 i e1 e2).1 hi))
  have := l_le_c x
  by_cases e : l y = l x
  · exact Or.inl e
  · right
    rcases le_total (l y) x.2 with h3 | h3
    · rw [min_eq_left h3] at a2; omega
    · rw [min_eq_right h3] at a2; omega

theorem stepF_nonneg {x y : Configuration} (h : RStep x y) (hc : 0 ≤ x.2) :
    (r y = r x → F y = F x - 1) ∧ (r y ≠ r x → F y = F x + 1) := by
  have hl : l y = l x := by
    rcases step_l h with e | ⟨e1, e2⟩
    · exact e
    · have := l_le_zero y; omega
  have h1 := h.1
  unfold F
  rw [h1, abs_of_nonneg hc, abs_of_nonneg (by omega : (0:ℤ) ≤ x.2 + 1), hl]
  rcases step_r h with e | ⟨e1, e2⟩
  · constructor
    · intro _; rw [e]; ring
    · intro ne; exact absurd e ne
  · constructor
    · intro e; omega
    · intro _; rw [e1, e2]; ring

theorem stepF_neg {x y : Configuration} (h : RStep x y) (hc : x.2 < 0) :
    (l y = l x → F y = F x + 1) ∧ (l y ≠ l x → F y = F x - 1) := by
  have hr : r y = r x := by
    rcases step_r h with e | ⟨e1, e2⟩
    · exact e
    · have := zero_le_r x; omega
  have h1 := h.1
  unfold F
  rw [h1, abs_of_neg hc, hr]
  rcases le_or_gt 0 (x.2 + 1) with h0 | h0
  · have : x.2 = -1 := by omega
    rw [abs_of_nonneg h0]
    rcases step_l h with e | ⟨e1, e2⟩
    · constructor
      · intro _; rw [e]; omega
      · intro ne; exact absurd e ne
    · constructor
      · intro e; omega
      · intro _; rw [e1, e2]; omega
  · rw [abs_of_neg h0]
    rcases step_l h with e | ⟨e1, e2⟩
    · constructor
      · intro _; rw [e]; ring
      · intro ne; exact absurd e ne
    · constructor
      · intro e; omega
      · intro _; rw [e1, e2]; ring

theorem stepF {x y : Configuration} (h : RStep x y) : F y = F x + 1 ∨ F y = F x - 1 := by
  rcases le_or_gt 0 x.2 with hc | hc
  · have := stepF_nonneg h hc
    by_cases e : r y = r x
    · exact Or.inr (this.1 e)
    · exact Or.inl (this.2 e)
  · have := stepF_neg h hc
    by_cases e : l y = l x
    · exact Or.inl (this.1 e)
    · exact Or.inr (this.2 e)

theorem adj_iff {x y : Configuration} : G.Adj x y ↔ RStep x y ∨ RStep y x := by
  show ((y.2 = x.2 + 1 ∨ x.2 = y.2 + 1) ∧ ∀ i : ℤ, i ≠ x.2 → i ≠ y.2 → (i ∈ x.1 ↔ i ∈ y.1)) ↔ _
  unfold RStep
  constructor
  · rintro ⟨h | h, h2⟩
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, fun i a b => (h2 i b a).symm⟩
  · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
    · exact ⟨Or.inl h, h2⟩
    · exact ⟨Or.inr h, fun i a b => (h2 i b a).symm⟩

theorem adjF {x y : Configuration} (h : G.Adj x y) : F y = F x + 1 ∨ F y = F x - 1 := by
  rcases adj_iff.1 h with h | h
  · exact stepF h
  · rcases stepF h with e | e
    · right; omega
    · left; omega

theorem walkF {u v : Configuration} (p : G.Walk u v) : F v ≤ F u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases adjF h with e | e <;> push_cast <;> omega


theorem F_nonneg_aux (x : Configuration) : |x.2| ≤ r x - l x := by
  have := c_le_r x; have := l_le_c x; have := zero_le_r x; have := l_le_zero x
  rcases abs_cases x.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem r_eq {x : Configuration} {m : ℤ} (h1 : m ∈ S x) (h2 : ∀ i ∈ S x, i ≤ m) : r x = m :=
  le_antisymm (r_le h2) (le_r h1)
theorem l_eq {x : Configuration} {m : ℤ} (h1 : m ∈ S x) (h2 : ∀ i ∈ S x, m ≤ i) : l x = m :=
  le_antisymm (l_le h1) (le_l h2)

def sp : Configuration := ({0}, 0)

theorem small {x : Configuration} (h1 : r x = 0) (h2 : l x = 0) : x = origin ∨ x = sp := by
  have hc : x.2 = 0 := by have := c_le_r x; have := l_le_c x; omega
  have hA : x.1 ⊆ {0} := by
    intro i hi
    have := A_le_r hi; have := l_le_A hi
    rw [Finset.mem_singleton]; omega
  rcases Finset.subset_singleton_iff.1 hA with h | h
  · left; exact Prod.ext h hc
  · right; exact Prod.ext h hc

theorem descent (x : Configuration) (h0 : x ≠ origin) (h1 : x ≠ sp) :
    ∃ y, G.Adj y x ∧ F y = F x - 1 := by
  set c := x.2 with hcdef
  have caseA : 0 ≤ c → c < r x → ∃ y, G.Adj y x ∧ F y = F x - 1 := by
    intro hc hr
    have hs : RStep x (x.1, c + 1) := ⟨rfl, fun i _ _ => Iff.rfl⟩
    refine ⟨(x.1, c + 1), adj_iff.2 (Or.inr hs), ?_⟩
    apply (stepF_nonneg hs hc).1
    rcases step_r hs with e | ⟨e1, _⟩
    · exact e
    · omega
  have caseC : c ≤ 0 → l x < c → ∃ y, G.Adj y x ∧ F y = F x - 1 := by
    intro hc hl
    have hs : RStep (x.1, c - 1) x := ⟨by simp [c], fun i _ _ => Iff.rfl⟩
    refine ⟨(x.1, c - 1), adj_iff.2 (Or.inl hs), ?_⟩
    have := (stepF_neg hs (by simp; omega)).1
    have e : l x = l (x.1, c - 1) := by
      rcases step_l hs with e | ⟨_, e2⟩
      · exact e
      · simp at e2; omega
    have := this e; omega
  rcases lt_trichotomy c 0 with hc | hc | hc
  · by_cases hl : l x < c
    · exact caseC hc.le hl
    · have hlc : l x = c := le_antisymm (l_le_c x) (not_lt.1 hl)
      set y : Configuration := (x.1.erase c, c + 1) with hy
      have hs : RStep x y := ⟨rfl, fun i h1 _ => by simp [y]; intro _ h; exact h1 h⟩
      refine ⟨y, adj_iff.2 (Or.inr hs), ?_⟩
      apply (stepF_neg hs hc).2
      have : c + 1 ≤ l y := by
        apply le_l
        intro i hi
        rcases mem_S.1 hi with rfl | rfl | hi
        · omega
        · simp [y]
        · simp only [y, Finset.mem_erase] at hi
          have := l_le_A hi.2; omega
      omega
  · by_cases hr : 0 < r x
    · exact caseA hc.ge (by omega)
    by_cases hl : l x < 0
    · exact caseC hc.le (by omega)
    exfalso
    rcases small (le_antisymm (not_lt.1 hr) (zero_le_r x))
      (le_antisymm (l_le_zero x) (not_lt.1 hl)) with h | h
    · exact h0 h
    · exact h1 h
  · by_cases hr : c < r x
    · exact caseA hc.le hr
    · have hrc : r x = c := le_antisymm (not_lt.1 hr) (c_le_r x)
      set y : Configuration := (x.1.erase c, c - 1) with hy
      have hs : RStep y x := ⟨by simp [y, c], fun i _ h2 => by simp [y]; intro _ h; exact h2 h⟩
      refine ⟨y, adj_iff.2 (Or.inl hs), ?_⟩
      have : r y ≤ c - 1 := by
        apply r_le
        intro i hi
        rcases mem_S.1 hi with rfl | rfl | hi
        · omega
        · simp [y]
        · simp only [y, Finset.mem_erase] at hi
          have := A_le_r hi.2; omega
      have := (stepF_nonneg hs (by simp [y]; omega)).2 (by omega)
      omega

theorem F_origin : F origin = 0 := by
  have h1 : r origin = 0 := r_eq (by simp [S, origin]) (by intro i hi; simp [S, origin] at hi; omega)
  have h2 : l origin = 0 := l_eq (by simp [S, origin]) (by intro i hi; simp [S, origin] at hi; omega)
  show 2 * (r origin - l origin) - |origin.2| = 0
  rw [h1, h2]; simp [origin]

theorem F_sp : F sp = 0 := by
  have h1 : r sp = 0 := r_eq (by simp [S, sp]) (by intro i hi; simp [S, sp] at hi; omega)
  have h2 : l sp = 0 := l_eq (by simp [S, sp]) (by intro i hi; simp [S, sp] at hi; omega)
  show 2 * (r sp - l sp) - |sp.2| = 0
  rw [h1, h2]; simp [sp]

theorem F_one_adj {x : Configuration} (h : F x = 1) : G.Adj origin x := by
  have := F_nonneg_aux x
  have := c_le_r x; have := l_le_c x; have := zero_le_r x; have := l_le_zero x
  have hrl : r x - l x = 1 := by unfold F at h; have := abs_nonneg x.2; omega
  have hc : |x.2| = 1 := by unfold F at h; omega
  rw [adj_iff]
  rcases abs_cases x.2 with ⟨h3, _⟩ | ⟨h3, _⟩
  · left
    refine ⟨by simp [origin]; omega, fun i h1 h2 => ?_⟩
    simp only [origin, Finset.notMem_empty, false_iff]
    intro hi
    have := A_le_r hi; have := l_le_A hi; simp [origin] at h1; omega
  · right
    refine ⟨by simp [origin]; omega, fun i h1 h2 => ?_⟩
    simp only [origin, Finset.notMem_empty, iff_false]
    intro hi
    have := A_le_r hi; have := l_le_A hi; simp [origin] at h2; omega

theorem walk_exists : ∀ n : ℕ, ∀ x : Configuration, F x = n → x ≠ sp →
    ∃ p : G.Walk origin x, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro x hx hsp
    have := F_nonneg_aux x
    have := zero_le_r x; have := l_le_zero x
    have h1 : r x - l x = 0 := by
      unfold F at hx; have := abs_nonneg x.2; push_cast at hx; omega
    rcases small (x := x) (by omega) (by omega) with h | h
    · subst h; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · exact absurd h hsp
  | succ n ih =>
    intro x hx hsp
    have h0 : x ≠ origin := by intro h; rw [h, F_origin] at hx; push_cast at hx; omega
    obtain ⟨y, hy, hF⟩ := descent x h0 hsp
    by_cases hys : y = sp
    · subst hys
      rw [F_sp] at hF
      have hn : n = 0 := by push_cast at hx; omega
      subst hn
      exact ⟨SimpleGraph.Walk.cons (F_one_adj (by push_cast at hx; omega)) SimpleGraph.Walk.nil, rfl⟩
    · obtain ⟨p, hp⟩ := ih y (by push_cast at hx; omega) hys
      exact ⟨p.concat hy, by rw [SimpleGraph.Walk.length_concat, hp]⟩

theorem F_nonneg (x : Configuration) : 0 ≤ F x := by
  have := F_nonneg_aux x; have := abs_nonneg x.2; unfold F; omega

theorem sp_walk : ∃ p : G.Walk origin sp, p.length = 2 := by
  have h1 : G.Adj origin ({0}, 1) := by
    rw [adj_iff]; left
    refine ⟨rfl, fun i h1 h2 => ?_⟩
    simp [origin] at h1 h2 ⊢; omega
  have h2 : G.Adj (({0}, 1) : Configuration) sp := by
    rw [adj_iff]; right
    refine ⟨rfl, fun i h1 h2 => ?_⟩
    simp [sp] at h1 h2 ⊢
  exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), rfl⟩

theorem reach (x : Configuration) : G.Reachable origin x := by
  by_cases h : x = sp
  · subst h; obtain ⟨p, _⟩ := sp_walk; exact ⟨p⟩
  · obtain ⟨p, _⟩ := walk_exists (F x).toNat x (Int.toNat_of_nonneg (F_nonneg x)).symm h
    exact ⟨p⟩

theorem connected : G.Connected := ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem dist_ge (x : Configuration) : F x ≤ (G.dist origin x : ℤ) := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist origin x
  have := walkF p
  rw [F_origin, hp] at this; omega

theorem dist_le' (x : Configuration) (h : x ≠ sp) : (G.dist origin x : ℤ) ≤ F x := by
  obtain ⟨p, hp⟩ := walk_exists (F x).toNat x (Int.toNat_of_nonneg (F_nonneg x)).symm h
  have := SimpleGraph.dist_le p
  rw [hp] at this
  have := Int.toNat_of_nonneg (F_nonneg x)
  omega

theorem dist_eq (x : Configuration) (h : x ≠ sp) : (G.dist origin x : ℤ) = F x :=
  le_antisymm (dist_le' x h) (dist_ge x)

theorem dist_sp : G.dist origin sp ≤ 2 := by
  obtain ⟨p, hp⟩ := sp_walk
  exact hp ▸ SimpleGraph.dist_le p

end OMA.Aux101284

namespace OMA.Aux101284
open OMA.S_mo_101284

def addLamp (q : ℤ) (x : Configuration) : Configuration := (insert q x.1, x.2)

theorem addLamp_rstep {q : ℤ} {x y : Configuration} (h : RStep x y) :
    RStep (addLamp q x) (addLamp q y) := by
  refine ⟨h.1, fun i h1 h2 => ?_⟩
  simp only [addLamp, Finset.mem_insert]
  rw [h.2 i h1 h2]

theorem addLamp_adj {q : ℤ} {x y : Configuration} (h : G.Adj x y) :
    G.Adj (addLamp q x) (addLamp q y) := by
  rcases adj_iff.1 h with h | h
  · exact adj_iff.2 (Or.inl (addLamp_rstep h))
  · exact adj_iff.2 (Or.inr (addLamp_rstep h))

def Rin (s : Set Configuration) (x y : Configuration) : Prop :=
  G.Adj x y ∧ x ∈ s ∧ y ∈ s

theorem lift {s : Set Configuration} {q : ℤ} (hq : ∀ x : Configuration, q ∈ x.1 → x ∈ s)
    (u v : Configuration) :
    Relation.ReflTransGen (Rin s) (addLamp q u) (addLamp q v) := by
  have h : Relation.ReflTransGen G.Adj u v :=
    (SimpleGraph.reachable_iff_reflTransGen u v).1 (connected u v)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    refine ih.tail ⟨addLamp_adj hxy, hq _ ?_, hq _ ?_⟩ <;> simp [addLamp]

theorem rin_rev {s : Set Configuration} {a b : Configuration}
    (h : Relation.ReflTransGen (Rin s) a b) : Relation.ReflTransGen (Rin s) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact Relation.ReflTransGen.head ⟨hxy.1.symm, hxy.2.2, hxy.2.1⟩ ih

theorem addLamp_comm (p q : ℤ) (x : Configuration) :
    addLamp p (addLamp q x) = addLamp q (addLamp p x) := by
  simp [addLamp, Finset.insert_comm]

theorem oneEnd_proof : oneEnd := by
  intro K hK
  obtain ⟨B0, hB0⟩ := (hK.image (fun x : Configuration => |x.2| + ∑ i ∈ x.1, |i|)).bddAbove
  set B : ℤ := max B0 0
  have hB : ∀ x ∈ K, |x.2| ≤ B ∧ ∀ i ∈ x.1, |i| ≤ B := by
    intro x hx
    have h1 : |x.2| + ∑ i ∈ x.1, |i| ≤ B0 := hB0 ⟨x, hx, rfl⟩
    have h2 : 0 ≤ ∑ i ∈ x.1, |i| := Finset.sum_nonneg (fun i _ => abs_nonneg i)
    have h3 : B0 ≤ B := le_max_left _ _
    refine ⟨by omega, fun i hi => ?_⟩
    have : |i| ≤ ∑ j ∈ x.1, |j| :=
      Finset.single_le_sum (f := fun i => |i|) (fun i _ => abs_nonneg i) hi
    have := abs_nonneg x.2
    omega
  have hB0' : 0 ≤ B := le_max_right _ _
  have far : ∀ q : ℤ, B < |q| → ∀ x : Configuration, q ∈ x.1 → x ∈ Kᶜ := by
    intro q hq x hx hxK
    have := (hB x hxK).2 q hx; omega
  set L : Set Configuration := {x | |x.2| ≤ B ∧ ∀ i ∈ x.1, |i| ≤ B}
  have hLfin : L.Finite := by
    apply Set.Finite.subset (Finset.finite_toSet
      ((Finset.Icc (-B) B).powerset ×ˢ Finset.Icc (-B) B))
    intro x hx
    simp only [L, Set.mem_ofPred_eq] at hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset,
      Finset.mem_Icc]
    refine ⟨fun i hi => ?_, ?_⟩
    · have := hx.2 i hi; rw [Finset.mem_Icc]; constructor <;> cases abs_cases i <;> omega
    · have := hx.1; constructor <;> cases abs_cases x.2 <;> omega
  refine ⟨L, hLfin, fun x hx => hB x hx, ?_⟩
  -- every point outside L connects to its copy with lamp P lit
  set P : ℤ := B + 1
  have hP : B < |P| := by rw [abs_of_nonneg (by omega)]; omega
  have toP : ∀ a : Configuration, a ∉ L →
      Relation.ReflTransGen (Rin Kᶜ) a (addLamp P a) := by
    intro a ha
    -- find a far lamp q and a path from a to addLamp q a
    have hq : ∃ q : ℤ, B < |q| ∧ Relation.ReflTransGen (Rin Kᶜ) a (addLamp q a) := by
      simp only [L, Set.mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at ha
      rcases ha with h | ⟨i, hi, h⟩
      · refine ⟨a.2, h, ?_⟩
        have haK : a ∈ Kᶜ := fun hk => by have := (hB a hk).1; omega
        set y : Configuration := (insert a.2 a.1, a.2 + 1)
        have hy : y ∈ Kᶜ := far a.2 h y (by simp [y])
        have hz : addLamp a.2 a ∈ Kᶜ := far a.2 h _ (by simp [addLamp])
        have h1 : RStep a y := ⟨rfl, fun j h1 _ => by simp [y, h1]⟩
        have h2 : RStep (addLamp a.2 a) y := ⟨rfl, fun j _ _ => by simp [y, addLamp]⟩
        exact (Relation.ReflTransGen.single ⟨adj_iff.2 (Or.inl h1), haK, hy⟩).tail
          ⟨adj_iff.2 (Or.inr h2), hy, hz⟩
      · refine ⟨i, h, ?_⟩
        have : addLamp i a = a := by
          simp [addLamp, Finset.insert_eq_of_mem hi]
        rw [this]
    obtain ⟨q, hq, h1⟩ := hq
    have h2 := lift (far q hq) a (addLamp P a)
    have h3 := lift (far P hP) (addLamp q a) a
    rw [addLamp_comm] at h3
    exact h1.trans (h2.trans h3)
  intro a b ha hb
  refine ⟨fun h => ha (hB a h), fun h => hb (hB b h), ?_⟩
  exact (toP a ha).trans ((lift (far P hP) a b).trans
    (rin_rev (toP b hb)))

end OMA.Aux101284

namespace OMA.Aux101284
open OMA.S_mo_101284

def chR (k : ℤ) (j : ℕ) : Configuration := ({-k}, k + j)
def chL (k : ℤ) (j : ℕ) : Configuration := ({k}, -k - j)

theorem F_chR {k : ℤ} (hk : 0 < k) (j : ℕ) : F (chR k j) = 3 * k + j := by
  have h1 : r (chR k j) = k + j :=
    r_eq (by simp [S, chR]) (by intro i hi; simp [S, chR] at hi; omega)
  have h2 : l (chR k j) = -k :=
    l_eq (by simp [S, chR]) (by intro i hi; simp [S, chR] at hi; omega)
  show 2 * (r (chR k j) - l (chR k j)) - |(chR k j).2| = _
  rw [h1, h2, show (chR k j).2 = k + j from rfl, abs_of_nonneg (by omega)]
  ring

theorem F_chL {k : ℤ} (hk : 0 < k) (j : ℕ) : F (chL k j) = 3 * k + j := by
  have h1 : r (chL k j) = k :=
    r_eq (by simp [S, chL]) (by intro i hi; simp [S, chL] at hi; omega)
  have h2 : l (chL k j) = -k - j :=
    l_eq (by simp [S, chL]) (by intro i hi; simp [S, chL] at hi; omega)
  show 2 * (r (chL k j) - l (chL k j)) - |(chL k j).2| = _
  rw [h1, h2, show (chL k j).2 = -k - j from rfl, abs_of_neg (by omega)]
  ring

theorem chR_ne {k : ℤ} (hk : 0 < k) (j : ℕ) : chR k j ≠ sp := by
  intro h
  have := congrArg Prod.snd h
  simp [chR, sp] at this; omega

theorem chL_ne {k : ℤ} (hk : 0 < k) (j : ℕ) : chL k j ≠ sp := by
  intro h
  have := congrArg Prod.snd h
  simp [chL, sp] at this; omega

theorem chR_adj (k : ℤ) (j : ℕ) : G.Adj (chR k j) (chR k (j + 1)) :=
  adj_iff.2 (Or.inl ⟨by simp [chR]; ring, fun _ _ _ => Iff.rfl⟩)

theorem chL_adj (k : ℤ) (j : ℕ) : G.Adj (chL k j) (chL k (j + 1)) :=
  adj_iff.2 (Or.inr ⟨by simp [chL]; ring, fun _ _ _ => Iff.rfl⟩)

theorem dist_chR {k : ℤ} (hk : 0 < k) (j : ℕ) : (G.dist origin (chR k j) : ℤ) = 3 * k + j := by
  rw [dist_eq _ (chR_ne hk j), F_chR hk]

theorem dist_chL {k : ℤ} (hk : 0 < k) (j : ℕ) : (G.dist origin (chL k j) : ℤ) = 3 * k + j := by
  rw [dist_eq _ (chL_ne hk j), F_chL hk]

theorem path_chR {k : ℤ} (hk : 0 < k) (R : ℕ) (hR : (R : ℤ) < 3 * k) (j : ℕ) :
    Relation.ReflTransGen (Rin {v | R < G.dist origin v}) (chR k 0) (chR k j) := by
  have mem : ∀ j : ℕ, chR k j ∈ {v | R < G.dist origin v} := by
    intro j
    show R < G.dist origin (chR k j)
    have := dist_chR hk j; omega
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih => exact ih.tail ⟨chR_adj k j, mem j, mem (j + 1)⟩

theorem path_chL {k : ℤ} (hk : 0 < k) (R : ℕ) (hR : (R : ℤ) < 3 * k) (j : ℕ) :
    Relation.ReflTransGen (Rin {v | R < G.dist origin v}) (chL k 0) (chL k j) := by
  have mem : ∀ j : ℕ, chL k j ∈ {v | R < G.dist origin v} := by
    intro j
    show R < G.dist origin (chL k j)
    have := dist_chL hk j; omega
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih => exact ih.tail ⟨chL_adj k j, mem j, mem (j + 1)⟩

def Inv (k : ℤ) (x : Configuration) : Prop := 0 < x.2 ∧ l x = -k ∧ k ≤ r x

theorem inv_step {k : ℤ} (hk : 0 < k) {x y : Configuration} (hx : Inv k x) (hxy : G.Adj x y)
    (hy1 : 3 * k ≤ F y) (hy2 : F y ≤ 4 * k - 1) : Inv k y := by
  obtain ⟨c0, lx, rx⟩ := hx
  rcases adj_iff.1 hxy with h | h
  · have hry : r x ≤ r y := by rcases step_r h with e | ⟨e1, e2⟩ <;> omega
    have hly : l y = l x := by
      rcases step_l h with e | ⟨e1, _⟩
      · exact e
      · omega
    refine ⟨by rw [h.1]; omega, by rw [hly, lx], by omega⟩
  · have hly : l y = l x := by
      rcases step_l h with e | ⟨_, e2⟩
      · exact e.symm
      · rw [h.1] at c0; omega
    have hF : F y = 2 * (r y - l y) - |y.2| := rfl
    have hc : x.2 = y.2 + 1 := h.1
    have hry : k ≤ r y := by
      rcases step_r h with e | ⟨e1, e2⟩
      · omega
      · by_contra hlt
        have hyk : y.2 = k - 1 := by omega
        rw [hly, lx, e1, hyk, abs_of_nonneg (by omega)] at hF
        omega
    refine ⟨?_, by rw [hly, lx], hry⟩
    by_contra hle
    have : y.2 = 0 := by omega
    rw [hly, lx, this] at hF
    simp at hF
    omega

theorem not_reach (C : ℕ) (hC : 0 < C) :
    ¬ reachInside (annulus (3 * C - 1) C) (chR C 0) (chL C 0) := by
  rintro ⟨_, _, h⟩
  have hk : (0 : ℤ) < C := by exact_mod_cast hC
  have key : ∀ y, Relation.ReflTransGen (Rin (annulus (3 * C - 1) C)) (chR C 0) y →
      Inv C y := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨by simp [chR]; omega, ?_, ?_⟩
      · exact l_eq (by simp [S, chR]) (by intro i hi; simp [S, chR] at hi; omega)
      · exact le_of_eq (r_eq (by simp [S, chR]) (by intro i hi; simp [S, chR] at hi; omega)).symm
    | @tail x y' _ hxy ih =>
      obtain ⟨hadj, _, hyA⟩ := hxy
      have hyd : G.dist origin y' ≤ 3 * C - 1 + C := hyA.2
      have hyR : 3 * C - 1 < G.dist origin y' := by
        obtain ⟨hh, _⟩ := hyA
        obtain ⟨b, _, hb⟩ := hh 0
        exact hb.1
      have hne : y' ≠ sp := by
        intro e; rw [e] at hyR; have := dist_sp; omega
      have hd := dist_eq y' hne
      apply inv_step hk ih hadj
      · rw [← hd]; omega
      · rw [← hd]; omega
  have := (key _ h).1
  simp [chL] at this
  omega

theorem third (C : ℕ) (hC : 0 < C) : ∃ (R : ℕ) (a b : Configuration),
    a ∈ annulus R C ∧ b ∈ annulus R C ∧
      lamplighter.dist origin a = R + 1 ∧ lamplighter.dist origin b = R + 1 ∧
      ¬ reachInside (annulus R C) a b := by
  have hk : (0 : ℤ) < C := by exact_mod_cast hC
  refine ⟨3 * C - 1, chR C 0, chL C 0, ?_, ?_, ?_, ?_, not_reach C hC⟩
  · refine ⟨fun T => ⟨chR C T, ?_, ?_⟩, ?_⟩
    · show T < G.dist origin (chR C T); have := dist_chR hk T; omega
    · refine ⟨?_, ?_, path_chR hk _ (by omega) T⟩
      · show 3 * C - 1 < G.dist origin (chR C 0); have := dist_chR hk 0; omega
      · show 3 * C - 1 < G.dist origin (chR C T); have := dist_chR hk T; omega
    · show G.dist origin (chR C 0) ≤ 3 * C - 1 + C; have := dist_chR hk 0; omega
  · refine ⟨fun T => ⟨chL C T, ?_, ?_⟩, ?_⟩
    · show T < G.dist origin (chL C T); have := dist_chL hk T; omega
    · refine ⟨?_, ?_, path_chL hk _ (by omega) T⟩
      · show 3 * C - 1 < G.dist origin (chL C 0); have := dist_chL hk 0; omega
      · show 3 * C - 1 < G.dist origin (chL C T); have := dist_chL hk T; omega
    · show G.dist origin (chL C 0) ≤ 3 * C - 1 + C; have := dist_chL hk 0; omega
  · show G.dist origin (chR C 0) = 3 * C - 1 + 1; have := dist_chR hk 0; omega
  · show G.dist origin (chL C 0) = 3 * C - 1 + 1; have := dist_chL hk 0; omega

end OMA.Aux101284

theorem OMA.solution : type_of% @OMA.S_mo_101284.main := by
  refine ⟨OMA.Aux101284.connected, OMA.Aux101284.oneEnd_proof, ?_⟩
  intro C hC
  exact OMA.Aux101284.third C hC
