import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R1
import Mathlib

-- Reduction opg-stable-set-meeting-all-longest-directed-paths.R1.H1.R1 of the strongly connected case.
-- A cycle whose order is one below the longest path order has stable complement:
-- two consecutive outside vertices reachable directly from the cycle would extend
-- a traversal of the cycle to a longer path. A maximum-order cycle is spanning.
namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R1

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

private theorem append_path {V : Type*} {D : Digraph V} {m : ℕ}
    {p : Fin (m + 1) → V} (hp : IsDirectedPath D p)
    {x : V} (hx : x ∉ Set.range p) (he : D.Adj (p (Fin.last m)) x) :
    IsDirectedPath D (Fin.snoc p x) := by
  refine ⟨Fin.snoc_injective_of_injective hp.1 hx, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using he
  | cast i =>
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hp.2 i

private theorem rotate_cycle {V : Type*} {D : Digraph V} {m : ℕ}
    (c : Fin (m + 1) → V) (hc : Function.Injective c)
    (hcycle : ∀ i, D.Adj (c i) (c (i + 1))) (j : Fin (m + 1)) :
    ∃ d : Fin (m + 1) → V, IsDirectedPath D d ∧
      d (Fin.last m) = c j ∧ Set.range d ⊆ Set.range c := by
  let d : Fin (m + 1) → V := fun i => c (i + (j - Fin.last m))
  refine ⟨d, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i i' h
    exact add_right_cancel (hc h)
  · intro i
    have hs : i.succ = i.castSucc + 1 := by
      calc
        i.succ = finRotate (m + 1) i.castSucc := (finRotate_of_lt i.isLt).symm
        _ = _ := finRotate_apply _
    simpa only [d, hs, add_right_comm i.castSucc 1] using
      hcycle (i.castSucc + (j - Fin.last m))
  · change c (Fin.last m + (j - Fin.last m)) = c j
    rw [add_comm, sub_add_cancel]
  · rintro _ ⟨i, rfl⟩
    exact Set.mem_range_self _

private theorem outside_independent {V : Type*} {D : Digraph V} {m : ℕ}
    (c : Fin (m + 1) → V) (hc : Function.Injective c)
    (hcycle : ∀ i, D.Adj (c i) (c (i + 1)))
    (hreach : ∀ v, Relation.ReflTransGen D.Adj (c 0) v)
    (hbound : ∀ p : Fin (m + 3) → V, ¬ IsDirectedPath D p) :
    (Set.range c)ᶜ.Pairwise (fun u v => ¬ D.Adj u v) := by
  have forbid (j : Fin (m + 1)) {x y : V}
      (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (hxy : x ≠ y)
      (he : D.Adj (c j) x) (hf : D.Adj x y) : False := by
    obtain ⟨d, hd, hdlast, hrange⟩ := rotate_cycle c hc hcycle j
    have hdx : x ∉ Set.range d := fun hm => hx (hrange hm)
    have hdxy : y ∉ Set.range (Fin.snoc d x) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact hxy (by simpa only [Fin.snoc_last] using hi)
      | cast i => exact hy (hrange ⟨_, by simpa only [Fin.snoc_castSucc] using hi⟩)
    have hpx := append_path hd hdx (hdlast.symm ▸ he)
    have hpy := append_path hpx hdxy (by simpa only [Fin.snoc_last] using hf)
    exact hbound _ hpy
  have reach (v : V) : v ∈ Set.range c ∨ ∃ j, D.Adj (c j) v := by
    have hw := hreach v
    induction hw with
    | refl => exact Or.inl (Set.mem_range_self 0)
    | @tail x y _ hxy ih =>
      by_cases hy : y ∈ Set.range c
      · exact Or.inl hy
      · rcases ih with ⟨i, rfl⟩ | ⟨j, hj⟩
        · exact Or.inr ⟨i, hxy⟩
        · by_cases hx : x ∈ Set.range c
          · obtain ⟨i, rfl⟩ := hx
            exact Or.inr ⟨i, hxy⟩
          · by_cases h : x = y
            · subst y
              exact Or.inr ⟨j, hj⟩
            · exact (forbid j hx hy h hj hxy).elim
  intro x hx y hy hxy h
  exact (reach x).elim (fun hx' => hx hx') fun ⟨j, hj⟩ => forbid j hx hy hxy hj h

private theorem transversal {V : Type*} {D : Digraph V} {m : ℕ}
    (c : Fin (m + 1) → V) (hc : Function.Injective c)
    (hcycle : ∀ i, D.Adj (c i) (c (i + 1)))
    (hreach : ∀ v, Relation.ReflTransGen D.Adj (c 0) v)
    (hbound : ∀ p : Fin (m + 3) → V, ¬ IsDirectedPath D p)
    (hlong : ∃ p : Fin (m + 2) → V, IsDirectedPath D p) :
    ∃ S : Set V, S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → V), IsDirectedPath D p →
        (∀ (k : ℕ) (q : Fin (k + 1) → V), IsDirectedPath D q → k ≤ n) →
        ∃ i, p i ∈ S := by
  refine ⟨(Set.range c)ᶜ, outside_independent c hc hcycle hreach hbound, ?_⟩
  intro n p hp hmax
  by_contra! h
  have hall : ∀ i, ∃ j, c j = p i := by simpa using h
  choose j hj using hall
  have hjinj : Function.Injective j := by
    intro x y he
    apply hp.1
    rw [← hj x, ← hj y, he]
  have hcard := Fintype.card_le_of_injective j hjinj
  simp only [Fintype.card_fin] at hcard
  obtain ⟨q, hq⟩ := hlong
  have hn := hmax (m + 1) q hq
  omega

private theorem ordered_cycle {V : Type*} {D : Digraph V} {m : ℕ}
    (c : Fin (m + 1) → V) (hc : IsDirectedPath D c)
    (hclose : D.Adj (c (Fin.last m)) (c 0)) :
    ∀ i, D.Adj (c i) (c (i + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [← finRotate_apply, finRotate_last]
    exact hclose
  | cast i =>
    have hs : i.castSucc + 1 = i.succ := by
      calc
        i.castSucc + 1 = finRotate (m + 1) i.castSucc := (finRotate_apply _).symm
        _ = i.succ := finRotate_of_lt i.isLt
    simpa only [hs] using hc.2 i

private theorem spanning_cycle {N m : ℕ} {D : Digraph (Fin N)}
    (c : Fin (m + 1) → Fin N) (hc : IsDirectedPath D c)
    (hclose : D.Adj (c (Fin.last m)) (c 0))
    (hreach : ∀ v, Relation.ReflTransGen D.Adj (c 0) v)
    (hbound : ∀ p : Fin (m + 2) → Fin N, ¬ IsDirectedPath D p) :
    ∀ v, v ∈ Set.range c := by
  intro v
  have hv := hreach v
  induction hv with
  | refl => exact Set.mem_range_self 0
  | @tail x y _ he ih =>
    obtain ⟨j, rfl⟩ := ih
    by_contra hy
    obtain ⟨p, hp, hlast, hrange⟩ := rotate_cycle c hc.1 (ordered_cycle c hc hclose) j
    exact hbound _ (append_path hp (fun hp' => hy (hrange hp')) (hlast.symm ▸ he))

private theorem of_spanning_cycle {N m : ℕ} {D : Digraph (Fin N)}
    (c : Fin (m + 1) → Fin N) (hc : IsDirectedPath D c)
    (hclose : D.Adj (c (Fin.last m)) (c 0))
    (hreach : ∀ v, Relation.ReflTransGen D.Adj (c 0) v)
    (hbound : ∀ p : Fin (m + 2) → Fin N, ¬ IsDirectedPath D p) :
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (k : ℕ) (q : Fin (k + 1) → Fin N), IsDirectedPath D q → k ≤ n) →
        ∃ i, p i ∈ S := by
  have hsurj : Function.Surjective c := spanning_cycle c hc hclose hreach hbound
  have hcard := Fintype.card_le_of_surjective c hsurj
  simp only [Fintype.card_fin] at hcard
  refine ⟨{c 0}, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  · intro n p hp hmax
    have hn := hmax m c hc
    have hn' := Fintype.card_le_of_injective p hp.1
    simp only [Fintype.card_fin] at hn'
    let e : Fin N ≃ Fin (n + 1) := finCongr (by omega)
    have hs : Function.Surjective (p ∘ e) := Finite.surjective_of_injective (hp.1.comp e.injective)
    obtain ⟨i, hi⟩ := hs (c 0)
    exact ⟨e i, hi⟩

private theorem exists_maximum {N : ℕ} {D : Digraph (Fin N)}
    (h : ∃ p : Fin 4 → Fin N, IsDirectedPath D p) :
    ∃ L, (∃ p : Fin (L + 1) → Fin N, IsDirectedPath D p) ∧
      ∀ n (p : Fin (n + 1) → Fin N), IsDirectedPath D p → n ≤ L := by
  classical
  let s := (Finset.range (N + 1)).filter (fun n =>
    ∃ p : Fin (n + 1) → Fin N, IsDirectedPath D p)
  have hcard (n : ℕ) (p : Fin (n + 1) → Fin N) (hp : IsDirectedPath D p) : n < N + 1 := by
    have h := Fintype.card_le_of_injective p hp.1
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨p, hp⟩ := h
  have hs : s.Nonempty := ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcard 3 p hp), p, hp⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  intro n q hq
  exact Finset.le_max' s n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcard n q hq), q, hq⟩)

/-- Longest path order exceeds circumference by exactly two. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)),
    4 ≤ N →
    (∀ v, ¬ D.Adj v v) →
    (∀ u v, Relation.ReflTransGen D.Adj u v) →
    (∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n + 1) → Fin N),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) →
    (∃ p : Fin 4 → Fin N, IsDirectedPath D p) →
    (∃ (k : ℕ) (c : Fin (2 * k + 3) → Fin N),
      IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) →
    ∀ L : ℕ,
    (∃ p : Fin (L + 1) → Fin N, IsDirectedPath D p) →
    (∀ n (p : Fin (n + 1) → Fin N), IsDirectedPath D p → n ≤ L) →
    (∀ m (c : Fin (m + 1) → Fin N), IsDirectedPath D c →
      D.Adj (c (Fin.last m)) (c 0) → m + 2 ≤ L) →
    (∃ (m : ℕ) (c : Fin (m + 1) → Fin N), m + 2 = L ∧
      IsDirectedPath D c ∧ D.Adj (c (Fin.last m)) (c 0)) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

/-- Longest path order exceeds circumference by at least three. -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)),
    4 ≤ N →
    (∀ v, ¬ D.Adj v v) →
    (∀ u v, Relation.ReflTransGen D.Adj u v) →
    (∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n + 1) → Fin N),
      IsDirectedPath D p ∧
      (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) ∧
      ∃ i, p i = v) →
    (∃ p : Fin 4 → Fin N, IsDirectedPath D p) →
    (∃ (k : ℕ) (c : Fin (2 * k + 3) → Fin N),
      IsDirectedPath D c ∧ D.Adj (c (Fin.last (2 * k + 2))) (c 0)) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) →
    (¬ ∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) →
    ∀ L : ℕ,
    (∃ p : Fin (L + 1) → Fin N, IsDirectedPath D p) →
    (∀ n (p : Fin (n + 1) → Fin N), IsDirectedPath D p → n ≤ L) →
    (∀ m (c : Fin (m + 1) → Fin N), IsDirectedPath D c →
      D.Adj (c (Fin.last m)) (c 0) → m + 3 ≤ L) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

theorem main : H1 → H2 → OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1.H1 := by
  intro h1 h2 N D hN hloop hstrong hcrit h4 hodd hkernel hrevKernel
  obtain ⟨L, hL, hmax⟩ := exists_maximum h4
  classical
  by_cases hnear : ∃ (m : ℕ) (c : Fin (m + 1) → Fin N),
      L ≤ m + 1 ∧ IsDirectedPath D c ∧ D.Adj (c (Fin.last m)) (c 0)
  · obtain ⟨m, c, hnear, hc, hclose⟩ := hnear
    have hle := hmax m c hc
    by_cases heq : m = L
    · exact of_spanning_cycle c hc hclose (hstrong (c 0))
        (fun p hp => by have := hmax (m + 1) p hp; omega)
    · have heq' : L = m + 1 := by omega
      subst L
      exact transversal c hc.1 (ordered_cycle c hc hclose) (hstrong (c 0))
        (fun p hp => by have := hmax (m + 2) p hp; omega) hL
  · have hgap (m : ℕ) (c : Fin (m + 1) → Fin N) (hc : IsDirectedPath D c)
        (hclose : D.Adj (c (Fin.last m)) (c 0)) : m + 2 ≤ L := by
      by_contra h
      exact hnear ⟨m, c, by omega, hc, hclose⟩
    by_cases htwo : ∃ (m : ℕ) (c : Fin (m + 1) → Fin N), m + 2 = L ∧
        IsDirectedPath D c ∧ D.Adj (c (Fin.last m)) (c 0)
    · exact h1 N D hN hloop hstrong hcrit h4 hodd hkernel hrevKernel L hL hmax hgap htwo
    · refine h2 N D hN hloop hstrong hcrit h4 hodd hkernel hrevKernel L hL hmax ?_
      intro m c hc hclose
      have h := hgap m c hc hclose
      by_contra h'
      exact htwo ⟨m, c, by omega, hc, hclose⟩

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R1
