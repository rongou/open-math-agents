import OMAStatements.S_mo_248538
import Mathlib.Tactic

open OMA.S_mo_248538

namespace OMA.P_mo_248538

lemma compat_aux (p q : DomCond) (hm : p.1 ≤ q.1)
    (he : ∀ k, k < p.1 → p.2 k = q.2 k)
    (hl : ∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k) :
    domCompat p q := by
  refine ⟨(q.1, fun k => max (p.2 k) (q.2 k)), ⟨hm, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩⟩
  · intro k
    exact le_max_left _ _
  · intro k hk
    change max (p.2 k) (q.2 k) = p.2 k
    rw [← he k hk, max_self]
  · intro k
    exact le_max_right _ _
  · intro k hk
    change max (p.2 k) (q.2 k) = q.2 k
    apply max_eq_right
    by_cases h : k < p.1
    · exact (he k h).le
    · exact hl k (by omega) hk

lemma compat_forward (p q : DomCond) (h : domCompat p q) (hm : p.1 ≤ q.1) :
    (∀ k, k < p.1 → p.2 k = q.2 k) ∧
    (∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k) := by
  obtain ⟨r, hp, hq⟩ := h
  constructor
  · intro k hk
    exact (hp.2.2 k hk).symm.trans (hq.2.2 k (by omega))
  · intro k _ hk
    exact (hp.2.1 k).trans_eq (hq.2.2 k hk)

lemma diff_dense (N c : Nat) : prodDomDense (prodDiffHit N c) := by
  intro p
  let k := max N (max p.1.1 p.2.1)
  let v := max (p.1.2 k) (p.2.2 k)
  have h1 : p.1.1 ≤ k := by dsimp [k]; omega
  have h2 : p.2.1 ≤ k := by dsimp [k]; omega
  have hn : N ≤ k := le_max_left _ _
  refine ⟨⟨(k+1, fun i => if i = k then v+c else p.1.2 i),
    (k+1, fun i => if i = k then v else p.2.2 i)⟩, ?_, ?_⟩
  · constructor
    · refine ⟨by change p.1.1 ≤ k+1; omega, ?_, ?_⟩
      · intro i
        change p.1.2 i ≤ (if i = k then v+c else p.1.2 i)
        split
        · subst i
          exact (le_max_left _ _).trans (Nat.le_add_right _ _)
        · exact le_rfl
      · intro i hi
        change (if i = k then v+c else p.1.2 i) = p.1.2 i
        rw [if_neg (by omega)]
    · refine ⟨by change p.2.1 ≤ k+1; omega, ?_, ?_⟩
      · intro i
        change p.2.2 i ≤ (if i = k then v else p.2.2 i)
        split
        · subst i
          exact le_max_right _ _
        · exact le_rfl
      · intro i hi
        change (if i = k then v else p.2.2 i) = p.2.2 i
        rw [if_neg (by omega)]
  · exact ⟨k, hn, Nat.lt_succ_self _, Nat.lt_succ_self _, by simp⟩

end OMA.P_mo_248538

open OMA.P_mo_248538

theorem OMA.solution : type_of% @OMA.S_mo_248538.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨diff_dense, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    exact ⟨le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
  · intro p q r hp hq
    exact ⟨hp.1.trans hq.1, fun k => (hp.2.1 k).trans (hq.2.1 k),
      fun k hk => (hq.2.2 k (by have := hp.1; omega)).trans (hp.2.2 k hk)⟩
  · intro p q hp hq
    exact Prod.ext (le_antisymm hp.1 hq.1) (funext fun k => le_antisymm (hp.2.1 k) (hq.2.1 k))
  · intro p q
    constructor
    · intro h
      rcases le_total p.1 q.1 with hm | hm
      · exact Or.inl ⟨hm, compat_forward p q h hm⟩
      · obtain ⟨r, hp, hq⟩ := h
        exact Or.inr ⟨hm, compat_forward q p ⟨r, hq, hp⟩ hm⟩
    · rintro (⟨hm, he, hl⟩ | ⟨hm, he, hl⟩)
      · exact compat_aux p q hm he hl
      · obtain ⟨r, hq, hp⟩ := compat_aux q p hm he hl
        exact ⟨r, hp, hq⟩
  · intro p q hm he
    exact compat_aux p q hm.le he (by omega)
  · intro a
    refine ⟨⟨by simp, by simp⟩, ?_, ?_⟩
    · intro p q hp hq
      exact ⟨fun k hk => (hq.1 k (by have := hp.1; omega)).trans (hp.2.2 k hk),
        fun k => (hp.2.1 k).trans (hq.2 k)⟩
    · intro p q hp hq
      exact ⟨(max p.1 q.1, a), ⟨le_max_left _ _, hp.2, hp.1⟩,
        ⟨le_max_right _ _, hq.2, hq.1⟩, fun _ _ => rfl, fun _ => le_rfl⟩
  · intro h p
    refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (h k)), ⟨le_rfl, ?_, ?_⟩, ?_⟩
    · intro k
      change p.2 k ≤ (if k < p.1 then p.2 k else max (p.2 k) (h k))
      split <;> simp
    · intro k hk
      simp [hk]
    · intro k hk
      change h k ≤ (if k < p.1 then p.2 k else max (p.2 k) (h k))
      simp [Nat.not_lt.mpr hk]
  · rintro a h ⟨p, hp, hh⟩
    exact ⟨p.1, fun k hk => (hh k hk).trans (hp.2 k)⟩
  · intro a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q
      simp [domLe, domShift]
    · intro b p
      simp [domFilter, domShift]
    · intro E hE p
      obtain ⟨q, hq, he⟩ := hE (domShift a p)
      let r : DomCond := (q.1, fun k => q.2 k - a k)
      have hr : domShift a r = q := by
        refine Prod.ext ?_ ?_
        · rfl
        · funext k
          have hk := hq.2.1 k
          change a k + p.2 k ≤ q.2 k at hk
          change a k + (q.2 k - a k) = q.2 k
          omega
      refine ⟨r, ⟨hq.1, ?_, ?_⟩, ?_⟩
      · intro k
        have hk := hq.2.1 k
        change a k + p.2 k ≤ q.2 k at hk
        change p.2 k ≤ q.2 k - a k
        omega
      · intro k hk
        have h := hq.2.2 k hk
        change q.2 k = a k + p.2 k at h
        change q.2 k - a k = p.2 k
        omega
      · simpa only [hr] using he
    · rintro b E ⟨p, hp, he⟩
      exact ⟨domShift a p, by simpa [domFilter, domShift] using hp, he⟩
  · intro N p
    obtain ⟨q, hq, k, hk, h1, h2, he⟩ := diff_dense N 0 p
    exact ⟨q, hq, k, hk, h1, h2, by omega⟩
  · intro a b h
    have ha : ∀ N, ∃ k, N ≤ k ∧ a k = 0 := by
      intro N
      obtain ⟨p, hp, hq, k, hk, h1, h2, he⟩ := h N
      have h3 := hp.1 k h1
      change a k + b k = p.1.2 k at h3
      have h4 := hq.1 k h2
      exact ⟨k, hk, by omega⟩
    refine ⟨ha, ?_⟩
    rintro ⟨p, hp, hh⟩
    obtain ⟨k, hk, he⟩ := ha p.1
    have h1 := hh k hk
    have h2 := hp.2 k
    change 1 ≤ p.2 k at h1
    omega
  · intro a b h N c
    obtain ⟨p, hp, hq, k, hk, h1, h2, he⟩ := h N c
    have h3 := hp.1 k h1
    change a k + b k = p.1.2 k at h3
    have h4 := hq.1 k h2
    exact ⟨k, hk, by omega⟩
  · intro P le hre htr F G hfg hd
    have hg : ∀ x, G x → quotientPred le F x := by
      intro x hx y hy
      obtain ⟨z, hz, hz', _⟩ := hd x y hx (hfg y hy)
      exact ⟨z, hz, hz'⟩
    refine ⟨hg, ?_⟩
    intro E hE
    have hD : ∀ p, ∃ q, le p q ∧ (E q ∨ ¬ quotientPred le F q) := by
      intro p
      by_cases hp : quotientPred le F p
      · obtain ⟨q, _, hq, he⟩ := hE p hp
        exact ⟨q, hq, Or.inl he⟩
      · exact ⟨p, hre p, Or.inr hp⟩
    refine ⟨hD, ?_⟩
    intro h
    obtain ⟨p, hp, he | he⟩ := h _ hD
    · exact ⟨p, hp, he⟩
    · exact False.elim (he (hg p hp))
