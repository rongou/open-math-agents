import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1
import Mathlib

/-! Adjust outdegrees by reversing two-edge paths. A reversed edge can add only its opposite endpoint to the changed neighbors of a vertex. -/

namespace E743H2
open Finset
open scoped Classical

variable {n : ℕ}

/-- Vertices whose edge with `v` changed between `D` and `E`. -/
def ch (D E : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun t => (t∈D v ↔ t∉E v) ∨ (v∈D t ↔ v∉E t)

/-- Reverse the arc `a → c`. -/
def rev (E : Fin n → Finset (Fin n)) (a c : Fin n) : Fin n → Finset (Fin n) :=
  fun u => if u = a then (E a).erase c else if u = c then insert a (E c) else E u

theorem mem_rev (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (u v : Fin n) :
    v ∈ rev E a c u ↔ (v ∈ E u ∧ ¬(u = a ∧ v = c)) ∨ (u = c ∧ v = a) := by
  by_cases hu : u = a
  · subst u
    simp [rev, hac, and_comm]
  · by_cases hv : u = c
    · subst u
      simp [rev, hu, or_comm]
    · simp [rev, hu, hv]

theorem rev_asym {E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → u ∉ rev E a c v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1 h2
  rw [mem_rev E hac] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact has _ _ h1 h2
    · exact h1' ⟨h2b, h2a⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact h2' ⟨h1b, h1a⟩
    · exact hac (h1b.symm.trans h2a)

theorem rev_sub {D E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → v∈D u ∨ u∈D v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1
  rw [mem_rev E hac] at h1
  rcases h1 with ⟨h1, _⟩ | ⟨h1a, h1b⟩
  · exact hsub _ _ h1
  · subst h1a; subst h1b; exact (hsub _ _ hc).symm

theorem rev_card (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c)
    (hc : c ∈ E a) (ha : a ∉ E c) (v : Fin n) :
    (rev E a c v).card + (if v = a then 1 else 0) = (E v).card + (if v = c then 1 else 0) := by
  unfold rev
  by_cases hva : v = a
  · subst hva
    have := Finset.card_pos.mpr ⟨c, hc⟩
    simp only [if_true, if_neg hac, Finset.card_erase_of_mem hc]
    omega
  · by_cases hvc : v = c
    · subst hvc
      simp only [if_neg hva, if_true, Finset.card_insert_of_notMem ha]
    · simp only [if_neg hva, if_neg hvc]

theorem ch_rev (D E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (v : Fin n) :
    (ch D (rev E a c) v).card ≤
      (ch D E v).card + (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
  -- Only the opposite endpoint can newly appear among the changed neighbors.
  let extra : Finset (Fin n) := if v = a then {c} else if v = c then {a} else ∅
  have hs : ch D (rev E a c) v ⊆ ch D E v ∪ extra := by
    intro t ht
    by_cases ht' : t ∈ extra
    · exact mem_union_right _ ht'
    · apply mem_union_left
      simp only [ch, mem_filter, mem_univ, true_and, mem_rev E hac] at ht ⊢
      by_cases hv : v = a <;> by_cases hw : v = c <;> simp_all [extra]
  have hc := (card_le_card hs).trans (card_union_le _ _)
  by_cases hv : v = a <;> by_cases hw : v = c <;> simp_all [extra, Nat.add_assoc]

theorem step (D E : Fin n → Finset (Fin n)) {x y z : Fin n}
    (has : ∀ u v, v∈E u → u∉E v) (hsub : ∀ u v, v∈E u → v∈D u ∨ u∈D v)
    (hxz : z ∈ E x) (hzy : y ∈ E z) :
    ∃ E' : Fin n → Finset (Fin n),
      (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
      (∀ v, (E' v).card + (if v = x then 1 else 0) = (E v).card + (if v = y then 1 else 0)) ∧
      (∀ v, (ch D E' v).card ≤ (ch D E v).card + (if v = x then 1 else 0)
        + (if v = y then 1 else 0) + (if v = z then 2 else 0)) := by
  have hxz' : x ≠ z := by rintro rfl; exact has _ _ hxz hxz
  have hzy' : z ≠ y := by rintro rfl; exact has _ _ hzy hzy
  have h1as := rev_asym has hxz
  have h1sub := rev_sub (D := D) has hsub hxz
  have hzy1 : y ∈ rev E x z z :=
    (mem_rev E hxz' z y).mpr (Or.inl ⟨hzy, fun h => hxz' h.1.symm⟩)
  refine ⟨rev (rev E x z) z y, rev_asym h1as hzy1, rev_sub h1as h1sub hzy1, ?_, ?_⟩
  · intro v
    have e1 := rev_card E hxz' hxz (has _ _ hxz) v
    have e2 := rev_card (rev E x z) hzy' hzy1 (h1as _ _ hzy1) v
    omega
  · intro v
    have c1 := ch_rev D E hxz' v
    have c2 := ch_rev D (rev E x z) hzy' v
    split_ifs at c1 c2 ⊢ <;> omega

theorem main_ind (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ) (hM : 0 < M)
    (hp : ∀ x y, x≠y → 2*(b+2*M)+n*b/M < (univ.filter fun z => z∈D x ∧ y∈D z).card) :
    ∀ (k : ℕ) (E : Fin n → Finset (Fin n)) (m : Fin n → ℕ),
      (∑ v, ((E v).card - w v)) = k →
      (∀ u v, v∈E u → u∉E v) → (∀ u v, v∈E u → v∈D u ∨ u∈D v) →
      (∑ u, (E u).card) = ∑ u, w u →
      (∀ v, (ch D E v).card + ((E v).card - w v) + (w v - (E v).card) ≤ b + 2 * m v) →
      (∀ v, m v ≤ M) →
      (∑ v, m v) + (∑ v, ((E v).card - w v)) ≤ n * b →
      ∃ E' : Fin n → Finset (Fin n),
        (∀ u v, v∈E' u → u∉E' v) ∧ (∀ u v, v∈E' u → v∈D u ∨ u∈D v) ∧
        (∀ v, (E' v).card = w v) ∧ (∀ v, (ch D E' v).card ≤ b+2*M) := by
  intro k
  induction k with
  | zero =>
    intro E m hk has hsub htot hinv hm _
    have h0 : ∀ v, (E v).card - w v = 0 := by
      intro v
      exact (Finset.sum_eq_zero_iff.mp hk) v (mem_univ v)
    have hle : ∀ v ∈ (univ : Finset (Fin n)), (E v).card ≤ w v := fun v _ => by
      have := h0 v; omega
    have heq : ∀ v, (E v).card = w v := fun v =>
      (Finset.sum_eq_sum_iff_of_le hle).mp htot v (mem_univ v)
    refine ⟨E, has, hsub, heq, ?_⟩
    intro v
    have := hinv v
    have := hm v
    omega
  | succ k ih =>
    intro E m hk has hsub htot hinv hm hbud
    -- a vertex with surplus
    obtain ⟨x, hx⟩ : ∃ x, w x < (E x).card := by
      by_contra hno
      push Not at hno
      have : (∑ v, ((E v).card - w v)) = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hno v; omega)
      omega
    -- a vertex with deficit
    obtain ⟨y, hy⟩ : ∃ y, (E y).card < w y := by
      by_contra hno
      push Not at hno
      have : (∑ u, w u) < ∑ u, (E u).card :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨x, mem_univ x, hx⟩
      omega
    have hxy : x ≠ y := by rintro rfl; omega
    -- a usable middle vertex
    obtain ⟨z, hzx, hzy, hzcx, hzcy, hzm⟩ :
        ∃ z, z ∈ D x ∧ y ∈ D z ∧ z ∉ ch D E x ∧ z ∉ ch D E y ∧ m z < M := by
      by_contra hno
      push Not at hno
      have hsubset : (univ.filter fun z => z∈D x ∧ y∈D z) ⊆
          ch D E x ∪ ch D E y ∪ (univ.filter fun z => M ≤ m z) := by
        intro z hz
        rw [mem_filter] at hz
        by_cases h1 : z ∈ ch D E x
        · exact mem_union_left _ (mem_union_left _ h1)
        · by_cases h2 : z ∈ ch D E y
          · exact mem_union_left _ (mem_union_right _ h2)
          · exact mem_union_right _
              (mem_filter.mpr ⟨mem_univ z, hno z hz.2.1 hz.2.2 h1 h2⟩)
      have hc1 := card_le_card hsubset
      have hc2 := card_union_le (ch D E x ∪ ch D E y) (univ.filter fun z => M ≤ m z)
      have hc3 := card_union_le (ch D E x) (ch D E y)
      have hsat : (univ.filter fun z => M ≤ m z).card ≤ n * b / M := by
        rw [Nat.le_div_iff_mul_le hM]
        have h1 : (univ.filter fun z => M ≤ m z).card • M ≤
            ∑ z ∈ (univ.filter fun z => M ≤ m z), m z :=
          Finset.card_nsmul_le_sum _ _ _ (fun z hz => (mem_filter.mp hz).2)
        have h2 : (∑ z ∈ (univ.filter fun z => M ≤ m z), m z) ≤ ∑ z, m z :=
          Finset.sum_le_sum_of_subset (subset_univ _)
        rw [smul_eq_mul] at h1
        omega
      have := hp x y hxy
      have := hinv x
      have := hinv y
      have := hm x
      have := hm y
      omega
    have hzEx : z ∈ E x := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcx
      by_contra h
      exact hzcx.1 ⟨fun _ => h, fun _ => hzx⟩
    have hyEz : y ∈ E z := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcy
      by_contra h
      exact hzcy.2 ⟨fun _ => h, fun _ => hzy⟩
    have hxz' : x ≠ z := by rintro rfl; exact has _ _ hzEx hzEx
    have hzy' : z ≠ y := by rintro rfl; exact has _ _ hyEz hyEz
    obtain ⟨E', has', hsub', hcard, hch⟩ := step D E has hsub hzEx hyEz
    -- pointwise bookkeeping
    have hpt : ∀ v, ((E' v).card - w v) + (if v = x then 1 else 0) = ((E v).card - w v) := by
      intro v
      have := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy] at this
        rw [if_pos rfl]
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl] at this
          rw [if_neg hvx]
          omega
        · rw [if_neg hvx, if_neg hvy] at this
          rw [if_neg hvx]
          omega
    have hsum1 : (∑ v, ((E' v).card - w v)) + 1 = ∑ v, ((E v).card - w v) := by
      rw [← Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib]
      simp
    have hsumc : (∑ v, (E' v).card) + 1 = (∑ v, (E v).card) + 1 := by
      have := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => hcard v)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
      simpa using this
    have hsumm : (∑ v, (if v = z then m v + 1 else m v)) = (∑ v, m v) + 1 := by
      have : ∀ v, (if v = z then m v + 1 else m v) = m v + (if v = z then 1 else 0) := by
        intro v; split_ifs <;> rfl
      rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
      simp
    refine ih E' (fun v => if v = z then m v + 1 else m v) (by omega) has' hsub' (by omega)
      ?_ ?_ (by omega)
    · intro v
      have h1 := hch v
      have h2 := hinv v
      have h3 := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy, if_neg hxz'] at h1
        rw [if_pos rfl, if_neg hxy] at h3
        simp only [if_neg hxz']
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl, if_neg (Ne.symm hzy')] at h1
          rw [if_neg hvx, if_pos rfl] at h3
          simp only [if_neg (Ne.symm hzy')]
          omega
        · by_cases hvz : v = z
          · subst hvz
            rw [if_neg hvx, if_neg hvy, if_pos rfl] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_true]
            omega
          · rw [if_neg hvx, if_neg hvy, if_neg hvz] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_neg hvz]
            omega
    · intro v
      have := hm v
      show (if v = z then m v + 1 else m v) ≤ M
      split_ifs with h
      · subst h; omega
      · exact this

end E743H2

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1.H2 := by
  intro n D w b M hM hasD htot hcl hp
  have hch0 : ∀ v, (E743H2.ch D D v).card = 0 := by
    intro v
    rw [Finset.card_eq_zero]
    ext t
    simp [E743H2.ch]
  have hbud : (∑ v : Fin n, (0:ℕ)) + (∑ v, ((D v).card - w v)) ≤ n * b := by
    have : (∑ v, ((D v).card - w v)) ≤ ∑ _v : Fin n, b :=
      Finset.sum_le_sum (fun v _ => by have := hcl v; omega)
    simp at this ⊢
    exact this
  exact E743H2.main_ind D w b M hM hp _ D (fun _ => 0) rfl hasD
    (fun u v h => Or.inl h) htot
    (fun v => by have := hch0 v; have := hcl v; omega) (fun _ => Nat.zero_le _) hbud
