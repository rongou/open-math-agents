import OMAReductions.R_oeis_a128508_R1
import Mathlib

namespace OMA.A128508Proof

open OMA.S_oeis_a128508

abbrev PP (t : ℕ) (s : Multiset ℕ) : Prop := s ≠ 0 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y + t

abbrev QQ (t : ℕ) (s : Multiset ℕ) : Prop := ∀ x ∈ s, x ≤ t

def D (t n : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition n => PP t p.parts)).card

def Q (t n : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition n => QQ t p.parts)).card

theorem ex_max (s : Multiset ℕ) (h : s ≠ 0) : ∃ M ∈ s, ∀ y ∈ s, y ≤ M := by
  obtain ⟨M, hM, h2⟩ := Finset.exists_max_image s.toFinset id (Multiset.toFinset_nonempty.2 h)
  exact ⟨M, Multiset.mem_toFinset.1 hM, fun y hy => h2 y (Multiset.mem_toFinset.2 hy)⟩

theorem ex_min (s : Multiset ℕ) (h : s ≠ 0) : ∃ m ∈ s, ∀ y ∈ s, m ≤ y := by
  obtain ⟨M, hM, h2⟩ := Finset.exists_min_image s.toFinset id (Multiset.toFinset_nonempty.2 h)
  exact ⟨M, Multiset.mem_toFinset.1 hM, fun y hy => h2 y (Multiset.mem_toFinset.2 hy)⟩

theorem sup_eq {s : Multiset ℕ} {M : ℕ} (hM : M ∈ s) (h : ∀ y ∈ s, y ≤ M) : s.sup = M :=
  le_antisymm (Multiset.sup_le.2 h) (Multiset.le_sup hM)

theorem sup_mem (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  obtain ⟨M, hM, h2⟩ := ex_max s h
  rw [sup_eq hM h2]; exact hM

theorem sum_cons_erase {s : Multiset ℕ} {x : ℕ} (h : x ∈ s) : x + (s.erase x).sum = s.sum := by
  conv_rhs => rw [← Multiset.cons_erase h]
  rw [Multiset.sum_cons]

def down (t n : ℕ) (q : Nat.Partition (n + t)) (h : ∃ x ∈ q.parts, t < x) : Nat.Partition n where
  parts := (q.parts.sup - t) ::ₘ q.parts.erase q.parts.sup
  parts_pos := by
    obtain ⟨x, hx, hxt⟩ := h
    have hle := Multiset.le_sup hx
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · omega
    · exact q.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    obtain ⟨x, hx, hxt⟩ := h
    have hle := Multiset.le_sup hx
    have hne : q.parts ≠ 0 := fun h0 => by simp [h0] at hx
    have h1 := sum_cons_erase (sup_mem _ hne)
    rw [q.parts_sum] at h1
    rw [Multiset.sum_cons]
    omega

theorem D_rec (t n : ℕ) (ht : 1 ≤ t) : D t (n + t) = Q t (n + t) + D t n := by
  unfold D Q
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition (n + t) => PP t p.parts)) (fun p => QQ t p.parts)]
  congr 1
  · rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro hq
      refine ⟨⟨?_, ?_⟩, hq⟩
      · intro h0
        have := p.parts_sum
        rw [h0, Multiset.sum_zero] at this
        omega
      · intro x hx y hy
        have := hq x hx
        have := p.parts_pos hy
        omega
  · rw [Finset.filter_filter]
    have key : ∀ q ∈ Finset.univ.filter
        (fun p : Nat.Partition (n + t) => PP t p.parts ∧ ¬ QQ t p.parts),
        ∃ x ∈ q.parts, t < x := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨_, hq⟩ := hq
      simp only [QQ, not_forall, not_le] at hq
      obtain ⟨x, hx, hxt⟩ := hq
      exact ⟨x, hx, hxt⟩
    apply Finset.card_bij (fun q hq => down t n q (key q hq))
    · intro q hq
      have hk := key q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨⟨hne, hpw⟩, _⟩ := hq
      obtain ⟨x, hx, hxt⟩ := hk
      have hL := sup_mem _ hne
      have hxL := Multiset.le_sup hx
      refine ⟨Multiset.cons_ne_zero, ?_⟩
      intro u hu v hv
      simp only [down, Multiset.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · omega
      · have := hpw _ hL _ (Multiset.mem_of_mem_erase hv); omega
      · have := Multiset.le_sup (Multiset.mem_of_mem_erase hu); omega
      · exact hpw _ (Multiset.mem_of_mem_erase hu) _ (Multiset.mem_of_mem_erase hv)
    · intro q1 hq1 q2 hq2 heq
      have hk1 := key q1 hq1
      have hk2 := key q2 hq2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      obtain ⟨⟨hne1, hpw1⟩, _⟩ := hq1
      obtain ⟨⟨hne2, hpw2⟩, _⟩ := hq2
      obtain ⟨x1, hx1, hxt1⟩ := hk1
      obtain ⟨x2, hx2, hxt2⟩ := hk2
      have hL1 := sup_mem _ hne1
      have hL2 := sup_mem _ hne2
      have h1 := Multiset.le_sup hx1
      have h2 := Multiset.le_sup hx2
      have hp := congrArg Nat.Partition.parts heq
      simp only [down] at hp
      
      have m1 : q1.parts.sup - t ∈ (q2.parts.sup - t) ::ₘ q2.parts.erase q2.parts.sup := by
        rw [← hp]; exact Multiset.mem_cons_self _ _
      have m2 : q2.parts.sup - t ∈ (q1.parts.sup - t) ::ₘ q1.parts.erase q1.parts.sup := by
        rw [hp]; exact Multiset.mem_cons_self _ _
      have ge1 : q2.parts.sup - t ≤ q1.parts.sup - t := by
        rcases Multiset.mem_cons.1 m1 with h | h
        · omega
        · have := hpw2 _ hL2 _ (Multiset.mem_of_mem_erase h); omega
      have ge2 : q1.parts.sup - t ≤ q2.parts.sup - t := by
        rcases Multiset.mem_cons.1 m2 with h | h
        · omega
        · have := hpw1 _ hL1 _ (Multiset.mem_of_mem_erase h); omega
      have hLL : q1.parts.sup = q2.parts.sup := by omega
      rw [hLL, Multiset.cons_inj_right] at hp
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase hL1, ← Multiset.cons_erase hL2, hLL, hp]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hne, hpw⟩ := hp
      obtain ⟨m, hm, hmin⟩ := ex_min _ hne
      have hmpos := p.parts_pos hm
      let q : Nat.Partition (n + t) :=
        { parts := (m + t) ::ₘ p.parts.erase m
          parts_pos := by
            intro i hi
            rcases Multiset.mem_cons.1 hi with rfl | hi
            · omega
            · exact p.parts_pos (Multiset.mem_of_mem_erase hi)
          parts_sum := by
            have h1 := sum_cons_erase hm
            rw [p.parts_sum] at h1
            rw [Multiset.sum_cons]
            omega }
      have hqmax : ∀ y ∈ q.parts, y ≤ m + t := by
        intro y hy
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact hpw _ (Multiset.mem_of_mem_erase hy) _ hm
      have hqsup : q.parts.sup = m + t := sup_eq (Multiset.mem_cons_self _ _) hqmax
      have hqmem : q ∈ Finset.univ.filter
          (fun p : Nat.Partition (n + t) => PP t p.parts ∧ ¬ QQ t p.parts) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨Multiset.cons_ne_zero, ?_⟩, ?_⟩
        · intro u hu v hv
          have hu' := hqmax u hu
          rcases Multiset.mem_cons.1 hv with rfl | hv
          · omega
          · have := hmin _ (Multiset.mem_of_mem_erase hv); omega
        · intro h
          have := h (m + t) (Multiset.mem_cons_self _ _)
          omega
      refine ⟨q, hqmem, ?_⟩
      apply Nat.Partition.ext
      simp only [down]
      rw [hqsup]
      show (m + t - t) ::ₘ ((m + t) ::ₘ p.parts.erase m).erase (m + t) = p.parts
      rw [Multiset.erase_cons_head, Nat.add_sub_cancel, Multiset.cons_erase hm]

def eraseP (t n : ℕ) (q : Nat.Partition (n + t + 1)) (h : t + 1 ∈ q.parts) : Nat.Partition n where
  parts := q.parts.erase (t + 1)
  parts_pos := fun hi => q.parts_pos (Multiset.mem_of_mem_erase hi)
  parts_sum := by
    have h1 := sum_cons_erase h
    rw [q.parts_sum] at h1
    omega

theorem Q_rec (t n : ℕ) : Q (t + 1) (n + t + 1) = Q t (n + t + 1) + Q (t + 1) n := by
  unfold Q
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition (n + t + 1) => QQ (t + 1) p.parts)) (fun p => t + 1 ∈ p.parts),
    add_comm]
  congr 1
  · rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨h1, h2⟩ x hx
      have := h1 x hx
      have : x ≠ t + 1 := fun h => h2 (h ▸ hx)
      omega
    · intro h
      refine ⟨fun x hx => by have := h x hx; omega, fun hm => ?_⟩
      have := h _ hm
      omega
  · rw [Finset.filter_filter]
    have key : ∀ q ∈ Finset.univ.filter
        (fun p : Nat.Partition (n + t + 1) => QQ (t + 1) p.parts ∧ t + 1 ∈ p.parts),
        t + 1 ∈ q.parts := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq.2
    apply Finset.card_bij (fun q hq => eraseP t n q (key q hq))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      intro x hx
      exact hq.1 x (Multiset.mem_of_mem_erase hx)
    · intro q1 hq1 q2 hq2 heq
      have hp := congrArg Nat.Partition.parts heq
      simp only [eraseP] at hp
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase (key q1 hq1), ← Multiset.cons_erase (key q2 hq2), hp]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let q : Nat.Partition (n + t + 1) :=
        { parts := (t + 1) ::ₘ p.parts
          parts_pos := by
            intro i hi
            rcases Multiset.mem_cons.1 hi with rfl | hi
            · omega
            · exact p.parts_pos hi
          parts_sum := by rw [Multiset.sum_cons, p.parts_sum]; omega }
      have hqmem : q ∈ Finset.univ.filter
          (fun p : Nat.Partition (n + t + 1) => QQ (t + 1) p.parts ∧ t + 1 ∈ p.parts) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Multiset.mem_cons_self _ _⟩
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact hp x hx
      refine ⟨q, hqmem, ?_⟩
      apply Nat.Partition.ext
      simp only [eraseP]
      exact Multiset.erase_cons_head _ _

theorem Q_small (t m : ℕ) (h : m ≤ t) : Q (t + 1) m = Q t m := by
  unfold Q
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · intro _ x hx
    have := Nat.Partition.le_of_mem_parts hx
    omega
  · intro h2 x hx
    have := h2 x hx
    omega

theorem Q_zero_left (t : ℕ) : Q t 0 = 1 := by
  unfold Q
  rw [Finset.filter_true_of_mem]
  · rfl
  · intro p _ x hx
    simp [Nat.Partition.partition_zero_parts] at hx

theorem Q_zero_succ (n : ℕ) : Q 0 (n + 1) = 0 := by
  unfold Q
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  have hne : p.parts ≠ 0 := by
    intro h0
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := h x hx
  have := p.parts_pos hx
  omega

theorem D_zero (t : ℕ) : D t 0 = 0 := by
  unfold D
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact h.1 (Nat.Partition.partition_zero_parts p)

theorem D_small (t m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ t) : D t m = Q t m := by
  unfold D Q
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · intro _ x hx
    have := Nat.Partition.le_of_mem_parts hx
    omega
  · intro _
    refine ⟨?_, ?_⟩
    · intro h0
      have := p.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    · intro x hx y hy
      have := Nat.Partition.le_of_mem_parts hx
      have := p.parts_pos hy
      omega

theorem a_split (n : ℕ) : D 3 n = a n + D 2 n := by
  unfold D a
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter
    (fun p : Nat.Partition n => PP 3 p.parts)) (fun p => PP 2 p.parts), add_comm]
  congr 1
  · rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨hne, hpw⟩, h2⟩
      obtain ⟨m, hm, hmin⟩ := ex_min _ hne
      simp only [PP, not_and, not_forall, not_le] at h2
      obtain ⟨z, hz, w, hw, hzw⟩ := h2 hne
      have h1 := hpw z hz m hm
      have h3 := hmin w hw
      have hz3 : z = m + 3 := by omega
      refine ⟨m, Multiset.mem_toFinset.2 hm, hz3 ▸ hz, fun y hy => ⟨hmin y hy, ?_⟩⟩
      exact hpw y hy m hm
    · rintro ⟨x, hx, hx3, hall⟩
      have hx' := Multiset.mem_toFinset.1 hx
      refine ⟨⟨fun h0 => by simp [h0] at hx', ?_⟩, ?_⟩
      · intro u hu v hv
        have := hall u hu
        have := hall v hv
        omega
      · intro h
        have := h.2 _ hx3 _ hx'
        omega
  · rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨h.1, ?_⟩, h⟩
      intro x hx y hy
      have := h.2 x hx y hy
      omega

theorem Q1 (n : ℕ) : Q 1 n = 1 := by
  induction n with
  | zero => exact Q_zero_left 1
  | succ n ih =>
    have := Q_rec 0 n
    simp only [Nat.add_zero, Q_zero_succ, zero_add] at this
    rw [this, ih]

theorem Q2 (n : ℕ) : Q 2 n = n / 2 + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact Q_zero_left 2
    | 1 => rw [Q_small 1 1 le_rfl, Q1]
    | n + 2 =>
      have := Q_rec 1 n
      rw [show n + 1 + 1 = n + 2 by ring, Q1] at this
      rw [this, ih n (by omega)]
      omega

theorem Q3_rec (n : ℕ) : Q 3 (n + 3) = Q 2 (n + 3) + Q 3 n := Q_rec 2 n

theorem Q3_0 : Q 3 0 = 1 := Q_zero_left 3

theorem Q3_1 : Q 3 1 = 1 := by rw [Q_small 2 1 (by norm_num), Q2]

theorem Q3_2 : Q 3 2 = 2 := by rw [Q_small 2 2 le_rfl, Q2]

theorem D3_rec (n : ℕ) : D 3 (n + 3) = Q 3 (n + 3) + D 3 n := D_rec 3 n (by norm_num)

theorem D2_rec (n : ℕ) : D 2 (n + 2) = Q 2 (n + 2) + D 2 n := D_rec 2 n (by norm_num)

theorem D3_1 : D 3 1 = 1 := by rw [D_small 3 1 le_rfl (by norm_num), Q3_1]

theorem D3_2 : D 3 2 = 2 := by rw [D_small 3 2 (by norm_num) (by norm_num), Q3_2]

theorem D2_1 : D 2 1 = 1 := by rw [D_small 2 1 le_rfl (by norm_num), Q2]

theorem a_second (m : ℕ) :
    a (m + 13) + 2 * a (m + 6) + a (m + 1) = a (m + 12) + 2 * a (m + 7) + a m + 2 := by
  have s0 := a_split m
  have s1 := a_split (m + 1)
  have s6 := a_split (m + 6)
  have s7 := a_split (m + 7)
  have s12 := a_split (m + 12)
  have s13 := a_split (m + 13)
  have e0 := D3_rec m
  have e3 := D3_rec (m + 3)
  have e6 := D3_rec (m + 6)
  have e9 := D3_rec (m + 9)
  have e1 := D3_rec (m + 1)
  have e4 := D3_rec (m + 4)
  have e7 := D3_rec (m + 7)
  have e10 := D3_rec (m + 10)
  have f0 := D2_rec m
  have f1 := D2_rec (m + 1)
  have f2 := D2_rec (m + 2)
  have f3 := D2_rec (m + 3)
  have f4 := D2_rec (m + 4)
  have f5 := D2_rec (m + 5)
  have f6 := D2_rec (m + 6)
  have f7 := D2_rec (m + 7)
  have f8 := D2_rec (m + 8)
  have f9 := D2_rec (m + 9)
  have f10 := D2_rec (m + 10)
  have f11 := D2_rec (m + 11)
  have g0 := Q3_rec m
  have g1 := Q3_rec (m + 1)
  have g3 := Q3_rec (m + 3)
  have g4 := Q3_rec (m + 4)
  have g6 := Q3_rec (m + 6)
  have g7 := Q3_rec (m + 7)
  have g9 := Q3_rec (m + 9)
  have g10 := Q3_rec (m + 10)
  simp only [Q2, show m + 1 + 3 = m + 4 by ring, show m + 3 + 3 = m + 6 by ring,
    show m + 4 + 3 = m + 7 by ring, show m + 6 + 3 = m + 9 by ring,
    show m + 7 + 3 = m + 10 by ring, show m + 9 + 3 = m + 12 by ring,
    show m + 10 + 3 = m + 13 by ring, show m + 1 + 2 = m + 3 by ring,
    show m + 2 + 2 = m + 4 by ring, show m + 3 + 2 = m + 5 by ring,
    show m + 4 + 2 = m + 6 by ring, show m + 5 + 2 = m + 7 by ring,
    show m + 6 + 2 = m + 8 by ring, show m + 7 + 2 = m + 9 by ring,
    show m + 8 + 2 = m + 10 by ring, show m + 9 + 2 = m + 11 by ring,
    show m + 10 + 2 = m + 12 by ring, show m + 11 + 2 = m + 13 by ring] at *
  omega

theorem d6 (k : ℕ) : d (k + 6) =
    if (k + 6) % 6 = 0 ∨ (k + 6) % 6 = 4 then d (k + 4) + 1
    else if (k + 6) % 6 = 1 ∨ (k + 6) % 6 = 3 then d (k + 4)
    else if (k + 6) % 6 = 2 then d (k + 4) + 2 * ((k + 6) / 6)
    else d (k + 1) := by
  rw [d]

theorem R1 (m j : ℕ) (hm : m = j + 2) (h6 : 6 ≤ m) (hr : m % 6 = 0 ∨ m % 6 = 4) :
    d m = d j + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  rw [d6, if_pos hr, show k + 4 = j by omega]

theorem R2 (m j : ℕ) (hm : m = j + 2) (h6 : 6 ≤ m) (hr : m % 6 = 1 ∨ m % 6 = 3) :
    d m = d j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  rw [d6, if_neg (by omega), if_pos hr, show k + 4 = j by omega]

theorem R3 (m j : ℕ) (hm : m = j + 2) (h6 : 6 ≤ m) (hr : m % 6 = 2) :
    d m = d j + 2 * (m / 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  rw [d6, if_neg (by omega), if_neg (by omega), if_pos hr, show k + 4 = j by omega]

theorem R4 (m j : ℕ) (hm : m = j + 5) (h6 : 6 ≤ m) (hr : m % 6 = 5) :
    d m = d j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  rw [d6, if_neg (by omega), if_neg (by omega), if_neg (by omega), show k + 1 = j by omega]

theorem dcf (k : ℕ) : d (6 * k) = k * k + k ∧ d (6 * k + 2) = k * k + 3 * k ∧
    d (6 * k + 4) = k * k + 3 * k + 1 ∧ d (6 * k + 5) = k * k + k ∧
    d (6 * k + 7) = k * k + k ∧ d (6 * k + 9) = k * k + k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h0, h2, h4, h5, h7, h9⟩ := ih
    have a0 := R1 (6 * (k + 1)) (6 * k + 4) (by ring) (by omega) (by omega)
    have a2 := R3 (6 * (k + 1) + 2) (6 * (k + 1)) (by ring) (by omega) (by omega)
    have a4 := R1 (6 * (k + 1) + 4) (6 * (k + 1) + 2) (by ring) (by omega) (by omega)
    have a5 := R4 (6 * (k + 1) + 5) (6 * (k + 1)) (by ring) (by omega) (by omega)
    have a7 := R2 (6 * (k + 1) + 7) (6 * (k + 1) + 5) (by ring) (by omega) (by omega)
    have a9 := R2 (6 * (k + 1) + 9) (6 * (k + 1) + 7) (by ring) (by omega) (by omega)
    rw [show (6 * (k + 1) + 2) / 6 = k + 1 by omega] at a2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a0, h4]; ring
    · rw [a2, a0, h4]; ring
    · rw [a4, a2, a0, h4]; ring
    · rw [a5, a0, h4]; ring
    · rw [a7, a5, a0, h4]; ring
    · rw [a9, a7, a5, a0, h4]; ring

theorem d_second (m : ℕ) : d (m + 12) + d m = 2 * d (m + 6) + 2 := by
  rcases Nat.lt_or_ge m 6 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * (q + 1) + r :=
      ⟨m / 6 - 1, m % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · rw [show 6 * (q + 1) + 0 + 12 = 6 * (q + 3) by ring,
        show 6 * (q + 1) + 0 + 6 = 6 * (q + 2) by ring, show 6 * (q + 1) + 0 = 6 * (q + 1) by ring,
        (dcf (q + 3)).1, (dcf (q + 2)).1, (dcf (q + 1)).1]
      ring
    · rw [show 6 * (q + 1) + 1 + 12 = 6 * (q + 2) + 7 by ring,
        show 6 * (q + 1) + 1 + 6 = 6 * (q + 1) + 7 by ring, show 6 * (q + 1) + 1 = 6 * q + 7 by ring,
        (dcf (q + 2)).2.2.2.2.1, (dcf (q + 1)).2.2.2.2.1, (dcf q).2.2.2.2.1]
      ring
    · rw [show 6 * (q + 1) + 2 + 12 = 6 * (q + 3) + 2 by ring,
        show 6 * (q + 1) + 2 + 6 = 6 * (q + 2) + 2 by ring,
        (dcf (q + 3)).2.1, (dcf (q + 2)).2.1, (dcf (q + 1)).2.1]
      ring
    · rw [show 6 * (q + 1) + 3 + 12 = 6 * (q + 2) + 9 by ring,
        show 6 * (q + 1) + 3 + 6 = 6 * (q + 1) + 9 by ring, show 6 * (q + 1) + 3 = 6 * q + 9 by ring,
        (dcf (q + 2)).2.2.2.2.2, (dcf (q + 1)).2.2.2.2.2, (dcf q).2.2.2.2.2]
      ring
    · rw [show 6 * (q + 1) + 4 + 12 = 6 * (q + 3) + 4 by ring,
        show 6 * (q + 1) + 4 + 6 = 6 * (q + 2) + 4 by ring,
        (dcf (q + 3)).2.2.1, (dcf (q + 2)).2.2.1, (dcf (q + 1)).2.2.1]
      ring
    · rw [show 6 * (q + 1) + 5 + 12 = 6 * (q + 3) + 5 by ring,
        show 6 * (q + 1) + 5 + 6 = 6 * (q + 2) + 5 by ring,
        (dcf (q + 3)).2.2.2.1, (dcf (q + 2)).2.2.2.1, (dcf (q + 1)).2.2.2.1]
      ring

theorem a_vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 1 ∧ a 6 = 1 ∧
    a 7 = 3 ∧ a 8 = 3 ∧ a 9 = 7 ∧ a 10 = 7 ∧ a 11 = 12 ∧ a 12 = 14 ∧ a 13 = 20 ∧
    a 14 = 22 ∧ a 15 = 32 := by
  have s := a_split
  have e := D3_rec
  have f := D2_rec
  have g := Q3_rec
  have := D_zero 3
  have := D_zero 2
  have := D3_1
  have := D3_2
  have := D2_1
  have := Q3_0
  have := Q3_1
  have := Q3_2
  have s0 := s 0
  have s1 := s 1
  have s2 := s 2
  have s3 := s 3
  have s4 := s 4
  have s5 := s 5
  have s6 := s 6
  have s7 := s 7
  have s8 := s 8
  have s9 := s 9
  have s10 := s 10
  have s11 := s 11
  have s12 := s 12
  have s13 := s 13
  have s14 := s 14
  have s15 := s 15
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  have e8 := e 8
  have e9 := e 9
  have e10 := e 10
  have e11 := e 11
  have e12 := e 12
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  have f3 := f 3
  have f4 := f 4
  have f5 := f 5
  have f6 := f 6
  have f7 := f 7
  have f8 := f 8
  have f9 := f 9
  have f10 := f 10
  have f11 := f 11
  have f12 := f 12
  have f13 := f 13
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  have g12 := g 12
  clear s e f g
  norm_num [Q2] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem conj (n : ℕ) (hn : 1 < n) : a (n + 1) = a n + d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 14 with h | h
    · obtain ⟨_, _, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := a_vals
      interval_cases n <;> simp only [v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
        v15] <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have i1 := ih (m + 6) (by omega) (by omega)
      have i0 := ih m (by omega) (by omega)
      have h2 := a_second m
      have h3 := d_second m
      rw [show m + 6 + 1 = m + 7 by ring] at i1
      rw [show m + 12 + 1 = m + 13 by ring]
      omega

end OMA.A128508Proof

theorem OMA.solution : OMA.R_oeis_a128508_R1.H2 := by
  exact @OMA.A128508Proof.conj
