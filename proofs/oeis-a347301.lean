import OMAStatements.S_oeis_a347301
import Mathlib

namespace OMA.Aux347301

open OMA.S_oeis_a347301

def PW : Finset ℤ := {1, 2, 4, 8, 16, 32, 64}

theorem pow_iff (a b : ℤ) (ha : -64 ≤ a) (hb : b ≤ 64) (hab : a < b) :
    (∃ k : ℕ, a + b = 2 ^ k) ↔ a + b ∈ PW := by
  constructor
  · rintro ⟨k, hk⟩
    have hk7 : k < 7 := by
      by_contra h
      push Not at h
      have : (2:ℤ) ^ 7 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
      norm_num at this
      omega
    interval_cases k <;> simp [PW, hk]
  · intro h
    simp only [PW, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h
    exacts [⟨0, by rw [h]; norm_num⟩, ⟨1, by rw [h]; norm_num⟩, ⟨2, by rw [h]; norm_num⟩,
      ⟨3, by rw [h]; norm_num⟩, ⟨4, by rw [h]; norm_num⟩, ⟨5, by rw [h]; norm_num⟩,
      ⟨6, by rw [h]; norm_num⟩]

def pwn (z : ℕ) : Bool :=
  z == 129 || z == 130 || z == 132 || z == 136 || z == 144 || z == 160 || z == 192

def qn (a b : ℕ) : Bool := Nat.blt a b && pwn (a + b)

def sh (x : ℤ) : ℕ := (x + 64).toNat

def scN (u : Finset ℕ) : ℕ := ((u ×ˢ u).filter (fun p => qn p.1 p.2 = true)).card

theorem key_iff (a b : ℤ) (ha : -64 ≤ a ∧ a ≤ 64) (hb : -64 ≤ b ∧ b ≤ 64) :
    (a < b ∧ ∃ k : ℕ, a + b = 2 ^ k) ↔ qn (sh a) (sh b) = true := by
  constructor
  · rintro ⟨hlt, hk⟩
    have := (pow_iff a b ha.1 hb.2 hlt).1 hk
    simp only [PW, Finset.mem_insert, Finset.mem_singleton] at this
    simp only [qn, pwn, sh, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, beq_iff_eq]
    omega
  · intro h
    simp only [qn, pwn, sh, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, beq_iff_eq] at h
    have hlt : a < b := by omega
    refine ⟨hlt, (pow_iff a b ha.1 hb.2 hlt).2 ?_⟩
    simp only [PW, Finset.mem_insert, Finset.mem_singleton]
    omega

theorem score_shift (s : Finset ℤ) (hs : ∀ x ∈ s, -64 ≤ x ∧ x ≤ 64) :
    score s = scN (s.image sh) := by
  classical
  have hinj : ∀ x ∈ s, ∀ y ∈ s, sh x = sh y → x = y := by
    intro x hx y hy h
    have := hs x hx
    have := hs y hy
    simp only [sh] at h
    omega
  unfold score scN
  rw [← Finset.card_image_of_injOn (f := Prod.map sh sh)]
  · congr 1
    ext ⟨m, n⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.map_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hp⟩, rfl, rfl⟩
      exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, (key_iff a b (hs a ha) (hs b hb)).1 hp⟩
    · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hq⟩
      exact ⟨a, b, ⟨⟨ha, hb⟩, (key_iff a b (hs a ha) (hs b hb)).2 hq⟩, rfl, rfl⟩
  · intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd] at h1 h2
    exact Prod.ext (hinj _ hp.1.1 _ hq.1.1 h1) (hinj _ hp.1.2 _ hq.1.2 h2)

def cntL (l : List ℕ) (q : ℕ → ℕ → Bool) : ℕ := (l.map fun a => (l.filter (q a)).length).sum

theorem len_filter_eq (l : List ℕ) (hl : l.Nodup) (p : ℕ → Bool) :
    (l.filter p).length = (l.toFinset.filter (fun b => p b = true)).card := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _)]

theorem card_prod (l : List ℕ) (hl : l.Nodup) (q : ℕ → ℕ → Bool) :
    ((l.toFinset ×ˢ l.toFinset).filter (fun p => q p.1 p.2 = true)).card = cntL l q := by
  rw [Finset.card_filter, Finset.sum_product, cntL, ← List.sum_toFinset _ hl]
  apply Finset.sum_congr rfl
  intro a _
  rw [len_filter_eq l hl (q a), Finset.card_filter]

def OL : List ℕ := (List.range 64).map (fun i => 2 * i + 1)

def TL : List ℕ := [31, 35, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 101, 105]

def T : Finset ℤ := (TL.map (fun n : ℕ => (n : ℤ) - 64)).toFinset

def LN : Finset ℕ := {1, 3, 5, 7}

def gU (U D : Finset ℕ) : ℕ := ((U ×ˢ U).filter
  (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D))).card

def gN (D : Finset ℕ) : ℕ := gU OL.toFinset D

def degL (x : ℕ) : ℕ := (OL.filter (fun y => qn x y || qn y x)).length

def bigB : Bool :=
  decide (List.IsChain (· < ·) TL) && (cntL OL qn == 160) && (cntL TL qn == 159) &&
  OL.all (fun x => x == 1 || x == 3 || x == 5 || x == 7 || Nat.ble 3 (degL x)) &&
  TL.all (fun n => Nat.ble 28 n && Nat.ble n 128) && (OL.length == 64) && (TL.length == 61) &&
  [3, 5, 7, 123, 125, 127].all (fun n => OL.contains n)

theorem bigB_ok : bigB = true := by decide +kernel

theorem big_facts : List.IsChain (· < ·) TL ∧ cntL OL qn = 160 ∧ cntL TL qn = 159 ∧
    OL.all (fun x => x == 1 || x == 3 || x == 5 || x == 7 || Nat.ble 3 (degL x)) = true ∧
    TL.all (fun n => Nat.ble 28 n && Nat.ble n 128) = true ∧ OL.length = 64 ∧ TL.length = 61 ∧
    [3, 5, 7, 123, 125, 127].all (fun n => OL.contains n) = true := by
  have h := bigB_ok
  unfold bigB at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem OL_nodup : OL.Nodup := by
  unfold OL
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  simp only at h
  omega
theorem TL_nodup : TL.Nodup :=
  (List.isChain_iff_pairwise.mp big_facts.1).nodup
theorem chkO : cntL OL qn = 160 := big_facts.2.1
theorem chkT : cntL TL qn = 159 := big_facts.2.2.1
theorem chkDeg : OL.all (fun x => x == 1 || x == 3 || x == 5 || x == 7 || Nat.ble 3 (degL x)) = true :=
  big_facts.2.2.2.1
theorem chkTr : TL.all (fun n => Nat.ble 28 n && Nat.ble n 128) = true := big_facts.2.2.2.2.1
theorem OL_len : OL.length = 64 := big_facts.2.2.2.2.2.1
theorem TL_len : TL.length = 61 := big_facts.2.2.2.2.2.2.1
theorem chkMem : [3, 5, 7, 123, 125, 127].all (fun n => OL.contains n) = true :=
  big_facts.2.2.2.2.2.2.2

theorem memOL (n : ℕ) (hn : n ∈ [3, 5, 7, 123, 125, 127]) : n ∈ OL.toFinset := by
  have h := List.all_eq_true.mp chkMem n hn
  rw [List.mem_toFinset]
  simpa using h

theorem edge_mem (U : Finset ℕ) (a b : ℕ) (D : Finset ℕ) (ha : a ∈ U) (hb : b ∈ U)
    (hq : qn a b = true) (hD : a ∈ D) :
    (a, b) ∈ (U ×ˢ U).filter (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D)) := by
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨ha, hb⟩, hq, Or.inl hD⟩

theorem three_le (U D : Finset ℕ) (e1 e2 e3 : ℕ × ℕ) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3)
    (h23 : e2 ≠ e3)
    (m1 : e1 ∈ (U ×ˢ U).filter (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D)))
    (m2 : e2 ∈ (U ×ˢ U).filter (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D)))
    (m3 : e3 ∈ (U ×ˢ U).filter (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D))) :
    3 ≤ gU U D := by
  unfold gU
  have hsub : ({e1, e2, e3} : Finset (ℕ × ℕ)) ⊆
      (U ×ˢ U).filter (fun p => qn p.1 p.2 = true ∧ (p.1 ∈ D ∨ p.2 ∈ D)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h
    · rw [h]; exact m1
    · rw [h]; exact m2
    · rw [h]; exact m3
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h12, h13⟩

theorem triples (D : Finset ℕ) (hD : D ⊆ LN) (hc : D.card = 3) : 3 ≤ gN D := by
  unfold gN
  have L3 : (3:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have L5 : (5:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have L7 : (7:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have L123 : (123:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have L125 : (125:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have L127 : (127:ℕ) ∈ [3, 5, 7, 123, 125, 127] := by simp
  have m3 := memOL 3 L3
  have m5 := memOL 5 L5
  have m7 := memOL 7 L7
  have m123 := memOL 123 L123
  have m125 := memOL 125 L125
  have m127 := memOL 127 L127
  have q1 : qn 3 127 = true := by decide
  have q2 : qn 5 125 = true := by decide
  have q3 : qn 5 127 = true := by decide
  have q4 : qn 7 123 = true := by decide
  have q5 : qn 7 125 = true := by decide
  generalize OL.toFinset = U at m3 m5 m7 m123 m125 m127 ⊢
  by_cases h5 : 5 ∈ D
  · by_cases h3 : 3 ∈ D
    · exact three_le U D (3, 127) (5, 125) (5, 127) (by decide) (by decide) (by decide)
        (edge_mem U 3 127 D m3 m127 q1 h3) (edge_mem U 5 125 D m5 m125 q2 h5)
        (edge_mem U 5 127 D m5 m127 q3 h5)
    · by_cases h7 : 7 ∈ D
      · exact three_le U D (7, 123) (5, 125) (5, 127) (by decide) (by decide) (by decide)
          (edge_mem U 7 123 D m7 m123 q4 h7) (edge_mem U 5 125 D m5 m125 q2 h5)
          (edge_mem U 5 127 D m5 m127 q3 h5)
      · exfalso
        have : D ⊆ {1, 5} := by
          intro y hy
          have := hD hy
          simp only [LN, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hy h3
          · right; rfl
          · exact absurd hy h7
        have := Finset.card_le_card this
        rw [hc] at this
        exact absurd (le_trans this Finset.card_le_two) (by norm_num)
  · by_cases h3 : 3 ∈ D
    · by_cases h7 : 7 ∈ D
      · exact three_le U D (3, 127) (7, 123) (7, 125) (by decide) (by decide) (by decide)
          (edge_mem U 3 127 D m3 m127 q1 h3) (edge_mem U 7 123 D m7 m123 q4 h7)
          (edge_mem U 7 125 D m7 m125 q5 h7)
      · exfalso
        have : D ⊆ {1, 3} := by
          intro y hy
          have := hD hy
          simp only [LN, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd hy h5
          · exact absurd hy h7
        have := Finset.card_le_card this
        rw [hc] at this
        exact absurd (le_trans this Finset.card_le_two) (by norm_num)
    · exfalso
      have : D ⊆ {1, 7} := by
        intro y hy
        have := hD hy
        simp only [LN, Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · left; rfl
        · exact absurd hy h3
        · exact absurd hy h5
        · right; rfl
      have := Finset.card_le_card this
      rw [hc] at this
      exact absurd (le_trans this Finset.card_le_two) (by norm_num)

theorem gU_mono (U : Finset ℕ) (x : ℕ) (D : Finset ℕ) (hx : x ∈ D) : gU U {x} ≤ gU U D := by
  unfold gU
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  rcases hp.2.2 with h | h
  · left; rw [Finset.mem_singleton.mp h]; exact hx
  · right; rw [Finset.mem_singleton.mp h]; exact hx

theorem deg_le (x : ℕ) (hx : x ∈ OL.toFinset) : degL x ≤ gN {x} := by
  unfold degL gN gU
  rw [len_filter_eq OL OL_nodup]
  apply Finset.card_le_card_of_injOn (fun y => (min x y, max x y))
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_singleton]
    obtain ⟨hyO, hq⟩ := hy
    simp only [qn, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hq
    rcases hq with ⟨h, hp⟩ | ⟨h, hp⟩
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨⟨hx, hyO⟩, by simp only [qn, Bool.and_eq_true, Nat.blt_eq]; exact ⟨h, hp⟩, Or.inl rfl⟩
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨⟨hyO, hx⟩, by simp only [qn, Bool.and_eq_true, Nat.blt_eq]; exact ⟨h, hp⟩, Or.inr rfl⟩
  · intro y1 _ y2 _ h
    simp only [Prod.mk.injEq] at h
    omega

theorem deg_big (x : ℕ) (hx : x ∈ OL.toFinset) (hL : x ∉ LN) : 3 ≤ gN {x} := by
  refine le_trans ?_ (deg_le x hx)
  have h := List.all_eq_true.mp chkDeg x (List.mem_toFinset.mp hx)
  simp only [LN, Finset.mem_insert, Finset.mem_singleton] at hL
  simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  omega

theorem T_card : T.card = 61 := by
  unfold T
  rw [List.toFinset_card_of_nodup, List.length_map, TL_len]
  · exact TL_nodup.map (fun a b h => by simpa using h)

theorem T_mem (x : ℤ) (hx : x ∈ T) : ∃ n ∈ TL, x = (n : ℤ) - 64 := by
  unfold T at hx
  rw [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  exact ⟨n, hn, rfl⟩

theorem T_range (x : ℤ) (hx : x ∈ T) : -64 ≤ x ∧ x ≤ 64 := by
  obtain ⟨n, hn, rfl⟩ := T_mem x hx
  have h := List.all_eq_true.mp chkTr n hn
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  omega

theorem T_image : T.image sh = TL.toFinset := by
  ext m
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn, rfl⟩ := T_mem x hx
    have : sh ((n : ℤ) - 64) = n := by simp only [sh]; omega
    rw [this]; exact hn
  · intro hm
    refine ⟨(m : ℤ) - 64, ?_, by simp only [sh]; omega⟩
    unfold T; rw [List.mem_toFinset, List.mem_map]; exact ⟨m, hm, rfl⟩

theorem T_score : score T = 159 := by
  rw [score_shift T T_range, T_image, scN, card_prod TL TL_nodup, chkT]

theorem odd_bound (U : Finset ℕ) (hU : U.card = 64) (hO : scN U = 160)
    (hdeg : ∀ x ∈ U, x ∉ LN → 3 ≤ gU U {x})
    (htr : ∀ D : Finset ℕ, D ⊆ LN → D.card = 3 → 3 ≤ gU U D)
    (S : Finset ℕ) (hsO : S ⊆ U) (hsc : S.card = 61) : scN S ≤ 157 := by
  have hDc : (U \ S).card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hsO
    omega
  have hsplit : scN S + gU U (U \ S) ≤ scN U := by
    unfold scN gU
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_union] at hp
      rw [Finset.mem_filter, Finset.mem_product]
      rcases hp with hp | hp
      · rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨hsO hp.1.1, hsO hp.1.2⟩, hp.2⟩
      · rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1, hp.2.1⟩
    · rw [Finset.disjoint_left]
      intro p hp hq
      rw [Finset.mem_filter, Finset.mem_product] at hp hq
      rcases hq.2.2 with h | h
      · exact (Finset.mem_sdiff.mp h).2 hp.1.1
      · exact (Finset.mem_sdiff.mp h).2 hp.1.2
  have hg : 3 ≤ gU U (U \ S) := by
    by_cases hL : U \ S ⊆ LN
    · exact htr _ hL hDc
    · obtain ⟨x, hxD, hxL⟩ := Finset.not_subset.mp hL
      exact le_trans (hdeg x (Finset.mem_sdiff.mp hxD).1 hxL) (gU_mono U x _ hxD)
  omega

theorem OL_facts : OL.toFinset.card = 64 ∧ scN OL.toFinset = 160 ∧
    (∀ x ∈ OL.toFinset, x ∉ LN → 3 ≤ gU OL.toFinset {x}) ∧
    (∀ D : Finset ℕ, D ⊆ LN → D.card = 3 → 3 ≤ gU OL.toFinset D) :=
  ⟨by rw [List.toFinset_card_of_nodup OL_nodup, OL_len],
   by rw [scN, card_prod OL OL_nodup, chkO],
   deg_big, triples⟩

theorem odd_mem (x : ℤ) (h1 : -64 ≤ x ∧ x ≤ 64) (h2 : x % 2 = 1) : sh x ∈ OL := by
  unfold OL
  simp only [List.mem_map, List.mem_range, sh]
  exact ⟨((x + 63) / 2).toNat, by omega, by omega⟩

theorem disproof : ¬ (type_of% @OMA.S_oeis_a347301.main) := by
  intro h
  obtain ⟨s, ⟨hcard, hrange⟩, hodd, hmax⟩ := h 61 (by norm_num)
  have hT : Admissible 61 T :=
    ⟨T_card, fun x hx => by have := T_range x hx; push_cast; omega⟩
  have h1 := hmax T hT
  rw [T_score] at h1
  have hsr : ∀ x ∈ s, -64 ≤ x ∧ x ≤ 64 := fun x hx => by
    have := hrange x hx; push_cast at this; omega
  rw [score_shift s hsr] at h1
  have hsc : (s.image sh).card = 61 := by
    rw [Finset.card_image_of_injOn, hcard]
    intro x hx y hy hxy
    have := hsr x hx
    have := hsr y hy
    simp only [sh] at hxy
    omega
  have hmem : ∀ x ∈ s, sh x ∈ OL := fun x hx => odd_mem x (hsr x hx) (Int.odd_iff.mp (hodd x hx))
  obtain ⟨f1, f2, f3, f4⟩ := OL_facts
  have hsO : s.image sh ⊆ OL.toFinset := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨x, hx, hxm⟩ := hm
    rw [List.mem_toFinset, ← hxm]
    exact hmem x hx
  generalize OL.toFinset = U at f1 f2 f3 f4 hsO
  have := odd_bound U f1 f2 f3 f4 _ hsO hsc
  omega

end OMA.Aux347301

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347301.main) := OMA.Aux347301.disproof
