import OMAStatements.S_oeis_a007086
import Mathlib

namespace OMA_A007086

open OMA.S_oeis_a007086

def E : List ℕ := [1, 2, 3, 6, 9, 10, 11, 12, 28, 29, 30, 53, 56, 57, 80, 82]

def inA (x : ℕ) : Prop := x ∈ E ∨ (104 ≤ x ∧ (x % 25 = 4 ∨ x % 25 = 5 ∨ x % 25 = 7))

instance : DecidablePred inA := fun x => by unfold inA; infer_instance

def Sf (m : ℕ) : Finset ℕ := (Finset.range m).filter inA

def P2 (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Sf m) ×ˢ (Sf m)).filter (fun p => p.1 < p.2 ∧ p.2 < m - p.1 - p.2 ∧ inA (m - p.1 - p.2))

def F (s : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) := (s.powersetCard 3).filter (fun t => t.sum id = m)

theorem E_le : ∀ x ∈ E, x ≤ 82 := by decide

theorem E_res : ∀ x ∈ E, x % 25 = 1 ∨ x % 25 = 2 ∨ x % 25 = 3 ∨ x % 25 = 4 ∨ x % 25 = 5 ∨
    x % 25 = 6 ∨ x % 25 = 7 ∨ x % 25 = 9 ∨ x % 25 = 10 ∨ x % 25 = 11 ∨ x % 25 = 12 := by decide

theorem E_triple : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x < y → y < z → x + y + z ≤ 219 := by decide

theorem E_pairQ : ∀ x ∈ E, ∀ y ∈ E, x < y → ∀ s ∈ [4, 5, 7], ∀ r ∈ [4, 5, 6, 7], (x + y + s) % 25 = r →
    (r = 4 ∧ x = 10 ∧ y = 12) ∨ (r = 5 ∧ x = 11 ∧ y = 12) ∨ (r = 7 ∧ x = 1 ∧ y = 2) := by decide

theorem inA_res {x : ℕ} (h : inA x) : x % 25 = 1 ∨ x % 25 = 2 ∨ x % 25 = 3 ∨ x % 25 = 4 ∨
    x % 25 = 5 ∨ x % 25 = 6 ∨ x % 25 = 7 ∨ x % 25 = 9 ∨ x % 25 = 10 ∨ x % 25 = 11 ∨ x % 25 = 12 := by
  rcases h with h | h
  · exact E_res x h
  · omega

theorem inA_small {x : ℕ} (h : inA x) (hx : x < 104) : x ∈ E := by
  rcases h with h | h
  · exact h
  · omega

theorem inA_big {x : ℕ} (hx : 83 ≤ x) :
    inA x ↔ (104 ≤ x ∧ (x % 25 = 4 ∨ x % 25 = 5 ∨ x % 25 = 7)) := by
  constructor
  · rintro (h | h)
    · have := E_le x h; omega
    · exact h
  · intro h; exact Or.inr h

theorem sort3 {t : Finset ℕ} (h : t.card = 3) : ∃ a b c, a < b ∧ b < c ∧ t = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact ⟨x, y, z, by omega, by omega, by ext w; simp; try tauto⟩
    | exact ⟨x, z, y, by omega, by omega, by ext w; simp; try tauto⟩
    | exact ⟨y, x, z, by omega, by omega, by ext w; simp; try tauto⟩
    | exact ⟨y, z, x, by omega, by omega, by ext w; simp; try tauto⟩
    | exact ⟨z, x, y, by omega, by omega, by ext w; simp; try tauto⟩
    | exact ⟨z, y, x, by omega, by omega, by ext w; simp; try tauto⟩

theorem sum3 {a b c : ℕ} (h1 : a < b) (h2 : b < c) : ({a, b, c} : Finset ℕ).sum id = a + b + c := by
  have ha : a ∉ ({b, c} : Finset ℕ) := by simp; omega
  have hb : b ∉ ({c} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
  simp only [id]
  omega

theorem mem_F {s : Finset ℕ} {m : ℕ} {t : Finset ℕ} :
    t ∈ F s m ↔ t ⊆ s ∧ t.card = 3 ∧ t.sum id = m := by
  simp [F, Finset.mem_powersetCard, and_assoc]

theorem mem_P2 {m x y : ℕ} : (x, y) ∈ P2 m ↔
    ((x < m ∧ inA x) ∧ (y < m ∧ inA y)) ∧ x < y ∧ y < m - x - y ∧ inA (m - x - y) := by
  simp [P2, Sf, Finset.mem_product]

theorem card_F_eq (m : ℕ) : (F (Sf m) m).card = (P2 m).card := by
  symm
  apply Finset.card_bij (fun p _ => ({p.1, p.2, m - p.1 - p.2} : Finset ℕ))
  · rintro ⟨x, y⟩ hp
    rw [mem_P2] at hp
    obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, h1, h2, h3⟩ := hp
    rw [mem_F]
    refine ⟨?_, Finset.card_eq_three.mpr ⟨x, y, m - x - y, by omega, by omega, by omega, rfl⟩,
      by rw [sum3 h1 h2]; omega⟩
    intro w hw
    simp at hw
    simp [Sf]
    rcases hw with rfl | rfl | rfl
    · exact ⟨hx1, hx2⟩
    · exact ⟨hy1, hy2⟩
    · exact ⟨by omega, h3⟩
  · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    rw [mem_P2] at hp hp'
    simp only at heq
    have e1 : x ∈ ({x', y', m - x' - y'} : Finset ℕ) := by rw [← heq]; simp
    have e2 : y ∈ ({x', y', m - x' - y'} : Finset ℕ) := by rw [← heq]; simp
    have e3 : x' ∈ ({x, y, m - x - y} : Finset ℕ) := by rw [heq]; simp
    have e4 : y' ∈ ({x, y, m - x - y} : Finset ℕ) := by rw [heq]; simp
    simp at e1 e2 e3 e4
    have : x = x' ∧ y = y' := by omega
    rw [this.1, this.2]
  · intro t ht
    rw [mem_F] at ht
    obtain ⟨hs, hc, hsum⟩ := ht
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := sort3 hc
    rw [sum3 hab hbc] at hsum
    have ha : a ∈ Sf m := hs (by simp)
    have hb : b ∈ Sf m := hs (by simp)
    have hc' : c ∈ Sf m := hs (by simp)
    simp [Sf] at ha hb hc'
    have hz : m - a - b = c := by omega
    refine ⟨(a, b), ?_, ?_⟩
    · rw [mem_P2, hz]
      exact ⟨⟨ha, hb⟩, hab, hbc, hc'.2⟩
    · simp only [hz]

theorem Sf_mono {m T : ℕ} (h : m ≤ T) : Sf m ⊆ Sf T := by
  intro x hx
  simp [Sf] at *
  exact ⟨by omega, hx.2⟩

theorem F_restrict {m T : ℕ} (h : m ≤ T) : F (Sf T) m = F (Sf m) m := by
  ext t
  rw [mem_F, mem_F]
  constructor
  · rintro ⟨hs, hc, hsum⟩
    refine ⟨?_, hc, hsum⟩
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := sort3 hc
    rw [sum3 hab hbc] at hsum
    intro w hw
    have hw' := hs hw
    simp [Sf] at hw' ⊢
    simp at hw
    refine ⟨?_, hw'.2⟩
    rcases hw with rfl | rfl | rfl <;> omega
  · rintro ⟨hs, hc, hsum⟩
    exact ⟨hs.trans (Sf_mono h), hc, hsum⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem fin_part : ∀ m < 220, (inA m → 4 ≤ m → (P2 m).card = 1) ∧ (¬ inA m → (P2 m).card ≠ 1) := by
  decide

theorem cls {m x y : ℕ} (hm : 220 ≤ m) (h : (x, y) ∈ P2 m) :
    (x ∈ E ∧ y ∈ E ∧ x < y ∧ 104 ≤ m - x - y ∧
      ((m - x - y) % 25 = 4 ∨ (m - x - y) % 25 = 5 ∨ (m - x - y) % 25 = 7)) ∨
    (x < y ∧ 104 ≤ y ∧ (y % 25 = 4 ∨ y % 25 = 5 ∨ y % 25 = 7) ∧ y < m - x - y ∧
      ((m - x - y) % 25 = 4 ∨ (m - x - y) % 25 = 5 ∨ (m - x - y) % 25 = 7) ∧ inA x) := by
  rw [mem_P2] at h
  obtain ⟨⟨⟨hxm, hx⟩, ⟨hym, hy⟩⟩, hxy, hyz, hz⟩ := h
  by_cases hz' : m - x - y < 104
  · have hzE := inA_small hz hz'
    have hyE := inA_small hy (by omega)
    have hxE := inA_small hx (by omega)
    have := E_triple x hxE y hyE _ hzE hxy hyz
    omega
  · have hzP := (inA_big (x := m - x - y) (by omega)).mp hz
    by_cases hy' : y < 104
    · left
      exact ⟨inA_small hx (by omega), inA_small hy hy', hxy, hzP.1, hzP.2⟩
    · right
      have hyP := (inA_big (x := y) (by omega)).mp hy
      exact ⟨hxy, hyP.1, hyP.2, hyz, hzP.2, hx⟩

theorem big_45 {m x y : ℕ} (hm : 220 ≤ m)
    (hr : m % 25 = 4 ∨ m % 25 = 5 ∨ m % 25 = 6 ∨ m % 25 = 7) (h : (x, y) ∈ P2 m) :
    (m % 25 = 4 ∧ x = 10 ∧ y = 12) ∨ (m % 25 = 5 ∧ x = 11 ∧ y = 12) ∨
      (m % 25 = 7 ∧ x = 1 ∧ y = 2) := by
  rcases cls hm h with ⟨hxE, hyE, hxy, hz1, hz2⟩ | ⟨hxy, hy1, hy2, hyz, hz2, hx⟩
  · exact E_pairQ x hxE y hyE hxy ((m - x - y) % 25) (by simp; omega) (m % 25) (by simp; omega)
      (by omega)
  · have := inA_res hx
    exfalso
    omega

theorem mem_of {m x y : ℕ} (hx : x ∈ E) (hy : y ∈ E) (hxy : x < y) (hs : x + y ≤ 116) (hm : 220 ≤ m)
    (hr : (m - x - y) % 25 = 4 ∨ (m - x - y) % 25 = 5 ∨ (m - x - y) % 25 = 7) : (x, y) ∈ P2 m := by
  have := E_le x hx
  have := E_le y hy
  rw [mem_P2]
  exact ⟨⟨⟨by omega, Or.inl hx⟩, ⟨by omega, Or.inl hy⟩⟩, hxy, by omega, Or.inr ⟨by omega, hr⟩⟩

def W : List (ℕ × ℕ × ℕ × ℕ) :=
  [(6, 12, 9, 11), (9, 10, 9, 12), (9, 11, 10, 12), (9, 12, 10, 11), (0, 0, 0, 0), (0, 0, 0, 0),
   (0, 0, 0, 0), (0, 0, 0, 0), (1, 2, 1, 3), (1, 3, 2, 3), (1, 2, 2, 3), (1, 3, 1, 6), (2, 3, 1, 6),
   (2, 6, 3, 6), (1, 6, 3, 6), (2, 6, 1, 9), (3, 6, 1, 10), (1, 9, 1, 11), (1, 10, 2, 9),
   (1, 11, 2, 10), (1, 12, 2, 11), (2, 12, 3, 11), (3, 12, 6, 9), (6, 10, 6, 12), (6, 11, 9, 10)]

def good (r a b c d : ℕ) : Prop :=
  a ∈ E ∧ b ∈ E ∧ a < b ∧ a + b ≤ 31 ∧
    ((r + 75 - a - b) % 25 = 4 ∨ (r + 75 - a - b) % 25 = 5 ∨ (r + 75 - a - b) % 25 = 7) ∧
  c ∈ E ∧ d ∈ E ∧ c < d ∧ c + d ≤ 31 ∧
    ((r + 75 - c - d) % 25 = 4 ∨ (r + 75 - c - d) % 25 = 5 ∨ (r + 75 - c - d) % 25 = 7) ∧
  (a ≠ c ∨ b ≠ d)

instance (r a b c d : ℕ) : Decidable (good r a b c d) := by unfold good; infer_instance

theorem W_good : ∀ r < 25, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
    good r (W.getD r (0, 0, 0, 0)).1 (W.getD r (0, 0, 0, 0)).2.1 (W.getD r (0, 0, 0, 0)).2.2.1
      (W.getD r (0, 0, 0, 0)).2.2.2 := by decide

theorem big_one (m : ℕ) (hm : 220 ≤ m) (hr : m % 25 = 4 ∨ m % 25 = 5 ∨ m % 25 = 7) :
    (P2 m).card = 1 := by
  rcases hr with hr | hr | hr
  · refine Finset.card_eq_one.mpr ⟨(10, 12), ?_⟩
    ext ⟨x, y⟩
    simp
    constructor
    · intro h; have := big_45 hm (by omega) h; omega
    · rintro ⟨rfl, rfl⟩; exact mem_of (by decide) (by decide) (by omega) (by omega) hm (by omega)
  · refine Finset.card_eq_one.mpr ⟨(11, 12), ?_⟩
    ext ⟨x, y⟩
    simp
    constructor
    · intro h; have := big_45 hm (by omega) h; omega
    · rintro ⟨rfl, rfl⟩; exact mem_of (by decide) (by decide) (by omega) (by omega) hm (by omega)
  · refine Finset.card_eq_one.mpr ⟨(1, 2), ?_⟩
    ext ⟨x, y⟩
    simp
    constructor
    · intro h; have := big_45 hm (by omega) h; omega
    · rintro ⟨rfl, rfl⟩; exact mem_of (by decide) (by decide) (by omega) (by omega) hm (by omega)

theorem big_ne (m : ℕ) (hm : 220 ≤ m) (hA : ¬ inA m) : (P2 m).card ≠ 1 := by
  by_cases h6 : m % 25 = 6
  · have : P2 m = ∅ := by
      ext ⟨x, y⟩
      simp
      intro h
      have := big_45 hm (by omega) h
      omega
    rw [this]; simp
  · have h4 : m % 25 ≠ 4 := fun h => hA (Or.inr ⟨by omega, by omega⟩)
    have h5 : m % 25 ≠ 5 := fun h => hA (Or.inr ⟨by omega, by omega⟩)
    have h7 : m % 25 ≠ 7 := fun h => hA (Or.inr ⟨by omega, by omega⟩)
    have hg := W_good (m % 25) (Nat.mod_lt _ (by norm_num)) h4 h5 h6 h7
    generalize W.getD (m % 25) (0, 0, 0, 0) = w at hg
    obtain ⟨a, b, c, d⟩ := w
    dsimp only [good] at hg
    obtain ⟨ha, hb, hab, hs1, hr1, hc, hd, hcd, hs2, hr2, hne⟩ := hg
    have m1 := mem_of ha hb hab (by omega) hm (by omega)
    have m2 := mem_of hc hd hcd (by omega) hm (by omega)
    have : 1 < (P2 m).card := Finset.one_lt_card.mpr ⟨(a, b), m1, (c, d), m2, by
      intro h; simp only [Prod.mk.injEq] at h; omega⟩
    omega

theorem G1 (m : ℕ) (h : inA m) (h4 : 4 ≤ m) : (F (Sf m) m).card = 1 := by
  rw [card_F_eq]
  by_cases hm : m < 220
  · exact (fin_part m hm).1 h h4
  · have hP := (inA_big (x := m) (by omega)).mp h
    exact big_one m (by omega) hP.2

theorem G2 (m : ℕ) (h : ¬ inA m) : (F (Sf m) m).card ≠ 1 := by
  rw [card_F_eq]
  by_cases hm : m < 220
  · exact (fin_part m hm).2 h
  · exact big_ne m (by omega) h

theorem core (T : ℕ) (hT : inA T) (h6 : 6 ≤ T) : nextTerm (Sf T) = T := by
  have h1 : (F (Sf T) T).card = 1 := G1 T hT (by omega)
  have hmem : T ∈ (Finset.range (3 * (Sf T).sup id + 1)).filter
      (fun m => m ∉ Sf T ∧ (((Sf T).powersetCard 3).filter (fun t => t.sum id = m)).card = 1) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by simp [Sf], h1⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
    have : t ∈ F (Sf T) T := by rw [ht]; exact Finset.mem_singleton_self t
    rw [mem_F] at this
    obtain ⟨hs, hc, hsum⟩ := this
    have : t.sum id ≤ t.card • (Sf T).sup id :=
      Finset.sum_le_card_nsmul _ _ _ (fun x hx => Finset.le_sup (f := id) (hs hx))
    rw [hc, smul_eq_mul] at this
    omega
  unfold nextTerm
  dsimp only
  rw [dif_pos ⟨T, hmem⟩]
  apply le_antisymm (Finset.min'_le _ _ hmem)
  apply Finset.le_min'
  intro m hm
  rw [Finset.mem_filter, Finset.mem_range] at hm
  by_contra hlt
  push Not at hlt
  have hA : ¬ inA m := fun h => hm.2.1 (by simp [Sf]; exact ⟨hlt, h⟩)
  have := G2 m hA
  rw [← F_restrict hlt.le] at this
  exact this hm.2.2

def f0 : List ℕ := [0, 1, 2, 3, 6, 9, 10, 11, 12, 28, 29, 30, 53, 56, 57, 80, 82]

def f (n : ℕ) : ℕ :=
  if n ≤ 16 then f0.getD n 0 else 25 * ((n - 17) / 3) + 104 + (n - 17) % 3 + (n - 17) % 3 / 2

theorem f_small : ∀ n < 17, 1 ≤ n → inA (f n) ∧ Sf (f (n + 1)) = insert (f n) (Sf (f n)) := by
  decide

theorem f_form (q : ℕ) : f (3 * q + 17) = 25 * q + 104 ∧ f (3 * q + 17 + 1) = 25 * q + 105 ∧
    f (3 * q + 17 + 2) = 25 * q + 107 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold f; rw [if_neg (by omega)]; omega)

theorem f_step (n : ℕ) (hn : 17 ≤ n) : 104 ≤ f n ∧ (f n % 25 = 4 ∨ f n % 25 = 5 ∨ f n % 25 = 7) ∧
    f n < f (n + 1) ∧ ∀ x, f n < x → x < f (n + 1) → ¬ (x % 25 = 4 ∨ x % 25 = 5 ∨ x % 25 = 7) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + 17 + r := ⟨(n - 17) / 3, (n - 17) % 3, by omega, by omega⟩
  have h0 := f_form q
  have h1 := f_form (q + 1)
  interval_cases r
  · rw [show 3 * q + 17 + 0 = 3 * q + 17 by omega, h0.1]
    rw [h0.2.1]
    exact ⟨by omega, by omega, by omega, fun x hx1 hx2 => by omega⟩
  · rw [h0.2.1, show 3 * q + 17 + 1 + 1 = 3 * q + 17 + 2 by omega, h0.2.2]
    exact ⟨by omega, by omega, by omega, fun x hx1 hx2 => by omega⟩
  · rw [h0.2.2, show 3 * q + 17 + 2 + 1 = 3 * (q + 1) + 17 by omega, h1.1]
    exact ⟨by omega, by omega, by omega, fun x hx1 hx2 => by omega⟩

theorem f_spec (n : ℕ) (hn : 1 ≤ n) : inA (f n) ∧ Sf (f (n + 1)) = insert (f n) (Sf (f n)) := by
  by_cases h : n < 17
  · exact f_small n h hn
  · obtain ⟨g1, g2, g3, g4⟩ := f_step n (by omega)
    refine ⟨Or.inr ⟨g1, g2⟩, ?_⟩
    ext x
    simp [Sf]
    by_cases hx : x ≤ 82
    · constructor
      · rintro ⟨_, h⟩; exact Or.inr ⟨by omega, h⟩
      · rintro (h | ⟨_, h⟩)
        · omega
        · exact ⟨by omega, h⟩
    · rw [inA_big (by omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hlt : x < f n
        · exact Or.inr ⟨hlt, h2, h3⟩
        · by_cases heq : x = f n
          · exact Or.inl heq
          · exact absurd h3 (g4 x (by omega) h1)
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨g3, g1, g2⟩
        · exact ⟨by omega, h2⟩

theorem f_ge (n : ℕ) (hn : 4 ≤ n) : 6 ≤ f n := by
  by_cases h : n < 17
  · interval_cases n <;> decide
  · have := (f_step n (by omega)).1
    omega

theorem terms_eq : ∀ k, terms k = Sf (f (k + 4))
  | 0 => by decide
  | k + 1 => by
    rw [terms, terms_eq k, core _ (f_spec (k + 4) (by omega)).1 (f_ge (k + 4) (by omega))]
    have : k + 1 + 4 = k + 4 + 1 := by omega
    rw [this, (f_spec (k + 4) (by omega)).2]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = f n := by
  unfold a
  split_ifs with h
  · interval_cases n <;> decide
  · rw [terms_eq]
    have : n - 4 + 4 = n := by omega
    rw [this]
    exact core _ (f_spec n hn).1 (f_ge n (by omega))

theorem f_rec (n : ℕ) (h : 25 ≤ n) : f n + f (n - 4) = f (n - 1) + f (n - 3) := by
  simp (disch := omega) only [f, if_neg]
  omega

open PowerSeries in
theorem gf : (PowerSeries.mk fun n => (f n : ℤ)) * (-X ^ 4 + X ^ 3 + X - 1) =
      22 * X ^ 18 - 21 * X ^ 17 + X ^ 16 - 2 * X ^ 13 - 7 * X ^ 12 - 15 * X ^ 9 + 2 * X ^ 8
        + 2 * X ^ 7 - 2 * X ^ 5 - 2 * X ^ 4 - X ^ 3 - X ^ 2 - X := by
  ext n
  have hmX : ∀ p : ℤ⟦X⟧, coeff n (p * X) = if 1 ≤ n then coeff (n - 1) p else 0 := by
    intro p; rw [← coeff_mul_X_pow', pow_one]
  have hc : ∀ (c : ℕ) [c.AtLeastTwo] (k : ℕ),
      coeff n ((OfNat.ofNat c : ℤ⟦X⟧) * X ^ k) = if n = k then (OfNat.ofNat c : ℤ) else 0 := by
    intro c _ k
    rw [← map_ofNat C c, coeff_C_mul_X_pow]
  simp [mul_add, mul_sub, mul_neg, coeff_mul_X_pow', coeff_mk, coeff_X_pow, hmX, coeff_X, hc]
  rcases Nat.lt_or_ge n 25 with h | h
  · interval_cases n <;> decide
  · simp (disch := omega) only [if_pos, if_neg]
    have := congrArg (Nat.cast : ℕ → ℤ) (f_rec n h)
    push_cast at this
    linarith

end OMA_A007086

open OMA_A007086 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007086.main := by
  have e : (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a007086.a n : ℤ)) =
      PowerSeries.mk fun n => (f n : ℤ) := by
    congr 1
    funext n
    split_ifs with h
    · subst h; decide
    · rw [a_eq n (by omega)]
  rw [e]
  exact gf
