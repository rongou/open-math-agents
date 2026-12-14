import OMAReductions.R_arxiv_2009_03418_R1
import Mathlib
/- Adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/
open OMA.S_arxiv_2009_03418
namespace OAI

/-! Harary–Hill arithmetic, residue-page definitions, and the even-order deletion inequality. -/

section

/-! The Harary–Hill formula and two-page crossing counts.

-/

open scoped BigOperators
noncomputable section
namespace Paper170

/-- The two contiguous residue blocks used by the explicit drawing. -/
def q0 (n r : ℕ) : Bool := decide (r % n < n / 2)

/-- Increasing four-tuples whose alternating edges occupy the same page. -/
def q1 (n : ℕ) : Finset (Fin 4 → Fin n) := by
  classical
  exact Finset.univ.filter (fun v => StrictMono v ∧
    q0 n ((v 0).val + (v 2).val) =
      q0 n ((v 1).val + (v 3).val))

/-- Residues with the same color after a cyclic shift by k. -/
def q2 (n k : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r => q0 n r = q0 n (r + k))

/-- Cyclic starting points and the first two positive gaps in the source count. -/
def q3 (n k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range n) ×ˢ ((Finset.Icc 1 (k - 1)) ×ˢ (Finset.Icc 1 (n - k - 1)))).filter
    (fun v => q0 n (2 * v.1 + v.2.1 + v.2.2) =
      q0 n (2 * v.1 + v.2.1 + v.2.2 + k))

/-- Starting labels producing a prescribed diagonal-sum residue. -/
def q4 (n b r : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun a => (2 * a + b) % n = r)

/-- One parity class of the same-color residues. -/
def q5 (n k p : ℕ) : Finset ℕ :=
  (q2 n k).filter (fun r => r % 2 = p)

/-- One parity class of the first-gap choices after a fixed offset. -/
def q6 (k b p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (k - 1)).filter (fun g => (g + b) % 2 = p)

end Paper170

end
end

section

noncomputable section
open scoped BigOperators
namespace Paper170

theorem q7 {n m : ℕ} (hn : 3 ≤ n) (hm : 2 * m ≤ n) :
    2 * ∑ k ∈ Finset.Icc 1 m, (k - 1) * (n - k - 1) * (n - 2 * k) =
      m * (m - 1) * (n - m - 1) * (n - m - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add,
      ih (by omega)]
    by_cases hzero : m = 0
    · subst m; simp
    have hm₁ : 1 ≤ m := by omega
    zify
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring

theorem q8 {n : ℕ} (hn : 3 ≤ n) :
    (2 * ∑ k ∈ Finset.Icc 1 (n / 2), (k - 1) * (n - k - 1) * (n - 2 * k)) =
      (n / 2) * (n / 2 - 1) * (n - n / 2 - 1) * (n - n / 2 - 2) :=
  q7 hn (by omega)

end Paper170

end
end

section

noncomputable section
open scoped BigOperators
namespace Paper170

theorem q9 {n : ℕ} (hn : 3 ≤ n) :
    (∑ k ∈ Finset.Icc 2 (n - 2),
      (k - 1) * (n - k - 1) * (n - 2 * min k (n - k))) =
      2 * ∑ k ∈ Finset.Icc 1 (n / 2), (k - 1) * (n - k - 1) * (n - 2 * k) := by
  let F : ℕ → ℕ := fun k => (k - 1) * (n - k - 1) * (n - 2 * min k (n - k))
  have hsym (k : ℕ) (hk : k ≤ n) : F (n - k) = F k := by
    dsimp [F]
    rw [Nat.sub_sub_self hk, min_comm]
    ring
  have hfull : (∑ k ∈ Finset.Icc 2 (n - 2), F k) = ∑ k ∈ Finset.Ico 1 n, F k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
      omega
    · intro k hk hnot
      simp only [Finset.mem_Ico, Finset.mem_Icc, not_and] at hk hnot
      have he : k = 1 ∨ k = n - 1 := by omega
      rcases he with rfl | rfl
      · simp [F]
      · have he : n - (n - 1) - 1 = 0 := by omega
        simp [F, he]
  have hsplit := Finset.sum_Ico_consecutive F (show 1 ≤ n / 2 + 1 by omega)
    (show n / 2 + 1 ≤ n by omega)
  have htail : (∑ k ∈ Finset.Ico (n / 2 + 1) n, F k) =
      ∑ k ∈ Finset.Ico 1 (n - n / 2), F k := by
    calc
      _ = ∑ k ∈ Finset.Ico (n / 2 + 1) n, F (n - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (hsym k (by have := (Finset.mem_Ico.mp hk).2; omega)).symm
      _ = _ := by
        simpa only [Nat.add_sub_cancel_left, Nat.add_sub_add_right] using
          (Finset.sum_Ico_reflect F (n / 2 + 1) (m := n) (n := n) (by omega))
  have hlow : (∑ k ∈ Finset.Ico 1 (n - n / 2), F k) =
      ∑ k ∈ Finset.Ico 1 (n / 2 + 1), F k := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k hk hnot
      simp only [Finset.mem_Ico, not_and] at hk hnot
      have he : n = 2 * k := by omega
      subst n
      simp [F, show 2 * k - k = k by omega]
  have hterm : (∑ k ∈ Finset.Ico 1 (n / 2 + 1), F k) =
      ∑ k ∈ Finset.Icc 1 (n / 2), (k - 1) * (n - k - 1) * (n - 2 * k) := by
    rw [Finset.Ico_add_one_right_eq_Icc]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [F]
    rw [min_eq_left (by have := (Finset.mem_Icc.mp hk).2; omega)]
  change (∑ k ∈ Finset.Icc 2 (n - 2), F k) = _
  rw [hfull, ← hsplit, htail, hlow, hterm]
  omega

end Paper170

end
end

section

noncomputable section

end
end

end OAI

namespace OAI

/-! Residue fibers, same-page residues, and parity counts. -/

section

noncomputable section
namespace Paper170

theorem q10 {n k : ℕ} (hn : 3 ≤ n)
    (hk : k ≤ n / 2) :
    q2 n k =
      Finset.Ico 0 (n / 2 - k) ∪ Finset.Ico (n / 2) (n - k) := by
  ext r
  simp only [q2, Finset.mem_filter, Finset.mem_range,
    q0, decide_eq_decide, Finset.mem_union, Finset.mem_Ico]
  by_cases hr : r < n
  · rw [Nat.mod_eq_of_lt hr]
    by_cases hrs : r + k < n
    · rw [Nat.mod_eq_of_lt hrs]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ r + k),
        Nat.mod_eq_of_lt (by omega : r + k - n < n)]
      omega
  · omega

theorem q11 {n k : ℕ} (hn : 3 ≤ n)
    (hk : n / 2 < k) (hkn : k < n) :
    q2 n k =
      Finset.Ico (n - k) (n / 2) ∪ Finset.Ico (n + n / 2 - k) n := by
  ext r
  simp only [q2, Finset.mem_filter, Finset.mem_range,
    q0, decide_eq_decide, Finset.mem_union, Finset.mem_Ico]
  by_cases hr : r < n
  · rw [Nat.mod_eq_of_lt hr]
    by_cases hrs : r + k < n
    · rw [Nat.mod_eq_of_lt hrs]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ r + k),
        Nat.mod_eq_of_lt (by omega : r + k - n < n)]
      omega
  · omega

theorem q12 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    (q2 n k).card = n - 2 * min k (n - k) := by
  by_cases hh : k ≤ n / 2
  · rw [q10 hn hh]
    have hd : Disjoint (Finset.Ico 0 (n / 2 - k)) (Finset.Ico (n / 2) (n - k)) := by
      apply Finset.disjoint_left.mpr
      simp only [Finset.mem_Ico]
      omega
    rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico,
      min_eq_left (by omega : k ≤ n - k)]
    omega
  · rw [q11 hn (by omega) (by omega)]
    have hd : Disjoint (Finset.Ico (n - k) (n / 2)) (Finset.Ico (n + n / 2 - k) n) := by
      apply Finset.disjoint_left.mpr
      simp only [Finset.mem_Ico]
      omega
    rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Nat.card_Ico,
      min_eq_right (by omega : n - k ≤ k)]
    omega

@[simp] theorem residueColor_mod (n r : ℕ) : q0 n (r % n) = q0 n r := by
  simp [q0]

theorem q13 {m : ℕ} (hm : 0 < m) (r : ℕ) :
    q0 (2 * m) (r + m) = !q0 (2 * m) r := by
  have hr := Nat.mod_lt r (by omega : 0 < 2 * m)
  simp only [q0, Nat.mul_div_right m (by decide : 0 < 2)]
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
  by_cases hh : r % (2 * m) < m
  · rw [Nat.mod_eq_of_lt (by omega : r % (2 * m) + m < 2 * m)]
    simp [hh, show ¬r % (2 * m) + m < m by omega]
  · rw [Nat.mod_eq_sub_mod (by omega : 2 * m ≤ r % (2 * m) + m),
      Nat.mod_eq_of_lt (by omega : r % (2 * m) + m - 2 * m < 2 * m)]
    simp [hh, show r % (2 * m) + m - 2 * m < m by omega]

theorem q14 {m k r : ℕ} (hm : 0 < m)
    (hr : r < 2 * m) :
    r ∈ q2 (2 * m) k ↔
      (r + m) % (2 * m) ∈ q2 (2 * m) k := by
  simp only [q2, Finset.mem_filter, Finset.mem_range, hr,
    Nat.mod_lt _ (by omega : 0 < 2 * m), true_and, residueColor_mod]
  rw [show q0 (2 * m) ((r + m) % (2 * m) + k) =
      q0 (2 * m) (r + k + m) by simp [q0, Nat.add_mod, Nat.add_right_comm]]
  rw [q13 hm, q13 hm]
  simp

end Paper170

end
end

section

noncomputable section
namespace Paper170

theorem q15 {n b r : ℕ} (hn : Odd n) (hr : r < n) :
    (q4 n b r).card = 1 := by
  let f : Fin n → Fin n := fun a => ⟨(2 * a.val + b) % n, Nat.mod_lt _ (by omega)⟩
  have hi : Function.Injective f := by
    intro a c h
    have hmod : Nat.ModEq n (2 * a.val + b) (2 * c.val + b) := congrArg Fin.val h
    have he := (hmod.add_right_cancel' b).cancel_left_of_coprime hn.coprime_two_right
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt c.isLt] using he
  obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hi) ⟨r, hr⟩
  have hset : q4 n b r = {a.val} := by
    ext c
    simp only [q4, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hcr⟩
      have he : f ⟨c, hc⟩ = f a := by
        rw [ha]
        exact Fin.ext hcr
      exact congrArg Fin.val (hi he)
    · rintro rfl
      exact ⟨a.isLt, congrArg Fin.val ha⟩
  rw [hset, Finset.card_singleton]

theorem q16 {n a c b : ℕ} (ha : a < n) (hc : c < n)
    (h : (a + b) % n = (c + b) % n) : a = c := by
  have he := Nat.ModEq.add_right_cancel' b h
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using he

theorem q17 {n r : ℕ} (hr : r < n) (b : ℕ) :
    ∃ a < n, (a + b) % n = r := by
  let f : Fin n → Fin n := fun a => ⟨(a.val + b) % n, Nat.mod_lt _ (by omega)⟩
  have hi : Function.Injective f := by
    intro a c h
    exact Fin.ext (q16 a.isLt c.isLt (congrArg Fin.val h))
  obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hi) ⟨r, hr⟩
  exact ⟨a.val, a.isLt, congrArg Fin.val ha⟩

theorem q18 {m a b r : ℕ} :
    (2 * a + b) % (2 * m) = r ↔
      (a + b / 2) % m = r / 2 ∧ b % 2 = r % 2 := by
  have hh : (2 * a + b) % (2 * m) = b % 2 + 2 * ((a + b / 2) % m) := by
    rw [Nat.mod_mul]
    congr 1
    · omega
    · rw [show (2 * a + b) / 2 = a + b / 2 by omega]
  rw [hh]
  omega

theorem q19 {m b r : ℕ} (hm : 0 < m) (hr : r < 2 * m) :
    (q4 (2 * m) b r).card = if r % 2 = b % 2 then 2 else 0 := by
  by_cases hp : r % 2 = b % 2
  · rw [if_pos hp]
    obtain ⟨a, ha, har⟩ := q17 (show r / 2 < m by omega) (b / 2)
    have hset : q4 (2 * m) b r = {a, a + m} := by
      ext c
      simp only [q4, Finset.mem_filter, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, q18]
      constructor
      · rintro ⟨hc, hcr, _⟩
        have he : c % m = a := q16 (Nat.mod_lt _ hm) ha
          (by simpa only [Nat.add_mod, Nat.mod_mod] using hcr.trans har.symm)
        by_cases hcm : c < m
        · left
          simpa only [Nat.mod_eq_of_lt hcm] using he
        · right
          rw [Nat.mod_eq_sub_mod (by omega : m ≤ c),
            Nat.mod_eq_of_lt (by omega : c - m < m)] at he
          omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, har, hp.symm⟩
        · refine ⟨by omega, ?_, hp.symm⟩
          simpa only [Nat.add_right_comm a m (b / 2), Nat.add_mod_right] using har
    rw [hset, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  · rw [if_neg hp]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a
    simp only [q4, Finset.mem_filter, Finset.mem_range, q18]
    rintro ⟨_, _, he⟩
    exact hp he.symm

end Paper170

end
end

section

noncomputable section
namespace Paper170

theorem q20 (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (hmap : ∀ r ∈ s, f r ∈ s) (hinv : ∀ r ∈ s, f (f r) = r)
    (hpar : ∀ r ∈ s, (f r + c) % 2 ≠ (r + c) % 2) :
    (s.filter (fun r => (r + c) % 2 = 0)).card =
      (s.filter (fun r => (r + c) % 2 = 1)).card := by
  apply Finset.card_nbij' f f
  · intro r hr
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hmap r hs, by have := hpar r hs; omega⟩
  · intro r hr
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hmap r hs, by have := hpar r hs; omega⟩
  · intro r hr
    exact hinv r (Finset.mem_filter.mp hr).1
  · intro r hr
    exact hinv r (Finset.mem_filter.mp hr).1

theorem q21 {a b : ℕ} (heven : Even (b - a)) (c : ℕ) :
    ((Finset.Ico a b).filter (fun r => (r + c) % 2 = 0)).card =
      ((Finset.Ico a b).filter (fun r => (r + c) % 2 = 1)).card := by
  obtain ⟨t, ht⟩ := heven
  let f : ℕ → ℕ := fun r => if (r - a) % 2 = 0 then r + 1 else r - 1
  apply q20 (Finset.Ico a b) f c
  · intro r hr
    simp only [Finset.mem_Ico] at hr ⊢
    dsimp [f]
    split_ifs <;> omega
  · intro r hr
    simp only [Finset.mem_Ico] at hr
    dsimp [f]
    split_ifs <;> omega
  · intro r hr
    simp only [Finset.mem_Ico] at hr
    dsimp [f]
    split_ifs <;> omega

theorem q22 {k : ℕ} (hk : Odd k) (b : ℕ) :
    (q6 k b 0).card = (q6 k b 1).card := by
  have heven : Even (k - 1) := by
    rw [Nat.even_iff]
    obtain ⟨t, ht⟩ := hk
    omega
  have heq : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    obtain ⟨t, ht⟩ := hk
    omega
  simpa only [q6, heq] using q21 heven b

theorem q23 (s t : Finset ℕ) (hd : Disjoint s t)
    (hs : (s.filter (fun r => r % 2 = 0)).card = (s.filter (fun r => r % 2 = 1)).card)
    (ht : (t.filter (fun r => r % 2 = 0)).card = (t.filter (fun r => r % 2 = 1)).card) :
    ((s ∪ t).filter (fun r => r % 2 = 0)).card =
      ((s ∪ t).filter (fun r => r % 2 = 1)).card := by
  have hdis (p : ℕ) : Disjoint (s.filter (fun r => r % 2 = p))
      (t.filter (fun r => r % 2 = p)) := hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [Finset.filter_union, Finset.card_union_of_disjoint (hdis 0),
    Finset.card_union_of_disjoint (hdis 1), hs, ht]

theorem q24 {m k : ℕ} (hm : 0 < m)
    (hk : 2 ≤ k) (hkn : k ≤ 2 * m - 2) (hparity : Odd m ∨ Even k) :
    (q5 (2 * m) k 0).card =
      (q5 (2 * m) k 1).card := by
  by_cases hmo : Odd m
  · obtain ⟨t, ht⟩ := hmo
    let f : ℕ → ℕ := fun r => if r < m then r + m else r - m
    have hform (r : ℕ) (hr : r < 2 * m) : f r = (r + m) % (2 * m) := by
      dsimp [f]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    apply q20 (q2 (2 * m) k) f 0
    · intro r hr
      have hrl : r < 2 * m := (Finset.mem_filter.mp hr).1 |> Finset.mem_range.mp
      rw [hform r hrl]
      exact (q14 hm hrl).mp hr
    · intro r hr
      have hrl : r < 2 * m := (Finset.mem_filter.mp hr).1 |> Finset.mem_range.mp
      dsimp [f]
      split_ifs <;> omega
    · intro r hr
      have hrl : r < 2 * m := (Finset.mem_filter.mp hr).1 |> Finset.mem_range.mp
      dsimp [f]
      split_ifs <;> omega
  · have hme : Even m := Nat.not_odd_iff_even.mp hmo
    have hke : Even k := hparity.resolve_left hmo
    have hm₂ : 3 ≤ 2 * m := by omega
    have even_diff (a b : ℕ) (ha : Even a) (hb : Even b) : Even (a - b) := by
      rw [Nat.even_iff] at *
      omega
    unfold q5
    by_cases hhalf : k ≤ m
    · rw [q10 hm₂ (by simpa using hhalf)]
      simp only [Nat.mul_div_right m (by decide : 0 < 2)]
      apply q23
      · apply Finset.disjoint_left.mpr
        simp only [Finset.mem_Ico]
        omega
      · simpa using q21 (a := 0) (b := m - k)
          (by simpa using even_diff m k hme hke) 0
      · have he : Even (2 * m - k - m) := by
          apply even_diff _ _ (even_diff _ _ (by simp) hke) hme
        simpa using q21 he 0
    · rw [q11 hm₂ (by simpa using Nat.lt_of_not_ge hhalf) (by omega)]
      simp only [Nat.mul_div_right m (by decide : 0 < 2)]
      apply q23
      · apply Finset.disjoint_left.mpr
        simp only [Finset.mem_Ico]
        omega
      · have he : Even (m - (2 * m - k)) := even_diff _ _ hme (even_diff _ _ (by simp) hke)
        simpa using q21 he 0
      · have he : Even (2 * m - (2 * m + m - k)) :=
          even_diff _ _ (by simp) (even_diff _ _
            (by simpa only [two_mul, add_assoc] using hme.add hme |>.add hme) hke)
        simpa using q21 he 0

end Paper170

end
end

end OAI

namespace OAI

/-! Cyclic gap enumeration and the exact Harary–Hill crossing-tuple count. -/

section

noncomputable section
open scoped BigOperators
namespace Paper170

def q25 (n : ℕ) : Finset (Fin 4 → ℕ) :=
  (q1 n).image (fun v i => (v i).val)

theorem q26 {n : ℕ} {v : Fin 4 → ℕ} :
    v ∈ q25 n ↔
      v 0 < v 1 ∧ v 1 < v 2 ∧ v 2 < v 3 ∧ v 3 < n ∧
        q0 n (v 0 + v 2) = q0 n (v 1 + v 3) := by
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, hw, hc⟩ := Finset.mem_filter.mp hw
    exact ⟨hw (by decide : (0 : Fin 4) < 1), hw (by decide : (1 : Fin 4) < 2),
      hw (by decide : (2 : Fin 4) < 3), (w 3).isLt, hc⟩
  · rintro ⟨h₀, h₁, h₂, h₃, hc⟩
    have hb (i : Fin 4) : v i < n := by fin_cases i <;> dsimp <;> omega
    let w : Fin 4 → Fin n := fun i => ⟨v i, hb i⟩
    apply Finset.mem_image.mpr
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hc⟩, rfl⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp only [w, Fin.mk_lt_mk] <;> assumption

theorem q27 (n : ℕ) :
    (q25 n).card = (q1 n).card := by
  apply Finset.card_image_of_injective
  intro v w h
  funext i
  exact Fin.ext (congrFun h i)

abbrev q28 := Σ _ : ℕ, ℕ × ℕ × ℕ

def q29 (n : ℕ) : Finset q28 :=
  (Finset.Icc 2 (n - 2)).sigma (fun k => q3 n k)

theorem q30 {n k a g h : ℕ} :
    (⟨k, a, g, h⟩ : q28) ∈ q29 n ↔
      2 ≤ k ∧ k ≤ n - 2 ∧ a < n ∧ 1 ≤ g ∧ g ≤ k - 1 ∧
        1 ≤ h ∧ h ≤ n - k - 1 ∧
          q0 n (2 * a + g + h) = q0 n (2 * a + g + h + k) := by
  simp [q29, q3, and_assoc]

def q31 (n : ℕ) (p : q28) : Fin 4 × (Fin 4 → ℕ) :=
  let k := p.1
  let a := p.2.1
  let b := a + p.2.2.1
  let c := b + p.2.2.2
  let d := a + k + p.2.2.2
  if d < n then (0, ![a, b, c, d])
  else if c < n then (1, ![d - n, a, b, c])
  else if b < n then (2, ![c - n, d - n, a, b])
  else (3, ![b - n, c - n, d - n, a])

def q32 (n : ℕ) (q : Fin 4 × (Fin 4 → ℕ)) : q28 :=
  let v := q.2
  match q.1.val with
  | 0 => ⟨(v 1 - v 0) + (v 3 - v 2), v 0, v 1 - v 0, v 2 - v 1⟩
  | 1 => ⟨(v 2 - v 1) + (v 0 + n - v 3), v 1, v 2 - v 1, v 3 - v 2⟩
  | 2 => ⟨(v 3 - v 2) + (v 1 - v 0), v 2, v 3 - v 2, v 0 + n - v 3⟩
  | _ => ⟨(v 0 + n - v 3) + (v 2 - v 1), v 3, v 0 + n - v 3, v 1 - v 0⟩

theorem q33 {n x y : ℕ} (t : ℕ) (h : x + t * n = y) :
    q0 n x = q0 n y := by
  rw [← h]
  simp [q0, Nat.add_mod]

theorem q34 {n k a g h : ℕ} (hk : 2 ≤ k) (_hkn : k ≤ n - 2)
    (ha : a < n) (hg : 1 ≤ g) (hgk : g ≤ k - 1)
    (hh : 1 ≤ h) (hhn : h ≤ n - k - 1) :
    let v := (q31 n ⟨k, a, g, h⟩).2
    v 0 < v 1 ∧ v 1 < v 2 ∧ v 2 < v 3 ∧ v 3 < n ∧
      (q0 n (v 0 + v 2) = q0 n (v 1 + v 3) ↔
        q0 n (2 * a + g + h) = q0 n (2 * a + g + h + k)) := by
  by_cases hd : a + k + h < n
  · simp only [q31, hd, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by omega, by omega, by omega, by trivial, ?_⟩
    rw [show a + (a + g + h) = 2 * a + g + h by omega,
      show a + g + (a + k + h) = 2 * a + g + h + k by omega]
  · by_cases hc : a + g + h < n
    · simp only [q31, hd, hc, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by omega, by omega, by omega, by trivial, ?_⟩
      rw [q33 1 (show (a + k + h - n + (a + g)) + 1 * n =
        2 * a + g + h + k by omega)]
      have he : a + (a + g + h) = 2 * a + g + h := by omega
      rw [he, eq_comm]
    · by_cases hb : a + g < n
      · simp only [q31, hd, hc, hb, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        refine ⟨by omega, by omega, by omega, by trivial, ?_⟩
        rw [q33 1 (show (a + g + h - n + a) + 1 * n =
          2 * a + g + h by omega),
          q33 1 (show (a + k + h - n + (a + g)) + 1 * n =
          2 * a + g + h + k by omega)]
      · simp only [q31, hd, hc, hb, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        refine ⟨by omega, by omega, by omega, ha, ?_⟩
        rw [q33 2 (show (a + g - n + (a + k + h - n)) + 2 * n =
          2 * a + g + h + k by omega),
          q33 1 (show (a + g + h - n + a) + 1 * n =
          2 * a + g + h by omega), eq_comm]

theorem q35 {n : ℕ} (j : Fin 4) (v : Fin 4 → ℕ)
    (h₀ : v 0 < v 1) (h₁ : v 1 < v 2) (h₂ : v 2 < v 3) (h₃ : v 3 < n) :
    let p := q32 n (j, v)
    2 ≤ p.1 ∧ p.1 ≤ n - 2 ∧ p.2.1 < n ∧ 1 ≤ p.2.2.1 ∧
      p.2.2.1 ≤ p.1 - 1 ∧ 1 ≤ p.2.2.2 ∧ p.2.2.2 ≤ n - p.1 - 1 := by
  fin_cases j <;> simp [q32] <;> omega

theorem q36 {n : ℕ} (j : Fin 4) (v : Fin 4 → ℕ)
    (h₀ : v 0 < v 1) (h₁ : v 1 < v 2) (h₂ : v 2 < v 3) (h₃ : v 3 < n) :
    q31 n (q32 n (j, v)) = (j, v) := by
  fin_cases j <;> simp (disch := omega) [q32, q31]
  all_goals split_ifs <;> try omega
  all_goals
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp <;> omega

theorem q37 {n k a g h : ℕ} (hk : 2 ≤ k) (_hkn : k ≤ n - 2)
    (ha : a < n) (hg : 1 ≤ g) (hgk : g ≤ k - 1)
    (hh : 1 ≤ h) (hhn : h ≤ n - k - 1) :
    q32 n (q31 n ⟨k, a, g, h⟩) = ⟨k, a, g, h⟩ := by
  unfold q31
  dsimp only
  split_ifs <;> simp [q32] <;> omega

theorem q38 {n : ℕ} {p : q28} (hp : p ∈ q29 n) :
    q31 n p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ q25 n := by
  rcases p with ⟨k, a, g, h⟩
  obtain ⟨hk, hkn, ha, hg, hgk, hh, hhn, hc⟩ := q30.mp hp
  obtain ⟨h₀, h₁, h₂, h₃, he⟩ := q34 hk hkn ha hg hgk hh hhn
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
    q26.mpr ⟨h₀, h₁, h₂, h₃, he.mpr hc⟩⟩

theorem q39 {n : ℕ} {q : Fin 4 × (Fin 4 → ℕ)}
    (hq : q ∈ (Finset.univ : Finset (Fin 4)) ×ˢ q25 n) :
    q32 n q ∈ q29 n := by
  rcases q with ⟨j, v⟩
  obtain ⟨h₀, h₁, h₂, h₃, hc⟩ := q26.mp (Finset.mem_product.mp hq).2
  obtain ⟨hk, hkn, ha, hg, hgk, hh, hhn⟩ := q35 j v h₀ h₁ h₂ h₃
  apply q30.mpr
  refine ⟨hk, hkn, ha, hg, hgk, hh, hhn, ?_⟩
  have he := (q34 hk hkn ha hg hgk hh hhn).2.2.2.2
  rw [show (⟨(q32 n (j, v)).1, (q32 n (j, v)).2.1,
      (q32 n (j, v)).2.2.1, (q32 n (j, v)).2.2.2⟩ : q28) =
      q32 n (j, v) from rfl, q36 j v h₀ h₁ h₂ h₃] at he
  exact he.mp hc

theorem q40 {n : ℕ} (_hn : 3 ≤ n) :
    4 * (q1 n).card =
      ∑ k ∈ Finset.Icc 2 (n - 2), (q3 n k).card := by
  have hcard : (q29 n).card =
      ((Finset.univ : Finset (Fin 4)) ×ˢ q25 n).card := by
    apply Finset.card_nbij' (q31 n) (q32 n)
    · exact fun _ hp => q38 hp
    · exact fun _ hq => q39 hq
    · rintro ⟨k, a, g, h⟩ hp
      obtain ⟨hk, hkn, ha, hg, hgk, hh, hhn, _⟩ := q30.mp hp
      exact q37 hk hkn ha hg hgk hh hhn
    · rintro ⟨j, v⟩ hq
      obtain ⟨h₀, h₁, h₂, h₃, _⟩ := q26.mp (Finset.mem_product.mp hq).2
      exact q36 j v h₀ h₁ h₂ h₃
  simpa only [q29, Finset.card_sigma, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, q27] using hcard.symm

end Paper170

end
end

section

noncomputable section
open scoped BigOperators
namespace Paper170

def q41 (n k b : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun a =>
    q0 n (2 * a + b) = q0 n (2 * a + b + k))

theorem q42 {n : ℕ} (hn : 0 < n) (k b : ℕ) :
    (q41 n k b).card =
      ∑ r ∈ q2 n k, (q4 n b r).card := by
  unfold q4
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext a
  simp [q41, q2, q0,
    Nat.mod_lt _ hn, Nat.add_mod]

theorem q43 {n : ℕ} (hn : Odd n) (k b : ℕ) :
    (q41 n k b).card = (q2 n k).card := by
  have hpos : 0 < n := by obtain ⟨t, ht⟩ := hn; omega
  rw [q42 hpos]
  calc
    (∑ r ∈ q2 n k, (q4 n b r).card) =
        ∑ _r ∈ q2 n k, 1 := by
      apply Finset.sum_congr rfl
      intro r hr
      exact q15 hn (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = _ := by simp

theorem q44 {m : ℕ} (hm : 0 < m) (k b : ℕ) :
    (q41 (2 * m) k b).card = 2 * (q5 (2 * m) k (b % 2)).card := by
  rw [q42 (by omega)]
  calc
    (∑ r ∈ q2 (2 * m) k, (q4 (2 * m) b r).card) =
        ∑ r ∈ q2 (2 * m) k, if r % 2 = b % 2 then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      exact q19 hm (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = _ := by rw [← Finset.sum_filter]; simp [q5, mul_comm]

theorem q45 (s : Finset ℕ) (b : ℕ) :
    (s.filter (fun r => (r + b) % 2 = 0)).card +
      (s.filter (fun r => (r + b) % 2 = 1)).card = s.card := by
  have he : s.filter (fun r => ¬(r + b) % 2 = 0) = s.filter (fun r => (r + b) % 2 = 1) := by
    ext r
    rcases Nat.mod_two_eq_zero_or_one (r + b) with h | h <;> simp [h]
  rw [← he]
  exact Finset.card_filter_add_card_filter_not (s := s) _

theorem q46 {m k : ℕ} (hm : 0 < m)
    (hk : 2 ≤ k) (hkn : k ≤ 2 * m - 2) (hparity : Odd m ∨ Even k) (b : ℕ) :
    (q41 (2 * m) k b).card = (q2 (2 * m) k).card := by
  rw [q44 hm]
  have hbal := q24 hm hk hkn hparity
  have htotal := q45 (q2 (2 * m) k) 0
  simp only [Nat.add_zero] at htotal
  change (q5 (2 * m) k 0).card +
    (q5 (2 * m) k 1).card = _ at htotal
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases hb with hb | hb <;> rw [hb] <;> omega

theorem q47 (s : Finset ℕ) (b x y : ℕ)
    (hbal : (s.filter (fun r => (r + b) % 2 = 0)).card =
      (s.filter (fun r => (r + b) % 2 = 1)).card) :
    (∑ r ∈ s, 2 * (if (r + b) % 2 = 0 then x else y)) = s.card * (x + y) := by
  have he : s.filter (fun r => ¬(r + b) % 2 = 0) = s.filter (fun r => (r + b) % 2 = 1) := by
    ext r
    rcases Nat.mod_two_eq_zero_or_one (r + b) with h | h <;> simp [h]
  rw [← Finset.mul_sum, Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul, he]
  rw [← q45 s b, hbal]
  ring

theorem q48 {m k : ℕ} (hm : 0 < m) (hk : Odd k) (b : ℕ) :
    (∑ g ∈ Finset.Icc 1 (k - 1), (q41 (2 * m) k (g + b)).card) =
      (k - 1) * (q2 (2 * m) k).card := by
  simp_rw [q44 hm]
  have hfun (g : ℕ) : (q5 (2 * m) k ((g + b) % 2)).card =
      if (g + b) % 2 = 0 then (q5 (2 * m) k 0).card
      else (q5 (2 * m) k 1).card := by
    rcases Nat.mod_two_eq_zero_or_one (g + b) with h | h <;> simp [h]
  simp_rw [hfun]
  rw [q47 _ _ _ _ (q22 hk b)]
  have htotal := q45 (q2 (2 * m) k) 0
  simp only [Nat.add_zero] at htotal
  change (q5 (2 * m) k 0).card +
    (q5 (2 * m) k 1).card = _ at htotal
  rw [htotal, Nat.card_Icc]
  congr 1

theorem q49 (n k : ℕ) :
    (q3 n k).card =
      ∑ g₂ ∈ Finset.Icc 1 (n - k - 1), ∑ g₁ ∈ Finset.Icc 1 (k - 1),
        (q41 n k (g₁ + g₂)).card := by
  simp only [q3, q41, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product, Nat.add_assoc]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext g₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem q50 {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    (q3 n k).card = (k - 1) * (n - k - 1) *
      (q2 n k).card := by
  rw [q49]
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    have heq : n = 2 * m := by omega
    clear hm
    subst n
    have hmp : 0 < m := by omega
    by_cases hpar : Odd m ∨ Even k
    · simp_rw [q46 hmp hk hkn hpar]
      simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      have h₁ : k - 1 + 1 - 1 = k - 1 := by omega
      have h₂ : 2 * m - k - 1 + 1 - 1 = 2 * m - k - 1 := by omega
      rw [h₁, h₂]
      ring
    · have hko : Odd k := Nat.not_even_iff_odd.mp (fun h => hpar (Or.inr h))
      simp_rw [q48 hmp hko]
      simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      have h₂ : 2 * m - k - 1 + 1 - 1 = 2 * m - k - 1 := by omega
      rw [h₂]
      ring
  · simp_rw [q43 ho]
    simp only [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    have h₁ : k - 1 + 1 - 1 = k - 1 := by omega
    have h₂ : n - k - 1 + 1 - 1 = n - k - 1 := by omega
    rw [h₁, h₂]
    ring

end Paper170

end
end

section

noncomputable section
open scoped BigOperators
namespace Paper170

theorem q51 {n : ℕ} (hn : 3 ≤ n) :
    (q1 n).card = hill n := by
  have hcount : 4 * (q1 n).card =
      (n / 2) * (n / 2 - 1) * (n - n / 2 - 1) * (n - n / 2 - 2) := by
    rw [q40 hn]
    calc
      (∑ k ∈ Finset.Icc 2 (n - 2), (q3 n k).card) =
          ∑ k ∈ Finset.Icc 2 (n - 2),
            (k - 1) * (n - k - 1) * (n - 2 * min k (n - k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk₁ := (Finset.mem_Icc.mp hk).1
        have hk₂ := (Finset.mem_Icc.mp hk).2
        rw [q50 hn hk₁ hk₂, q12 hn hk₁ hk₂]
      _ = _ := by rw [q9 hn, q8 hn]
  have h₁ : n - n / 2 - 1 = (n - 1) / 2 := by omega
  have h₂ : n / 2 - 1 = (n - 2) / 2 := by omega
  have h₃ : n - n / 2 - 2 = (n - 3) / 2 := by omega
  rw [h₁, h₂, h₃] at hcount
  have hp : n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) =
      4 * (q1 n).card := by rw [hcount]; ring
  rw [hill, hp]
  omega

end Paper170

end
end

end OAI

-- OAI.Combinatorics.Crossing.DrawingDefinition
namespace OAI

noncomputable section

namespace Zarankiewicz

abbrev Plane := ℝ × ℝ

def ProperCrossing (A B : Set Plane) (x : Plane) : Prop :=
  ∃ chart : OpenPartialHomeomorph Plane Plane,
    x ∈ chart.source ∧ chart x = (0,0) ∧
    chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
    chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.CompleteCrossing.Drawing
namespace OAI

section

noncomputable section

open Set

open scoped BigOperators Classical

namespace Paper170

def q54 (x : Plane) : ℝ := x.1 ^ 2 + x.2 ^ 2

def q55 (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1

def q56 (a b : Plane) (t : ℝ) : Plane := (1 - t) • a + t • b

variable {V E : Type} (G : OMA.S_arxiv_2009_03418.Graph V E)

variable {G}

structure PolygonalParametrization {a b : Plane} (γ : Path a b) where
  pieces : ℕ
  positive : 0 < pieces
  knot : Fin (pieces + 1) → unitInterval
  increasing : StrictMono knot
  first : knot 0 = 0
  last : knot (Fin.last pieces) = 1
  affine : ∀ i : Fin pieces, ∀ t : unitInterval,
    knot i.castSucc ≤ t → t ≤ knot i.succ →
    γ t = q56 (γ (knot i.castSucc)) (γ (knot i.succ))
      (((t : ℝ) - knot i.castSucc) / ((knot i.succ : ℝ) - knot i.castSucc))

variable [Fintype V] [Fintype E]

def q57 (z : Plane) : Plane := (z.1 / q54 z, z.2 / q54 z)

end Paper170

end

end

section

noncomputable section

variable {Vertex Edge : Type} {graph : OMA.S_arxiv_2009_03418.Graph Vertex Edge}

namespace Paper170Geometry

open scoped BigOperators Classical

theorem q58 (D : OMA.S_arxiv_2009_03418.AdmissibleDrawing graph) (x : Plane)
    (e f : Edge) (hef : e ≠ f)
    (he : x ∈ OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing e)
    (hf : x ∈ OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing f) (g : Edge) :
    x ∈ OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing g ↔ g = e ∨ g = f := by
  constructor
  · intro hg
    by_contra hh
    have hge : e ≠ g := by tauto
    have hgf : f ≠ g := by tauto
    have hmem : x ∈ OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing e ∩ OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing f ∩
        OMA.S_arxiv_2009_03418.edgeInterior D.toContinuousDrawing g := ⟨⟨he,hf⟩,hg⟩
    rw [D.no_triples e f g hef hge hgf] at hmem
    exact hmem
  · rintro (rfl | rfl) <;> assumption

variable [Fintype Edge]

end Paper170Geometry

end

end

end OAI

-- OAI.Combinatorics.Crossing.PlanarSegments
namespace OAI

noncomputable section

namespace Zarankiewicz

open scoped Classical

def q55 (u v : Plane) : ℝ := u.1*v.2-u.2*v.1

def q56 (a b : Plane) (t : ℝ) : Plane := (1-t) • a+t • b

def q59 (a b : Plane) : Set Plane := q56 a b '' Set.Ioo 0 1

def q60 (a b c d : Plane) : Prop :=
  q55 (b-a) (d-c) ≠ 0 ∧
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      q56 a b t = q56 c d u

def q61 (a b c d : Plane) : ℝ :=
  if q60 a b c d then
    (if 0 < q55 (b-a) (d-c) then 1 else -1) else 0

@[simp] theorem segmentPoint_zero (a b : Plane) : q56 a b 0 = a := by
  simp [q56]

@[simp] theorem segmentPoint_one (a b : Plane) : q56 a b 1 = b := by
  simp [q56]

theorem q62 (a b : Plane) (t : ℝ) :
    q56 b a (1-t) = q56 a b t := by
  simp [q56, add_comm]

theorem q63 (u v : Plane) : q55 v u = -q55 u v := by
  simp only [q55]
  ring

theorem q64 (a b c d : Plane)
    (hn : q55 (b-a) (d-c) ≠ 0) (t u t' u' : ℝ)
    (h : q56 a b t = q56 c d u)
    (h' : q56 a b t' = q56 c d u') : t = t' ∧ u = u' := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have h₁' := congrArg Prod.fst h'
  have h₂' := congrArg Prod.snd h'
  change (1-t)*a.1+t*b.1 = (1-u)*c.1+u*d.1 at h₁
  change (1-t)*a.2+t*b.2 = (1-u)*c.2+u*d.2 at h₂
  change (1-t')*a.1+t'*b.1 = (1-u')*c.1+u'*d.1 at h₁'
  change (1-t')*a.2+t'*b.2 = (1-u')*c.2+u'*d.2 at h₂'
  have ht : (t-t') * q55 (b-a) (d-c) = 0 := by
    dsimp [q55]
    linear_combination (d.2-c.2)*h₁ - (d.1-c.1)*h₂ - (d.2-c.2)*h₁' + (d.1-c.1)*h₂'
  have hu : (u-u') * q55 (b-a) (d-c) = 0 := by
    dsimp [q55]
    linear_combination (b.2-a.2)*h₁ - (b.1-a.1)*h₂ - (b.2-a.2)*h₁' + (b.1-a.1)*h₂'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hn)⟩

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.SegmentSymmetries
namespace OAI

noncomputable section

namespace Zarankiewicz

open scoped Classical

theorem q65 (a b c d : Plane) :
    q60 c d a b ↔ q60 a b c d := by
  constructor
  · rintro ⟨hn,t,ht,u,hu,he⟩
    refine ⟨?_,u,hu,t,ht,he.symm⟩
    rw [q63] at hn
    exact neg_ne_zero.mp hn
  · rintro ⟨hn,t,ht,u,hu,he⟩
    refine ⟨?_,u,hu,t,ht,he.symm⟩
    rw [q63]
    exact neg_ne_zero.mpr hn

theorem q66 (a b c d : Plane)
    (hn : q55 (b-a) (d-c) ≠ 0) : (q59 a b ∩ q59 c d).Subsingleton := by
  rintro x ⟨⟨t,ht,htx⟩,⟨u,hu,hux⟩⟩ y ⟨⟨t',ht',hty⟩,⟨u',hu',huy⟩⟩
  have hh := q64 a b c d hn t u t' u'
    (htx.trans hux.symm) (hty.trans huy.symm)
  rw [← htx, ← hty, hh.1]

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.SegmentParameters
namespace OAI

noncomputable section

namespace Zarankiewicz

def q67 (a b c d : Plane) : ℝ :=
  q55 (d-c) (a-c) / q55 (b-a) (d-c)

def q68 (a b c d : Plane) : ℝ :=
  -q55 (b-a) (c-a) / q55 (b-a) (d-c)

theorem q69 (a b c d : Plane) (hn : q55 (b-a) (d-c) ≠ 0) :
    q56 a b (q67 a b c d) =
      q56 c d (q68 a b c d) := by
  apply Prod.ext
  · change (1-q67 a b c d)*a.1+q67 a b c d*b.1 =
      (1-q68 a b c d)*c.1+q68 a b c d*d.1
    unfold q67 q68
    field_simp
    dsimp [q55]
    ring
  · change (1-q67 a b c d)*a.2+q67 a b c d*b.2 =
      (1-q68 a b c d)*c.2+q68 a b c d*d.2
    unfold q67 q68
    field_simp
    dsimp [q55]
    ring

theorem q70 (a b c d : Plane) (hn : q55 (b-a) (d-c) ≠ 0) :
    q60 a b c d ↔
      q67 a b c d ∈ Set.Ioo (0 : ℝ) 1 ∧
      q68 a b c d ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rintro ⟨_,t,ht,u,hu,he⟩
    have hh := q64 a b c d hn t u
      (q67 a b c d) (q68 a b c d)
      he (q69 a b c d hn)
    exact ⟨hh.1 ▸ ht,hh.2 ▸ hu⟩
  · rintro ⟨ht,hu⟩
    exact ⟨hn,_,ht,_,hu,q69 a b c d hn⟩

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.SegmentSides
namespace OAI

noncomputable section

namespace Zarankiewicz

def q71 (a b c : Plane) : ℝ := q55 (b-a) (c-a)

theorem q72 (a b : Plane) (t : ℝ) : q71 a b (q56 a b t) = 0 := by
  dsimp [q71, q55, q56]
  ring

theorem q73 (a b c d : Plane) (u : ℝ) :
    q71 a b (q56 c d u) = (1-u)*q71 a b c+u*q71 a b d := by
  dsimp [q71,q55,q56]
  ring

theorem q74 (a b c d : Plane) :
    q71 a b d-q71 a b c = q55 (b-a) (d-c) := by
  dsimp [q71,q55]
  ring

theorem q75 (a b c d : Plane) :
    q71 c d a-q71 c d b = q55 (b-a) (d-c) := by
  dsimp [q71,q55]
  ring

theorem q76 (a b c d : Plane)
    (hc : q71 a b c < 0) (hd : 0 < q71 a b d)
    (ha : 0 < q71 c d a) (hb : q71 c d b < 0) :
    q61 a b c d = 1 := by
  have hdiff := q74 a b c d
  have hother := q75 a b c d
  have hdet : 0 < q55 (b-a) (d-c) := by linarith
  have hcros : q60 a b c d := by
    apply (q70 a b c d (ne_of_gt hdet)).mpr
    constructor
    · change 0 < q71 c d a / q55 (b-a) (d-c) ∧ q71 c d a / q55 (b-a) (d-c) < 1
      exact ⟨div_pos ha hdet, (div_lt_one hdet).mpr (by linarith)⟩
    · change 0 < -q71 a b c / q55 (b-a) (d-c) ∧ -q71 a b c / q55 (b-a) (d-c) < 1
      exact ⟨div_pos (neg_pos.mpr hc) hdet, (div_lt_one hdet).mpr (by linarith)⟩
  simp [q61,hcros,hdet]

theorem q77 (a b c d : Plane)
    (hside : (0 < q71 a b c ∧ 0 < q71 a b d) ∨
      (q71 a b c < 0 ∧ q71 a b d < 0)) : ¬ q60 a b c d := by
  rintro ⟨_,t,ht,u,hu,he⟩
  have hzero := congrArg (q71 a b) he
  rw [q72,q73] at hzero
  have hpos : 0 < 1-u := by linarith [hu.2]
  rcases hside with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · have := add_pos (mul_pos hpos hc) (mul_pos hu.1 hd)
    linarith
  · have := add_neg (mul_neg_of_pos_of_neg hpos hc) (mul_neg_of_pos_of_neg hu.1 hd)
    linarith

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.SegmentContinuity
namespace OAI

noncomputable section

namespace Zarankiewicz

open scoped Topology Classical

def q78 (a b c d : Plane) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    q56 a b t = q56 c d u →
      q55 (b-a) (d-c) ≠ 0 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ u ∈ Set.Ioo (0 : ℝ) 1

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.IntervalSegments
namespace OAI

namespace Zarankiewicz

def q79 (a b t : unitInterval) : unitInterval :=
  ⟨(1-t.val)*a.val+t.val*b.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) a.property.1)
        (mul_nonneg t.property.1 b.property.1)
    · have h₀ := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr t.property.2)
      have h₁ := mul_le_mul_of_nonneg_left b.property.2 t.property.1
      linarith⟩

end Zarankiewicz

end OAI

-- OAI.Combinatorics.Crossing.PathSubarc
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.IntervalSegmentStrict

-- OAI.Combinatorics.Crossing.AffinePathHalves
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.FiniteAffineCover
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.AffineIntervalRestriction
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.SortedMarkedParameters
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.OffsetVectors
namespace OAI

noncomputable section

namespace Zarankiewicz

def q80 (v : Plane) : Plane := (-v.2,v.1)

def q54 (v : Plane) : ℝ := v.1^2+v.2^2

theorem q81 (v : Plane) (hv : v ≠ 0) : 0 < q54 v := by
  have hx := sq_nonneg v.1
  have hy := sq_nonneg v.2
  have hnon : 0 ≤ q54 v := by dsimp [q54]; linarith
  rcases eq_or_lt_of_le hnon with hzero | hpos
  · have h₁ : v.1=0 := by dsimp [q54] at hzero; nlinarith
    have h₂ : v.2=0 := by dsimp [q54] at hzero; nlinarith
    exact False.elim (hv (Prod.ext h₁ h₂))
  · exact hpos

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.ParallelDirection
namespace OAI

noncomputable section

namespace Zarankiewicz

open scoped Topology

def q82 (u v : Plane) : ℝ := u.1*v.1+u.2*v.2

theorem q83 (u v : Plane) :
    q54 u • v = q82 u v • u+q55 u v • q80 u := by
  apply Prod.ext <;> dsimp [q54,q82,q55,q80] <;> ring

theorem q84 (u v : Plane) (hu : u ≠ 0) (h : q55 u v=0) :
    v = (q82 u v/q54 u) • u := by
  have hs := ne_of_gt (q81 u hu)
  have hh := q83 u v
  rw [h,zero_smul,add_zero] at hh
  calc
    v = (q54 u)⁻¹ • (q54 u • v) := by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    _ = (q54 u)⁻¹ • (q82 u v • u) := by rw [hh]
    _ = _ := by rw [smul_smul,div_eq_mul_inv,mul_comm]

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.PolygonalParametrization
namespace OAI

noncomputable section

namespace Zarankiewicz

structure PolygonalParametrization {a b : Plane} (γ : Path a b) where
  pieces : ℕ
  knot : Fin (pieces+1) → unitInterval
  increasing : StrictMono knot
  first : knot 0=0
  last : knot (Fin.last pieces)=1
  affine : ∀ i : Fin pieces, ∀ t : unitInterval,
    γ (q79 (knot i.castSucc) (knot i.succ) t) =
      q56 (γ (knot i.castSucc)) (γ (knot i.succ)) t.val

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.OrderedAffineSubdivision
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.CompleteCrossing.Plane
namespace OAI

section

noncomputable section

open Set

open scoped BigOperators Classical

namespace Paper170

theorem q85 (a b : Plane) (t : ℝ) :
    q56 a b t = Zarankiewicz.q56 a b t := rfl

theorem q81 {x : Plane} (hx : x ≠ 0) : 0 < q54 x := by
  have h0 : 0 ≤ x.1^2 := sq_nonneg x.1
  have h1 : 0 ≤ x.2^2 := sq_nonneg x.2
  change 0 < x.1^2 + x.2^2
  by_contra hh
  have ha : x.1 = 0 := by nlinarith
  have hb : x.2 = 0 := by nlinarith
  exact hx (Prod.ext ha hb)

theorem q86 : Function.Involutive q57 := by
  intro x
  by_cases hx : x = 0
  · subst x
    simp [q57, q54]
  · have hq : q54 x ≠ 0 := ne_of_gt (q81 hx)
    have hlen : q54 (q57 x) = (q54 x)⁻¹ := by
      change (x.1 / q54 x)^2 + (x.2 / q54 x)^2 = _
      rw [div_pow, div_pow, ← add_div]
      change q54 x / q54 x ^ 2 = (q54 x)⁻¹
      field_simp [hq]
    rw [q57, hlen]
    apply Prod.ext <;> simp [q57, hq]

theorem q87 (x : Plane) (hx : q54 x = 1) : q57 x = x := by
  simp [q57, hx]

end Paper170

end

end

end OAI

-- OAI.Combinatorics.Crossing.CircleChords
namespace OAI

noncomputable section

namespace Zarankiewicz

def q88 (t : ℝ) : Plane := ((1-t^2)/(1+t^2), 2*t/(1+t^2))

theorem q89 (t : ℝ) : 0 < 1+t^2 := by nlinarith [sq_nonneg t]

theorem q90 (t : ℝ) : (q88 t).1^2+(q88 t).2^2 = 1 := by
  have h := ne_of_gt (q89 t)
  dsimp [q88]
  field_simp
  ring

theorem q91 (t : ℝ) : (q88 t).2/(1+(q88 t).1) = t := by
  have h := ne_of_gt (q89 t)
  have hden : 1+(q88 t).1 = 2/(1+t^2) := by
    dsimp [q88]
    field_simp
    ring
  rw [hden]
  dsimp [q88]
  field_simp

theorem q92 : Function.Injective q88 := by
  intro a b hab
  have hh := congrArg (fun z : Plane => z.2/(1+z.1)) hab
  simpa only [q91] using hh

theorem q93 (a b c : ℝ) :
    q71 (q88 a) (q88 b) (q88 c) =
      4*(b-a)*(c-a)*(c-b)/((1+a^2)*(1+b^2)*(1+c^2)) := by
  have ha := ne_of_gt (q89 a)
  have hb := ne_of_gt (q89 b)
  have hc := ne_of_gt (q89 c)
  dsimp [q71,q55,q88]
  field_simp
  ring

theorem q94 (a b c : ℝ) (hab : a<b) (hbc : b<c) :
    0 < q71 (q88 a) (q88 b) (q88 c) := by
  rw [q93]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab))
      (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc))
    (mul_pos (mul_pos (q89 a) (q89 b)) (q89 c))

theorem q95 (a b c : Plane) : q71 b c a = q71 a b c := by
  dsimp [q71,q55]
  ring

theorem q96 (a b c : Plane) : q71 a c b = -q71 a b c := by
  exact q63 (b-a) (c-a)

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.ProperCrossingLocality
namespace OAI

noncomputable section

namespace Zarankiewicz

theorem q97 (e : OpenPartialHomeomorph Plane Plane) (A L : Set Plane)
    (h : e '' (e.source ∩ A)=e.target ∩ L) (x : Plane) (hx : x ∈ e.source) :
    x ∈ A ↔ e x ∈ L := by
  constructor
  · intro ha
    have hh : e x ∈ e '' (e.source ∩ A) := ⟨x,⟨hx,ha⟩,rfl⟩
    rw [h] at hh
    exact hh.2
  · intro hl
    have hh : e x ∈ e '' (e.source ∩ A) := h.symm ▸ ⟨e.map_source hx,hl⟩
    obtain ⟨y,hy,he⟩ := hh
    have hyx : y=x := e.injOn hy.1 hx he
    exact hyx ▸ hy.2

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.CrossingCoordinates
namespace OAI

noncomputable section

namespace Zarankiewicz

def q98 (o u v x : Plane) : Plane :=
  (q55 (x-o) v/q55 u v,q55 u (x-o)/q55 u v)

def q99 (o u v s : Plane) : Plane := o+s.1 • u+s.2 • v

theorem q100 (o u v : Plane) (h : q55 u v ≠ 0) (x : Plane) :
    q99 o u v (q98 o u v x)=x := by
  have hc := mul_inv_cancel₀ h
  apply Prod.ext
  · dsimp [q99,q98,q55] at *
    simp only [div_eq_mul_inv]
    linear_combination (x.1-o.1)*hc
  · dsimp [q99,q98,q55] at *
    simp only [div_eq_mul_inv]
    linear_combination (x.2-o.2)*hc

theorem q101 (o u v : Plane) (h : q55 u v ≠ 0) (s : Plane) :
    q98 o u v (q99 o u v s)=s := by
  have hc := mul_inv_cancel₀ h
  apply Prod.ext
  · dsimp [q99,q98,q55] at *
    simp only [div_eq_mul_inv]
    linear_combination s.1*hc
  · dsimp [q99,q98,q55] at *
    simp only [div_eq_mul_inv]
    linear_combination s.2*hc

theorem q102 (o u v : Plane) : Continuous (q98 o u v) := by
  unfold q98 q55
  fun_prop

theorem q103 (o u v : Plane) : Continuous (q99 o u v) := by
  unfold q99
  fun_prop

def q104 (o u v : Plane) (h : q55 u v ≠ 0)
    (U : Set Plane) (hU : IsOpen U) : OpenPartialHomeomorph Plane Plane where
  toFun := q98 o u v
  invFun := q99 o u v
  source := q98 o u v ⁻¹' U
  target := U
  map_source' := fun {_} hx => hx
  map_target' := fun {s} hs => by
    change q98 o u v (q99 o u v s) ∈ U
    rw [q101 o u v h]
    exact hs
  left_inv' := fun {x} _ => q100 o u v h x
  right_inv' := fun {s} _ => q101 o u v h s
  continuousOn_toFun := (q102 o u v).continuousOn
  continuousOn_invFun := (q103 o u v).continuousOn
  open_source := hU.preimage (q102 o u v)
  open_target := hU

@[simp] theorem crossingCoordinates_origin (o u v : Plane) : q98 o u v o=(0,0) := by
  simp [q98, q55]

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.SegmentCrossingCoordinates
namespace OAI

namespace Zarankiewicz

theorem q105 (a b c d o : Plane) (t s : ℝ)
    (ho : o=q56 a b t) :
    q99 o (b-a) (d-c) (s-t,0)=q56 a b s := by
  rw [ho]
  apply Prod.ext <;> dsimp [q99,q56] <;> ring

theorem q106 (a b c d o : Plane) (t s : ℝ)
    (ho : o=q56 c d t) :
    q99 o (b-a) (d-c) (0,s-t)=q56 c d s := by
  rw [ho]
  apply Prod.ext <;> dsimp [q99,q56] <;> ring

theorem q107 (a b c d o : Plane) (t s : ℝ)
    (hd : q55 (b-a) (d-c) ≠ 0) (ho : o=q56 a b t) :
    q98 o (b-a) (d-c) (q56 a b s)=(s-t,0) := by
  rw [← q105 a b c d o t s ho]
  exact q101 o (b-a) (d-c) hd _

theorem q108 (a b c d o : Plane) (t s : ℝ)
    (hd : q55 (b-a) (d-c) ≠ 0) (ho : o=q56 c d t) :
    q98 o (b-a) (d-c) (q56 c d s)=(0,s-t) := by
  rw [← q106 a b c d o t s ho]
  exact q101 o (b-a) (d-c) hd _

end Zarankiewicz

end OAI

-- OAI.Combinatorics.Crossing.ProperSegmentCrossing
namespace OAI

noncomputable section

namespace Zarankiewicz

theorem q109 (a b c d x : Plane) (hd : q55 (b-a) (d-c) ≠ 0)
    (hx : x ∈ q59 a b) (hy : x ∈ q59 c d) :
    ProperCrossing (q59 a b) (q59 c d) x := by
  obtain ⟨t,ht,hxt⟩ := hx
  obtain ⟨u,hu,hxu⟩ := hy
  let U : Set Plane := Set.Ioo (-t) (1-t) ×ˢ Set.Ioo (-u) (1-u)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let chart := q104 x (b-a) (d-c) hd U hU
  have hzero : (0,0) ∈ U := ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
    ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have hsource : x ∈ chart.source := by
    change q98 x (b-a) (d-c) x ∈ U
    rw [crossingCoordinates_origin]
    exact hzero
  refine ⟨chart,hsource,crossingCoordinates_origin x (b-a) (d-c),?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro y ⟨z,hz,rfl⟩
      refine ⟨chart.map_source hz.1,?_⟩
      obtain ⟨s,hs,he⟩ := hz.2
      rw [← he]
      change (q98 x (b-a) (d-c) (q56 a b s)).2=0
      rw [q107 a b c d x t s hd hxt.symm]
    · rintro y ⟨hy,hy0⟩
      have hs : t+y.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
      have he : chart (q56 a b (t+y.1))=y := by
        change q98 x (b-a) (d-c) (q56 a b (t+y.1))=y
        rw [q107 a b c d x t (t+y.1) hd hxt.symm]
        apply Prod.ext
        · dsimp
          ring
        · exact hy0.symm
      refine ⟨q56 a b (t+y.1),⟨?_,⟨t+y.1,hs,rfl⟩⟩,he⟩
      change chart (q56 a b (t+y.1)) ∈ U
      rw [he]
      exact hy
  · apply Set.Subset.antisymm
    · rintro y ⟨z,hz,rfl⟩
      refine ⟨chart.map_source hz.1,?_⟩
      obtain ⟨s,hs,he⟩ := hz.2
      rw [← he]
      change (q98 x (b-a) (d-c) (q56 c d s)).1=0
      rw [q108 a b c d x u s hd hxu.symm]
    · rintro y ⟨hy,hy0⟩
      have hs : u+y.2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
      have he : chart (q56 c d (u+y.2))=y := by
        change q98 x (b-a) (d-c) (q56 c d (u+y.2))=y
        rw [q108 a b c d x u (u+y.2) hd hxu.symm]
        apply Prod.ext
        · exact hy0.symm
        · dsimp
          ring
      refine ⟨q56 c d (u+y.2),⟨?_,⟨u+y.2,hs,rfl⟩⟩,he⟩
      change chart (q56 c d (u+y.2)) ∈ U
      rw [he]
      exact hy

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.RadialExterior
namespace OAI

noncomputable section

namespace Zarankiewicz

theorem q110 (u v : Plane) (t : ℝ) :
    q54 (u+t • v)=q54 u+2*t*q82 u v+t^2*q54 v := by
  dsimp [q54,q82]
  ring

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.ChordTransversality
namespace OAI

noncomputable section

namespace Zarankiewicz

theorem q111 (a b c d : Plane)
    (ha : q71 c d a ≠ 0) (hb : q71 c d b ≠ 0)
    (hc : q71 a b c ≠ 0) (hd : q71 a b d ≠ 0) :
    q78 a b c d := by
  intro t ht u hu he
  have hdet : q55 (b-a) (d-c) ≠ 0 := by
    intro hz
    have hdiff := q74 a b c d
    have heq : q71 a b c=q71 a b d := by linarith
    have hh := congrArg (q71 a b) he
    rw [q72,q73,← heq] at hh
    apply hc
    nlinarith
  have ht0 : t ≠ 0 := by
    intro h
    subst t
    rw [segmentPoint_zero] at he
    exact ha (by rw [he,q72])
  have ht1 : t ≠ 1 := by
    intro h
    subst t
    rw [segmentPoint_one] at he
    exact hb (by rw [he,q72])
  have hu0 : u ≠ 0 := by
    intro h
    subst u
    rw [segmentPoint_zero] at he
    exact hc (by rw [← he,q72])
  have hu1 : u ≠ 1 := by
    intro h
    subst u
    rw [segmentPoint_one] at he
    exact hd (by rw [← he,q72])
  exact ⟨hdet,⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht1⟩,
    ⟨lt_of_le_of_ne hu.1 hu0.symm,lt_of_le_of_ne hu.2 hu1⟩⟩

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.Crossing.RoundCircleChords
namespace OAI

noncomputable section

namespace Zarankiewicz

theorem q112 (z a b c : Plane) (r : ℝ)
    (ha : q54 (a-z)=r^2) (hb : q54 (b-z)=r^2)
    (hc : q54 (c-z)=r^2) (hab : a ≠ b)
    (hd : q55 (b-a) (c-a)=0) : c=a ∨ c=b := by
  have hlen := q81 (b-a) (sub_ne_zero.mpr (Ne.symm hab))
  let t := q82 (b-a) (c-a)/q54 (b-a)
  have hp : c-a=t • (b-a) := q84 (b-a) (c-a)
    (sub_ne_zero.mpr (Ne.symm hab)) hd
  have hba : (a-z)+(b-a)=b-z := by abel
  have hca : c-z=(a-z)+t • (b-a) := by rw [← hp]; abel
  have h₁ := q110 (a-z) (b-a) 1
  simp only [one_smul,hba,ha,hb,one_pow,one_mul] at h₁
  rw [hca,q110,ha] at hc
  have hh : t*(t-1)*q54 (b-a)=0 := by linear_combination hc+t*h₁
  have ht := (mul_eq_zero.mp hh).resolve_right (ne_of_gt hlen)
  rcases mul_eq_zero.mp ht with ht | ht
  · left
    rw [ht,zero_smul] at hp
    exact sub_eq_zero.mp hp
  · right
    have ht1 : t=1 := sub_eq_zero.mp ht
    rw [ht1,one_smul] at hp
    exact sub_left_injective hp

theorem q113 (z a b c : Plane) (r : ℝ)
    (ha : q54 (a-z)=r^2) (hb : q54 (b-z)=r^2)
    (hc : q54 (c-z)=r^2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    q71 a b c ≠ 0 := by
  intro hd
  exact (q112 z a b c r ha hb hc hab hd).elim
    (fun h => hac h.symm) (fun h => hbc h.symm)

theorem q114 (z a b c d : Plane) (r : ℝ)
    (ha : q54 (a-z)=r^2) (hb : q54 (b-z)=r^2)
    (hc : q54 (c-z)=r^2) (hd : q54 (d-z)=r^2)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    q78 a b c d := by
  exact q111 a b c d
    (q113 z c d a r hc hd ha hcd hac.symm had.symm)
    (q113 z c d b r hc hd hb hcd hbc.symm hbd.symm)
    (q113 z a b c r ha hb hc hab hac hbc)
    (q113 z a b d r ha hb hd hab had hbd)

theorem q115 (z a b : Plane) (r : ℝ)
    (ha : q54 (a-z)=r^2) (hb : q54 (b-z)=r^2)
    (hab : a ≠ b) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    q54 (q56 a b t-z) < r^2 := by
  have he : q54 (q56 a b t-z)=
      (1-t)*q54 (a-z)+t*q54 (b-z)-t*(1-t)*q54 (b-a) := by
    dsimp [q54,q56]
    ring
  have hp := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
    (q81 (b-a) (sub_ne_zero.mpr hab.symm))
  rw [he,ha,hb]
  linarith

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.CompleteCrossing.CircleArcs
namespace OAI

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

def q116 {n : ℕ} (p : Fin n → Plane) (e : CompleteEdge n) : Set Plane :=
  (q56 (p e.val.1) (p e.val.2)) '' Ioo (0 : ℝ) 1

structure CircleConfiguration (n : ℕ) where
  point : Fin n → Plane
  injective : Function.Injective point
  on_circle : ∀ i, q54 (point i) = 1
  cyclic_order : ∀ i j k, i < j → j < k →
    0 < q55 (point j - point i) (point k - point i)
  no_antipodal : ∀ i j, i ≠ j → point i + point j ≠ 0
  no_triple_chords : ∀ e f g : CompleteEdge n, e ≠ f → e ≠ g → f ≠ g →
    q116 point e ∩ q116 point f ∩ q116 point g = ∅

def q117 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n)
    (t : unitInterval) : Plane :=
  let x := q56 (C.point e.val.1) (C.point e.val.2) t.val
  if q0 n (e.val.1.val + e.val.2.val) then x else q57 x

structure TwoPageDrawing {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) : Prop where
  vertex_eq : D.vertex = C.point
  edge_eq : ∀ e t, D.edge e t = q117 C e t

def q118 (a b c d : Plane) : Plane :=
  a + (q55 (c - a) (d - c) / q55 (b - a) (d - c)) • (b - a)

def q119 {n : ℕ} (C : CircleConfiguration n) (v : Fin 4 → Fin n) : Plane :=
  let x := q118 (C.point (v 0)) (C.point (v 2))
    (C.point (v 1)) (C.point (v 3))
  if q0 n ((v 0).val + (v 2).val) then x else q57 x

end Paper170

end

end

section

noncomputable section

open Set

namespace Paper170

theorem q120 {n : ℕ} (p : Fin n → Plane) (e : CompleteEdge n) :
    q116 p e =
      (fun t : unitInterval => q56 (p e.val.1) (p e.val.2) t.val) ''
        Ioo (0 : unitInterval) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.val, ht, rfl⟩

theorem q121 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n) :
    q117 C e '' Ioo (0 : unitInterval) 1 =
      if q0 n (e.val.1.val + e.val.2.val) then q116 C.point e
      else q57 '' q116 C.point e := by
  change (fun t => q117 C e t) '' _ = _
  cases hc : q0 n (e.val.1.val + e.val.2.val) <;>
    simp [q117, hc, q120, Set.image_image]

theorem q122 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D)
    (e : CompleteEdge n) :
    edgeInterior D.toContinuousDrawing e =
      if q0 n (e.val.1.val + e.val.2.val) then q116 C.point e
      else q57 '' q116 C.point e := by
  change (D.edge e : unitInterval → Plane) '' _ = _
  rw [show (D.edge e : unitInterval → Plane) = q117 C e from funext (hD.edge_eq e)]
  exact q121 C e

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

theorem q123 {n : ℕ} (p : Fin n → Plane)
    (hp : Function.Injective p) (hc : ∀ i, q54 (p i) = 1)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Zarankiewicz.q71 (p i) (p j) (p k) ≠ 0 := by
  apply Zarankiewicz.q113 0 (p i) (p j) (p k) 1
  · simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using hc i
  · simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using hc j
  · simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using hc k
  · exact hp.ne hij
  · exact hp.ne hik
  · exact hp.ne hjk

theorem q124 {a b x : Plane} (hx : x ∈ Zarankiewicz.q59 a b) :
    x ∈ Zarankiewicz.q59 b a := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    Zarankiewicz.q62 a b t⟩

theorem q125 {a b c x : Plane}
    (hn : Zarankiewicz.q71 a b c ≠ 0)
    (hx : x ∈ Zarankiewicz.q59 a b)
    (hy : x ∈ Zarankiewicz.q59 a c) : False := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨u, hu, hf⟩ := hy
  have hz := congrArg (Zarankiewicz.q71 a b) (he.trans hf.symm)
  rw [Zarankiewicz.q72, Zarankiewicz.q73] at hz
  have ha : Zarankiewicz.q71 a b a = 0 := by simp [Zarankiewicz.q71, Zarankiewicz.q55]
  rw [ha, mul_zero, zero_add] at hz
  exact hn ((mul_eq_zero.mp hz.symm).resolve_left (ne_of_gt hu.1))

theorem q126 {n : ℕ} (p : Fin n → Plane)
    (hp : Function.Injective p) (hc : ∀ i, q54 (p i) = 1)
    (e f : CompleteEdge n) (hef : e ≠ f) (x : Plane)
    (he : x ∈ q116 p e) (hf : x ∈ q116 p f) :
    e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧ e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2 := by
  have he' : x ∈ Zarankiewicz.q59 (p e.val.1) (p e.val.2) := he
  have hf' : x ∈ Zarankiewicz.q59 (p f.val.1) (p f.val.2) := hf
  have hei : e.val.1 < e.val.2 := e.property
  have hfi : f.val.1 < f.val.2 := f.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hother : e.val.2 ≠ f.val.2 := by
      intro hh
      exact hef (Subtype.ext (Prod.ext h hh))
    have hn := q123 p hp hc (ne_of_lt hei)
      (show e.val.1 ≠ f.val.2 by rw [h]; exact ne_of_lt hfi) hother
    rw [← h] at hf'
    exact q125 hn he' hf'
  · intro h
    have hn := q123 p hp hc (ne_of_lt hei)
      (show e.val.1 ≠ f.val.1 by rw [h]; exact ne_of_gt hfi) (by omega)
    have hf'' := q124 hf'
    rw [← h] at hf''
    exact q125 hn he' hf''
  · intro h
    have hn := q123 p hp hc (ne_of_gt hei)
      (show e.val.2 ≠ f.val.2 by rw [h]; exact ne_of_lt hfi) (by omega)
    have he'' := q124 he'
    rw [← h] at hf'
    exact q125 hn he'' hf'
  · intro h
    have hother : e.val.1 ≠ f.val.1 := by
      intro hh
      exact hef (Subtype.ext (Prod.ext hh h))
    have hn := q123 p hp hc (ne_of_gt hei)
      (show e.val.2 ≠ f.val.1 by rw [h]; exact ne_of_gt hfi) hother
    have he'' := q124 he'
    have hf'' := q124 hf'
    rw [← h] at hf''
    exact q125 hn he'' hf''

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

theorem CircleConfiguration.orient_inside {n : ℕ} (C : CircleConfiguration n)
    {i j k : Fin n} (hik : i < k) (hkj : k < j) :
    Zarankiewicz.q71 (C.point i) (C.point j) (C.point k) < 0 := by
  rw [Zarankiewicz.q96]
  exact neg_neg_of_pos (C.cyclic_order i k j hik hkj)

theorem CircleConfiguration.orient_outside {n : ℕ} (C : CircleConfiguration n)
    {i j k : Fin n} (hij : i < j) (hk : k < i ∨ j < k) :
    0 < Zarankiewicz.q71 (C.point i) (C.point j) (C.point k) := by
  rcases hk with hk | hk
  · rw [Zarankiewicz.q95 (C.point k) (C.point i) (C.point j)]
    exact C.cyclic_order k i j hk hij
  · exact C.cyclic_order i j k hij hk

theorem CircleConfiguration.alternating_cross {n : ℕ} (C : CircleConfiguration n)
    {i k j l : Fin n} (hik : i < k) (hkj : k < j) (hjl : j < l) :
    Zarankiewicz.q60 (C.point i) (C.point j) (C.point k) (C.point l) := by
  have hsign := Zarankiewicz.q76
    (C.point i) (C.point j) (C.point k) (C.point l)
    (C.orient_inside hik hkj) (C.orient_outside (hik.trans hkj) (Or.inr hjl))
    (C.orient_outside (hkj.trans hjl) (Or.inl hik)) (C.orient_inside hkj hjl)
  by_contra h
  simp [Zarankiewicz.q61, h] at hsign

theorem q127 (a b c d : Plane) :
    q118 a b c d =
      Zarankiewicz.q56 a b (Zarankiewicz.q67 a b c d) := by
  have hnum : q55 (c - a) (d - c) = Zarankiewicz.q55 (d - c) (a - c) := by
    dsimp [q55, Zarankiewicz.q55]
    ring
  unfold q118
  rw [hnum]
  change a + Zarankiewicz.q67 a b c d • (b - a) = _
  ext <;> simp [Zarankiewicz.q56] <;> ring

theorem q128 (a b c d : Plane)
    (h : Zarankiewicz.q60 a b c d) :
    Zarankiewicz.q59 a b ∩ Zarankiewicz.q59 c d =
      {q118 a b c d} := by
  have ht := (Zarankiewicz.q70 a b c d h.1).mp h
  have hp : q118 a b c d ∈
      Zarankiewicz.q59 a b ∩ Zarankiewicz.q59 c d := by
    rw [q127]
    exact ⟨⟨_, ht.1, rfl⟩, ⟨_, ht.2, (Zarankiewicz.q69 a b c d h.1).symm⟩⟩
  ext x
  constructor
  · intro hx
    exact (Zarankiewicz.q66 a b c d h.1 hx hp)
  · rintro rfl
    exact hp

theorem q129 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) :
    q116 C.point e ∩ q116 C.point f =
      if (e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2) ∨
         (f.val.1 < e.val.1 ∧ e.val.1 < f.val.2 ∧ f.val.2 < e.val.2) then
        {q118 (C.point e.val.1) (C.point e.val.2)
          (C.point f.val.1) (C.point f.val.2)}
      else ∅ := by
  by_cases halt : (e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2) ∨
      (f.val.1 < e.val.1 ∧ e.val.1 < f.val.2 ∧ f.val.2 < e.val.2)
  · rw [if_pos halt]
    apply q128
    rcases halt with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact C.alternating_cross h₁ h₂ h₃
    · exact (Zarankiewicz.q65 _ _ _ _).mp
        (C.alternating_cross h₁ h₂ h₃)
  · rw [if_neg halt]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h02, h03, h12, h13⟩ := q126 C.point C.injective
      C.on_circle e f hef x hx.1 hx.2
    have hei := e.property
    have hfi := f.property
    have htrans := Zarankiewicz.q114 0
      (C.point e.val.1) (C.point e.val.2) (C.point f.val.1) (C.point f.val.2) 1
      (by simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using C.on_circle e.val.1)
      (by simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using C.on_circle e.val.2)
      (by simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using C.on_circle f.val.1)
      (by simpa only [sub_zero, one_pow, q54, Zarankiewicz.q54] using C.on_circle f.val.2)
      (C.injective.ne (ne_of_lt hei)) (C.injective.ne (ne_of_lt hfi))
      (C.injective.ne h02) (C.injective.ne h03) (C.injective.ne h12) (C.injective.ne h13)
    obtain ⟨t, ht, he⟩ := hx.1
    obtain ⟨u, hu, hf⟩ := hx.2
    have heq := he.trans hf.symm
    have hcross : Zarankiewicz.q60 (C.point e.val.1) (C.point e.val.2)
        (C.point f.val.1) (C.point f.val.2) :=
      ⟨(htrans t ⟨ht.1.le, ht.2.le⟩ u ⟨hu.1.le, hu.2.le⟩ heq).1, t, ht, u, hu, heq⟩
    apply Zarankiewicz.q77 _ _ _ _ _ hcross
    by_cases hinside : e.val.1 < f.val.1 ∧ f.val.1 < e.val.2
    · exact Or.inr ⟨C.orient_inside hinside.1 hinside.2,
        C.orient_inside (by omega) (by omega)⟩
    · exact Or.inl ⟨C.orient_outside hei (by omega), C.orient_outside hei (by omega)⟩

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

@[simp] theorem inversion_zero : q57 0 = 0 := by
  simp [q57, q54]

theorem q130 {x : Plane} (hx : x ≠ 0) : q57 x ≠ 0 := by
  intro h
  exact hx ((q86 x).symm.trans ((congrArg q57 h).trans inversion_zero))

theorem q131 : Continuous q54 := by
  unfold q54
  fun_prop

theorem q132 {x : Plane} (hx : x ≠ 0) : ContinuousAt q57 x := by
  have hq := ne_of_gt (q81 hx)
  exact (continuous_fst.continuousAt.div q131.continuousAt hq).prodMk
    (continuous_snd.continuousAt.div q131.continuousAt hq)

def q133 : OpenPartialHomeomorph Plane Plane where
  toFun := q57
  invFun := q57
  source := {x | x ≠ 0}
  target := {x | x ≠ 0}
  map_source' := fun _ hx => q130 hx
  map_target' := fun _ hx => q130 hx
  left_inv' := fun x _ => q86 x
  right_inv' := fun x _ => q86 x
  continuousOn_toFun := fun _ hx => (q132 hx).continuousWithinAt
  continuousOn_invFun := fun _ hx => (q132 hx).continuousWithinAt
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl

theorem q134 (c : OpenPartialHomeomorph Plane Plane) (A L : Set Plane)
    (h : c '' (c.source ∩ A) = c.target ∩ L) :
    (q133.trans c) '' ((q133.trans c).source ∩ q57 '' A) =
      (q133.trans c).target ∩ L := by
  let e := q133.trans c
  apply Set.Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    have hs : z ≠ 0 ∧ q57 z ∈ c.source := hz.1
    obtain ⟨a, ha, rfl⟩ := hz.2
    have hi : q57 (q57 a) ∈ A := (q86 a).symm ▸ ha
    exact ⟨e.map_source hz.1,
      (Zarankiewicz.q97 c A L h _ hs.2).mp hi⟩
  · rintro y ⟨hy, hL⟩
    have hz := e.map_target hy
    have hs : e.symm y ≠ 0 ∧ q57 (e.symm y) ∈ c.source := hz
    have he : c (q57 (e.symm y)) = y := e.right_inv hy
    have ha : q57 (e.symm y) ∈ A :=
      (Zarankiewicz.q97 c A L h _ hs.2).mpr (he.symm ▸ hL)
    exact ⟨e.symm y, ⟨hz, ⟨q57 (e.symm y), ha, q86 _⟩⟩,
      e.right_inv hy⟩

theorem ProperCrossing.inverted {A B : Set Plane} {x : Plane}
    (h : ProperCrossing A B x) (hx : x ≠ 0) :
    ProperCrossing (q57 '' A) (q57 '' B) (q57 x) := by
  obtain ⟨c, hs, he, hA, hB⟩ := h.chart_exists
  refine ⟨q133.trans c, ⟨q130 hx, ?_⟩, ?_,
    q134 c A _ hA, q134 c B _ hB⟩
  · change q57 (q57 x) ∈ c.source
    rwa [q86]
  · change c (q57 (q57 x)) = (0, 0)
    rwa [q86]

theorem q135 {x : Plane} (hx : x ≠ 0) :
    q54 (q57 x) = (q54 x)⁻¹ := by
  have hq := ne_of_gt (q81 hx)
  change (x.1 / q54 x)^2 + (x.2 / q54 x)^2 = _
  rw [div_pow, div_pow, ← add_div]
  change q54 x / q54 x ^ 2 = _
  field_simp

theorem q136 {a b : Plane} (ha : q54 a = 1)
    (hb : q54 b = 1) (hab : a + b ≠ 0) (t : ℝ) :
    q56 a b t ≠ 0 := by
  intro h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  change (1-t)*a.1+t*b.1=0 at h0
  change (1-t)*a.2+t*b.2=0 at h1
  have ht : t = 1/2 := by
    have he : (1-t)^2 * q54 a = t^2 * q54 b := by
      unfold q54
      linear_combination ((1-t)*a.1-t*b.1)*h0 + ((1-t)*a.2-t*b.2)*h1
    rw [ha, hb] at he
    nlinarith
  apply hab
  ext <;> dsimp <;> rw [ht] at h0 h1 <;> linarith

theorem CircleConfiguration.q136 {n : ℕ} (C : CircleConfiguration n)
    (e : CompleteEdge n) (t : ℝ) :
    q56 (C.point e.val.1) (C.point e.val.2) t ≠ 0 :=
  Paper170.q136 (C.on_circle _) (C.on_circle _)
    (C.no_antipodal _ _ (ne_of_lt e.property)) t

theorem CircleConfiguration.chord_inside {n : ℕ} (C : CircleConfiguration n)
    (e : CompleteEdge n) {x : Plane} (hx : x ∈ q116 C.point e) :
    q54 x < 1 := by
  obtain ⟨t, ht, rfl⟩ := hx
  simpa only [q54, Zarankiewicz.q54, sub_zero, one_pow, q85] using
    Zarankiewicz.q115 0 (C.point e.val.1) (C.point e.val.2) 1
      (by simpa only [q54, Zarankiewicz.q54, sub_zero, one_pow] using C.on_circle e.val.1)
      (by simpa only [q54, Zarankiewicz.q54, sub_zero, one_pow] using C.on_circle e.val.2)
      (C.injective.ne (ne_of_lt e.property)) t ht

theorem CircleConfiguration.chord_mem_ne_zero {n : ℕ} (C : CircleConfiguration n)
    (e : CompleteEdge n) {x : Plane} (hx : x ∈ q116 C.point e) : x ≠ 0 := by
  obtain ⟨t, _, rfl⟩ := hx
  exact C.q136 e t

theorem CircleConfiguration.inverted_chord_outside {n : ℕ} (C : CircleConfiguration n)
    (e : CompleteEdge n) {x : Plane} (hx : x ∈ q57 '' q116 C.point e) :
    1 < q54 x := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [q135 (C.chord_mem_ne_zero e hy)]
  exact (one_lt_inv₀ (q81 (C.chord_mem_ne_zero e hy))).mpr (C.chord_inside e hy)

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

theorem q137 {a b : Plane} (hab : a ≠ b) :
    Function.Injective (q56 a b) := by
  intro s t h
  apply AffineMap.lineMap_injective ℝ hab
  simpa only [AffineMap.lineMap_apply_module, q56] using h

theorem q138 (a b : Plane) : Continuous (q56 a b) := by
  unfold q56
  fun_prop

theorem q139 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n) :
    Continuous (q117 C e) := by
  have hseg : Continuous (fun t : unitInterval => q56 (C.point e.val.1) (C.point e.val.2) t.val) :=
    (q138 _ _).comp continuous_subtype_val
  change Continuous (fun t => q117 C e t)
  cases hc : q0 n (e.val.1.val + e.val.2.val)
  ·
    simp only [q117, hc, Bool.false_eq_true, ↓reduceIte]
    exact continuous_iff_continuousAt.mpr (fun t =>
      (q132 (C.q136 e t.val)).comp
        (f := fun u : unitInterval => q56 (C.point e.val.1) (C.point e.val.2) u.val)
        hseg.continuousAt)
  · simpa only [q117, hc, ↓reduceIte] using hseg

def q140 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n) :
    Path (C.point e.val.1) (C.point e.val.2) where
  toFun := q117 C e
  continuous_toFun := q139 C e
  source' := by
    simp [q117, q56, q87 _ (C.on_circle _)]
  target' := by
    simp [q117, q56, q87 _ (C.on_circle _)]

theorem q141 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n) :
    Function.Injective (q117 C e) := by
  have hseg := (q137 (C.injective.ne (ne_of_lt e.property))).comp
    (show Function.Injective (fun t : unitInterval => t.val) from Subtype.val_injective)
  cases hc : q0 n (e.val.1.val + e.val.2.val)
  · intro s t h
    apply hseg
    change q56 (C.point e.val.1) (C.point e.val.2) s.val =
      q56 (C.point e.val.1) (C.point e.val.2) t.val
    exact q86.injective (by simpa only [q117, hc, Bool.false_eq_true, ↓reduceIte] using h)
  · intro s t h
    apply hseg
    change q56 (C.point e.val.1) (C.point e.val.2) s.val =
      q56 (C.point e.val.1) (C.point e.val.2) t.val
    simpa only [q117, hc, ↓reduceIte] using h

theorem q142 {n : ℕ} (C : CircleConfiguration n)
    (e : CompleteEdge n) (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) (v : Fin n) :
    q117 C e t ≠ C.point v := by
  have hmem : q117 C e t ∈ q117 C e '' Ioo (0 : unitInterval) 1 := ⟨t, ht, rfl⟩
  rw [q121] at hmem
  intro he
  rw [he] at hmem
  cases hc : q0 n (e.val.1.val + e.val.2.val)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
    have h := C.inverted_chord_outside e hmem
    rw [C.on_circle] at h
    exact (lt_irrefl _ h)
  · simp only [hc, ↓reduceIte] at hmem
    have h := C.chord_inside e hmem
    rw [C.on_circle] at h
    exact (lt_irrefl _ h)

def q143 {n : ℕ} (C : CircleConfiguration n) :
    ContinuousDrawing (completeGraph n) where
  vertex := C.point
  vertex_injective := C.injective
  edge := q140 C
  edge_injective := q141 C
  interior_avoids_vertices := q142 C

theorem q144 {n : ℕ} (C : CircleConfiguration n) (e : CompleteEdge n) :
    edgeInterior (q143 C) e =
      if q0 n (e.val.1.val + e.val.2.val) then q116 C.point e
      else q57 '' q116 C.point e :=
  q121 C e

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

theorem CircleConfiguration.chord_proper {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) {x : Plane}
    (hx : x ∈ q116 C.point e) (hy : x ∈ q116 C.point f) :
    ProperCrossing (q116 C.point e) (q116 C.point f) x := by
  have hp : x ∈ q116 C.point e ∩ q116 C.point f := ⟨hx, hy⟩
  rw [q129 C e f hef] at hp
  split_ifs at hp with halt
  · have hcross : Zarankiewicz.q60 (C.point e.val.1) (C.point e.val.2)
        (C.point f.val.1) (C.point f.val.2) := by
      rcases halt with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact C.alternating_cross h₁ h₂ h₃
      · exact (Zarankiewicz.q65 _ _ _ _).mp (C.alternating_cross h₁ h₂ h₃)
    exact ⟨Zarankiewicz.q109 _ _ _ _ x hcross.1 hx hy⟩
  · exact hp.elim

theorem CircleConfiguration.chord_inter_finite {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) :
    (q116 C.point e ∩ q116 C.point f).Finite := by
  rw [q129 C e f hef]
  split_ifs <;> simp

theorem CircleConfiguration.chord_inverted_disjoint {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) :
    Disjoint (q116 C.point e) (q57 '' q116 C.point f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact lt_asymm (C.chord_inside e hx) (C.inverted_chord_outside f hy)

theorem q145 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) {x : Plane}
    (hx : x ∈ edgeInterior (q143 C) e)
    (hy : x ∈ edgeInterior (q143 C) f) :
    q0 n (e.val.1.val + e.val.2.val) =
      q0 n (f.val.1.val + f.val.2.val) := by
  rw [q144] at hx hy
  cases he : q0 n (e.val.1.val + e.val.2.val) <;>
    cases hf : q0 n (f.val.1.val + f.val.2.val) <;>
    simp only [he, hf, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
  · exact (lt_asymm (C.inverted_chord_outside e hx) (C.chord_inside f hy)).elim
  · exact (lt_asymm (C.chord_inside e hx) (C.inverted_chord_outside f hy)).elim

theorem q146 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) :
    (edgeInterior (q143 C) e ∩ edgeInterior (q143 C) f).Finite := by
  rw [q144, q144]
  cases he : q0 n (e.val.1.val + e.val.2.val) <;>
    cases hf : q0 n (f.val.1.val + f.val.2.val) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← Set.image_inter q86.injective]
    exact (C.chord_inter_finite e f hef).image _
  · rw [(C.chord_inverted_disjoint f e).symm.inter_eq]
    exact Set.finite_empty
  · rw [(C.chord_inverted_disjoint e f).inter_eq]
    exact Set.finite_empty
  · exact C.chord_inter_finite e f hef

theorem q147 {n : ℕ} (C : CircleConfiguration n) :
    (crossingPoints (q143 C)).Finite := by
  have heq : crossingPoints (q143 C) =
      ⋃ e : CompleteEdge n, ⋃ f : CompleteEdge n,
        if e = f then ∅ else edgeInterior (q143 C) e ∩
          edgeInterior (q143 C) f := by
    ext x
    simp only [crossingPoints, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨e, f, hef, hx, hy⟩
      exact ⟨e, f, by rw [if_neg hef]; exact ⟨hx, hy⟩⟩
    · rintro ⟨e, f, hx⟩
      split_ifs at hx with hef
      · exact hx.elim
      · exact ⟨e, f, hef, hx.1, hx.2⟩
  rw [heq]
  apply Set.finite_iUnion
  intro e
  apply Set.finite_iUnion
  intro f
  split_ifs with hef
  · exact Set.finite_empty
  · exact q146 C e f hef

theorem q148 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) (x : Plane)
    (hx : x ∈ edgeInterior (q143 C) e)
    (hy : x ∈ edgeInterior (q143 C) f) :
    ProperCrossing (edgeInterior (q143 C) e)
      (edgeInterior (q143 C) f) x := by
  have hc := q145 C e f hx hy
  simp only [q144] at hx hy ⊢
  rw [hc] at hx ⊢
  cases hf : q0 n (f.val.1.val + f.val.2.val) <;>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, he⟩ := hy
    have hba : b = a := q86.injective he
    subst b
    exact ProperCrossing.inverted (C.chord_proper e f hef ha hb) (C.chord_mem_ne_zero e ha)
  · exact C.chord_proper e f hef hx hy

theorem q149 {n : ℕ} (C : CircleConfiguration n)
    (e f g : CompleteEdge n) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    edgeInterior (q143 C) e ∩ edgeInterior (q143 C) f ∩
      edgeInterior (q143 C) g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hcf := q145 C e f hx.1.1 hx.1.2
  have hcg := q145 C e g hx.1.1 hx.2
  simp only [q144, ← hcf, ← hcg] at hx
  cases he : q0 n (e.val.1.val + e.val.2.val) <;>
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hx
  · have hm : x ∈ q57 ''
        (q116 C.point e ∩ q116 C.point f ∩ q116 C.point g) := by
      rw [Set.image_inter q86.injective,
        Set.image_inter q86.injective]
      exact hx
    rw [C.no_triple_chords e f g hef heg hfg, Set.image_empty] at hm
    exact hm.elim
  · rw [C.no_triple_chords e f g hef heg hfg] at hx
    exact hx.elim

def q150 {n : ℕ} (C : CircleConfiguration n) :
    AdmissibleDrawing (completeGraph n) where
  toContinuousDrawing := q143 C
  crossings_finite := q147 C
  crossings_proper := q148 C
  no_triples := q149 C

theorem q151 {n : ℕ} (C : CircleConfiguration n) :
    ∃ D : AdmissibleDrawing (completeGraph n), TwoPageDrawing C D :=
  ⟨q150 C, rfl, fun _ _ => rfl⟩

end Paper170

end

end

end OAI

-- OAI.Combinatorics.Crossing.AffineSubdivisionRefinement
namespace OAI

noncomputable section

end

end OAI

-- OAI.Combinatorics.Crossing.GenericPolynomialBox
namespace OAI

noncomputable section

namespace Zarankiewicz

open scoped BigOperators

theorem q152 {σ κ : Type*} [Fintype κ]
    (P : κ → MvPolynomial σ ℝ) (hP : ∀ k, P k ≠ 0)
    (lo hi : σ → ℝ) (hinterval : ∀ i, lo i < hi i) :
    ∃ x : σ → ℝ, (∀ i, x i ∈ Set.Ioo (lo i) (hi i)) ∧ ∀ k, MvPolynomial.eval x (P k) ≠ 0 := by
  classical
  let Q := ∏ k, P k
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hP k)
  have hex : ∃ x : σ → ℝ, (∀ i, x i ∈ Set.Ioo (lo i) (hi i)) ∧ MvPolynomial.eval x Q ≠ 0 := by
    by_contra hh
    apply hQ
    apply MvPolynomial.funext_set (fun i => Set.Ioo (lo i) (hi i)) (fun i => Set.Ioo_infinite (hinterval i))
    intro x hx
    rw [map_zero]
    by_contra hz
    exact hh ⟨x,fun i => hx i (Set.mem_univ i),hz⟩
  obtain ⟨x,hx,hval⟩ := hex
  refine ⟨x,hx,?_⟩
  have he : (∏ k, MvPolynomial.eval x (P k)) ≠ 0 := by simpa only [Q,map_prod] using hval
  exact fun k => (Finset.prod_ne_zero_iff.mp he) k (Finset.mem_univ k)

end Zarankiewicz

end

end OAI

-- OAI.Combinatorics.CompleteCrossing.CirclePlacement
namespace OAI

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

def q153 {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (c + d) * e * f - c * d * (e + f) - (a + b) * (e * f - c * d) +
    a * b * (e + f - c - d)

def q154 (a b : ℝ) (z : Plane) : ℝ :=
  (1 - a * b) * z.1 + (a + b) * z.2 - (1 + a * b)

theorem q155 (a b : ℝ) : q154 a b (Zarankiewicz.q88 a) = 0 := by
  have ha := ne_of_gt (Zarankiewicz.q89 a)
  unfold q154 Zarankiewicz.q88
  field_simp
  ring

theorem q156 (a b t : ℝ) :
    q154 a b (q56 (Zarankiewicz.q88 a) (Zarankiewicz.q88 b) t) = 0 := by
  have ha := q155 a b
  have hb := q155 b a
  unfold q154 at *
  change (1 - a * b) * ((1 - t) * (Zarankiewicz.q88 a).1 + t * (Zarankiewicz.q88 b).1) +
    (a + b) * ((1 - t) * (Zarankiewicz.q88 a).2 + t * (Zarankiewicz.q88 b).2) -
      (1 + a * b) = 0
  linear_combination (1 - t) * ha + t * hb

theorem q157 (a b c d e f : ℝ) (z : Plane)
    (h₁ : q154 a b z = 0) (h₂ : q154 c d z = 0) (h₃ : q154 e f z = 0) :
    q153 a b c d e f = 0 := by
  have he : 2 * q153 a b c d e f = 0 := by
    unfold q153 q154 at *
    linear_combination
      -((1 - c * d) * (e + f) - (1 - e * f) * (c + d)) * h₁ -
      ((1 - e * f) * (a + b) - (1 - a * b) * (e + f)) * h₂ -
      ((1 - a * b) * (c + d) - (1 - c * d) * (a + b)) * h₃
  linarith

def q158 {n : ℕ} (v : Fin 6 → Fin n) : MvPolynomial (Fin n) ℝ :=
  q153 (MvPolynomial.X (v 0)) (MvPolynomial.X (v 1))
    (MvPolynomial.X (v 2)) (MvPolynomial.X (v 3))
    (MvPolynomial.X (v 4)) (MvPolynomial.X (v 5))

theorem q159 {n : ℕ} (v : Fin 6 → Fin n) (t : Fin n → ℝ) :
    MvPolynomial.eval t (q158 v) =
      q153 (t (v 0)) (t (v 1)) (t (v 2)) (t (v 3)) (t (v 4)) (t (v 5)) := by
  simp [q158, q153]

theorem q160 {n : ℕ} (v : Fin 6 → Fin n)
    (hv : Function.Injective v) : q158 v ≠ 0 := by
  let t : Fin n → ℝ := fun i => if i = v 2 ∨ i = v 4 ∨ i = v 5 then 1 else 0
  have he : MvPolynomial.eval t (q158 v) = 1 := by
    rw [q159]
    simp only [t, hv.eq_iff]
    norm_num [q153, Fin.ext_iff]
  intro hz
  rw [hz, map_zero] at he
  exact zero_ne_one he

theorem q161 (n : ℕ) : Nonempty (CircleConfiguration n) := by
  let I := {v : Fin 6 → Fin n // Function.Injective v}
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨t, ht, havoid⟩ := Zarankiewicz.q152
    (fun v : I => q158 v.val)
    (fun v => q160 v.val v.property)
    (fun i : Fin n => 2 * (i.val : ℝ) + 1) (fun i : Fin n => 2 * (i.val : ℝ) + 2)
    (by intro i; linarith)
  have htmono : StrictMono t := by
    intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    linarith [(ht i).2, (ht j).1]
  have htpos (i : Fin n) : 0 < t i := by
    have hnonneg : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    linarith [(ht i).1]
  let p := Zarankiewicz.q88 ∘ t
  have hp : Function.Injective p := Zarankiewicz.q92.comp htmono.injective
  have hcircle (i : Fin n) : q54 (p i) = 1 := Zarankiewicz.q90 (t i)
  refine ⟨{
    point := p
    injective := hp
    on_circle := hcircle
    cyclic_order := ?_
    no_antipodal := ?_
    no_triple_chords := ?_ }⟩
  · intro i j k hij hjk
    exact Zarankiewicz.q94 (t i) (t j) (t k) (htmono hij) (htmono hjk)
  · intro i j _ he
    have hi : 0 < (p i).2 := div_pos (by linarith [htpos i]) (Zarankiewicz.q89 _)
    have hj : 0 < (p j).2 := div_pos (by linarith [htpos j]) (Zarankiewicz.q89 _)
    have hz := congrArg Prod.snd he
    change (p i).2 + (p j).2 = 0 at hz
    linarith
  · intro e f g hef heg hfg
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hEF := q126 p hp hcircle e f hef z hz.1.1 hz.1.2
    have hEG := q126 p hp hcircle e g heg z hz.1.1 hz.2
    have hFG := q126 p hp hcircle f g hfg z hz.1.2 hz.2
    let v : Fin 6 → Fin n := ![e.val.1, e.val.2, f.val.1, f.val.2, g.val.1, g.val.2]
    have hv : Function.Injective v := by
      intro i j heq
      have he' := e.property
      have hf' := f.property
      have hg' := g.property
      fin_cases i <;> fin_cases j <;> norm_num [v, Fin.ext_iff] at heq ⊢ <;> omega
    have hne := havoid (⟨v, hv⟩ : I)
    rw [q159] at hne
    have hline (a : CompleteEdge n) (ha : z ∈ q116 p a) :
        q154 (t a.val.1) (t a.val.2) z = 0 := by
      obtain ⟨u, _, rfl⟩ := ha
      exact q156 _ _ u
    apply hne
    exact q157 _ _ _ _ _ _ z
      (hline e hz.1.1) (hline f hz.1.2) (hline g hz.2)

end Paper170

end

end

end OAI

-- OAI.Combinatorics.CompleteCrossing.TwoPage
namespace OAI

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

lemma q162 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D)
    (e f : CompleteEdge n) (x : Plane)
    (he : x ∈ edgeInterior D.toContinuousDrawing e)
    (hf : x ∈ edgeInterior D.toContinuousDrawing f) :
    q0 n (e.val.1.val + e.val.2.val) = q0 n (f.val.1.val + f.val.2.val) ∧
      ∃ y, y ∈ q116 C.point e ∩ q116 C.point f ∧
        x = if q0 n (e.val.1.val + e.val.2.val) then y else q57 y := by
  rw [q122 C D hD e] at he
  rw [q122 C D hD f] at hf
  cases hec : q0 n (e.val.1.val + e.val.2.val) <;>
    cases hfc : q0 n (f.val.1.val + f.val.2.val)
  · simp only [hec, Bool.false_eq_true, ↓reduceIte] at he
    simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨y, hy, rfl⟩ := he
    obtain ⟨z, hz, hzy⟩ := hf
    have hzy' : z = y := q86.injective hzy
    subst z
    exact ⟨rfl, y, ⟨hy, hz⟩, rfl⟩
  · simp only [hec, Bool.false_eq_true, ↓reduceIte] at he
    simp only [hfc, ↓reduceIte] at hf
    have h1 := C.inverted_chord_outside e he
    have h2 := C.chord_inside f hf
    linarith
  · simp only [hec, ↓reduceIte] at he
    simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hf
    have h1 := C.chord_inside e he
    have h2 := C.inverted_chord_outside f hf
    linarith
  · simp only [hec, ↓reduceIte] at he
    simp only [hfc, ↓reduceIte] at hf
    exact ⟨rfl, x, ⟨he, hf⟩, rfl⟩

lemma q163 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n) (hef : e ≠ f) (y : Plane)
    (hy : y ∈ q116 C.point e ∩ q116 C.point f) :
    ((e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2) ∨
      (f.val.1 < e.val.1 ∧ e.val.1 < f.val.2 ∧ f.val.2 < e.val.2)) ∧
      y = q118 (C.point e.val.1) (C.point e.val.2)
        (C.point f.val.1) (C.point f.val.2) := by
  rw [q129 C e f hef] at hy
  split_ifs at hy with h
  · exact ⟨h, hy⟩
  · exact hy.elim

lemma q164 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D)
    (e f : CompleteEdge n) (hef : e ≠ f) (x : Plane)
    (he : x ∈ edgeInterior D.toContinuousDrawing e)
    (hf : x ∈ edgeInterior D.toContinuousDrawing f) :
    q0 n (e.val.1.val + e.val.2.val) = q0 n (f.val.1.val + f.val.2.val) ∧
    ((e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2) ∨
      (f.val.1 < e.val.1 ∧ e.val.1 < f.val.2 ∧ f.val.2 < e.val.2)) ∧
    x = if q0 n (e.val.1.val + e.val.2.val) then
      q118 (C.point e.val.1) (C.point e.val.2) (C.point f.val.1) (C.point f.val.2)
      else q57 (q118 (C.point e.val.1) (C.point e.val.2)
        (C.point f.val.1) (C.point f.val.2)) := by
  obtain ⟨hc, y, hy, hx⟩ := q162 C D hD e f x he hf
  obtain ⟨ho, rfl⟩ := q163 C e f hef y hy
  exact ⟨hc, ho, hx⟩

lemma q165 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D)
    (e : CompleteEdge n) (y : Plane) (hy : y ∈ q116 C.point e) :
    (if q0 n (e.val.1.val + e.val.2.val) then y else q57 y) ∈
      edgeInterior D.toContinuousDrawing e := by
  rw [q122 C D hD]
  cases h : q0 n (e.val.1.val + e.val.2.val)
  · exact ⟨y, hy, rfl⟩
  · exact hy

lemma q166 {n : ℕ} (C : CircleConfiguration n)
    (e f : CompleteEdge n)
    (ho : e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2) :
    q118 (C.point e.val.1) (C.point e.val.2)
      (C.point f.val.1) (C.point f.val.2) ∈ q116 C.point e ∩ q116 C.point f := by
  have hef : e ≠ f := by intro h; subst f; exact (lt_irrefl _ ho.1)
  rw [q129 C e f hef, if_pos (Or.inl ho)]
  exact Set.mem_singleton _

end Paper170

end

end

section

noncomputable section

open Set

open scoped Classical

namespace Paper170

def q167 {n : ℕ} (v : Fin 4 → Fin n) (hv : StrictMono v) : CompleteEdge n :=
  ⟨(v 0, v 2), hv (by decide)⟩

def q168 {n : ℕ} (v : Fin 4 → Fin n) (hv : StrictMono v) : CompleteEdge n :=
  ⟨(v 1, v 3), hv (by decide)⟩

lemma q169 {n : ℕ} (v : Fin 4 → Fin n) (hv : StrictMono v) :
    q167 v hv ≠ q168 v hv := by
  intro h
  exact (ne_of_lt (hv (by decide : (0 : Fin 4) < 1)))
    (congrArg (fun e => e.val.1) h)

lemma q170 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D)
    (v : Fin 4 → Fin n) (hv : v ∈ q1 n) :
    let hm := (Finset.mem_filter.mp hv).2.1
    q119 C v ∈ edgeInterior D.toContinuousDrawing (q167 v hm) ∧
      q119 C v ∈ edgeInterior D.toContinuousDrawing (q168 v hm) := by
  let hm := (Finset.mem_filter.mp hv).2.1
  have hc := (Finset.mem_filter.mp hv).2.2
  have hy := q166 C (q167 v hm) (q168 v hm)
    ⟨hm (by decide : (0 : Fin 4) < 1), hm (by decide : (1 : Fin 4) < 2),
      hm (by decide : (2 : Fin 4) < 3)⟩
  constructor
  · exact q165 C D hD (q167 v hm) _ hy.1
  · have h := q165 C D hD (q168 v hm) _ hy.2
    change (if q0 n ((v 1).val + (v 3).val) then _ else _) ∈ _ at h
    rw [← hc] at h
    exact h

lemma q171 {n : ℕ} (C : CircleConfiguration n) (e f : CompleteEdge n)
    (ho : e.val.1 < f.val.1 ∧ f.val.1 < e.val.2 ∧ e.val.2 < f.val.2)
    (hc : q0 n (e.val.1.val + e.val.2.val) = q0 n (f.val.1.val + f.val.2.val)) :
    ∃ v ∈ q1 n, q119 C v =
      if q0 n (e.val.1.val + e.val.2.val) then
        q118 (C.point e.val.1) (C.point e.val.2) (C.point f.val.1) (C.point f.val.2)
      else q57 (q118 (C.point e.val.1) (C.point e.val.2)
        (C.point f.val.1) (C.point f.val.2)) := by
  let v : Fin 4 → Fin n := ![e.val.1, f.val.1, e.val.2, f.val.2]
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact ho.1
    · exact ho.2.1
    · exact ho.2.2
  · exact hc

lemma q172 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D) :
    SurjOn (q119 C) (q1 n : Set (Fin 4 → Fin n))
      (crossingPoints D.toContinuousDrawing) := by
  rintro x ⟨e, f, hef, he, hf⟩
  obtain ⟨hc, ho, hx⟩ := q164 C D hD e f hef x he hf
  rcases ho with ho | ho
  · obtain ⟨v, hv, hp⟩ := q171 C e f ho hc
    exact ⟨v, hv, hp.trans hx.symm⟩
  · obtain ⟨_, _, hx'⟩ := q164 C D hD f e hef.symm x hf he
    obtain ⟨v, hv, hp⟩ := q171 C f e ho hc.symm
    exact ⟨v, hv, hp.trans hx'.symm⟩

lemma q173 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D) :
    InjOn (q119 C) (q1 n : Set (Fin 4 → Fin n)) := by
  intro v hv w hw hpoint
  let hv' := (Finset.mem_filter.mp hv).2.1
  let hw' := (Finset.mem_filter.mp hw).2.1
  have hpv := q170 C D hD v hv
  have hpw := q170 C D hD w hw
  rw [← hpoint] at hpw
  have hinc := Paper170Geometry.q58 D (q119 C v)
    (q167 v hv') (q168 v hv') (q169 v hv') hpv.1 hpv.2
  have he := (hinc (q167 w hw')).mp hpw.1
  have hf := (hinc (q168 w hw')).mp hpw.2
  rcases he with he | he <;> rcases hf with hf | hf
  · exact (q169 w hw' (he.trans hf.symm)).elim
  · have h0 := congrArg (fun e => e.val.1) he
    have h2 := congrArg (fun e => e.val.2) he
    have h1 := congrArg (fun e => e.val.1) hf
    have h3 := congrArg (fun e => e.val.2) hf
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  · have h0 : w 0 = v 1 := congrArg (fun e => e.val.1) he
    have h1 : w 1 = v 0 := congrArg (fun e => e.val.1) hf
    have hlt := hw' (by decide : (0 : Fin 4) < 1)
    rw [h0, h1] at hlt
    exact (lt_asymm (hv' (by decide : (0 : Fin 4) < 1)) hlt).elim
  · exact (q169 w hw' (he.trans hf.symm)).elim

theorem q174 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D) :
    BijOn (q119 C) (q1 n : Set (Fin 4 → Fin n))
      (crossingPoints D.toContinuousDrawing) := by
  refine ⟨?_, q173 C D hD, q172 C D hD⟩
  intro v hv
  have hp := q170 C D hD v hv
  exact ⟨_, _, q169 _ _, hp.1, hp.2⟩

end Paper170

end

end

section

noncomputable section

namespace Paper170

theorem q175 {n : ℕ} (C : CircleConfiguration n)
    (D : AdmissibleDrawing (completeGraph n)) (hD : TwoPageDrawing C D) :
    crossingCount D = (q1 n).card := by
  have h := (q174 C D hD).ncard_eq
  simpa [crossingCount, Set.ncard_eq_toFinset_card _ D.crossings_finite] using h.symm

end Paper170

end

end

section

noncomputable section

namespace Paper170

theorem q176 (n : ℕ) :
    ∃ D : AdmissibleDrawing (completeGraph n), crossingCount D = (q1 n).card := by
  obtain ⟨C⟩ := q161 n
  obtain ⟨D, hD⟩ := q151 C
  exact ⟨D, q175 C D hD⟩

end Paper170

end

end

end OAI

open OAI.Paper170
theorem OMA.solution : OMA.R_arxiv_2009_03418_R1.H1 := by
  intro n hn
  obtain ⟨D, hD⟩ := q176 n
  exact ⟨D, hD.trans (q51 hn)⟩
