import OMAReductions.R_mse_511808_R1
import Mathlib

/-!
A lower Brun sieve with two successive square-root intervals at each truncation order.
On the logarithmic scale the intervals have endpoints T, T/2, T/4, and so on.
In pair k the upper weight truncates both intervals at degree 2k + 2.
The lower weight also allows one interval to exceed its truncation by one.
The q7 Mertens estimate for the von Mangoldt function bounds the cost of these
extra terms, and the sum of the logarithmic cutoffs bounds the moduli in their support.
-/

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section

private def q0 (g : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (-1) ^ t.card * ∏ p ∈ t, g p

private def q1 (s : Finset ℕ) (u : Finset ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, u t * q0 g t

private def q2 (s : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ s, (1 - g p)

private def q3 (s : Finset ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  q1 s (fun t => if t.card ≤ n then 1 else 0) g

private lemma q4 (s : Finset ℕ) (g : ℕ → ℝ) : q3 s g 0 = 1 := by
  simp [q3, q1, q0]

private lemma q5 {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (n : ℕ) :
    q3 (insert a s) g (n + 1) = q3 s g (n + 1) - g a * q3 s g n := by
  unfold q3 q1
  rw [sum_powerset_insert ha, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  simp only [q0, card_insert_of_notMem hat, Nat.add_le_add_iff_right,
    prod_insert hat, pow_succ]
  ring

private lemma q6 (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (q3 s g n - q2 s g) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [q3, q1, q0, q2]
  | @insert a s ha ih =>
    have hgs : ∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1 :=
      fun p hp => hg p (mem_insert_of_mem hp)
    obtain ⟨hga, hga'⟩ := hg a (mem_insert_self _ _)
    cases n with
    | zero =>
      rw [q4, pow_zero, one_mul, sub_nonneg]
      apply prod_le_one
      · exact fun p hp => sub_nonneg.mpr (hg p hp).2
      · exact fun p hp => sub_le_self _ (hg p hp).1
    | succ n =>
      rw [q5 ha, q2, prod_insert ha]
      have h := ih hgs (n + 1)
      have h' := mul_nonneg hga (ih hgs n)
      change 0 ≤ (-1 : ℝ) ^ (n + 1) *
        (q3 s g (n + 1) - g a * q3 s g n - (1 - g a) * q2 s g)
      rw [show (-1 : ℝ) ^ (n + 1) *
          (q3 s g (n + 1) - g a * q3 s g n - (1 - g a) * q2 s g) =
          (-1 : ℝ) ^ (n + 1) * (q3 s g (n + 1) - q2 s g) +
            g a * ((-1 : ℝ) ^ n * (q3 s g n - q2 s g)) by rw [pow_succ]; ring]
      exact add_nonneg h h'

private def q7 (s : Finset ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard n, ∏ p ∈ t, g p

private lemma q8 {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ)
    (n : ℕ) :
    q7 (insert a s) g (n + 1) = q7 s g (n + 1) + g a * q7 s g n := by
  unfold q7
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro t ht
    rw [prod_insert (fun h => ha ((mem_powersetCard.mp ht).1 h))]
  · intro a₁ h₁ a₂ h₂ he
    have hh₁ : a ∉ a₁ := fun h => ha ((mem_powersetCard.mp h₁).1 h)
    have hh₂ : a ∉ a₂ := fun h => ha ((mem_powersetCard.mp h₂).1 h)
    simpa [erase_insert hh₁, erase_insert hh₂] using congrArg (fun t => t.erase a) he
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

private lemma q9 (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p)
    (n : ℕ) :
    (n.factorial : ℝ) * q7 s g n ≤ (∑ p ∈ s, g p) ^ n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp [q7]
    | succ n =>
      have he : (∅ : Finset ℕ).powersetCard (n + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [q7, he]
  | @insert a s ha ih =>
    have hgs : ∀ p ∈ s, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga := hg a (mem_insert_self _ _)
    cases n with
    | zero => simp [q7]
    | succ n =>
      rw [q8 ha, sum_insert ha, add_comm (g a)]
      calc
        _ = ((n + 1).factorial : ℝ) * q7 s g (n + 1) +
            (g a * (n + 1)) * ((n.factorial : ℝ) * q7 s g n) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
        _ ≤ (∑ p ∈ s, g p) ^ (n + 1) +
            (g a * (n + 1)) * (∑ p ∈ s, g p) ^ n :=
              add_le_add (ih hgs _) (mul_le_mul_of_nonneg_left (ih hgs _) (by positivity))
        _ ≤ _ := by
          simpa [Nat.cast_add, Nat.cast_one, pow_succ', mul_assoc, mul_left_comm, mul_comm]
            using pow_add_mul_le_add_pow (sum_nonneg hgs)
              (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sum_nonneg hgs)) hga)
              (n + 1)

private lemma q10 (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    q1 s (fun t => if t.card = 2 * k + 1 then 1 else 0) g =
      -q7 s g (2 * k + 1) := by
  simp only [q1, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [← powersetCard_eq_filter, q7, ← sum_neg_distrib]
  apply sum_congr rfl
  intro t ht
  have hc := (mem_powersetCard.mp ht).2
  simp [q0, hc, pow_succ, pow_mul]

private lemma q11 (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    q3 s g (2 * k + 1) =
      q3 s g (2 * k) + q1 s (fun t => if t.card = 2 * k + 1 then 1 else 0) g := by
  unfold q3 q1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  by_cases h : t.card ≤ 2 * k
  · simp [h, show t.card ≤ 2 * k + 1 by omega, show t.card ≠ 2 * k + 1 by omega]
  · by_cases h' : t.card = 2 * k + 1
    · simp [h']
    · simp [h, h', show ¬ t.card ≤ 2 * k + 1 by omega]

private lemma q12 {s t : Finset ℕ} (h : Disjoint s t)
    (f : Finset ℕ → ℝ) :
    ∑ a ∈ (s ∪ t).powerset, f a = ∑ b ∈ s.powerset, ∑ c ∈ t.powerset, f (b ∪ c) := by
  rw [← sum_product s.powerset t.powerset (fun a => f (a.1 ∪ a.2))]
  have project (b c : Finset ℕ) (hb : b ⊆ s) (hc : c ⊆ t) :
      (b ∪ c) ∩ s = b ∧ (b ∪ c) ∩ t = c := by
    rw [disjoint_left] at h
    constructor <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun ⟨hu, hs⟩ => hu.resolve_right (fun hc' => h hs (hc hc')),
        fun hx => ⟨Or.inl hx, hb hx⟩⟩
    · exact ⟨fun ⟨hu, ht⟩ => hu.resolve_left (fun hb' => h (hb hb') ht),
        fun hx => ⟨Or.inr hx, hc hx⟩⟩
  symm
  refine sum_bij (fun a _ => a.1 ∪ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha₁) (mem_powerset.mp ha₂))
  · intro a ha b hb he
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    have pa := project _ _ (mem_powerset.mp ha₁) (mem_powerset.mp ha₂)
    have pb := project _ _ (mem_powerset.mp hb₁) (mem_powerset.mp hb₂)
    rw [he] at pa
    exact Prod.ext (pa.1.symm.trans pb.1) (pa.2.symm.trans pb.2)
  · intro a ha
    refine ⟨(a ∩ s, a ∩ t), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext x
    have hh := mem_powerset.mp ha
    simp only [mem_union, mem_inter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      exact (mem_union.mp (hh hx)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)

private def q13 (s t : Finset ℕ) (u v : Finset ℕ → ℝ) (a : Finset ℕ) : ℝ :=
  u (a ∩ s) * v (a ∩ t)

private lemma q14 {s t : Finset ℕ} (h : Disjoint s t)
    (u v : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    q1 (s ∪ t) (q13 s t u v) g = q1 s u g * q1 t v g := by
  unfold q1
  rw [q12 h, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have has := mem_powerset.mp ha
  have hbt := mem_powerset.mp hb
  have hab := h.mono has hbt
  have ea : (a ∪ b) ∩ s = a := by
    ext p
    have hd : p ∈ s → p ∉ t := fun hp => disjoint_left.mp h hp
    have hpa : p ∈ a → p ∈ s := fun hp => has hp
    have hpb : p ∈ b → p ∈ t := fun hp => hbt hp
    simp only [mem_inter, mem_union]
    tauto
  have eb : (a ∪ b) ∩ t = b := by
    ext p
    have hd : p ∈ s → p ∉ t := fun hp => disjoint_left.mp h hp
    have hpa : p ∈ a → p ∈ s := fun hp => has hp
    have hpb : p ∈ b → p ∈ t := fun hp => hbt hp
    simp only [mem_inter, mem_union]
    tauto
  rw [q13, ea, eb, q0, card_union_of_disjoint hab, pow_add, prod_union hab]
  unfold q0
  ring

private lemma q15 (s : Finset ℕ) (u v : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    q1 s (fun a => u a + v a) g = q1 s u g + q1 s v g := by
  simp only [q1, add_mul, sum_add_distrib]

private lemma q16 {s t : Finset ℕ} (h : Disjoint s t) :
    ∑ p ∈ s ∪ t, log (p : ℝ) = (∑ p ∈ s, log (p : ℝ)) + ∑ p ∈ t, log (p : ℝ) :=
  sum_union h

private def q17 (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private lemma q18 {p : ℕ} (hp : 2 < p) : q17 p ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨div_nonneg zero_le_one hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

/-- The two weights select disjoint families of subsets carrying the usual
inclusion–exclusion sign. Their logarithmic size bounds are `B` and `B + H`. -/
private structure Sieve (s : Finset ℕ) (B H loss : ℝ) where
  upper : Finset ℕ → ℝ
  extra : Finset ℕ → ℝ
  coefficients : ∀ t ⊆ s, (upper t = 0 ∧ extra t = 0) ∨
    (upper t = 1 ∧ extra t = 0) ∨ (upper t = 0 ∧ extra t = 1)
  upper_level : ∀ t ⊆ s, upper t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B
  extra_level : ∀ t ⊆ s, extra t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B + H
  bounds : ∀ g : ℕ → ℝ, (∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) →
    q1 s upper g + q1 s extra g ≤ q2 s g ∧ q2 s g ≤ q1 s upper g
  main_loss : -(q1 s extra q17) ≤ loss * q1 s upper q17

private def Sieve.weaken {s : Finset ℕ} {B H loss B' loss' : ℝ}
    (w : Sieve s B H loss) (hB : B ≤ B') (hl : loss ≤ loss')
    (hs : ∀ p ∈ s, 2 < p) : Sieve s B' H loss' where
  upper := w.upper
  extra := w.extra
  coefficients := w.coefficients
  upper_level t ht hu := (w.upper_level t ht hu).trans hB
  extra_level t ht he := (w.extra_level t ht he).trans (add_le_add_left hB H)
  bounds := w.bounds
  main_loss := w.main_loss.trans (mul_le_mul_of_nonneg_right hl
    ((prod_nonneg fun p hp => sub_nonneg.mpr (q18 (hs p hp)).2).trans
      (w.bounds _ (fun p hp => q18 (hs p hp))).2))

private def Sieve.exact {s : Finset ℕ} {B H loss : ℝ}
    (hB : ∑ p ∈ s, log (p : ℝ) ≤ B) (hl : 0 ≤ loss)
    (hs : ∀ p ∈ s, 2 < p) : Sieve s B H loss where
  upper := fun _ => 1
  extra := fun _ => 0
  coefficients := by simp
  upper_level t ht _ :=
    (sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => log_natCast_nonneg p)).trans hB
  extra_level := by simp
  bounds := by
    intro g _
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) g s
    simp [q2, q1, q0, h]
  main_loss := by
    simp only [q1, zero_mul, sum_const_zero, neg_zero, one_mul]
    have h : ∑ t ∈ s.powerset, q0 q17 t = q2 s q17 := by
      simpa [q2, q0] using (Finset.prod_sub (fun _ => (1 : ℝ)) q17 s).symm
    rw [h]
    exact mul_nonneg hl (prod_nonneg fun p hp => sub_nonneg.mpr (q18 (hs p hp)).2)

private def Sieve.combine {s t : Finset ℕ} {B C H r r' : ℝ}
    (h : Disjoint s t) (u : Sieve s B H r) (v : Sieve t C H r')
    (hs : ∀ p ∈ s, 2 < p) (ht : ∀ p ∈ t, 2 < p) :
    Sieve (s ∪ t) (B + C) H (r + r') where
  upper := q13 s t u.upper v.upper
  extra := fun a => q13 s t u.extra v.upper a + q13 s t u.upper v.extra a
  coefficients a _ := by
    rcases u.coefficients (a ∩ s) inter_subset_right with h₁ | h₁ | h₁ <;>
      rcases v.coefficients (a ∩ t) inter_subset_right with h₂ | h₂ | h₂ <;>
      simp [q13, h₁.1, h₁.2, h₂.1, h₂.2]
  upper_level a ha hu := by
    have eq : a = (a ∩ s) ∪ (a ∩ t) := by
      ext p
      simp only [mem_union, mem_inter]
      have hp := fun (hp : p ∈ a) => mem_union.mp (ha hp)
      tauto
    have hd := h.mono (inter_subset_right (s₁ := a)) (inter_subset_right (s₁ := a))
    have hu₁ := u.upper_level _ inter_subset_right (left_ne_zero_of_mul (by exact hu))
    have hu₂ := v.upper_level _ inter_subset_right (right_ne_zero_of_mul (by exact hu))
    rw [show (∑ p ∈ a, log (p : ℝ)) = _ from congrArg
      (fun z : Finset ℕ => ∑ p ∈ z, log (p : ℝ)) eq, q16 hd]
    exact add_le_add hu₁ hu₂
  extra_level a ha he := by
    have eq : a = (a ∩ s) ∪ (a ∩ t) := by
      ext p
      simp only [mem_union, mem_inter]
      have hp := fun (hp : p ∈ a) => mem_union.mp (ha hp)
      tauto
    have hd := h.mono (inter_subset_right (s₁ := a)) (inter_subset_right (s₁ := a))
    rw [show (∑ p ∈ a, log (p : ℝ)) = _ from congrArg
      (fun z : Finset ℕ => ∑ p ∈ z, log (p : ℝ)) eq, q16 hd]
    by_cases h₁ : q13 s t u.extra v.upper a = 0
    · have h₂ : q13 s t u.upper v.extra a ≠ 0 := by simpa [h₁] using he
      have ha₁ := u.upper_level _ inter_subset_right (left_ne_zero_of_mul (by exact h₂))
      have ha₂ := v.extra_level _ inter_subset_right (right_ne_zero_of_mul (by exact h₂))
      linarith
    · have ha₁ := u.extra_level _ inter_subset_right (left_ne_zero_of_mul (by exact h₁))
      have ha₂ := v.upper_level _ inter_subset_right (right_ne_zero_of_mul (by exact h₁))
      linarith
  bounds g hg := by
    have hgs := fun p hp => hg p (mem_union_left _ hp)
    have hgt := fun p hp => hg p (mem_union_right _ hp)
    obtain ⟨hs₁, hs₂⟩ := u.bounds g hgs
    obtain ⟨ht₁, ht₂⟩ := v.bounds g hgt
    have ds : 0 ≤ q2 s g := prod_nonneg fun p hp => sub_nonneg.mpr (hgs p hp).2
    have dt : 0 ≤ q2 t g := prod_nonneg fun p hp => sub_nonneg.mpr (hgt p hp).2
    have hve : q1 t v.extra g ≤ 0 := by linarith
    rw [q14 h, q15, q14 h, q14 h]
    rw [show q2 (s ∪ t) g = q2 s g * q2 t g from prod_union h]
    constructor
    · calc
        _ = (q1 s u.upper g + q1 s u.extra g) * q1 t v.upper g +
              q1 s u.upper g * q1 t v.extra g := by ring
        _ ≤ q2 s g * q1 t v.upper g + q2 s g * q1 t v.extra g :=
          add_le_add (mul_le_mul_of_nonneg_right hs₁ (dt.trans ht₂))
            (mul_le_mul_of_nonpos_right hs₂ hve)
        _ = q2 s g * (q1 t v.upper g + q1 t v.extra g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ ds
    · exact mul_le_mul hs₂ ht₂ dt (ds.trans hs₂)
  main_loss := by
    rw [q15, q14 h, q14 h, q14 h]
    have hu : 0 ≤ q1 s u.upper q17 :=
      (prod_nonneg fun p hp => sub_nonneg.mpr (q18 (hs p hp)).2).trans
        (u.bounds _ (fun p hp => q18 (hs p hp))).2
    have hv : 0 ≤ q1 t v.upper q17 :=
      (prod_nonneg fun p hp => sub_nonneg.mpr (q18 (ht p hp)).2).trans
        (v.bounds _ (fun p hp => q18 (ht p hp))).2
    calc
      _ = -(q1 s u.extra q17) * q1 t v.upper q17 +
          q1 s u.upper q17 * -(q1 t v.extra q17) := by ring
      _ ≤ (r * q1 s u.upper q17) * q1 t v.upper q17 +
          q1 s u.upper q17 * (r' * q1 t v.upper q17) :=
        add_le_add (mul_le_mul_of_nonneg_right u.main_loss hv)
          (mul_le_mul_of_nonneg_left v.main_loss hu)
      _ = _ := by ring

private def q19 (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

private lemma q20 {p : ℕ} (hp : 2 < p) : q17 p ≤ q19 p := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma q21 {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p)
    (h : ∑ p ∈ s, q19 p ≤ 7 / 8) : 1 / 3 ≤ q2 s q17 := by
  have hp (p : ℕ) (hp : p ∈ s) : exp (-q19 p) ≤ 1 - q17 p := by
    have hr : (2 : ℝ) < p := by exact_mod_cast hs p hp
    have hpos : 0 < 1 - q17 p := by
      unfold q17
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    have hinv : 1 - (1 - q17 p)⁻¹ = -q19 p := by
      have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
      have he : 1 - q17 p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        unfold q17
        field_simp
        ring
      rw [he, inv_div]
      unfold q19
      field_simp
      ring
    rw [← log_le_log_iff (exp_pos _) hpos, log_exp, ← hinv]
    exact one_sub_inv_le_log_of_pos hpos
  have hexp : 1 / 3 ≤ exp (-(1 : ℝ)) := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith [exp_one_lt_d9]
  calc
    _ ≤ exp (-(1 : ℝ)) := hexp
    _ ≤ exp (-(∑ p ∈ s, q19 p)) := exp_le_exp.mpr (by linarith)
    _ = ∏ p ∈ s, exp (-q19 p) := by rw [← sum_neg_distrib, exp_sum]
    _ ≤ _ := prod_le_prod (fun p _ => (exp_pos _).le) hp

private lemma q22 (k : ℕ) :
    3 * ((7 / 8 : ℝ) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ))
      ≤ (7 / 20) * (1 / 8 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    let n := 2 * (k + 1) + 1
    have he : 2 * (k + 1 + 1) + 1 = n + 2 := by dsimp [n]; omega
    rw [he, pow_succ (1 / 8 : ℝ), pow_add, show n + 2 = (n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by dsimp [n]; omega)
    have hratio : (7 / 8 : ℝ) ^ 2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    change 3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ)) ≤ _ at ih
    calc
      _ = (3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ))) *
          ((7 / 8 : ℝ) ^ 2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1))) := by
            have h₀ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
            field_simp
      _ ≤ ((7 / 20 : ℝ) * (1 / 8 : ℝ) ^ k) * (1 / 8) :=
        mul_le_mul ih hratio (by positivity) (by positivity)
      _ = _ := by ring

private def Sieve.band {s : Finset ℕ} {T H : ℝ} (k : ℕ) (hT : 0 ≤ T) (hTH : T ≤ H)
    (hs : ∀ p ∈ s, 2 < p) (hlog : ∀ p ∈ s, log (p : ℝ) ≤ T)
    (hmass : ∑ p ∈ s, q19 p ≤ 7 / 8) :
    Sieve s (2 * ((k : ℝ) + 1) * T) H ((7 / 20) * (1 / 8 : ℝ) ^ k) where
  upper := fun t => if t.card ≤ 2 * (k + 1) then 1 else 0
  extra := fun t => if t.card = 2 * (k + 1) + 1 then 1 else 0
  coefficients t _ := by
    by_cases h : t.card ≤ 2 * (k + 1)
    · simp [h, show t.card ≠ 2 * (k + 1) + 1 by omega]
    · by_cases h' : t.card = 2 * (k + 1) + 1 <;> simp [h, h']
  upper_level t ht hu := by
    have hc : t.card ≤ 2 * (k + 1) := by by_contra h; simp [h] at hu
    calc
      _ ≤ ∑ _ ∈ t, T := sum_le_sum fun p hp => hlog p (ht hp)
      _ = (t.card : ℝ) * T := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hT
  extra_level t ht he := by
    have hc : t.card = 2 * (k + 1) + 1 := by by_contra h; simp [h] at he
    calc
      _ ≤ ∑ _ ∈ t, T := sum_le_sum fun p hp => hlog p (ht hp)
      _ = (t.card : ℝ) * T := by simp
      _ ≤ _ := by rw [hc]; push_cast; linarith
  bounds g hg := by
    change q3 s g (2 * (k + 1)) + _ ≤ _ ∧ _ ≤ q3 s g (2 * (k + 1))
    rw [← q11]
    have h₁ := q6 s g hg (2 * (k + 1) + 1)
    have h₂ := q6 s g hg (2 * (k + 1))
    simp [pow_succ, pow_mul] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  main_loss := by
    rw [q10, neg_neg]
    let n := 2 * (k + 1) + 1
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnon p (hp : p ∈ s) := (q18 (hs p hp)).1
    have hsm : ∑ p ∈ s, q17 p ≤ 7 / 8 :=
      (sum_le_sum fun p hp => q20 (hs p hp)).trans hmass
    have h₁ : q7 s q17 n ≤ (7 / 8 : ℝ) ^ n / (n.factorial : ℝ) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (q9 s q17 hnon n).trans
        (pow_le_pow_left₀ (sum_nonneg hnon) hsm _)
    have h₂ : (1 / 3 : ℝ) ≤ q3 s q17 (2 * (k + 1)) := by
      apply (q21 hs hmass).trans
      simpa [pow_mul, sub_nonneg] using
        (q6 s q17 (fun p hp => q18 (hs p hp)) (2 * (k + 1)))
    have h₃ := q22 k
    change q7 s q17 n ≤
      (7 / 20) * (1 / 8 : ℝ) ^ k * q3 s q17 (2 * (k + 1))
    calc
      _ ≤ (7 / 8 : ℝ) ^ n / (n.factorial : ℝ) := h₁
      _ ≤ ((7 / 20 : ℝ) * (1 / 8 : ℝ) ^ k) * (1 / 3) := by
        change 3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ)) ≤ _ at h₃
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

open scoped ArithmeticFunction.vonMangoldt

private lemma q23 (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

private lemma q24 (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [q23]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

private def q25 (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

private lemma q26 {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ q25 n ∧ q25 n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [q23]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * q25 n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [q25, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * q25 n := by
    rw [he, q24]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * q25 n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, q24, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith

private def q27 (T : ℝ) : Finset ℕ :=
  (Ioc 2 ⌊exp T⌋₊).filter Nat.Prime

private lemma q28 {p : ℕ} {T : ℝ} :
    p ∈ q27 T ↔ p.Prime ∧ 2 < p ∧ log (p : ℝ) ≤ T := by
  simp only [q27, mem_filter, mem_Ioc]
  constructor
  · intro ⟨⟨hp, hpl⟩, hpr⟩
    exact ⟨hpr, hp, (log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp hpl)⟩
  · intro ⟨hpr, hp, hpl⟩
    exact ⟨⟨hp, (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mp hpl)⟩, hpr⟩

private lemma q29 : Monotone q27 := fun _ _ h _ hp =>
  let ⟨h₁, h₂, h₃⟩ := q28.mp hp
  q28.mpr ⟨h₁, h₂, h₃.trans h⟩

private lemma q30 {T : ℝ} (hT : 0 ≤ T) :
    T - 2 ≤ q25 ⌊exp T⌋₊ ∧ q25 ⌊exp T⌋₊ ≤ T + 7 := by
  let n := ⌊exp T⌋₊
  have hn : 0 < n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp hT)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog₁ : log (n : ℝ) ≤ T :=
    (log_le_iff_le_exp hnp).2 (Nat.floor_le (exp_pos _).le)
  have hlog₂ : T ≤ log (n : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (exp T)
    change exp T < (n : ℝ) + 1 at h
    have h' : (n : ℝ) + 1 ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hh := log_le_log (exp_pos _) (h.le.trans h')
    rw [log_exp, log_mul (by norm_num) hnp.ne'] at hh
    linarith [log_two_lt_d9]
  obtain ⟨hl, hu⟩ := q26 hn
  exact ⟨by linarith, by linarith⟩

private lemma q31 {s : Finset ℕ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ A < log (p : ℝ) ∧ log (p : ℝ) ≤ B) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ B - A + 10 := by
  let lo := Ioc 0 ⌊exp A⌋₊
  let hi := Ioc 0 ⌊exp B⌋₊
  have hsub : lo ⊆ hi := Ioc_subset_Ioc_right (Nat.floor_mono (exp_le_exp.mpr hAB))
  have hs' : s ⊆ hi \ lo := by
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := hs p hp
    have hpr' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, ?_⟩, ?_⟩
    · exact (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp hpr').mp hhi)
    · intro hp'
      exact (not_le.mpr hlo) ((log_le_iff_le_exp hpr').mpr
        ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Ioc.mp hp').2))
  have h₁ : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ ∑ d ∈ hi \ lo, Λ d / (d : ℝ) := by
    have he : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) = ∑ p ∈ s, Λ p / (p : ℝ) := by
      exact sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have h₂ := sum_sdiff (f := fun d : ℕ => Λ d / (d : ℝ)) hsub
  change (∑ d ∈ hi \ lo, Λ d / (d : ℝ)) + q25 ⌊exp A⌋₊ = q25 ⌊exp B⌋₊ at h₂
  linarith [(q30 hA).1, (q30 (hA.trans hAB)).2]

private lemma q32 {s : Finset ℕ} {A B : ℝ} (hA : 5000 ≤ A) (hAB : A ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ A < log (p : ℝ) ∧ log (p : ℝ) ≤ B) :
    ∑ p ∈ s, q19 p ≤ (101 / 100) * (B - A + 10) / A := by
  have hAp : 0 < A := by linarith
  rw [le_div_iff₀ hAp, mul_comm, mul_sum]
  calc
    _ ≤ ∑ p ∈ s, (101 / 100 : ℝ) * (log (p : ℝ) / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr, hlo, _⟩ := hs p hp
      have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hlarge : (202 : ℝ) ≤ p := by linarith [log_le_sub_one_of_pos hpos]
      have hden : 0 < (p : ℝ) - 2 := by linarith
      have hh : q19 p ≤ (101 / 100 : ℝ) / p := by
        unfold q19
        rw [div_le_div_iff₀ hden hpos]
        linarith
      calc
        _ ≤ A * ((101 / 100 : ℝ) / p) := mul_le_mul_of_nonneg_left hh hAp.le
        _ ≤ log (p : ℝ) * ((101 / 100 : ℝ) / p) :=
          mul_le_mul_of_nonneg_right hlo.le (by positivity)
        _ = _ := by ring
    _ = (101 / 100 : ℝ) * (∑ p ∈ s, log (p : ℝ) / (p : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (q31 hAp.le hAB hs) (by positivity)

private def q33 (T : ℝ) : Finset ℕ :=
  q27 T \ q27 (T / 2)

private lemma q34 {T : ℝ} (hT : 10000 ≤ T) :
    ∑ p ∈ q33 T, q19 p ≤ 7 / 8 := by
  let s := q33 T
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ T / 2 < log (p : ℝ) ∧ log (p : ℝ) ≤ T := by
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, htwo, hlog⟩ := q28.mp hp₁
    exact ⟨hpr, lt_of_not_ge (fun h => hp₂ (q28.mpr ⟨hpr, htwo, h⟩)), hlog⟩
  let lo := s.filter (fun p : ℕ => log (p : ℝ) ≤ 3 * T / 4)
  let hi := s.filter (fun p : ℕ => ¬ log (p : ℝ) ≤ 3 * T / 4)
  have hlo : ∑ p ∈ lo, q19 p ≤ (101 / 100 : ℝ) * (3 * T / 4 - T / 2 + 10) / (T / 2) := by
    apply q32 (A := T / 2) (B := 3 * T / 4) (by linarith) (by linarith)
    intro p hp
    exact ⟨(hs p (mem_filter.mp hp).1).1, (hs p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  have hhi : ∑ p ∈ hi, q19 p ≤ (101 / 100 : ℝ) * (T - 3 * T / 4 + 10) / (3 * T / 4) := by
    apply q32 (A := 3 * T / 4) (B := T) (by linarith) (by linarith)
    intro p hp
    exact ⟨(hs p (mem_filter.mp hp).1).1, lt_of_not_ge (mem_filter.mp hp).2,
      (hs p (mem_filter.mp hp).1).2.2⟩
  have hlo' : (101 / 100 : ℝ) * (3 * T / 4 - T / 2 + 10) / (T / 2) ≤ 13 / 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hhi' : (101 / 100 : ℝ) * (T - 3 * T / 4 + 10) / (3 * T / 4) ≤ 7 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have he : (∑ p ∈ lo, q19 p) + (∑ p ∈ hi, q19 p) = ∑ p ∈ s, q19 p :=
    sum_filter_add_sum_filter_not s _ _
  change (∑ p ∈ s, q19 p) ≤ _
  linarith

private def q35 : ℝ := ∑ p ∈ q27 20000, log (p : ℝ)

private lemma q36 (T : ℝ) : ∀ p ∈ q27 T, 2 < p :=
  fun _ hp => (q28.mp hp).2.1

private def q37 {T H : ℝ} (k : ℕ) (hT : 10000 ≤ T) (hTH : T ≤ H) :
    Sieve (q33 T) (2 * ((k : ℝ) + 1) * T) H ((7 / 20) * (1 / 8 : ℝ) ^ k) :=
  Sieve.band k (by linarith) hTH
    (fun p hp => (q28.mp (mem_sdiff.mp hp).1).2.1)
    (fun p hp => (q28.mp (mem_sdiff.mp hp).1).2.2)
    (q34 hT)

private lemma q38 (T : ℝ) : Disjoint (q33 T) (q27 (T / 2)) :=
  disjoint_sdiff_self_left

private lemma q39 {T : ℝ} (hT : 0 ≤ T) :
    q33 T ∪ q27 (T / 2) = q27 T :=
  sdiff_union_of_subset (q29 (by linarith))

/-- The two upper cutoffs spend `3 * (k + 1) * T` in logarithmic size.
The remaining intervals start at `T / 4`, and the lowest primes are sifted exactly. -/
private lemma q40 (n k : ℕ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) (hn : T ≤ n) :
    Nonempty (Sieve (q27 T) ((4 * ((k : ℝ) + 1) + 3 / 2) * T + q35) H
      ((4 / 5) * (1 / 8 : ℝ) ^ k)) := by
  induction n generalizing k T with
  | zero =>
    have hsmall : T ≤ 20000 := by norm_num at hn; linarith
    have hB : ∑ p ∈ q27 T, log (p : ℝ) ≤ q35 :=
      sum_le_sum_of_subset_of_nonneg (q29 hsmall) fun p _ _ => log_natCast_nonneg p
    exact ⟨Sieve.exact (hB.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity) (q36 T)⟩
  | succ n ih =>
    by_cases hsmall : T ≤ 20000
    · have hB : ∑ p ∈ q27 T, log (p : ℝ) ≤ q35 :=
        sum_le_sum_of_subset_of_nonneg (q29 hsmall) fun p _ _ => log_natCast_nonneg p
      refine ⟨Sieve.exact (hB.trans ?_) (by positivity) (q36 T)⟩
      exact le_add_of_nonneg_left (by positivity)
    · push Not at hsmall
      have hquarter : T / 2 / 2 ≤ n := by
        push_cast at hn
        linarith
      obtain ⟨tail⟩ := ih (k + 1) (T := T / 2 / 2) (by linarith) (by linarith) hquarter
      let middle := q37 k (T := T / 2) (H := H) (by linarith) (by linarith)
      have w₁ := middle.combine (q38 (T / 2)) tail
        (fun p hp => q36 _ p (mem_sdiff.mp hp).1) (q36 _)
      rw [q39 (T := T / 2) (by linarith)] at w₁
      let top := q37 k (T := T) (H := H) (by linarith) hTH
      have w₂ := top.combine (q38 T) w₁
        (fun p hp => q36 _ p (mem_sdiff.mp hp).1) (q36 _)
      rw [q39 hT] at w₂
      refine ⟨w₂.weaken ?_ ?_ (q36 _)⟩
      · push_cast
        nlinarith
      · rw [pow_succ (1 / 8 : ℝ)]
        linarith

private def q41 {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (t : Finset ℕ) : ℝ := w.upper t + w.extra t

private lemma Sieve.coefficient_bound {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    {t : Finset ℕ} (ht : t ⊆ s) :
    |q41 w t * (-1 : ℝ) ^ t.card| ≤ 1 := by
  rcases w.coefficients t ht with h | h | h <;> simp [q41, h.1, h.2, abs_pow]

private lemma Sieve.coefficient_level {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (hH : 0 ≤ H) {t : Finset ℕ} (ht : t ⊆ s) (h : q41 w t ≠ 0) :
    ∑ p ∈ t, log (p : ℝ) ≤ B + H := by
  by_cases hu : w.upper t = 0
  · have he : w.extra t ≠ 0 := by simpa [q41, hu] using h
    exact w.extra_level t ht he
  · exact (w.upper_level t ht hu).trans (le_add_of_nonneg_right hH)

private lemma Sieve.main_lower {s : Finset ℕ} {B H : ℝ} (w : Sieve s B H (4 / 5))
    (hs : ∀ p ∈ s, 2 < p) :
    (1 / 5 : ℝ) * q2 s q17 ≤ q1 s (q41 w) q17 := by
  have h := (w.bounds _ (fun p hp => q18 (hs p hp))).2
  have hr := w.main_loss
  unfold q41
  rw [q15]
  linarith

private def q42 (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private lemma q43 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (q42 t).primeFactors = t :=
  Nat.primeFactors_prod ht

private lemma q44 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (q42 t) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (ht p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq

private lemma q45 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    Odd (q42 t) := by
  have hn := (q44 (fun p hp => (ht p hp).1)).ne_zero
  have he := q43 (fun p hp => (ht p hp).1)
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hd
  have hh : 2 ∈ (q42 t).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  rw [he] at hh
  exact (lt_irrefl 2) (ht 2 hh).2

private lemma q46 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    q42 t ∣ m ↔ ∀ p ∈ t, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q => q) hp).trans h
  · intro h
    have hh : t ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hh).trans (Nat.prod_primeFactors_dvd m)

private lemma q47 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, q17 p = 1 / ((q42 t).totient : ℝ) := by
  have hs := q44 ht
  have hφ : (q42 t).totient = ∏ p ∈ t, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, q43 ht]
  rw [hφ, Nat.cast_prod]
  calc
    _ = ∏ p ∈ t, 1 / (((p - 1 : ℕ) : ℝ)) := by
      exact prod_congr rfl fun p hp => by
        simp [q17, Nat.cast_sub (ht p hp).one_lt.le]
    _ = _ := by rw [prod_div_distrib]; simp

private lemma q48 {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    log (q42 t : ℝ) = ∑ p ∈ t, log (p : ℝ) := by
  unfold q42
  rw [Nat.cast_prod, log_prod]
  exact fun p hp => by exact_mod_cast (ht p hp).ne_zero

private def q49 (x d : ℕ) : ℝ :=
  (((range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)

private def q50 (x d : ℕ) : ℝ :=
  q49 x d - (x.primeCounting : ℝ) / (d.totient : ℝ)

private def q51 (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (fun d => Squarefree d ∧ Odd d ∧ d ^ 3 ≤ x)

private def q52 (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  x.primesLE.filter (fun p => ∀ q ∈ s, ¬q ∣ p + 2)

private def q53 (p q : ℕ) : ℝ := if q ∣ p + 2 then 1 else 0

private lemma q54 (p q : ℕ) : q53 p q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold q53
  split_ifs <;> norm_num

private lemma q55 {t : Finset ℕ} (ht : ∀ q ∈ t, q.Prime) (p : ℕ) :
    ∏ q ∈ t, q53 p q = if q42 t ∣ p + 2 then 1 else 0 := by
  have hnon : p + 2 ≠ 0 := by omega
  simp only [q46 ht hnon]
  split_ifs with h
  · exact prod_eq_one fun q hq => if_pos (h q hq)
  · push Not at h
    obtain ⟨q, hq, hn⟩ := h
    exact prod_eq_zero hq (if_neg hn)

private lemma q56 (s : Finset ℕ) (p : ℕ) :
    q2 s (q53 p) = if ∀ q ∈ s, ¬q ∣ p + 2 then 1 else 0 := by
  unfold q2
  split_ifs with h
  · exact prod_eq_one fun q hq => by simp [q53, h q hq]
  · push Not at h
    obtain ⟨q, hq, hd⟩ := h
    exact prod_eq_zero hq (by simp [q53, hd])

private lemma q57 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    (x : ℕ) (c : Finset ℕ → ℝ) :
    ∑ p ∈ x.primesLE, q1 s c (q53 p) =
      ∑ t ∈ s.powerset, (c t * (-1) ^ t.card) * q49 x (q42 t) := by
  unfold q1
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp only [q0, ← mul_assoc, ← mul_sum]
  congr 1
  simp_rw [q55 (fun q hq => hs q (mem_powerset.mp ht hq))]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, q49,
    Nat.primesLE_eq_filter_range, filter_filter]

private lemma q58 {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (hH : 0 ≤ H) {x : ℕ} (hx : 0 < x)
    (hlevel : 3 * (B + H) ≤ log (x : ℝ)) :
    -(∑ d ∈ q51 x, |q50 x d|) ≤
      ∑ t ∈ s.powerset, (q41 w t * (-1) ^ t.card) * q50 x (q42 t) := by
  classical
  let support := s.powerset.filter (fun t => q41 w t ≠ 0)
  have he : (∑ t ∈ s.powerset, (q41 w t * (-1) ^ t.card) * q50 x (q42 t)) =
      ∑ t ∈ support, (q41 w t * (-1) ^ t.card) * q50 x (q42 t) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    split_ifs with h <;> simp_all
  have hinj : Set.InjOn q42 (support : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_powerset.mp (mem_filter.mp (mem_coe.mp ha)).1
    have hb' := mem_powerset.mp (mem_filter.mp (mem_coe.mp hb)).1
    rw [← q43 (fun p hp => (hs p (ha' hp)).1),
      ← q43 (fun p hp => (hs p (hb' hp)).1), hab]
  have hsub : support.image q42 ⊆ q51 x := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have hts := mem_powerset.mp (mem_filter.mp ht).1
    have hp : ∀ p ∈ t, p.Prime ∧ 2 < p := fun p hp => hs p (hts hp)
    have hsq := q44 (fun p hp' => (hp p hp').1)
    have hmod : 0 < q42 t := Nat.pos_of_ne_zero hsq.ne_zero
    have hlog := w.coefficient_level hH hts (mem_filter.mp ht).2
    have hlog' : log ((q42 t ^ 3 : ℕ) : ℝ) ≤ log (x : ℝ) := by
      rw [Nat.cast_pow, log_pow, q48 (fun p hp' => (hp p hp').1)]
      norm_num
      linarith
    have hpow : q42 t ^ 3 ≤ x := by
      exact_mod_cast (log_le_log_iff (by positivity : 0 < ((q42 t ^ 3 : ℕ) : ℝ))
        (by exact_mod_cast hx : (0 : ℝ) < x)).mp hlog'
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hpow)),
        hsq, q45 hp, hpow⟩
  have hsum : ∑ t ∈ support, |q50 x (q42 t)| ≤ ∑ d ∈ q51 x, |q50 x d| := by
    rw [← sum_image (f := fun d => |q50 x d|) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  rw [he]
  refine (neg_le_neg hsum).trans ?_
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro t ht
  have hcoeff := w.coefficient_bound (mem_powerset.mp (mem_filter.mp ht).1)
  have habs : |(q41 w t * (-1) ^ t.card) * q50 x (q42 t)| ≤
      |q50 x (q42 t)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  exact (neg_le_neg habs).trans (neg_abs_le _)

private lemma q59 {s : Finset ℕ} {B H : ℝ} (w : Sieve s B H (4 / 5))
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (hH : 0 ≤ H) {x : ℕ} (hx : 0 < x)
    (hlevel : 3 * (B + H) ≤ log (x : ℝ)) :
    (1 / 5 : ℝ) * (x.primeCounting : ℝ) * q2 s q17 -
      ∑ d ∈ q51 x, |q50 x d| ≤ ((q52 s x).card : ℝ) := by
  have hmodel := w.main_lower (fun p hp => (hs p hp).2)
  have herr := q58 w hs hH hx hlevel
  have hpoint : (∑ p ∈ x.primesLE, q1 s (q41 w) (q53 p)) ≤
      ((q52 s x).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ x.primesLE, q2 s (q53 p) := by
        apply sum_le_sum
        intro p hp
        unfold q41
        rw [q15]
        exact (w.bounds _ (fun q _ => q54 p q)).1
      _ = _ := by
        simp_rw [q56]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rfl
  have he : (∑ p ∈ x.primesLE, q1 s (q41 w) (q53 p)) =
      (x.primeCounting : ℝ) * q1 s (q41 w) q17 +
        ∑ t ∈ s.powerset, (q41 w t * (-1) ^ t.card) * q50 x (q42 t) := by
    rw [q57 (fun p hp => (hs p hp).1), q1, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [q0, q47 (fun p hp => (hs p (mem_powerset.mp ht hp)).1), q50]
    ring
  rw [he] at hpoint
  have hm := mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg x.primeCounting)
  linarith

private def q60 (x : ℕ) : ℝ := log ((x + 2 : ℕ) : ℝ) / 21

private def q61 (x : ℕ) : Finset ℕ :=
  (range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2)

private lemma q62 (x : ℕ) : q61 x = q27 (q60 x) := by
  ext q
  rw [q61, mem_filter, q28]
  have he (hq : q.Prime) : q ^ 21 ≤ x + 2 ↔ log (q : ℝ) ≤ q60 x := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hlog := log_le_log_iff (pow_pos hq' 21) (by positivity : 0 < ((x + 2 : ℕ) : ℝ))
    rw [log_pow] at hlog
    have hpow : ((q : ℝ) ^ 21 ≤ ((x + 2 : ℕ) : ℝ)) ↔ q ^ 21 ≤ x + 2 := by norm_cast
    rw [hpow] at hlog
    unfold q60
    norm_num at hlog
    push_cast
    constructor
    · intro h
      linarith [hlog.mpr h]
    · intro h
      exact hlog.mp (by linarith)
  constructor
  · intro ⟨_, hq, htwo, hp⟩
    exact ⟨hq, htwo, (he hq).mp hp⟩
  · intro ⟨hq, htwo, hlog⟩
    have hp := (he hq).mpr hlog
    exact ⟨mem_range.mpr (by have := (Nat.le_self_pow (by decide : 21 ≠ 0) q).trans hp; omega),
      hq, htwo, hp⟩

private lemma q63 (x : ℕ) : 0 ≤ q60 x := by
  unfold q60
  exact div_nonneg (log_natCast_nonneg _) (by norm_num)

private lemma q64 (x : ℕ) :
    (q52 (q61 x) x).card ≤
      {p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}.ncard + 1 := by
  let target := {p : ℕ | p ≤ x ∧ p.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}
  change _ ≤ target.ncard + 1
  have hf : target.Finite := x.primesLE.finite_toSet.subset fun p hp =>
    Nat.mem_primesLE.mpr ⟨hp.1, hp.2.1⟩
  have hsub : (q52 (q61 x) x : Set ℕ) ⊆ insert 2 target := by
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hp
    rcases hpp.eq_two_or_odd with htwo | hodd
    · exact Or.inl htwo
    · refine Or.inr ⟨hpx, hpp, ?_⟩
      intro q hq hqd
      by_contra! hsmall
      have hqn : q ≠ 2 := by
        rintro rfl
        have hpar := Nat.dvd_iff_mod_eq_zero.mp hqd
        omega
      have hqtwo : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hqn)
      have hqle := (Nat.le_of_dvd (by omega : 0 < p + 2) hqd).trans
        (Nat.add_le_add_right hpx 2)
      exact hs q (mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hqtwo, hsmall⟩) hqd
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (hf.insert _)).trans (Set.ncard_insert_le _ _)

private lemma q65 (m : ℕ) :
    q2 (Ioc 2 (m + 2)) q17 = 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num [q2]
  | succ m ih =>
    unfold q2 at ih ⊢
    rw [show (m + 1 + 2 : ℕ) = (m + 2) + 1 by omega,
      prod_Ioc_succ_top (show 2 ≤ m + 2 by omega), ih, q17]
    push_cast
    have h₁ : (m : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [show (m : ℝ) + 2 + 1 - 1 = (m : ℝ) + 2 by ring]
    field_simp
    ring

private lemma q66 {T : ℝ} (hT : 0 ≤ T) :
    1 / exp T ≤ q2 (q27 T) q17 := by
  let n := ⌊exp T⌋₊
  let m := n - 2
  have hn : 1 ≤ n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp hT)
  have he : (m : ℝ) + 1 ≤ exp T := by
    have h : m + 1 ≤ n := by dsimp [m]; omega
    exact (by exact_mod_cast h : (m : ℝ) + 1 ≤ n).trans (Nat.floor_le (exp_pos _).le)
  have hsub : q27 T ⊆ Ioc 2 (m + 2) := by
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨h.1, h.2.trans (by dsimp [m]; omega)⟩
  calc
    _ ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) he
    _ = q2 (Ioc 2 (m + 2)) q17 := (q65 m).symm
    _ ≤ _ := prod_le_prod_of_subset_of_le_one hsub
      (fun p hp => sub_nonneg.mpr (q18 (mem_Ioc.mp hp).1).2)
      (fun p hp _ => sub_le_self _ (q18 (mem_Ioc.mp hp).1).1)

private lemma q67 {x : ℕ} (hx : 2 ≤ x) :
    exp (q60 x) ≤ sqrt (x : ℝ) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have h : log ((x + 2 : ℕ) : ℝ) ≤ 2 * log (x : ℝ) := by
    rw [← show log ((x : ℝ) ^ 2) = 2 * log (x : ℝ) by simp [log_pow]]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) hx₀.le]
  rw [← log_le_log_iff (exp_pos _) (sqrt_pos_of_pos hx₀), log_exp, log_sqrt hx₀.le]
  unfold q60
  linarith [log_natCast_nonneg x]

private lemma q68 :
    ∀ᶠ x : ℕ in atTop, 10 ≤ (x.primeCounting : ℝ) * q2 (q27 (q60 x)) q17 := by
  let a := log (2 : ℝ) / 4
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    OMA.R_mse_511808_R1.tendsto_div_log_sq.eventually_gt_atTop ((10 / a) ^ 2)] with x hx hlarge
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hlog : 0 < log (x : ℝ) := log_pos (by linarith)
  have haux : 10 * log (x : ℝ) ≤ a * sqrt (x : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt hx₀.le]
    have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sq_pos_of_pos hlog)).mp hlarge) (sq_pos_of_pos ha)
    have he : a ^ 2 * ((10 / a) ^ 2 * log (x : ℝ) ^ 2) = 10 ^ 2 * log (x : ℝ) ^ 2 := by
      field_simp
    rw [he] at h
    exact h.le
  have hsqrt : sqrt (x : ℝ) ≤ x := by
    apply (sq_le_sq₀ (sqrt_nonneg _) hx₀.le).mp
    rw [sq_sqrt hx₀.le]
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 1 by linarith) hx₀.le]
  have hlog1 : log ((x + 1 : ℕ) : ℝ) ≤ 2 * log (x : ℝ) := by
    rw [← show log ((x : ℝ) ^ 2) = 2 * log (x : ℝ) by simp [log_pow]]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) hx₀.le]
  have hlogsmall : log ((x + 1 : ℕ) : ℝ) ≤ 2 * a * x := by
    have h := mul_le_mul_of_nonneg_left hsqrt ha.le
    linarith
  have hpi : 10 * sqrt (x : ℝ) ≤ (x.primeCounting : ℝ) := by
    have h := Chebyshev.pi_ge x
    rw [div_le_iff₀ hlog] at h
    apply le_of_mul_le_mul_right _ hlog
    have ha' : log 2 = 4 * a := by dsimp [a]; ring
    rw [ha'] at h
    push_cast at hlogsmall
    calc
      _ = (10 * log (x : ℝ)) * sqrt (x : ℝ) := by ring
      _ ≤ (a * sqrt (x : ℝ)) * sqrt (x : ℝ) :=
        mul_le_mul_of_nonneg_right haux (sqrt_nonneg _)
      _ = a * x := by rw [mul_assoc, ← pow_two, sq_sqrt hx₀.le]
      _ ≤ _ := by linarith [mul_nonneg ha.le hx₀.le]
      _ ≤ _ := h
  let T := q60 x
  have hT := q63 x
  have hE := q67 hx
  have hπ : 10 * exp T ≤ (x.primeCounting : ℝ) :=
    (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 10)).trans hpi
  calc
    _ = (10 * exp T) * (1 / exp T) := by field_simp
    _ ≤ (x.primeCounting : ℝ) * (1 / exp T) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (q66 hT) (Nat.cast_nonneg _)

private lemma q69 :
    ∀ᶠ x : ℕ in atTop, 3 * ((13 / 2) * q60 x + q35) ≤ log (x : ℝ) := by
  have hlog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlog.eventually_gt_atTop (13 + 42 * q35)] with x hx hlarge
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0 : ℝ) < x := by linarith
  have h : log ((x + 2 : ℕ) : ℝ) ≤ log (x : ℝ) + 1 := by
    have h₁ : log ((x + 2 : ℕ) : ℝ) ≤ log (2 * (x : ℝ)) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    rw [log_mul (by norm_num) hp.ne'] at h₁
    linarith [log_two_lt_d9]
  unfold q60
  linarith

private theorem q70 : OMA.R_mse_511808_R1.H1 := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), q68, q69]
    with x hx hmain hlevel
  let T := q60 x
  have hT : 0 ≤ T := q63 x
  obtain ⟨w⟩ := q40 ⌈T⌉₊ 0 hT le_rfl (Nat.le_ceil T)
  norm_num at w
  have hx' : 0 < x := by omega
  have hb := q59 w (fun p hp => ⟨(q28.mp hp).1, (q28.mp hp).2.1⟩)
    hT hx' (show 3 * ((11 / 2) * T + q35 + T) ≤ log (x : ℝ) by
      change 3 * ((13 / 2) * T + q35) ≤ log (x : ℝ) at hlevel
      linarith)
  rw [← q62] at hb hmain
  have hc := q64 x
  have hs : ((q52 (q61 x) x).card : ℝ) ≤
      ({p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}.ncard : ℝ) + 1 := by
    exact_mod_cast hc
  change (1 / 10 : ℝ) * (x.primeCounting : ℝ) * q2 (q61 x) q17 -
    ∑ d ∈ q51 x, |q50 x d| ≤ _
  linarith

end
end ShiftedPrimeBrun

theorem OMA.solution : OMA.R_mse_511808_R1.H1 := ShiftedPrimeBrun.q70
