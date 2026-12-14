import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1_H2_R1

/-! # Consecutive prime gaps in the upper transition window

For successive primes p ≤ q in the window, the quotient bin changes with
indicator min(1, n/p - n/q) plus a signed difference of fractional parts
on gaps shorter than one in reciprocal coordinates. Summing counts the
occupied bins, with one initial bin for a nonempty list. Its normalized
contribution tends to zero. The two analytic limits below remain hypotheses.
-/
-- Credit: @William7743

namespace OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1_H2_R1

open Filter Finset
open scoped Topology



theorem card_image_eq_jumps (l : List ℕ) (f : ℕ → ℕ)
    (h : l.Pairwise (fun p q => f q ≤ f p)) :
    (l.toFinset.image f).card =
      (if l = [] then 0 else 1) +
      ((l.zip l.tail).map (fun pq => if f pq.1 = f pq.2 then (0 : ℕ) else 1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have h₁ := List.pairwise_cons.mp h
      have hab : f b ≤ f a := h₁.1 b (by simp)
      have htail := ih h₁.2
      simp only [List.toFinset_cons, Finset.image_insert, List.cons_ne_nil, if_false,
        List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at htail ⊢
      by_cases heq : f a = f b
      · simp [heq, htail]
      · have hbtop : ∀ c ∈ t, f c ≤ f b := (List.pairwise_cons.mp h₁.2).1
        have hnotmem : f a ∉ insert (f b) (t.toFinset.image f) := by
          intro hm
          rcases Finset.mem_insert.mp hm with he | hm'
          · exact heq he
          · obtain ⟨c, hc, hac⟩ := Finset.mem_image.mp hm'
            have hcb := hbtop c (List.mem_toFinset.mp hc)
            omega
        rw [Finset.card_insert_of_notMem hnotmem, htail, if_neg heq]
        omega

open Finset

theorem filter_image_div (n : ℕ) (S : Finset ℕ) (w : ℕ → Prop) [DecidablePred w] :
    ((S.image (fun p => n / p)).filter w) =
      ((S.filter fun p => w (n / p)).sort (· ≤ ·)).toFinset.image (fun p => n / p) := by
  rw [Finset.sort_toFinset]
  ext q
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨p, ⟨hp, hq⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hq⟩

theorem sort_div_order (n : ℕ) (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) :
    (S.sort (· ≤ ·)).Pairwise (fun p q => n / q ≤ n / p) := by
  have hsort := S.pairwise_sort (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro i j hi hj hij
  exact Nat.div_le_div_left (hsort i j hi hj hij)
    (hpos _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)))

theorem adjacent_pos_le (l : List ℕ) (hsorted : l.Pairwise (· ≤ ·))
    (hpositive : ∀ p ∈ l, 0 < p) :
    ∀ pq ∈ l.zip l.tail, 0 < pq.1 ∧ pq.1 ≤ pq.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have hab := (List.pairwise_cons.mp hsorted).1 b (by simp)
      have htail := (List.pairwise_cons.mp hsorted).2
      intro pq hpq
      change pq ∈ (a, b) :: (b :: l).zip (b :: l).tail at hpq
      rw [List.mem_cons] at hpq
      rcases hpq with rfl | hpq
      · exact ⟨hpositive a (by simp), hab⟩
      · exact ih htail (fun p hp => hpositive p (List.mem_cons_of_mem a hp)) pq hpq

private theorem jump_floor (x y : ℝ) (hyx : y ≤ x) :
    (if ⌊x⌋ = ⌊y⌋ then (0 : ℝ) else 1) =
      min 1 (x - y) + (if x - y < 1 then Int.fract y - Int.fract x else 0) := by
  by_cases hlt : x - y < 1
  · rw [if_pos hlt, min_eq_right hlt.le]
    unfold Int.fract
    by_cases he : ⌊x⌋ = ⌊y⌋
    · rw [if_pos he, he]
      ring
    · rw [if_neg he]
      have hmono : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_mono hyx
      have hupper : (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) < 2 := by
        linarith [Int.floor_le x, Int.lt_floor_add_one y]
      have hupper' : ⌊x⌋ - ⌊y⌋ < (2 : ℤ) := by
        exact_mod_cast hupper
      have hstep : ⌊x⌋ - ⌊y⌋ = (1 : ℤ) := by omega
      have hstep' : (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) = 1 := by
        exact_mod_cast hstep
      linarith
  · rw [if_neg hlt, min_eq_left (le_of_not_gt hlt), add_zero]
    have hne : ⌊x⌋ ≠ ⌊y⌋ := by
      intro he
      have hbelow := Int.lt_floor_add_one x
      rw [he] at hbelow
      linarith [Int.floor_le y]
    rw [if_neg hne]

theorem jump_eq (n p q : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
    (if n / p = n / q then (0 : ℝ) else 1) =
      min 1 ((n : ℝ) / p - (n : ℝ) / q) +
        (if (n : ℝ) / p - (n : ℝ) / q < 1 then
          Int.fract ((n : ℝ) / q) - Int.fract ((n : ℝ) / p) else 0) := by
  have horder : (n : ℝ) / q ≤ (n : ℝ) / p :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by exact_mod_cast hp)
      (by exact_mod_cast hpq)
  have cast_floor (r : ℕ) : ⌊(n : ℝ) / r⌋ = ((n / r : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
    exact (Int.natCast_ediv n r).symm
  simpa only [cast_floor, Nat.cast_inj] using jump_floor ((n : ℝ) / p) ((n : ℝ) / q) horder

theorem scale_to_infty :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) / Real.log n)) atTop atTop := by
  have hratio : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact div_pos (Real.log_pos hn') (lt_trans zero_lt_one hn')
  apply Real.tendsto_sqrt_atTop.comp
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hratio

theorem boundary_vanish (l : ℕ → List ℕ) :
    Tendsto (fun n => (if l n = [] then (0 : ℝ) else 1) /
      Real.sqrt ((n : ℝ) / Real.log n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp scale_to_infty) ?_ ?_
  · intro n
    exact div_nonneg (by split <;> norm_num) (Real.sqrt_nonneg _)
  · intro n
    rw [Function.comp_apply, ← one_div]
    exact div_le_div_of_nonneg_right (by split <;> norm_num) (Real.sqrt_nonneg _)

private theorem cleared_of_limit (A Y : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n => A n/Y n) atTop (𝓝 c))
    (hY : ∀ n : ℕ, 2 ≤ n → 0 < Y n) (m : ℕ) (hm : 1 ≤ m) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ a b : ℕ, N ≤ a → a ≤ b →
      (m:ℝ)*|A a*Y b-A b*Y a| ≤ Y a*Y b := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (1/(m:ℝ)) (by positivity)
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro a b ha hab
  have hYa := hY a (by omega)
  have hYb := hY b (by omega)
  have hdiff := hN a (by omega) b (by omega)
  rw [Real.dist_eq] at hdiff
  change |A a / Y a - A b / Y b| < 1 / (m:ℝ) at hdiff
  have he : A a/Y a-A b/Y b = (A a*Y b-A b*Y a)/(Y a*Y b) := by field_simp
  rw [he,abs_div,abs_of_pos (mul_pos hYa hYb),div_lt_div_iff₀ (mul_pos hYa hYb) hm'] at hdiff
  linarith

private theorem sum_gap (n : ℕ) (pairs : List (ℕ × ℕ))
    (hp : ∀ v ∈ pairs, 0 < v.1 ∧ v.1 ≤ v.2) :
    (((pairs.map (fun z => if n/z.1=n/z.2 then (0:ℕ) else 1)).sum : ℕ) : ℝ) =
      (pairs.map (fun z => min 1 ((n:ℝ)/z.1 - (n:ℝ)/z.2))).sum +
      (pairs.map (fun z => if (n:ℝ)/z.1 - (n:ℝ)/z.2 < 1 then
        Int.fract ((n:ℝ)/z.2) - Int.fract ((n:ℝ)/z.1) else 0)).sum := by
  induction pairs with
  | nil => simp
  | cons v tail ih =>
    obtain ⟨ha,hb⟩ := hp v (by simp)
    have hj := jump_eq n v.1 v.2 ha hb
    have ht := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    linarith

private theorem window_count (n : ℕ) (S : Finset ℕ) (w : ℕ → Prop) [DecidablePred w]
    (hpos : ∀ p ∈ S, 0 < p) :
    let ps := (S.filter fun p => w (n/p)).sort (· ≤ ·)
    let pairs := ps.zip ps.tail
    (((S.image (fun p => n/p)).filter w).card : ℝ) =
      (if ps = [] then (0:ℝ) else 1) +
      (pairs.map (fun z => min 1 ((n:ℝ)/z.1 - (n:ℝ)/z.2))).sum +
      (pairs.map (fun z => if (n:ℝ)/z.1 - (n:ℝ)/z.2 < 1 then
        Int.fract ((n:ℝ)/z.2) - Int.fract ((n:ℝ)/z.1) else 0)).sum := by
  let P := S.filter fun p => w (n/p)
  let ps := P.sort (· ≤ ·)
  have hP (p : ℕ) (hp : p ∈ P) := hpos p (Finset.mem_filter.mp hp).1
  have hs := card_image_eq_jumps ps (fun p => n/p) (sort_div_order n P hP)
  have adj := adjacent_pos_le ps (P.pairwise_sort (· ≤ ·)) (fun p hp => hP p ((Finset.mem_sort _).mp hp))
  have hadd := sum_gap n (ps.zip ps.tail) adj
  dsimp only
  rw [filter_image_div, show ((S.filter fun p => w (n/p)).sort (· ≤ ·)) = ps by rfl, hs,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,hadd,add_assoc]


/-- Convergence of the sum of clipped reciprocal gaps between successive window primes. -/
def H1 : Prop := ∀ M : ℕ, 1 ≤ M → ∃ c : ℝ, Tendsto (fun n : ℕ =>
    let Y := Real.sqrt ((n:ℝ)/Real.log n)
    let S := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
    let ps := (S.filter (fun p => Y < (↑(n/p):ℝ) ∧ (↑(n/p):ℝ) ≤ M*Y)).sort (· ≤ ·)
    let pairs := ps.zip ps.tail
    (pairs.map (fun z => min 1 ((n:ℝ)/z.1-(n:ℝ)/z.2))).sum / Y) atTop (𝓝 c)

/-- Convergence of the signed endpoint correction on gaps of reciprocal width less than one. -/
def H2 : Prop := ∀ M : ℕ, 1 ≤ M → ∃ c : ℝ, Tendsto (fun n : ℕ =>
    let Y := Real.sqrt ((n:ℝ)/Real.log n)
    let S := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
    let ps := (S.filter (fun p => Y < (↑(n/p):ℝ) ∧ (↑(n/p):ℝ) ≤ M*Y)).sort (· ≤ ·)
    let pairs := ps.zip ps.tail
    (pairs.map (fun z => if (n:ℝ)/z.1-(n:ℝ)/z.2 < 1 then
      Int.fract ((n:ℝ)/z.2) - Int.fract ((n:ℝ)/z.1) else 0)).sum / Y) atTop (𝓝 c)



theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1.H2 := by
  intro hclip hfrac M hM m hm
  let scale (n : ℕ) := Real.sqrt ((n:ℝ)/Real.log n)
  let primes (n : ℕ) := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
  let win (n j : ℕ) := scale n < (j:ℝ) ∧ (j:ℝ) ≤ M*scale n
  let ps (n : ℕ) := ((primes n).filter (fun p => win n (n/p))).sort (· ≤ ·)
  let count (n : ℕ) : ℝ := (((primes n).image (fun p => n/p)).filter (win n)).card
  let pairs (n : ℕ) := (ps n).zip (ps n).tail
  let clip (n : ℕ) := ((pairs n).map (fun z => min 1 ((n:ℝ)/z.1-(n:ℝ)/z.2))).sum
  let error (n : ℕ) := ((pairs n).map (fun z => if (n:ℝ)/z.1-(n:ℝ)/z.2 < 1 then
      Int.fract ((n:ℝ)/z.2) - Int.fract ((n:ℝ)/z.1) else 0)).sum
  let first (n : ℕ) := if ps n = [] then (0:ℝ) else 1
  obtain ⟨u,hu⟩ := hclip M hM
  obtain ⟨v,hv⟩ := hfrac M hM
  change Tendsto (fun n => clip n/scale n) atTop (𝓝 u) at hu
  change Tendsto (fun n => error n/scale n) atTop (𝓝 v) at hv
  have hf : Tendsto (fun n => first n / scale n) atTop (𝓝 0) := boundary_vanish ps
  have hc : Tendsto (fun n => count n / scale n) atTop (𝓝 (u+v)) := by
    have H := (hf.add hu).add hv
    rw [zero_add] at H
    apply H.congr (fun n => ?_)
    rw [← add_div, ← add_div]
    exact congrArg (fun x : ℝ => x/scale n) (window_count n (primes n) (win n)
      (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)).symm
  apply cleared_of_limit count scale (u+v) hc _ m hm
  intro n hn
  have hh : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  exact Real.sqrt_pos.2 (div_pos (by linarith) (Real.log_pos hh))


end OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1_H2_R1
