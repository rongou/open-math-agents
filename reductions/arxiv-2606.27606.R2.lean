import OMAStatements.S_arxiv_2606_27606

/-!
# Peng's cubic inequality, reduced to linear systems on the odd indices

Source: https://arxiv.org/abs/2606.27606, Problem 3.4
Reduction arxiv-2606.27606.R2 by @ArtemCherbaev

Fix the even part e and total mass a. Every addition triple involves zero
or two odd indices. Consequently the part of the excess depending on the
odd vector v is a quadratic form Q, with v on a simplex of mass a - A(e).
The even contribution is controlled inductively by halving the cutoff.

H1 computes the rows L of this form. H2 is a scalar test after solving a
linear system. For each nonempty odd support S solve L_i(v) = l on S and
sum v_i = a - A(e), setting v to zero off S. Ignore nonpositive solutions
and those with L_i(v) > l elsewhere. The form must be strictly negative
on nonzero zero-sum directions supported on S. This last test makes the
bordered linear system nonsingular: the difference of two solutions is
a zero-sum vector w with constant rows on S, so its quadratic value is zero.

The proof below chooses a maximizer of Q with maximum E3 among ties.
Perturbing in both directions proves the strict test, including when there
are multiple maximizers. Moving mass to one index gives the row conditions.
The odd contribution at that point is just l times the odd mass.
-/

namespace OMA.R_arxiv_2606_27606_R2

open OMA.S_arxiv_2606_27606 Finset

/-- Identify the rows of the quadratic form on odd indices. Its two sums
come from triples with the distinguished index as input or as output. -/
def H1 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ) (a : ℝ),
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    let Q := fun z : ℕ → ℝ => C N (fun i => e i + z i) - C N e - 2 * a * E3 N z
    let K := fun a b : ℕ => ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2)
    let L := fun i : ℕ =>
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) -
      2 * a * (i : ℝ)^3 * v i
    ∀ i ∈ Icc 1 N, i % 2 = 1 →
      let d := fun j : ℕ => if j = i then (1 : ℝ) else 0
      Q (fun j => v j + d j) - Q v - Q d = 2 * L i

/-- On each candidate odd support the row equations are linear in v and l.
The inequalities on unused odd indices discard inadmissible supports.
Only systems with a positive common row value need testing. -/
def H2 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ) (a l : ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    C N e ≤ 2 * A N e * E3 N e →
    A N e < a → A N v = a - A N e → 0 < l →
    let K := fun a b : ℕ => ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2)
    let L := fun i : ℕ =>
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) -
      2 * a * (i : ℝ)^3 * v i
    (∀ i ∈ Icc 1 N, i % 2 = 1 → L i ≤ l ∧ (0 < v i → L i = l)) →
    (∀ w : ℕ → ℝ, (∀ i, v i = 0 → w i = 0) → A N w = 0 → (∃ i, w i ≠ 0) →
      C N (fun i => e i + w i) - C N e - 2 * a * E3 N w < 0) →
    l * (a - A N e) ≤ 2 * a * E3 N e - C N e

lemma sum_even_indices (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, i % 2 = 1 → f i = 0) :
    ∑ i ∈ Icc 1 N, f i = ∑ i ∈ Icc 1 (N / 2), f (2 * i) := by
  let s := (Icc 1 (N / 2)).image (fun i => 2 * i)
  have hs : s ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [mem_Icc] at hj ⊢
    omega
  calc
    _ = ∑ i ∈ s, f i := by
      symm
      apply sum_subset hs
      intro i hi h
      apply hf
      rw [mem_Icc] at hi
      by_contra hn
      exact h (mem_image.mpr ⟨i / 2, mem_Icc.mpr (by omega), by omega⟩)
    _ = _ := sum_image (by
      intro i _ j _ hij
      change 2 * i = 2 * j at hij
      omega)

lemma dilation (N : ℕ) (e : ℕ → ℝ) (he : ∀ i, i % 2 = 1 → e i = 0) :
    A N e = A (N / 2) (fun i => e (2*i)) ∧
    E3 N e = 8 * E3 (N / 2) (fun i => e (2*i)) ∧
    C N e = 8 * C (N / 2) (fun i => e (2*i)) := by
  refine ⟨sum_even_indices N e he, ?_, ?_⟩
  · unfold E3
    rw [sum_even_indices N _ (by intro i hi; simp [he i hi]), mul_sum]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  · unfold C
    rw [sum_even_indices N _ (by intro i hi; simp [he i hi]), mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_even_indices N _ (by intro i hi; simp [he i hi]), mul_sum]
    apply sum_congr rfl
    intro b _
    rw [← mul_add 2 a b]
    push_cast
    ring

lemma mixed (N : ℕ) (e o : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 → e i = 0) (ho : ∀ i, i % 2 = 0 → o i = 0) (t : ℝ) :
    C N (fun i => e i + t * o i) =
      C N e + t^2 * (C N (fun i => e i + o i) - C N e) := by
  unfold C
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [ho a ha, ho b hb, ho (a+b) (by omega)]
    ring
  · rw [ho a ha, he b hb, he (a+b) (by omega)]
    ring
  · rw [he a ha, ho b hb, he (a+b) (by omega)]
    ring
  · rw [he a ha, he b hb, ho (a+b) (by omega)]
    ring

lemma energy (N : ℕ) (e o : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 → e i = 0) (ho : ∀ i, i % 2 = 0 → o i = 0) (t : ℝ) :
    E3 N (fun i => e i + t * o i) = E3 N e + t^2 * E3 N o := by
  unfold E3
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [ho a ha]
    ring
  · rw [he a ha]
    ring

lemma mass (N : ℕ) (e o : ℕ → ℝ) (t : ℝ) :
    A N (fun i => e i + t * o i) = A N e + t * A N o := by
  unfold A
  rw [sum_add_distrib, mul_sum]

set_option maxHeartbeats 800000 in
lemma alongC (N : ℕ) (e v w : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 → e i = 0)
    (hv : ∀ i, i % 2 = 0 → v i = 0)
    (hw : ∀ i, i % 2 = 0 → w i = 0) (s t : ℝ) :
    C N (fun i => e i + (s * v i + t * w i)) - C N e =
      s^2 * (C N (fun i => e i + v i) - C N e) +
      t^2 * (C N (fun i => e i + w i) - C N e) +
      s*t*(C N (fun i => e i + (v i + w i)) -
        C N (fun i => e i + v i) - C N (fun i => e i + w i) + C N e) := by
  simp only [C, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  generalize ((i : ℝ) + j) * ((i : ℝ)^2 + i * j + (j : ℝ)^2) = k
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [hv i hi, hw i hi, hv j hj, hw j hj, hv (i+j) (by omega), hw (i+j) (by omega)]
    ring
  · rw [hv i hi, hw i hi, he j hj, he (i+j) (by omega)]
    ring
  · rw [he i hi, hv j hj, hw j hj, he (i+j) (by omega)]
    ring
  · rw [he i hi, he j hj, hv (i+j) (by omega), hw (i+j) (by omega)]
    ring

lemma alongE3 (N : ℕ) (v w : ℕ → ℝ) (s t : ℝ) :
    E3 N (fun i => s * v i + t * w i) =
      s^2 * E3 N v + t^2 * E3 N w + s*t*(E3 N (fun i => v i + w i) - E3 N v - E3 N w) := by
  simp only [E3, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma along (N : ℕ) (e v w : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 → e i = 0)
    (hv : ∀ i, i % 2 = 0 → v i = 0)
    (hw : ∀ i, i % 2 = 0 → w i = 0) (a s t : ℝ) :
    let Q := fun z : ℕ → ℝ => C N (fun i => e i + z i) - C N e - 2 * a * E3 N z
    Q (fun i => s * v i + t * w i) =
      s^2 * Q v + t^2 * Q w + s*t*(Q (fun i => v i + w i) - Q v - Q w) := by
  dsimp only
  rw [alongC N e v w he hv hw s t, alongE3 N v w s t]
  ring

lemma feasible_pm {N : ℕ} {v w : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i, N < i → v i = 0) (hw : ∀ i, v i = 0 → w i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, 0 ≤ v i + ε * w i) ∧ (∀ i, 0 ≤ v i + (-ε) * w i) := by
  let r (i : ℕ) := if v i = 0 then (1 : ℝ) else v i / (|w i| + 1)
  let s := (Finset.range (N+1)).image r
  have hne : s.Nonempty := ⟨r 0, Finset.mem_image_of_mem r (Finset.mem_range.mpr (by omega))⟩
  let ε := s.min' hne
  have hp : 0 < ε := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hne)
    change 0 < s.min' hne
    rw [← hi]
    by_cases hz : v i = 0
    · simp [r, hz]
    · rw [show r i = v i / (|w i| + 1) from if_neg hz]
      exact div_pos (lt_of_le_of_ne (hv i) (Ne.symm hz)) (by positivity)
  have hbound (i : ℕ) : |ε * w i| ≤ v i := by
    by_cases hz : v i = 0
    · simp [hw i hz, hz]
    have hi : i ≤ N := le_of_not_gt fun h => hz (hs i h)
    have hr : ε ≤ r i := Finset.min'_le s _ (Finset.mem_image_of_mem r
      (Finset.mem_range.mpr (by omega)))
    rw [show r i = v i / (|w i| + 1) from if_neg hz] at hr
    rw [abs_mul, abs_of_pos hp]
    linarith [(le_div_iff₀ (by positivity : 0 < |w i| + 1)).mp hr]
  exact ⟨ε, hp, fun i => by linarith [(abs_le.mp (hbound i)).1],
    fun i => by linarith [(abs_le.mp (hbound i)).2]⟩

set_option maxHeartbeats 600000 in
lemma best_strict (N : ℕ) (Q : (ℕ → ℝ) → ℝ) (hc : Continuous Q)
    (hquad : ∀ v w : ℕ → ℝ, (∀ i, i % 2 = 0 → v i = 0) →
      (∀ i, i % 2 = 0 → w i = 0) → ∀ s t : ℝ,
      Q (fun i => s * v i + t * w i) =
        s^2 * Q v + t^2 * Q w + s*t*(Q (fun i => v i + w i) - Q v - Q w))
    (o : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ o i) (hs : ∀ i, i % 2 = 0 ∨ N < i → o i = 0) :
    ∃ v : ℕ → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, i % 2 = 0 ∨ N < i → v i = 0) ∧
      A N v = A N o ∧ Q o ≤ Q v ∧
      (∀ z : ℕ → ℝ, (∀ i, 0 ≤ z i) → (∀ i, i % 2 = 0 ∨ N < i → z i = 0) →
        A N z = A N o → Q z ≤ Q v) ∧
      (∀ w : ℕ → ℝ, (∀ i, v i = 0 → w i = 0) → A N w = 0 →
        (∃ i, w i ≠ 0) → Q w < 0) := by
  let S := Set.Icc (0 : ℕ → ℝ) (fun _ => A N o) ∩
    ({z : ℕ → ℝ | ∀ i, i % 2 = 0 ∨ N < i → z i = 0} ∩ {z | A N z = A N o})
  have hA : Continuous (A N) := by
    unfold A
    exact continuous_finsetSum _ fun i _ => continuous_apply i
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ (isClosed_eq hA continuous_const))
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have memS (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i)
      (hzs : ∀ i, i % 2 = 0 ∨ N < i → z i = 0) (hm : A N z = A N o) : z ∈ S := by
    refine ⟨⟨hz, ?_⟩, hzs, hm⟩
    intro i
    change z i ≤ A N o
    rw [← hm]
    by_cases hi : i ∈ Icc 1 N
    · exact single_le_sum (f := z) (fun j _ => hz j) hi
    · rw [mem_Icc] at hi
      rw [hzs i (by omega)]
      exact sum_nonneg fun j _ => hz j
  have ho : o ∈ S := memS o hn hs rfl
  obtain ⟨u, hu, hmax⟩ := hS.exists_isMaxOn ⟨o, ho⟩ hc.continuousOn
  let T := S ∩ {z | Q z = Q u}
  have hT : IsCompact T := hS.inter_right (isClosed_eq hc continuous_const)
  have he : Continuous (E3 N) := by
    unfold E3
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)
  obtain ⟨v, hv, hbest⟩ := hT.exists_isMaxOn ⟨u, hu, rfl⟩ he.continuousOn
  have hn' : ∀ i, 0 ≤ v i := hv.1.1.1
  have hs' : ∀ i, i % 2 = 0 ∨ N < i → v i = 0 := hv.1.2.1
  have hm' : A N v = A N o := hv.1.2.2
  have hvQ : Q v = Q u := hv.2
  refine ⟨v, hn', hs', hm', (hmax ho).trans_eq hvQ.symm,
    fun z hz hzs hm => (hmax (memS z hz hzs hm)).trans_eq hvQ.symm, ?_⟩
  intro w hw hwa hwne
  have hws (i : ℕ) (hi : i % 2 = 0 ∨ N < i) : w i = 0 := hw i (hs' i hi)
  obtain ⟨t, ht, h₁, h₂⟩ := feasible_pm (N := N) hn' (fun i hi => hs' i (Or.inr hi)) hw
  let z := fun (r : ℝ) (i : ℕ) => v i + r * w i
  have hz (r : ℝ) (hr : ∀ i, 0 ≤ v i + r * w i) : z r ∈ S := by
    apply memS _ hr
    · intro i hi
      simp only [hs' i hi, hws i hi, mul_zero, add_zero]
    · change ∑ i ∈ Icc 1 N, (v i + r * w i) = A N o
      rw [sum_add_distrib, ← mul_sum]
      change A N v + r * A N w = A N o
      rw [hm', hwa, mul_zero, add_zero]
  have hzp := hz t h₁
  have hzm := hz (-t) h₂
  have hq (r : ℝ) : Q (z r) = Q v + r^2 * Q w +
      r * (Q (fun i => v i + w i) - Q v - Q w) := by
    simpa only [one_mul, one_pow, z] using
      hquad v w (fun i hi => hs' i (Or.inl hi)) (fun i hi => hws i (Or.inl hi)) 1 r
  by_contra! hbad
  have hqq : 2 * Q u ≤ Q (z t) + Q (z (-t)) := by
    rw [hq t, hq (-t), hvQ]
    linarith only [mul_nonneg (sq_nonneg t) hbad]
  have m₁ : Q (z t) ≤ Q u := hmax hzp
  have m₂ : Q (z (-t)) ≤ Q u := hmax hzm
  have g₁ : z t ∈ T := ⟨hzp, show Q (z t) = Q u by linarith only [m₁, m₂, hqq]⟩
  have g₂ : z (-t) ∈ T := ⟨hzm, show Q (z (-t)) = Q u by linarith only [m₁, m₂, hqq]⟩
  have hwpos : 0 < E3 N w := by
    obtain ⟨i, hi⟩ := hwne
    have him : i ∈ Icc 1 N := by
      have hh : ¬ (i % 2 = 0 ∨ N < i) := fun h => hi (hws i h)
      rw [mem_Icc]
      omega
    have hip : 0 < i := (mem_Icc.mp him).1
    unfold E3
    exact sum_pos' (fun j _ => by positivity) ⟨i, him, mul_pos (by positivity) (sq_pos_of_ne_zero hi)⟩
  have eadd : E3 N (z t) + E3 N (z (-t)) = 2 * E3 N v + 2 * t^2 * E3 N w := by
    unfold E3
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [z]
    ring
  have htpos : 0 < 2 * t^2 * E3 N w := by positivity
  have ep : E3 N (z t) ≤ E3 N v := hbest g₁
  have em : E3 N (z (-t)) ≤ E3 N v := hbest g₂
  linarith only [htpos, ep, em, eadd]

lemma slope_le {b c r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ r → b*t+c*t^2 ≤ 0) : b ≤ 0 := by
  by_contra! hb
  let t := min r (b / (|c| + 1))
  have hd : 0 < |c| + 1 := by positivity
  have ht : 0 < t := lt_min hr (div_pos hb hd)
  have hm : t * (|c| + 1) ≤ b := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hs : 0 < b + c*t := by
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs c) ht.le]
  linarith [mul_pos hs ht, h t ht.le (min_le_left _ _)]

lemma slope_eq {b c r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, -r ≤ t → t ≤ r → b*t+c*t^2 ≤ 0) : b = 0 := by
  have hu : b ≤ 0 := slope_le (c := c) hr fun t ht htr =>
    h t (le_trans (neg_nonpos.mpr hr.le) ht) htr
  have hl : -b ≤ 0 := by
    apply slope_le (c := c) hr
    intro t ht htr
    linarith [h (-t) (neg_le_neg htr) (by linarith)]
  exact le_antisymm hu (neg_nonpos.mp hl)

/- Move a fraction t of the mass to a single coordinate. At positive
coordinates both signs of a sufficiently small t are feasible. -/
set_option maxHeartbeats 600000 in
lemma optimal_rows (N : ℕ) (Q : (ℕ → ℝ) → ℝ) (v L : ℕ → ℝ) (M : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hs : ∀ i, i % 2 = 0 ∨ N < i → v i = 0)
    (hm : A N v = M) (hp : 0 < M)
    (hmax : ∀ z : ℕ → ℝ, (∀ i, 0 ≤ z i) → (∀ i, i % 2 = 0 ∨ N < i → z i = 0) →
        A N z = M → Q z ≤ Q v)
    (hquad : ∀ w : ℕ → ℝ, (∀ i, i % 2 = 0 → w i = 0) → ∀ s t : ℝ,
      Q (fun i => s * v i + t * w i) =
        s^2 * Q v + t^2 * Q w + s*t*(Q (fun i => v i + w i) - Q v - Q w))
    (hrow : ∀ i ∈ Icc 1 N, i % 2 = 1 →
      let d := fun j : ℕ => if j = i then (1 : ℝ) else 0
      Q (fun j => v j + d j) - Q v - Q d = 2 * L i) :
    ∀ i ∈ Icc 1 N, i % 2 = 1 →
      L i ≤ Q v / M ∧ (0 < v i → L i = Q v / M) := by
  intro i hi hodd
  let d := fun j : ℕ => if j = i then (1 : ℝ) else 0
  have hd : ∀ j, j % 2 = 0 ∨ N < j → d j = 0 := by
    intro j hj
    have := mem_Icc.mp hi
    exact if_neg (by omega)
  have hsum : A N d = 1 := by simp [A, d, hi]
  let b := 2 * (M * L i - Q v)
  let c := Q v + M^2 * Q d - 2 * M * L i
  have key (t : ℝ) (ht : - v i / M ≤ t) (ht' : t ≤ 1) :
      b*t + c*t^2 ≤ 0 := by
    let z := fun j => (1-t) * v j + (t*M) * d j
    have hz : ∀ j, 0 ≤ z j := by
      intro j
      by_cases hj : j = i
      · subst j
        simp [z, d]
        by_cases ht0 : 0 ≤ t
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hv i)) (mul_nonneg ht0 hp.le)
        · linarith [(div_le_iff₀ hp).mp ht, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) (hv i)]
      · simp only [z, d, if_neg hj, mul_zero, add_zero]
        exact mul_nonneg (sub_nonneg.mpr ht') (hv j)
    have hzs : ∀ j, j % 2 = 0 ∨ N < j → z j = 0 := by
      intro j hj
      simp only [z, hs j hj, hd j hj, mul_zero, add_zero]
    have hzm : A N z = M := by
      change A N (fun j => (1-t) * v j + (t*M) * d j) = M
      rw [mass, show A N (fun j => (1-t) * v j) = (1-t) * A N v from
        (mul_sum (Icc 1 N) v (1-t)).symm, hm, hsum]
      ring
    have hq := hquad d (fun j hj => hd j (Or.inl hj)) (1-t) (t*M)
    have hr : Q (fun j => v j + d j) - Q v - Q d = 2 * L i := hrow i hi hodd
    rw [hr] at hq
    have eq : b*t + c*t^2 = Q z - Q v := by
      dsimp only [b, c, z]
      rw [hq]
      ring
    exact eq.trans_le (sub_nonpos.mpr (hmax z hz hzs hzm))
  constructor
  · have hb : b ≤ 0 := slope_le (c := c) zero_lt_one fun t ht ht' =>
      key t (le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv i)) hp.le) ht) ht'
    apply (le_div_iff₀ hp).mpr
    dsimp only [b] at hb
    linarith
  · intro hpos
    have hmin : 0 < min (v i / M) 1 := lt_min (div_pos hpos hp) zero_lt_one
    have hb : b = 0 := by
      apply slope_eq (c := c) hmin
      intro t ht ht'
      apply key t _ (ht'.trans (min_le_right _ _))
      rw [neg_div]
      exact (neg_le_neg (min_le_left _ _)).trans ht
    apply (eq_div_iff hp.ne').mpr
    dsimp only [b] at hb
    linarith

lemma parity_step (h1 : H1) (h2 : H2) (N : ℕ) (e o : ℕ → ℝ)
    (hen : ∀ i, 0 ≤ e i) (hon : ∀ i, 0 ≤ o i)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (ho : ∀ i, i % 2 = 0 ∨ N < i → o i = 0)
    (hbase : C N e ≤ 2 * A N e * E3 N e) :
    C N (fun i => e i + o i) ≤ 2 * A N (fun i => e i + o i) * E3 N (fun i => e i + o i) := by
  let M := A N o
  let a := A N e + M
  have hm : 0 ≤ M := sum_nonneg fun i _ => hon i
  have hmass : A N (fun i => e i + o i) = a := by
    simpa only [one_mul] using mass N e o 1
  have henergy : E3 N (fun i => e i + o i) = E3 N e + E3 N o := by
    simpa only [one_mul, one_pow] using energy N e o
      (fun i h => he i (.inl h)) (fun i h => ho i (.inl h)) 1
  rcases hm.eq_or_lt with hz | hp
  · have zo : o = fun _ => 0 := by
      funext i
      by_cases hi : i ∈ Icc 1 N
      · have hb : o i ≤ M := single_le_sum (f := o) (fun j _ => hon j) hi
        linarith [hon i]
      · rw [mem_Icc] at hi
        exact ho i (by omega)
    rw [zo]
    simpa only [add_zero] using hbase
  rw [hmass, henergy]
  let Q := fun z : ℕ → ℝ => C N (fun i => e i + z i) - C N e - 2 * a * E3 N z
  have hc : Continuous Q := by
    unfold Q C E3
    fun_prop
  obtain ⟨v, hv, hs, hvm, hcmp, hmax, hstrict⟩ := best_strict N Q hc
    (fun v w hv hw s t => along N e v w (fun i h => he i (.inl h)) hv hw a s t) o hon ho
  have he3 : 0 ≤ E3 N e := by
    unfold E3
    exact sum_nonneg fun i _ => by positivity
  have ha : A N e < a := lt_add_of_pos_right _ hp
  have hd : 0 ≤ 2 * a * E3 N e - C N e := by
    nlinarith only [hbase, mul_nonneg (sub_nonneg.mpr ha.le) he3]
  suffices hh : Q v ≤ 2 * a * E3 N e - C N e by
    have := hcmp.trans hh
    dsimp only [Q] at this
    linarith
  by_cases hn : Q v ≤ 0
  · exact hn.trans hd
  have hpos : 0 < Q v / M := div_pos (lt_of_not_ge hn) hp
  have hM : a - A N e = M := by dsimp only [a]; ring
  have hsys := h2 N e v a (Q v / M) hen hv he hs hbase ha (hvm.trans hM.symm) hpos
  have hb : Q v / M * (a - A N e) ≤ 2 * a * E3 N e - C N e := by
    refine hsys ?_ hstrict
    apply optimal_rows N Q v _ M hv hs hvm hp hmax
    · intro w hw s t
      exact along N e v w (fun i h => he i (.inl h)) (fun i h => hs i (.inl h)) hw a s t
    · exact h1 N e v a he hs
  rwa [hM, div_mul_cancel₀ _ hp.ne'] at hb

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_27606.main := by
  intro h1 h2 N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx cut
    by_cases hz : N = 0
    · subst N
      simp [C, A, E3]
    let e := fun i => if i % 2 = 0 then x i else 0
    let o := fun i => if i % 2 = 0 then 0 else x i
    have hen : ∀ i, 0 ≤ e i := by intro i; unfold e; split <;> simp [hx]
    have hon : ∀ i, 0 ≤ o i := by intro i; unfold o; split <;> simp [hx]
    have he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0 := by
      intro i hi
      unfold e
      split
      · exact cut i (by omega)
      · rfl
    have ho : ∀ i, i % 2 = 0 ∨ N < i → o i = 0 := by
      intro i hi
      unfold o
      split
      · rfl
      · exact cut i (by omega)
    have hbase : C N e ≤ 2 * A N e * E3 N e := by
      have hh := ih (N/2) (by omega) (fun i => e (2*i)) (fun i => hen (2*i))
        (fun i hi => he (2*i) (.inr (by omega)))
      obtain ⟨hm, hg, hc⟩ := dilation N e fun i h => he i (.inl h)
      rw [hm, hg, hc]
      linarith
    have heq : x = fun i => e i + o i := by
      funext i
      dsimp only [e, o]
      split <;> simp
    rw [heq]
    exact parity_step h1 h2 N e o hen hon he ho hbase

end OMA.R_arxiv_2606_27606_R2
