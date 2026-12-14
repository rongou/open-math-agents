import OMAStatements.S_mo_506593

/-!
# Concentrating sparsity by grouping adjacent terms

A negative answer to Mizar, MathOverflow 506593.
Source: https://mathoverflow.net/questions/506593
Credit: @jacklarmer
Tool: Codex (gpt-6.2-astra)

The ternary weights adapt the fixed-parameter digit example suggested by Mizar.
-/


namespace MO506593

def q0 (i : ℕ) : ℕ :=
  if h : i = 0 then 0 else q0 (i / 3) + (if i % 3 = 1 then 1 else 0)
termination_by i
decreasing_by omega

noncomputable def q1 (s : ℝ) (i : ℕ) : ℝ := s ^ q0 i

noncomputable def q2 (f : ℕ → ℝ) (h k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, f (h + i)

@[simp] theorem ones_zero : q0 0 = 0 := by rw [q0]; simp

@[simp] theorem ones_mul_three (q : ℕ) : q0 (3*q) = q0 q := by
  by_cases h : q = 0
  · simp [h]
  · conv_lhs => rw [q0]
    have h0 : 3*q ≠ 0 := by omega
    simp [h0]

@[simp] theorem ones_mul_three_add_one (q : ℕ) : q0 (3*q + 1) = q0 q + 1 := by
  conv_lhs => rw [q0]
  have hdiv : (3*q+1)/3 = q := by omega
  have hmod : (3*q+1)%3 = 1 := by omega
  simp [hdiv, hmod]

@[simp] theorem ones_mul_three_add_two (q : ℕ) : q0 (3*q + 2) = q0 q := by
  conv_lhs => rw [q0]
  have hdiv : (3*q+2)/3 = q := by omega
  have hmod : (3*q+2)%3 = 2 := by omega
  simp [hdiv, hmod]

theorem q3 (q : ℕ) :
    q0 q ≤ q0 (q+1) + 1 ∧ q0 (q+1) ≤ q0 q + 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨r, hqr⟩ : ∃ r : ℕ, q = 3*r ∨ q = 3*r+1 ∨ q = 3*r+2 := by
      exact ⟨q/3, by omega⟩
    rcases hqr with hq | hq | hq
    · subst q
      simp
      omega
    · subst q
      change q0 (3*r+1) ≤ q0 (3*r+2) + 1 ∧ q0 (3*r+2) ≤ q0 (3*r+1) + 1
      simp
      omega
    · have hr : r < q := by omega
      have hi := ih r hr
      have he : q+1 = 3*(r+1) := by omega
      rw [he, hq, ones_mul_three_add_two, ones_mul_three]
      exact hi

theorem q4 {a b : ℕ} (hab : a ≤ b) :
    q0 a ≤ q0 b + (b-a) ∧ q0 b ≤ q0 a + (b-a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := q3 b
    omega

theorem q5 (f : ℕ → ℝ) (h a b : ℕ) :
    q2 f h (a+b) = q2 f h a + q2 f (h+a) b := by
  simp [q2, Finset.sum_range_add, Nat.add_assoc]

theorem q6 (s : ℝ) (q r : ℕ) :
    q2 (q1 s) (q*3^r) (3^r) = q1 s q * (2+s)^r := by
  induction r generalizing q with
  | zero => simp [q2]
  | succ r ih =>
    have hlen : 3^(r+1) = 3^r + (3^r + 3^r) := by ring
    have hpos : q*3^(r+1) = (3*q)*3^r := by ring
    rw [hpos, hlen, q5, q5]
    have h1 : 3*q*3^r + 3^r = (3*q+1)*3^r := by ring
    have h2 : (3*q+1)*3^r + 3^r = (3*q+2)*3^r := by ring
    rw [h1, h2, ih, ih, ih]
    simp [q1, pow_succ]
    ring

end MO506593

namespace MO506593

/-- A moment estimate for the ternary construction. At some scale at least
    `m`, few squared weights reach `δ` times their mean. -/
theorem q7 {s δ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ)
    (m : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hmoment : ∀ N : ℕ, ∑ i ∈ Finset.range (3 ^ N), g i = (2 + s) ^ N) :
    ∃ N : ℕ, m ≤ 3 ^ N ∧
      (((Finset.range (3 ^ N)).filter
        (fun i => δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2)).card : ℝ) ≤
        δ * (3 : ℝ) ^ N := by
  classical
  let u := Real.sqrt ((2 + s ^ 2) / 3)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have husq : u ^ 2 = (2 + s ^ 2) / 3 := Real.sq_sqrt (by positivity)
  let q := (2 + s) / (3 * u)
  have hq : 0 < q := div_pos (by positivity) (by positivity)
  have hq1 : q < 1 := by
    apply (div_lt_one (by positivity : 0 < 3 * u)).2
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs1)]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, q ^ K < δ * Real.sqrt δ :=
    exists_pow_lt_of_lt_one (mul_pos hδ (Real.sqrt_pos.2 hδ)) hq1
  let N := K + m
  have hN : q ^ N ≤ δ * Real.sqrt δ :=
    (pow_le_pow_of_le_one hq.le hq1.le (show K ≤ N by dsimp [N]; omega)).trans hK.le
  refine ⟨N, ?_, ?_⟩
  · exact le_trans (show m ≤ N by dsimp [N]; omega)
      (Nat.lt_pow_self (n := N) (by decide : 1 < 3)).le
  let T := (Finset.range (3 ^ N)).filter
    (fun i => δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2)
  let c := Real.sqrt δ * u ^ N
  have hc : 0 < c := mul_pos (Real.sqrt_pos.2 hδ) (pow_pos hu _)
  have hc2 : c ^ 2 = δ * ((2 + s ^ 2) / 3) ^ N := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hδ.le, ← pow_mul, Nat.mul_comm, pow_mul, husq]
  have hmarkov : (T.card : ℝ) * c ≤ (2 + s) ^ N := by
    calc
      (T.card : ℝ) * c = ∑ _i ∈ T, c := by simp
      _ ≤ ∑ i ∈ T, g i := Finset.sum_le_sum (fun i hi => by
        have ht := (Finset.mem_filter.mp hi).2
        change δ * ((2 + s ^ 2) / 3) ^ N ≤ (g i) ^ 2 at ht
        rw [← hc2] at ht
        exact (sq_le_sq₀ hc.le (hg i)).mp ht)
      _ ≤ ∑ i ∈ Finset.range (3 ^ N), g i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hg i)
      _ = _ := hmoment N
  have hpow : (2 + s) ^ N ≤ δ * Real.sqrt δ * (3 * u) ^ N := by
    dsimp [q] at hN
    rw [div_pow] at hN
    exact (div_le_iff₀ (by positivity)).mp hN
  apply (le_of_mul_le_mul_right · hc)
  change (T.card : ℝ) * c ≤ δ * (3 : ℝ) ^ N * c
  calc
    _ ≤ _ := hmarkov
    _ ≤ _ := hpow
    _ = _ := by dsimp [c]; rw [mul_pow]; ring

end MO506593

namespace MO506593

open Filter Topology in
theorem q8 {m : ℕ} (_hm : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ (a b : ℕ), b ≤ a + 7*m → (s^2)^a ≤ 2*(s^2)^b := by
  have hpow : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), (1 / 2 : ℝ) < (s ^ 2) ^ (7 * m) :=
    ((continuousAt_id.pow 2).pow (7 * m)).eventually (eventually_gt_nhds (by norm_num))
  have h : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), (0 < s ∧ (1 / 2 : ℝ) < (s ^ 2) ^ (7 * m)) ∧ s < 1 :=
    ((eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).and hpow).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  obtain ⟨s, ⟨hs, hp⟩, hs₁⟩ := h.exists
  have hwidth : 1 ≤ 2 * (s^2)^(7*m) := by linarith
  refine ⟨s, hs, hs₁, ?_⟩
  intro a b hab
  have hmono : (s^2)^(a+7*m) ≤ (s^2)^b :=
    pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hs.le hs₁.le) hab
  rw [pow_add] at hmono
  calc
    (s^2)^a = (s^2)^a * 1 := (mul_one _).symm
    _ ≤ (s^2)^a * (2*(s^2)^(7*m)) := by gcongr
    _ = 2 * ((s^2)^a * (s^2)^(7*m)) := by ring
    _ ≤ 2*(s^2)^b := by gcongr

end MO506593

open Finset

namespace MO506593

private theorem q9 (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) (a n : ℕ) :
    0 ≤ q2 f a n :=
  Finset.sum_nonneg (fun _ _ ↦ hf _)

private theorem q10 (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {a b p q : ℕ}
    (hab : a ≤ b) (hend : b + p ≤ a + q) :
    q2 f b p ≤ q2 f a q := by
  let l := b - a
  let u := (a + q) - (b + p)
  have hl : a+l = b := by dsimp [l]; omega
  have hq : q = (l + p) + u := by dsimp [l,u]; omega
  rw [hq, q5, q5, hl]
  linarith [q9 f hf a l, q9 f hf (a+(l+p)) u]

private theorem q11 (f : ℕ → ℝ) (d q n : ℕ) :
    q2 f (q*d) (n*d) = ∑ u ∈ range n, q2 f ((q+u)*d) d := by
  induction n with
  | zero => simp [q2]
  | succ n ih =>
    rw [Nat.succ_mul, q5, ih, Finset.sum_range_succ, Nat.add_mul]

private theorem q12 {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ, 2 * 3^r ≤ k ∧ k < 6 * 3^r := by
  let a := k / 2
  have ha : 0 < a := by dsimp [a]; omega
  refine ⟨Nat.log 3 a, ?_, ?_⟩
  · have ht := Nat.pow_log_le_self 3 (Nat.ne_of_gt ha)
    dsimp [a] at ht ⊢
    omega
  · have ht := Nat.lt_pow_succ_log_self (b := 3) (by decide) a
    rw [pow_succ] at ht
    dsimp [a] at ht ⊢
    omega

theorem q13 (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {m : ℕ}
    (_hm : 0 < m)
    (hcells : ∀ (r p q : ℕ), p ≤ q + 7*m → q ≤ p + 7*m →
      q2 f (p * 3^r) (3^r) ≤ 2 * q2 f (q * 3^r) (3^r))
    {h k i j : ℕ} (hk : 0 < k) (hi : i < m) (hj : j < m) :
    q2 f (h+i*k) k ≤ 14 * q2 f (h+j*k) k := by
  by_cases hone : k = 1
  · subst k
    have hc := hcells 0 (h+i) (h+j) (by omega) (by omega)
    simp only [pow_zero, Nat.mul_one] at hc ⊢
    linarith [q9 f hf (h+j) 1]
  obtain ⟨r, hdr, hkr⟩ := q12 (by omega : 2 ≤ k)
  let d := 3^r
  have hd : 0 < d := by dsimp [d]; positivity
  have hkd : k ≤ 6*d := Nat.le_of_lt hkr
  let b := h/d
  let c := fun z : ℕ => (h+z*k)/d
  have hclo (z : ℕ) : b ≤ c z :=
    Nat.div_le_div_right (by omega)
  have hchi (z : ℕ) : c z ≤ b + 6*z := by
    have hle : h+z*k ≤ h+(6*z)*d := by
      have := Nat.mul_le_mul_left z hkd
      nlinarith
    have hdiv := Nat.div_le_div_right (c := d) hle
    simpa [c,b,Nat.add_mul_div_right,hd] using hdiv
  have hleft (z : ℕ) : c z * d ≤ h+z*k := Nat.div_mul_le_self _ _
  have hright (z : ℕ) : h+z*k < (c z+1)*d := by
    simpa [c, Nat.mul_comm] using Nat.lt_mul_div_succ (h+z*k) hd
  have hupper : q2 f (h+i*k) k ≤ q2 f (c i*d) (7*d) := by
    apply q10 f hf (hleft i)
    have hh := hright i
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  have hlower : q2 f ((c j+1)*d) d ≤ q2 f (h+j*k) k := by
    apply q10 f hf (Nat.le_of_lt (hright j))
    have := hleft j
    change 2*d ≤ k at hdr
    nlinarith
  have heach (u : ℕ) (hu : u ∈ range 7) :
      q2 f ((c i+u)*d) d ≤ 2 * q2 f ((c j+1)*d) d := by
    apply hcells r
    · have := hchi i
      have := hclo j
      have := mem_range.mp hu
      omega
    · have := hchi j
      have := hclo i
      omega
  have hsum := Finset.sum_le_sum heach
  rw [← q11] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

end MO506593

namespace OMA.S_mo_506593
open Finset
noncomputable section

private theorem q14 {m : ℕ} (hm : 0 < m) (b : ℕ → ℝ)
    (hb : ∀ i < m, 0 ≤ b i) (hc : ∀ i < m, ∀ j < m, b i ≤ 14*b j) :
    ¬ SparseAt (1/16) m b := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hall (i : ℕ) (hi : i ∈ range m) :
      (1/16 : ℝ) * ((∑ j ∈ range m, b j) / m) ≤ b i := by
    have hi' := mem_range.mp hi
    have hsum : ∑ j ∈ range m, b j ≤ ∑ _j ∈ range m, 14 * b i :=
      sum_le_sum fun j hj => hc j (mem_range.mp hj) i hi'
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    have havg : (∑ j ∈ range m, b j) / m ≤ 14 * b i :=
      (div_le_iff₀ hm').2 (by simpa [mul_comm] using hsum)
    linarith [hb i hi']
  intro hs
  change (((range m).filter _).card : ℝ) ≤ _ at hs
  rw [filter_eq_self.mpr hall, card_range] at hs
  linarith

open MO506593

/-- For each proposed grouping length, a nearly uniform ternary digit q1
has comparable local block sums at every scale and is globally sparse. -/
theorem q15 : ¬ Concentration := by
  classical
  intro h
  obtain ⟨m, hm, δ, hδ, guarantee⟩ := h (1/16) (by norm_num)
  obtain ⟨s, hs, hs1, hratio⟩ := q8 hm
  have weight_pos (u : ℝ) (hu : 0 < u) (i : ℕ) : 0 < q1 u i := by
    unfold q1
    positivity
  have total (u : ℝ) (N : ℕ) :
      ∑ i ∈ range (3^N), q1 u i = (2+u)^N := by
    simpa [q2, q1, ones_zero] using q6 u 0 N
  obtain ⟨N, hmN, hcount⟩ := q7 hs hs1 hδ m (q1 s)
    (fun i => (weight_pos s hs i).le) (total s)
  have hsq (i : ℕ) : q1 (s^2) i = (q1 s i)^2 := by
    simp only [q1, ← pow_mul, Nat.mul_comm 2]
  have hsparse : SparseAt δ (3^N) (q1 (s^2)) := by
    unfold SparseAt
    rw [total]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, div_pow, hsq] using hcount
  obtain ⟨h₀, k, hk, _, hgroup⟩ := guarantee (3^N) (q1 (s^2)) hmN
    (fun i _ => weight_pos _ (sq_pos_of_pos hs) i) hsparse
  have cells (r p q : ℕ) (hp : p ≤ q + 7*m) (hq : q ≤ p + 7*m) :
      q2 (q1 (s^2)) (p*3^r) (3^r) ≤
        2*q2 (q1 (s^2)) (q*3^r) (3^r) := by
    rw [q6, q6]
    have near : q0 q ≤ q0 p + 7*m := by
      rcases le_total p q with hpq | hqp
      · have h₁ := (q4 hpq).2
        omega
      · have h₂ := (q4 hqp).1
        omega
    have hc := hratio (q0 p) (q0 q) near
    have hfac : 0 ≤ (2+s^2)^r := by positivity
    simpa only [q1, mul_assoc] using mul_le_mul_of_nonneg_right hc hfac
  have hn (x : ℕ) : 0 ≤ q1 (s^2) x := (weight_pos _ (sq_pos_of_pos hs) x).le
  apply q14 hm (grouped (q1 (s^2)) h₀ k) _ _ hgroup
  · intro i _
    exact sum_nonneg fun _ _ => hn _
  · intro i hi j hj
    exact q13 (q1 (s^2)) hn hm cells hk hi hj

end
end OMA.S_mo_506593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506593.main) :=
  OMA.S_mo_506593.q15
