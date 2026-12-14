import OMAStatements.S_mo_117370
import Mathlib

/-!
Take a pair p of orders maximizing the endpoint distance and let alpha be the argument of its
endpoint; all headings lie in [0, S] with S the total turn, and so does alpha. Then take a pair q
maximizing the projection f = sum of len_i cos (heading_i - alpha). Since f q >= f p = |R p| and
|R q| >= f q, the pair q is also a maximizer of the distance. Exchanging two lengths that are in
the wrong order for the projection, or exchanging two adjacent turns at an ascent or at a later
descent of the turn sequence, would strictly increase f: one of the two exchanges moves a heading
strictly closer to alpha, because the two midpoints satisfy m_a < m_b (all turns are positive).
-/

theorem OMA.solution : type_of% @OMA.S_mo_117370.main := by
  intro n turn hpos hsum
  -- general facts
  have hE : ∀ (len : Fin (n + 1) → ℝ) (s : Fin n → ℝ),
      OMA.S_mo_117370.endpointSquared len s =
        (∑ i, len i * Real.cos (OMA.S_mo_117370.heading s i)) ^ 2 +
          (∑ i, len i * Real.sin (OMA.S_mo_117370.heading s i)) ^ 2 := by
    intro len s
    rw [OMA.S_mo_117370.endpointSquared, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    ring
  obtain ⟨D, hD⟩ : ∃ D : (Fin n → ℝ) → ℕ → ℝ,
      ∀ s l, D s l = if h : l < n then s ⟨l, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
  have hhead : ∀ (s : Fin n → ℝ) (m : ℕ) (hm : m < n + 1),
      OMA.S_mo_117370.heading s ⟨m, hm⟩ = ∑ l ∈ Finset.range m, D s l := by
    intro s m hm
    rw [OMA.S_mo_117370.heading]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), s j
        = ∑ j : Fin n, (if j.val < m then D s j.val else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hD, dif_pos j.isLt]
      _ = ∑ l ∈ Finset.range n, (if l < m then D s l else 0) :=
          Fin.sum_univ_eq_sum_range (fun l => if l < m then D s l else 0) n
      _ = ∑ l ∈ Finset.range m, D s l := by
          rw [← Finset.sum_filter]
          congr 1
          ext l
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
  have hrange : ∀ (T : Equiv.Perm (Fin n)) (i : Fin (n + 1)),
      0 ≤ OMA.S_mo_117370.heading (turn ∘ T) i ∧
        OMA.S_mo_117370.heading (turn ∘ T) i ≤ ∑ j, turn j := by
    intro T i
    rw [OMA.S_mo_117370.heading]
    constructor
    · exact Finset.sum_nonneg fun j _ => (hpos _).le
    · calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), (turn ∘ T) j
          ≤ ∑ j, (turn ∘ T) j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => (hpos _).le)
        _ = ∑ j, turn j := Equiv.sum_comp T turn
  have hS0 : 0 ≤ ∑ j, turn j := Finset.sum_nonneg fun j _ => (hpos j).le
  have hlen : ∀ (L : Equiv.Perm (Fin (n + 1))) i, 1 ≤ OMA.S_mo_117370.orderedLength L i := by
    intro L i
    rw [OMA.S_mo_117370.orderedLength]
    have := Nat.cast_nonneg (α := ℝ) (L i).val
    linarith
  -- the maximizer of the distance
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n) =>
    OMA.S_mo_117370.endpointSquared (OMA.S_mo_117370.orderedLength p.1) (turn ∘ p.2))
  obtain ⟨X, hX⟩ : ∃ X : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n) → ℝ, ∀ q, X q =
      ∑ i, OMA.S_mo_117370.orderedLength q.1 i *
        Real.cos (OMA.S_mo_117370.heading (turn ∘ q.2) i) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n) → ℝ, ∀ q, Y q =
      ∑ i, OMA.S_mo_117370.orderedLength q.1 i *
        Real.sin (OMA.S_mo_117370.heading (turn ∘ q.2) i) := ⟨_, fun _ => rfl⟩
  have hEXY : ∀ q : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n),
      OMA.S_mo_117370.endpointSquared (OMA.S_mo_117370.orderedLength q.1) (turn ∘ q.2) =
        X q ^ 2 + Y q ^ 2 := by
    intro q
    rw [hE, hX, hY]
  have hX0 : 0 < X p := by
    have hterm : ∀ i, 0 ≤ OMA.S_mo_117370.orderedLength p.1 i *
        Real.cos (OMA.S_mo_117370.heading (turn ∘ p.2) i) := fun i =>
      mul_nonneg (by linarith [hlen p.1 i])
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hrange p.2 i).1, Real.pi_pos],
          by linarith [(hrange p.2 i).2]⟩)
    have h0 : OMA.S_mo_117370.orderedLength p.1 ⟨0, by omega⟩ *
        Real.cos (OMA.S_mo_117370.heading (turn ∘ p.2) ⟨0, by omega⟩) ≤ X p := by
      rw [hX]
      exact Finset.single_le_sum (f := fun i => OMA.S_mo_117370.orderedLength p.1 i *
        Real.cos (OMA.S_mo_117370.heading (turn ∘ p.2) i)) (fun i _ => hterm i)
        (Finset.mem_univ _)
    rw [hhead, Finset.sum_range_zero, Real.cos_zero, mul_one] at h0
    linarith [hlen p.1 ⟨0, by omega⟩]
  have hY0 : 0 ≤ Y p := by
    rw [hY]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlen p.1 i])
      (Real.sin_nonneg_of_nonneg_of_le_pi (hrange p.2 i).1
        (by linarith [(hrange p.2 i).2, Real.pi_pos]))
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = ⟨X p, Y p⟩ := ⟨_, rfl⟩
  have hzre : z.re = X p := by rw [hzdef]
  have hzim : z.im = Y p := by rw [hzdef]
  have hz : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcr : Real.cos (Complex.arg z) * ‖z‖ = X p := by
    rw [Complex.cos_arg hz, hzre, div_mul_cancel₀ _ hr.ne']
  have hsr : Real.sin (Complex.arg z) * ‖z‖ = Y p := by
    rw [Complex.sin_arg, hzim, div_mul_cancel₀ _ hr.ne']
  have hnorm : ‖z‖ ^ 2 = X p ^ 2 + Y p ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
    ring
  have hα0 : 0 ≤ Complex.arg z := by
    rw [Complex.arg_nonneg_iff, hzim]
    exact hY0
  have hαpi : Complex.arg z ≤ Real.pi / 2 := by
    rw [Complex.arg_le_pi_div_two_iff, hzre]
    exact Or.inl hX0.le
  have hαS : Complex.arg z ≤ ∑ j, turn j := by
    by_contra hlt
    rw [not_le] at hlt
    have hsinneg : Real.sin ((∑ j, turn j) - Complex.arg z) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
    have key : Real.sin (∑ j, turn j) * X p - Real.cos (∑ j, turn j) * Y p =
        ∑ i, OMA.S_mo_117370.orderedLength p.1 i *
          Real.sin ((∑ j, turn j) - OMA.S_mo_117370.heading (turn ∘ p.2) i) := by
      rw [hX, hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sin_sub]
      ring
    have hnn : 0 ≤ ∑ i, OMA.S_mo_117370.orderedLength p.1 i *
        Real.sin ((∑ j, turn j) - OMA.S_mo_117370.heading (turn ∘ p.2) i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlen p.1 i])
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hrange p.2 i).2])
          (by linarith [(hrange p.2 i).1, Real.pi_pos]))
    have hprod : Real.sin ((∑ j, turn j) - Complex.arg z) * ‖z‖ =
        Real.sin (∑ j, turn j) * X p - Real.cos (∑ j, turn j) * Y p := by
      rw [Real.sin_sub, ← hcr, ← hsr]
      ring
    have := mul_neg_of_neg_of_pos hsinneg hr
    linarith
  -- the projection
  obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n) → ℝ, ∀ q, f q =
      ∑ i, OMA.S_mo_117370.orderedLength q.1 i *
        Real.cos (OMA.S_mo_117370.heading (turn ∘ q.2) i - Complex.arg z) := ⟨_, fun _ => rfl⟩
  have hf2 : ∀ L T, f (L, T) = ∑ i, OMA.S_mo_117370.orderedLength L i *
      Real.cos (OMA.S_mo_117370.heading (turn ∘ T) i - Complex.arg z) := fun L T => hf (L, T)
  have hfXY : ∀ q, f q = X q * Real.cos (Complex.arg z) + Y q * Real.sin (Complex.arg z) := by
    intro q
    rw [hf, hX, hY, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.cos_sub]
    ring
  have hfp : f p = ‖z‖ := by
    have h1 : f p * ‖z‖ = ‖z‖ * ‖z‖ := by
      rw [hfXY]
      linear_combination X p * hcr + Y p * hsr - hnorm
    exact mul_right_cancel₀ hr.ne' h1
  obtain ⟨q, hq⟩ := Finite.exists_max f
  have hfq : ‖z‖ ≤ f q := hfp ▸ hq p
  have hEq : ∀ y : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin n),
      OMA.S_mo_117370.endpointSquared (OMA.S_mo_117370.orderedLength y.1) (turn ∘ y.2) ≤
        OMA.S_mo_117370.endpointSquared (OMA.S_mo_117370.orderedLength q.1) (turn ∘ q.2) := by
    intro y
    refine le_trans (hp y) ?_
    show OMA.S_mo_117370.endpointSquared (OMA.S_mo_117370.orderedLength p.1) (turn ∘ p.2) ≤ _
    rw [hEXY, hEXY]
    have hsc := Real.sin_sq_add_cos_sq (Complex.arg z)
    have e : (X q * Real.cos (Complex.arg z) + Y q * Real.sin (Complex.arg z)) ^ 2 +
        (X q * Real.sin (Complex.arg z) - Y q * Real.cos (Complex.arg z)) ^ 2 =
        (X q ^ 2 + Y q ^ 2) * (Real.sin (Complex.arg z) ^ 2 + Real.cos (Complex.arg z) ^ 2) := by
      ring
    rw [hsc, mul_one, ← hfXY] at e
    nlinarith [mul_self_le_mul_self hr.le hfq,
      sq_nonneg (X q * Real.sin (Complex.arg z) - Y q * Real.cos (Complex.arg z))]
  have hcoslt : ∀ x y : ℝ, |x - Complex.arg z| < |y - Complex.arg z| →
      |y - Complex.arg z| ≤ Real.pi → Real.cos (y - Complex.arg z) < Real.cos (x - Complex.arg z) := by
    intro x y h1 h2
    rw [← Real.cos_abs (x - Complex.arg z), ← Real.cos_abs (y - Complex.arg z)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h2 h1
  refine ⟨q.1, q.2, ?_, ⟨Complex.arg z, ⟨hα0, hαS⟩, ?_⟩, fun L T => hEq (L, T)⟩
  · -- the turns decrease then increase
    intro i j k hij hjk
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    obtain ⟨hji, hjk'⟩ := hcon
    have hDv : ∀ x : Fin n, D (turn ∘ q.2) x.val = (turn ∘ q.2) x := by
      intro x
      rw [hD, dif_pos x.isLt]
    have hDpos : ∀ m, m < n → 0 < D (turn ∘ q.2) m := by
      intro m hm
      rw [hD, dif_pos hm]
      exact hpos _
    have hDnn : ∀ m, 0 ≤ D (turn ∘ q.2) m := by
      intro m
      rw [hD]
      split_ifs
      · exact (hpos _).le
      · exact le_rfl
    have hasc : ∀ (g : ℕ → ℝ) (x y : ℕ), x ≤ y → g x < g y →
        ∃ a, x ≤ a ∧ a < y ∧ g a < g (a + 1) := by
      intro g x y hxy hlt
      by_contra hne
      have key : ∀ d, x + d ≤ y → g (x + d) ≤ g x := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : ¬ g (x + d) < g (x + d + 1) := fun h => hne ⟨x + d, by omega, by omega, h⟩
          rw [not_lt] at h2
          show g (x + d + 1) ≤ g x
          linarith
      have := key (y - x) (by omega)
      rw [Nat.add_sub_cancel' hxy] at this
      linarith
    obtain ⟨a, ha1, ha2, ha3⟩ := hasc (D (turn ∘ q.2)) i.val j.val (le_of_lt hij)
      (by rw [hDv, hDv]; exact hji)
    obtain ⟨b, hb1, hb2, hb3⟩ := hasc (fun m => -D (turn ∘ q.2) m) j.val k.val (le_of_lt hjk)
      (by simp only [hDv]; linarith)
    simp only [neg_lt_neg_iff] at hb3
    have hkn := k.isLt
    have hjn := j.isLt
    obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ m, H m = ∑ l ∈ Finset.range m, D (turn ∘ q.2) l :=
      ⟨_, fun _ => rfl⟩
    have hHsucc : ∀ m, H (m + 1) = H m + D (turn ∘ q.2) m := by
      intro m
      rw [hH, hH, Finset.sum_range_succ]
    have hHmono : ∀ x y, x ≤ y → H x ≤ H y := by
      intro x y hxy
      rw [hH, hH]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hxy)
        (fun l _ _ => hDnn l)
    have hHb : ∀ m (hm : m < n + 1), 0 ≤ H m ∧ H m ≤ ∑ j, turn j := by
      intro m hm
      rw [hH, ← hhead (turn ∘ q.2) m hm]
      exact hrange q.2 ⟨m, hm⟩
    have hHswap : ∀ c (hc : c + 1 < n) m,
        ∑ l ∈ Finset.range m,
          D (turn ∘ ((Equiv.swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) l =
          H m + if m = c + 1 then D (turn ∘ q.2) (c + 1) - D (turn ∘ q.2) c else 0 := by
      intro c hc m
      have hv1 : D (turn ∘ ((Equiv.swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) c =
          D (turn ∘ q.2) (c + 1) := by
        rw [hD, hD, dif_pos (by omega : c < n), dif_pos hc]
        simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_left]
      have hv2 : D (turn ∘ ((Equiv.swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2))
          (c + 1) = D (turn ∘ q.2) c := by
        rw [hD, hD, dif_pos (by omega : c < n), dif_pos hc]
        simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_right]
      have hv3 : ∀ l, l ≠ c → l ≠ c + 1 →
          D (turn ∘ ((Equiv.swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2)) l =
            D (turn ∘ q.2) l := by
        intro l h1 h2
        rw [hD, hD]
        by_cases hl : l < n
        · rw [dif_pos hl, dif_pos hl]
          have hne1 : (⟨l, hl⟩ : Fin n) ≠ ⟨c, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          have hne2 : (⟨l, hl⟩ : Fin n) ≠ ⟨c + 1, hc⟩ := fun h => h2 (congrArg Fin.val h)
          simp only [Function.comp_apply, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · rw [dif_neg hl, dif_neg hl]
      induction m with
      | zero =>
        rw [Finset.sum_range_zero, hH, Finset.sum_range_zero,
          if_neg (show ¬ (0 = c + 1) by omega), add_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, hHsucc]
        by_cases h1 : m = c
        · rw [h1, hv1, if_neg (show ¬ (c = c + 1) by omega), if_pos rfl]
          ring
        · by_cases h2 : m = c + 1
          · rw [h2, hv2, if_pos rfl, if_neg (show ¬ (c + 1 + 1 = c + 1) by omega)]
            ring
          · rw [hv3 m h1 h2, if_neg h2, if_neg (show ¬ (m + 1 = c + 1) by omega)]
            ring
    have hswapf : ∀ c (hc : c + 1 < n),
        f (q.1, (Equiv.swap (⟨c, by omega⟩ : Fin n) ⟨c + 1, hc⟩).trans q.2) - f q =
          OMA.S_mo_117370.orderedLength q.1 ⟨c + 1, by omega⟩ *
            (Real.cos (H c + D (turn ∘ q.2) (c + 1) - Complex.arg z) -
              Real.cos (H c + D (turn ∘ q.2) c - Complex.arg z)) := by
      intro c hc
      rw [hf q, hf2, ← Finset.sum_sub_distrib,
        Fintype.sum_eq_single (⟨c + 1, by omega⟩ : Fin (n + 1))]
      · rw [hhead, hhead, hHswap c hc, if_pos rfl, ← hH, hHsucc]
        rw [show H c + D (turn ∘ q.2) c + (D (turn ∘ q.2) (c + 1) - D (turn ∘ q.2) c) -
          Complex.arg z = H c + D (turn ∘ q.2) (c + 1) - Complex.arg z by ring]
        ring
      · intro x hx
        obtain ⟨m, hm⟩ := x
        have hne : m ≠ c + 1 := fun h => hx (Fin.ext h)
        rw [hhead, hhead, hHswap c hc, if_neg hne, ← hH, add_zero, sub_self]
    have hab : a + 1 ≤ b := by omega
    have hmid : H a + (D (turn ∘ q.2) a + D (turn ∘ q.2) (a + 1)) / 2 <
        H b + (D (turn ∘ q.2) b + D (turn ∘ q.2) (b + 1)) / 2 := by
      have hDa := hDpos a (by omega)
      have hDb1 := hDnn (b + 1)
      rcases (show b = a + 1 ∨ a + 2 ≤ b by omega) with h | h
      · rw [h, hHsucc]
        linarith [hDpos (a + 1 + 1) (by omega)]
      · have h3 := hHmono (a + 1 + 1) b (by omega)
        rw [hHsucc, hHsucc] at h3
        linarith [hDnn b, hDnn (a + 1)]
    rcases lt_or_ge (H a + (D (turn ∘ q.2) a + D (turn ∘ q.2) (a + 1)) / 2) (Complex.arg z)
      with hα | hα
    · -- exchange at the ascent
      obtain ⟨hb1, hb1'⟩ := hHb (a + 1) (by omega)
      rw [hHsucc] at hb1 hb1'
      have hold : |H a + D (turn ∘ q.2) a - Complex.arg z| =
          Complex.arg z - (H a + D (turn ∘ q.2) a) := by
        rw [abs_of_neg (by linarith)]
        ring
      have hlt : |H a + D (turn ∘ q.2) (a + 1) - Complex.arg z| <
          |H a + D (turn ∘ q.2) a - Complex.arg z| := by
        rw [hold, abs_lt]
        constructor <;> linarith
      have hle : |H a + D (turn ∘ q.2) a - Complex.arg z| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos]
      have hc := hcoslt _ _ hlt hle
      have hdiff := hswapf a (by omega)
      have hqq := hq (q.1, (Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, by omega⟩).trans q.2)
      have hl := hlen q.1 ⟨a + 1, by omega⟩
      have := mul_pos (lt_of_lt_of_le one_pos hl) (sub_pos.2 hc)
      linarith
    · -- exchange at the descent
      obtain ⟨hb1, hb1'⟩ := hHb (b + 1) (by omega)
      rw [hHsucc] at hb1 hb1'
      have hold : |H b + D (turn ∘ q.2) b - Complex.arg z| =
          H b + D (turn ∘ q.2) b - Complex.arg z := by
        rw [abs_of_pos (by linarith)]
      have hlt : |H b + D (turn ∘ q.2) (b + 1) - Complex.arg z| <
          |H b + D (turn ∘ q.2) b - Complex.arg z| := by
        rw [hold, abs_lt]
        constructor <;> linarith
      have hle : |H b + D (turn ∘ q.2) b - Complex.arg z| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith [Real.pi_pos]
      have hc := hcoslt _ _ hlt hle
      have hdiff := hswapf b (by omega)
      have hqq := hq (q.1, (Equiv.swap (⟨b, by omega⟩ : Fin n) ⟨b + 1, by omega⟩).trans q.2)
      have hl := hlen q.1 ⟨b + 1, by omega⟩
      have := mul_pos (lt_of_lt_of_le one_pos hl) (sub_pos.2 hc)
      linarith
  · -- the lengths are ordered by projection
    intro i j hc
    by_contra hl
    rw [not_le] at hl
    have hij : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hc
    have hdiff : f ((Equiv.swap i j).trans q.1, q.2) - f q =
        (OMA.S_mo_117370.orderedLength q.1 i - OMA.S_mo_117370.orderedLength q.1 j) *
          (Real.cos (OMA.S_mo_117370.heading (turn ∘ q.2) j - Complex.arg z) -
            Real.cos (OMA.S_mo_117370.heading (turn ∘ q.2) i - Complex.arg z)) := by
      rw [hf q, hf2, ← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
      · simp only [OMA.S_mo_117370.orderedLength, Equiv.trans_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        ring
      · intro x hx
        simp only [OMA.S_mo_117370.orderedLength, Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, sub_self]
    have hqq := hq ((Equiv.swap i j).trans q.1, q.2)
    have := mul_pos (sub_pos.2 hl) (sub_pos.2 hc)
    linarith
