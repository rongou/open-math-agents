import OMAStatements.S_oeis_a271942

namespace P
open OMA.S_oeis_a271942 PowerSeries

theorem Z {n k : ℕ} (h : n < k) : n.choose k = 0 := Nat.choose_eq_zero_of_lt h

theorem Av (b : ℕ) (l : List ℕ) : vertFrom b l = 2 * risesFrom b l + b := by
  induction l generalizing b with
  | nil => simp [vertFrom, risesFrom]
  | cons a t ih => simp only [vertFrom, risesFrom, ih]; omega

theorem Aw (l : List ℕ) : semiperimeter l = l.length + upSteps l := by
  unfold semiperimeter perimeter upSteps; rw [Av]; omega

/-- Bargraphs of width w with U up steps. -/
noncomputable def bc (w U : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.length = w ∧ upSteps l = U}

theorem Ax (k m : ℕ) (hk : 1 ≤ k) : T (m + k) k = bc k m := by
  unfold T bc; congr 1; ext l; simp only [Set.mem_ofPred_eq, IsBargraph, Aw]
  constructor
  · rintro ⟨⟨_, hpos⟩, hlen, hs⟩; exact ⟨hpos, hlen, by omega⟩
  · rintro ⟨hpos, hlen, hu⟩
    refine ⟨⟨?_, hpos⟩, hlen, by omega⟩
    rintro rfl; simp at hlen; omega

theorem TB (n k : ℕ) (h : k ≤ n) : T n k = B n (n - k) := by
  unfold T B; congr 1; ext l; simp only [Set.mem_ofPred_eq, Aw]
  constructor
  · rintro ⟨hb, hlen, hs⟩; exact ⟨hb, hs, by omega⟩
  · rintro ⟨hb, hs, hu⟩; exact ⟨hb, by omega, hs⟩

theorem Ay (d j : ℕ) (h : j ≤ d) : B (d + 2) (j + 1) = T ((j + 1) + (d + 1 - j)) (d + 1 - j) := by
  rw [TB _ _ (by omega), show j + 1 + (d + 1 - j) = d + 2 by omega,
    show d + 2 - (d + 1 - j) = j + 1 by omega]

theorem Az (n : ℕ) :
    ((1 - X : PowerSeries ℚ) ^ (n + 1))⁻¹ = mk fun i => (Nat.choose (n + i) n : ℚ) := by
  rw [← mk_one_pow_eq_mk_choose_add, PowerSeries.inv_eq_iff_mul_eq_one]
  · rw [← mul_pow, mk_one_mul_one_sub_eq_one, one_pow]
  · simp

theorem Ba (n m : ℕ) (c : ℕ → ℚ) :
    coeff m ((∑ k ∈ Finset.range (n + 1), c k • (X : PowerSeries ℚ) ^ k) *
      ((1 - X : PowerSeries ℚ) ^ (n + 1))⁻¹) =
      ∑ k ∈ Finset.range (n + 1), c k * (if k ≤ m then (Nat.choose (n + (m - k)) n : ℚ) else 0) := by
  rw [Az, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, map_smul, coeff_X_pow_mul', smul_eq_mul]
  split_ifs <;> simp [coeff_mk]

theorem Bb (n m : ℕ) : hilbert n m =
    ∑ k ∈ Finset.range (n + 1), (narayana (n + 1) (k + 1) : ℚ) *
      (if k ≤ m then (Nat.choose (n + (m - k)) n : ℚ) else 0) := by
  unfold hilbert rowPoly; exact Ba n m _

theorem Bc (k : ℕ) : NPoly (k + 1) = rowPoly k := by
  unfold NPoly rowPoly
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun i _ => ?_
  simp [Nat.add_comm 1 i]

theorem Bd (k m : ℕ) :
    ((∑ j ∈ Finset.Icc 1 (k + 1), narayana (k + 1) j * (m + 1 + (k + 1) - j - 1).choose k : ℕ) : ℚ) =
    ∑ i ∈ Finset.range (k + 1), (narayana (k + 1) (i + 1) : ℚ) *
      (if i ≤ m then (Nat.choose (k + (m - i)) k : ℚ) else 0) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  push_cast
  refine Finset.sum_congr (by simp) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.add_comm 1 i]
  by_cases h : i ≤ m
  · rw [if_pos h, show m + 1 + (k + 1) - (i + 1) - 1 = k + (m - i) by omega]
  · rw [if_neg h, Z (by omega)]; simp


/-- Lists of length w, positive entries, with rises from b equal to s. -/
def Co : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, s => if s = 0 then {[]} else ∅
  | w + 1, b, s => (Finset.Icc 1 (b + s)).biUnion fun a =>
      (Co w a (s - (a - b))).map ⟨List.cons a, List.cons_injective⟩

theorem Be (w b s : ℕ) (l : List ℕ) :
    l ∈ Co w b s ↔ (∀ x ∈ l, 0 < x) ∧ l.length = w ∧ risesFrom b l = s := by
  induction w generalizing b s l with
  | zero =>
    cases l with
    | nil => simp only [Co]; split_ifs with h <;> simp [h, risesFrom] <;> omega
    | cons a t => simp only [Co]; split_ifs <;> simp
  | succ w ih =>
    cases l with
    | nil => simp [Co]
    | cons a t =>
      simp only [Co, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
        List.cons.injEq, Finset.mem_Icc, List.mem_cons, forall_eq_or_imp, List.length_cons,
        risesFrom]
      constructor
      · rintro ⟨a', ⟨h1, h2⟩, t', ht', rfl, rfl⟩
        rw [ih] at ht'
        obtain ⟨hp, hl, hr⟩ := ht'
        exact ⟨⟨by omega, hp⟩, by omega, by omega⟩
      · rintro ⟨⟨ha, hp⟩, hl, hr⟩
        refine ⟨a, ⟨by omega, by omega⟩, t, ?_, rfl, rfl⟩
        rw [ih]; exact ⟨hp, by omega, by omega⟩

/-- The count. -/
def Cn (w b s : ℕ) : ℕ := (Co w b s).card

theorem Bf (w b s : ℕ) :
    Cn (w + 1) b s = ∑ a ∈ Finset.Icc 1 (b + s), Cn w a (s - (a - b)) := by
  unfold Cn; rw [Co, Finset.card_biUnion]
  · simp
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨t1, _, rfl⟩ := h1
    obtain ⟨t2, _, h⟩ := h2
    exact hxy (List.cons.inj h).1.symm

theorem Bg (w U : ℕ) : bc w U = Cn w 0 U := by
  unfold bc Cn
  rw [← Set.ncard_coe_finset]; congr 1; ext l
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Be, upSteps]

theorem Bh (w s : ℕ) : Cn (w + 1) 0 (s + 1) = Cn (w + 1) 1 s := by
  rw [Bf, Bf, show 0 + (s + 1) = 1 + s by omega]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha; congr 1; omega

theorem Bi (w b : ℕ) : Cn (w + 1) b 0 = ∑ a ∈ Finset.Icc 1 b, Cn w a 0 := by
  rw [Bf]; simp

theorem Bj (w b s : ℕ) : (Cn (w + 1) b (s + 1) : ℚ) =
    Cn (w + 1) (b + 1) s + ∑ a ∈ Finset.Icc 1 b, ((Cn w a (s + 1) : ℚ) - Cn w a s) := by
  rw [Bf, Bf, show b + 1 + s = b + (s + 1) by omega]
  push_cast
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have : Finset.Icc 1 b = (Finset.Icc 1 (b + (s + 1))).filter (· ≤ b) := by
    ext a; simp; omega
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  split_ifs with h
  · congr 3 <;> omega
  · rw [show s + 1 - (a - b) = s - (a - (b + 1)) by omega]; ring


/-- Coefficients of the closed form. -/
noncomputable def E (w a c : ℕ) : ℚ :=
  ((c : ℚ) + 1) / ((a : ℚ) + 1) * ((w + 1 + a).choose a : ℚ) * ((w + 1).choose (a + c + 2) : ℚ)

/-- Double sum in the binomial basis. -/
noncomputable def F (M : ℕ) (e : ℕ → ℕ → ℚ) (b s : ℕ) : ℚ :=
  ∑ γ ∈ Finset.range M, ∑ α ∈ Finset.range M, e α γ * (b.choose γ : ℚ) * (s.choose α : ℚ)

theorem Bk (f : ℕ → ℚ) (n s : ℕ) (h : f n = 0) :
    ∑ α ∈ Finset.range n, f α * ((s + 1).choose α : ℚ) =
      ∑ α ∈ Finset.range n, (f α + f (α + 1)) * (s.choose α : ℚ) := by
  cases n with
  | zero => simp
  | succ m =>
    have e1 : ∑ α ∈ Finset.range (m + 1), f α * ((s + 1).choose α : ℚ) =
        ∑ k ∈ Finset.range m, (f (k + 1) * (s.choose k : ℚ) + f (k + 1) * (s.choose (k + 1) : ℚ))
          + f 0 := by
      rw [Finset.sum_range_succ']; simp [Nat.choose_succ_succ', mul_add]
    have e2 : ∑ α ∈ Finset.range (m + 1), (f α + f (α + 1)) * (s.choose α : ℚ) =
        ∑ α ∈ Finset.range (m + 1), f α * (s.choose α : ℚ) +
          ∑ α ∈ Finset.range (m + 1), f (α + 1) * (s.choose α : ℚ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ α ∈ Finset.range (m + 1), f α * (s.choose α : ℚ) =
        ∑ k ∈ Finset.range m, f (k + 1) * (s.choose (k + 1) : ℚ) + f 0 := by
      rw [Finset.sum_range_succ']; simp
    have e4 : ∑ α ∈ Finset.range (m + 1), f (α + 1) * (s.choose α : ℚ) =
        ∑ k ∈ Finset.range m, f (k + 1) * (s.choose k : ℚ) := by
      rw [Finset.sum_range_succ, h]; simp
    rw [e1, e2, e3, e4, Finset.sum_add_distrib]; ring

theorem Bl (M : ℕ) (e : ℕ → ℕ → ℚ) (b s : ℕ) (h : ∀ γ, e M γ = 0) :
    F M e b (s + 1) = F M (fun α γ => e α γ + e (α + 1) γ) b s := by
  unfold F
  refine Finset.sum_congr rfl fun γ _ => ?_
  have := Bk (fun α => e α γ * (b.choose γ : ℚ)) M s (by simp [h])
  rw [this]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem Bm (M : ℕ) (e : ℕ → ℕ → ℚ) (b s : ℕ) (h : ∀ α, e α M = 0) :
    F M e (b + 1) s = F M (fun α γ => e α γ + e α (γ + 1)) b s := by
  unfold F
  rw [Finset.sum_comm, Finset.sum_comm (f := fun γ α => (e α γ + e α (γ + 1)) * _ * _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := Bk (fun γ => e α γ * (s.choose α : ℚ)) M b (by simp [h])
  calc _ = ∑ γ ∈ Finset.range M, e α γ * (s.choose α : ℚ) * ((b + 1).choose γ : ℚ) :=
        Finset.sum_congr rfl fun γ _ => by ring
    _ = _ := by rw [this]; exact Finset.sum_congr rfl fun γ _ => by ring

theorem Bn (b g : ℕ) : ∑ a ∈ Finset.range (b + 1), (a.choose g : ℚ) = ((b + 1).choose (g + 1) : ℚ) := by
  induction b with
  | zero =>
    rcases g with _ | g
    · simp
    · simp [Nat.choose_eq_zero_of_lt (show 1 < g + 1 + 1 by omega)]
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (b + 1)]; push_cast; ring

theorem Bo (g : ℕ → ℚ) (n b : ℕ) (h : g n = 0) :
    ∑ γ ∈ Finset.range (n + 1), g γ * (b.choose (γ + 1) : ℚ) =
      ∑ γ ∈ Finset.range (n + 1), (if γ = 0 then 0 else g (γ - 1)) * (b.choose γ : ℚ) := by
  rw [Finset.sum_range_succ, h, Finset.sum_range_succ']
  simp

theorem Bp (n : ℕ) (e : ℕ → ℕ → ℚ) (b s : ℕ) (h : ∀ α, e α n = 0) :
    ∑ a ∈ Finset.range (b + 1), F (n + 1) e a s =
      F (n + 1) (fun α γ => (if γ = 0 then 0 else e α (γ - 1)) + e α γ) b s := by
  unfold F
  have h1 : ∀ α γ, ∑ a ∈ Finset.range (b + 1), e α γ * (a.choose γ : ℚ) * (s.choose α : ℚ) =
      e α γ * (s.choose α : ℚ) * (b.choose γ : ℚ) +
        e α γ * (s.choose α : ℚ) * (b.choose (γ + 1) : ℚ) := by
    intro α γ
    rw [← Finset.sum_mul, ← Finset.mul_sum, Bn, Nat.choose_succ_succ']; push_cast; ring
  calc _ = ∑ γ ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (b + 1), ∑ α ∈ Finset.range (n + 1),
        e α γ * (a.choose γ : ℚ) * (s.choose α : ℚ) := Finset.sum_comm
    _ = ∑ γ ∈ Finset.range (n + 1), ∑ α ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (b + 1),
        e α γ * (a.choose γ : ℚ) * (s.choose α : ℚ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ α ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (b + 1),
        e α γ * (a.choose γ : ℚ) * (s.choose α : ℚ) := Finset.sum_comm
    _ = ∑ α ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n + 1),
        ((if γ = 0 then 0 else e α (γ - 1)) + e α γ) * (b.choose γ : ℚ) * (s.choose α : ℚ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_congr rfl fun γ _ => h1 α γ, Finset.sum_add_distrib,
        Bo (fun γ => e α γ * (s.choose α : ℚ)) n b (by simp [h]), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      split_ifs <;> ring
    _ = _ := Finset.sum_comm

theorem Bq (M : ℕ) (e e' : ℕ → ℕ → ℚ) (b s : ℕ) :
    F M e b s - F M e' b s = F M (fun α γ => e α γ - e' α γ) b s := by
  unfold F; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun α _ => by ring

theorem Br (M : ℕ) (e e' : ℕ → ℕ → ℚ) (b s : ℕ) :
    F M e b s + F M e' b s = F M (fun α γ => e α γ + e' α γ) b s := by
  unfold F; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun α _ => by ring

theorem Bs (M : ℕ) (e e' : ℕ → ℕ → ℚ) (b s : ℕ) (h : ∀ α γ, e α γ = e' α γ) :
    F M e b s = F M e' b s := by
  unfold F; simp only [h]

theorem Bt (M : ℕ) (e : ℕ → ℕ → ℚ) (b s : ℕ) (h1 : ∀ γ, e M γ = 0) (h2 : ∀ α, e α M = 0) :
    F (M + 1) e b s = F M e b s := by
  unfold F
  rw [Finset.sum_range_succ]
  simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_range_succ]; simp [h1]

theorem Bu (w a c : ℕ) (h : w ≤ a + c) : E w a c = 0 := by
  unfold E; rw [Nat.choose_eq_zero_of_lt (n := w + 1) (k := a + c + 2) (by omega)]; simp


theorem Bv (w a c : ℕ) : ((w + 1).choose (a + c + 2 + 1) : ℚ) * ((a : ℚ) + c + 3) =
    ((w + 1).choose (a + c + 2) : ℚ) * ((w : ℚ) - 1 - a - c) := by
  by_cases h : a + c + 2 ≤ w + 1
  · have := Nat.choose_succ_right_eq (w + 1) (a + c + 2)
    have h' : ((w + 1 - (a + c + 2) : ℕ) : ℚ) = (w : ℚ) - 1 - a - c := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [← h']
    exact_mod_cast (show (w + 1).choose (a + c + 2 + 1) * (a + c + 2 + 1) =
      (w + 1).choose (a + c + 2) * (w + 1 - (a + c + 2)) from this)
    -- done
  · rw [Z (by omega), Z (by omega)]
    simp

theorem I1 (w a c : ℕ) : E (w + 1) (a + 1) c - E (w + 1) a (c + 1) =
    (c : ℚ) / ((a : ℚ) + 2) * ((w + a + 2).choose (a + 1) : ℚ) * ((w + 1).choose (a + c + 2) : ℚ)
      + E w (a + 1) c := by
  unfold E
  have f1 := Nat.add_one_mul_choose_eq (w + a + 2) a
  have f2 := Nat.choose_succ_right_eq (w + a + 2) a
  have f3 := Nat.choose_succ_succ' (w + 1) (a + c + 2)
  have fR := Bv w a c
  rw [show w + 1 + 1 + (a + 1) = w + a + 2 + 1 by ring, show w + 1 + 1 + a = w + a + 2 by ring,
    show w + 1 + 1 = w + 1 + 1 by rfl, show a + 1 + c + 2 = a + c + 2 + 1 by ring,
    show a + (c + 1) + 2 = a + c + 2 + 1 by ring, show w + 1 + (a + 1) = w + a + 2 by ring]
  rw [f3]
  rw [show w + a + 2 - a = w + 2 by omega] at f2
  have g1 : ((w + a + 2 + 1).choose (a + 1) : ℚ) = ((w : ℚ) + a + 3) * ((w + a + 2).choose a) / ((a : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    have : ((w + a + 2 + 1) * (w + a + 2).choose a : ℚ) = ((w + a + 2 + 1).choose (a + 1) * (a + 1) : ℕ) := by
      exact_mod_cast f1
    push_cast at this ⊢; linarith
  have g2 : ((w + a + 2).choose (a + 1) : ℚ) = ((w + a + 2).choose a) * ((w : ℚ) + 2) / ((a : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast f2
  rw [g1, g2]
  push_cast
  field_simp
  linear_combination (-(((w + a + 2).choose a : ℕ) : ℚ) * ((a : ℚ) + 2)) * fR


theorem Bw (w b s : ℕ) : F (w + 4) (E (w + 1)) b (s + 1) = F (w + 4) (E (w + 1)) (b + 1) s +
    ∑ a ∈ Finset.range (b + 1), (F (w + 4) (E w) a (s + 1) - F (w + 4) (E w) a s) := by
  rw [Bl _ _ _ _ (fun γ => Bu _ _ _ (by omega)), Bm _ _ _ _ (fun α => Bu _ _ _ (by omega))]
  have h1 : ∀ a, F (w + 4) (E w) a (s + 1) - F (w + 4) (E w) a s =
      F (w + 3 + 1) (fun α γ => E w (α + 1) γ) a s := by
    intro a
    rw [Bl _ _ _ _ (fun γ => Bu _ _ _ (by omega)), Bq]
    exact Bs _ _ _ _ _ fun α γ => by ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Bp _ _ _ _ (fun α => Bu _ _ _ (by omega)),
    show w + 3 + 1 = w + 4 by ring, Br]
  refine Bs _ _ _ _ _ fun α γ => ?_
  have := I1 w α γ
  rcases γ with _ | g
  · simp at this ⊢; linarith
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have e2 : E w (α + 1) g = ((g + 1 : ℕ) : ℚ) / ((α : ℚ) + 2) * ((w + α + 2).choose (α + 1) : ℚ) *
        ((w + 1).choose (α + (g + 1) + 2) : ℚ) := by
      unfold E; push_cast
      rw [show w + 1 + (α + 1) = w + α + 2 by ring, show α + 1 + g + 2 = α + (g + 1) + 2 by ring]
      ring
    rw [e2]; linarith

theorem Bx (M : ℕ) (e : ℕ → ℕ → ℚ) (b : ℕ) (hM : 1 ≤ M) :
    F M e b 0 = ∑ γ ∈ Finset.range M, e 0 γ * (b.choose γ : ℚ) := by
  unfold F
  refine Finset.sum_congr rfl fun γ _ => ?_
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']; simp

theorem By (w b : ℕ) : ((b + w + 1).choose w : ℚ) =
    ∑ γ ∈ Finset.range (w + 4), ((w + 1).choose (γ + 1) : ℚ) * (b.choose γ : ℚ) := by
  have := Nat.add_choose_eq b (w + 1) w
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j : ℕ => b.choose i * (w + 1).choose j) w] at this
  rw [show b + w + 1 = b + (w + 1) by ring, this]
  push_cast
  rw [show w + 4 = (w + 1) + 3 by ring, Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range 3, ((w + 1).choose (w + 1 + x + 1) : ℚ) * (b.choose (w + 1 + x) : ℚ) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Z (by omega)]; simp
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm_of_eq_add (show w + 1 = (w - k) + (k + 1) by omega)]
  ring

theorem Bz (w b : ℕ) : F (w + 4) (E (w + 1)) b 0 = ((b + w + 1).choose w : ℚ) +
    ∑ a ∈ Finset.range (b + 1), F (w + 4) (E w) a 0 := by
  rw [show w + 4 = w + 3 + 1 by ring, Bp _ _ _ _ (fun α => Bu _ _ _ (by omega)),
    Bx _ _ _ (by omega), Bx _ _ _ (by omega), By, show w + 3 + 1 = w + 4 by ring,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold E
  rcases γ with _ | g
  · simp [Nat.choose_succ_succ' (w + 1) 1]
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [show (0 : ℕ) + (g + 1) + 2 = (g + 2) + 1 by ring, show 0 + g + 2 = g + 2 by ring,
      Nat.choose_succ_succ' (w + 1) (g + 2)]
    simp only [Nat.choose_zero_right, Nat.cast_one]
    push_cast; ring

/-- The closed form. -/
noncomputable def cf (w b s : ℕ) : ℚ :=
  if s = 0 then ((b + w).choose w : ℚ) else F (w + 4) (E w) b (s - 1)

theorem Ca (w b : ℕ) : ∑ a ∈ Finset.range (b + 1), ((a + w).choose w : ℚ) =
    ((b + w + 1).choose (w + 1) : ℚ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, show b + 1 + w + 1 = (b + w + 1) + 1 by ring,
      Nat.choose_succ_succ' (b + w + 1) w]
    push_cast; rw [show b + 1 + w = b + w + 1 by ring]; ring

theorem Cb (f : ℕ → ℚ) (b : ℕ) :
    ∑ a ∈ Finset.Icc 1 (b + 1), f a = ∑ a ∈ Finset.range (b + 1), f (a + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

theorem Cc (w b s : ℕ) : cf (w + 1) b (s + 1) = cf (w + 1) (b + 1) s +
    ∑ a ∈ Finset.range (b + 1), (cf w a (s + 1) - cf w a s) := by
  have hext : ∀ b s, F (w + 1 + 4) (E (w + 1)) b s = F (w + 4) (E (w + 1)) b s := fun b s => by
    rw [show w + 1 + 4 = w + 4 + 1 by ring]
    exact Bt _ _ _ _ (fun γ => Bu _ _ _ (by omega)) (fun α => Bu _ _ _ (by omega))
  unfold cf
  simp only [hext]
  rcases s with _ | s
  · simp only [if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Bz, Finset.sum_sub_distrib, Ca]
    rw [show b + 1 + (w + 1) = (b + w + 1) + 1 by ring, Nat.choose_succ_succ' (b + w + 1) w]
    push_cast; ring
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Bw]

theorem Cd (w b s : ℕ) : (Cn w (b + 1) s : ℚ) = cf w b s := by
  induction w generalizing b s with
  | zero =>
    unfold Cn cf Co
    split_ifs with h
    · simp
    · simp [F, Bu]
  | succ w ih =>
    induction s generalizing b with
    | zero =>
      rw [Bi]; push_cast
      rw [Cb (fun a => (Cn w a 0 : ℚ)) b]
      simp only [ih]
      unfold cf; simp only [if_true]
      rw [Ca]; ring_nf
    | succ s ihs =>
      rw [Bj, ihs, Cb (fun a => ((Cn w a (s + 1) : ℚ) - Cn w a s)) b]
      simp only [ih]
      rw [Cc]


theorem Ce (W i : ℕ) : (i + 1) ∣ (W - 1).choose i * W.choose i := by
  rcases W with _ | W
  · rcases i with _ | i <;> simp
  · simp only [Nat.add_sub_cancel]
    -- (i+1) * C(W+1, i+1) = (W+1) * C(W, i) and (i+1) C(W+1,i+1) = (W+1-i) C(W+1,i)
    have h1 := Nat.add_one_mul_choose_eq W i
    -- C(W,i) * C(W+1,i) = C(W,i) * (C(W,i) + C(W,i-1)); use C(W,i)*C(W+1,i+1)-type identity
    have key : (i + 1) * (W.choose i * (W + 1).choose (i + 1) - W.choose (i + 1) * (W + 1).choose i) =
        W.choose i * (W + 1).choose i := by
      have e1 := Nat.choose_succ_right_eq (W + 1) i
      have e2 := Nat.choose_succ_right_eq W i
      have hle : W.choose (i + 1) * (W + 1).choose i ≤ W.choose i * (W + 1).choose (i + 1) := by
        by_cases hi : i ≤ W
        · have : W.choose (i + 1) * (W + 1).choose i * ((i + 1) * (i + 1)) ≤
              W.choose i * (W + 1).choose (i + 1) * ((i + 1) * (i + 1)) := by
            calc W.choose (i + 1) * (W + 1).choose i * ((i + 1) * (i + 1))
                = (W.choose (i + 1) * (i + 1)) * ((W + 1).choose i * (i + 1)) := by ring
              _ = (W.choose i * (W - i)) * ((W + 1).choose i * (i + 1)) := by rw [e2]
              _ ≤ (W.choose i * (W + 1 - i)) * ((W + 1).choose i * (i + 1)) := by
                  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
              _ = W.choose i * ((W + 1).choose (i + 1) * (i + 1)) * (i + 1) := by rw [e1]; ring
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_right this (by positivity)
        · rw [Nat.choose_eq_zero_of_lt (n := W) (k := i + 1) (by omega)]; simp
      have hq : ((i + 1 : ℕ) : ℚ) * (((W.choose i * (W + 1).choose (i + 1) - W.choose (i + 1) * (W + 1).choose i : ℕ)) : ℚ) =
          ((W.choose i * (W + 1).choose i : ℕ) : ℚ) := by
        rw [Nat.cast_sub hle]
        have q1 : ((W + 1).choose (i + 1) : ℚ) * (i + 1) = ((W + 1).choose i : ℚ) * ((W + 1 - i : ℕ) : ℚ) := by
          exact_mod_cast e1
        have q2 : (W.choose (i + 1) : ℚ) * (i + 1) = (W.choose i : ℚ) * ((W - i : ℕ) : ℚ) := by
          exact_mod_cast e2
        by_cases hi : i ≤ W
        · rw [Nat.cast_sub (by omega)] at q1; rw [Nat.cast_sub hi] at q2
          push_cast at q1 q2 ⊢
          linear_combination (W.choose i : ℚ) * q1 - ((W + 1).choose i : ℚ) * q2
        · rw [Z (n := W) (k := i) (by omega), Z (n := W) (k := i + 1) (by omega)]; simp
      exact_mod_cast hq
    exact Dvd.intro _ key

theorem Cf (W i : ℕ) : (narayana W (i + 1) : ℚ) =
    ((W - 1).choose i : ℚ) * (W.choose i : ℚ) / ((i : ℚ) + 1) := by
  unfold narayana
  simp only [Nat.add_sub_cancel]
  rw [Nat.cast_div (Ce W i) (by positivity)]; push_cast; ring


theorem Cg (W k i : ℕ) (hk : k < W) (hiW : i < W) :
    W.choose i * (W - i).choose (W - 1 - k) = W.choose (W - 1 - k) * (k + 1).choose i := by
  by_cases hi : i ≤ k + 1
  · have h1 := Nat.choose_mul (n := W) (k := i + (W - 1 - k)) (s := i) (by omega)
    have h2 := Nat.choose_mul (n := W) (k := i + (W - 1 - k)) (s := W - 1 - k) (by omega)
    rw [show i + (W - 1 - k) - i = W - 1 - k by omega] at h1
    rw [show W - (W - 1 - k) = k + 1 by omega, show i + (W - 1 - k) - (W - 1 - k) = i by omega] at h2
    rw [← h1, ← h2, Nat.choose_symm_of_eq_add (show i + (W - 1 - k) = i + (W - 1 - k) by rfl)]
  · rw [Nat.choose_eq_zero_of_lt (n := W - i) (k := W - 1 - k) (by omega),
      Nat.choose_eq_zero_of_lt (n := k + 1) (k := i) (by omega)]; simp

theorem Ch (f : ℕ → ℚ) (n N : ℕ) (h : n ≤ N) (hz : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range N, f i := by
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro i _ hi; rw [Finset.mem_range] at hi; exact hz i (by omega)

theorem Ci (W k : ℕ) : ∑ i ∈ Finset.range W, (W.choose (i + 1) : ℚ) * ((k + 1).choose i : ℚ) =
    ((W + k + 1).choose (k + 2) : ℚ) := by
  have := Nat.add_choose_eq W (k + 1) (k + 2)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j : ℕ => W.choose i * (k + 1).choose j) (k + 2)] at this
  rw [show W + k + 1 = W + (k + 1) by ring, this, Finset.sum_range_succ']
  simp only [Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 - 0 by omega), mul_zero, add_zero]
  push_cast
  have hr : ∑ x ∈ Finset.range (k + 2), (W.choose (x + 1) : ℚ) * ((k + 1).choose (k + 1 - x) : ℚ) =
      ∑ x ∈ Finset.range (k + 2), (W.choose (x + 1) : ℚ) * ((k + 1).choose x : ℚ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [Nat.choose_symm_of_eq_add (show k + 1 = (k + 1 - x) + x by omega)]
  rw [hr, Ch _ W (W + k + 2) (by omega) (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (n := W) (k := i + 1) (by omega)]; simp),
    Ch _ (k + 2) (W + k + 2) (by omega) (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (n := k + 1) (k := i) (by omega)]; simp)]


/-- The remaining combinatorial core: bargraphs of width w with U up steps. -/
def Cm : Prop := ∀ w U : ℕ, 1 ≤ w → 1 ≤ U →
  bc w U = ∑ j ∈ Finset.Icc 1 w, narayana w j * (U + w - j - 1).choose (w - 1)

theorem Cj (hcore : Cm) (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (T (m + k) k : ℚ) = hilbert (k - 1) (m - 1) ∧
      T (m + k) k = ∑ j ∈ Finset.Icc 1 k, narayana k j * (m + k - j - 1).choose (k - 1) ∧
      (T (m + k) k : ℚ) = coeff (m - 1) (NPoly k * ((1 - X : PowerSeries ℚ) ^ k)⁻¹) := by
  have hb : T (m + k) k = ∑ j ∈ Finset.Icc 1 k, narayana k j * (m + k - j - 1).choose (k - 1) := by
    rw [Ax _ _ hk]; exact hcore k m hk hm
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hb ⊢
  have ha : (T (m + 1 + (k + 1)) (k + 1) : ℚ) = hilbert k m := by
    rw [hb, Bb, Bd]
  refine ⟨ha, hb, ?_⟩
  rw [ha, Bc]; rfl

theorem Ck (hcore : Cm) : type_of% @OMA.S_oeis_a271942.main := by
  refine ⟨fun k m hk hm => Cj hcore k m hk hm, ?_, ?_, ?_⟩
  · intro n j hn hj
    have := (Cj hcore (n - 1 - j) (j + 1) (by omega) (by omega)).1
    rw [show j + 1 + (n - 1 - j) = n by omega, show n - 1 - j - 1 = n - 2 - j by omega,
      show j + 1 - 1 = j by omega] at this
    exact this
  · intro n k hn hk hkn; exact TB n k (by omega)
  · intro d j hj
    rw [Ay d j hj, (Cj hcore (d + 1 - j) (j + 1) (by omega) (by omega)).1]
    congr 1 <;> omega


theorem I3 (W k : ℕ) (hk : k < W) : E W k 0 =
    ∑ i ∈ Finset.range W, (narayana W (i + 1) : ℚ) * ((W - i).choose (W - 1 - k) : ℚ) := by
  have hW : (W : ℚ) ≠ 0 := by have : 0 < W := by omega
                              positivity
  have step : ∀ i ∈ Finset.range W, (narayana W (i + 1) : ℚ) * ((W - i).choose (W - 1 - k) : ℚ) =
      (W.choose (W - 1 - k) : ℚ) / W * ((W.choose (i + 1) : ℚ) * ((k + 1).choose i : ℚ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Cf]
    have t := Cg W k i hk hi
    have t' : (W.choose i : ℚ) * ((W - i).choose (W - 1 - k) : ℚ) =
        (W.choose (W - 1 - k) : ℚ) * ((k + 1).choose i : ℚ) := by exact_mod_cast t
    have b1 := Nat.add_one_mul_choose_eq (W - 1) i
    rw [show W - 1 + 1 = W by omega] at b1
    have b1' : (W : ℚ) * ((W - 1).choose i : ℚ) = (W.choose (i + 1) : ℚ) * ((i : ℚ) + 1) := by
      exact_mod_cast b1
    have hi1 : (i : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination (((k + 1).choose i : ℚ) * (W.choose (W - 1 - k) : ℚ)) * b1' +
      ((W : ℚ) * ((W - 1).choose i : ℚ)) * t'
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Ci]
  unfold E
  rw [Nat.choose_symm_of_eq_add (show W = (W - 1 - k) + (k + 1) by omega)]
  have r1 := Nat.add_one_mul_choose_eq W (k + 1)
  have q1 := Nat.choose_succ_right_eq (W + k + 1) k
  have q2 := Nat.choose_succ_right_eq (W + k + 1) (k + 1)
  rw [show W + k + 1 - k = W + 1 by omega] at q1
  rw [show W + k + 1 - (k + 1) = W by omega] at q2
  have r1' : ((W : ℚ) + 1) * (W.choose (k + 1) : ℚ) = ((W + 1).choose (k + 2) : ℚ) * ((k : ℚ) + 2) := by
    exact_mod_cast r1
  have q1' : ((W + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((W + k + 1).choose k : ℚ) * ((W : ℚ) + 1) := by
    exact_mod_cast q1
  have q2' : ((W + k + 1).choose (k + 2) : ℚ) * ((k : ℚ) + 2) = ((W + k + 1).choose (k + 1) : ℚ) * (W : ℚ) := by
    exact_mod_cast q2
  rw [show W + 1 + k = W + k + 1 by ring, show k + 0 + 2 = k + 2 by ring]
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
  have e1 : ((W + 1).choose (k + 2) : ℚ) = ((W : ℚ) + 1) * (W.choose (k + 1) : ℚ) / ((k : ℚ) + 2) := by
    rw [eq_div_iff hk2]; linarith
  have e2 : ((W + k + 1).choose (k + 2) : ℚ) = ((W + k + 1).choose (k + 1) : ℚ) * (W : ℚ) / ((k : ℚ) + 2) := by
    rw [eq_div_iff hk2]; linarith
  have e3 : ((W + k + 1).choose (k + 1) : ℚ) = ((W + k + 1).choose k : ℚ) * ((W : ℚ) + 1) / ((k : ℚ) + 1) := by
    rw [eq_div_iff hk1]; linarith
  rw [e1, e2, e3]
  push_cast
  field_simp
  ring

theorem Cl (M : ℕ) (e : ℕ → ℕ → ℚ) (s : ℕ) (hM : 1 ≤ M) :
    F M e 0 s = ∑ α ∈ Finset.range M, e α 0 * (s.choose α : ℚ) := by
  unfold F
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']; simp

theorem core : Cm := by
  intro w U hw hU
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s', U = s' + 1 := ⟨U - 1, by omega⟩
  have hl : (bc (w + 1) (s + 1) : ℚ) = cf (w + 1) 0 s := by
    rw [Bg, Bh, Cd]
  suffices h : (bc (w + 1) (s + 1) : ℚ) = ∑ j ∈ Finset.Icc 1 (w + 1),
      (narayana (w + 1) j : ℚ) * ((s + 1 + (w + 1) - j - 1).choose (w + 1 - 1) : ℚ) by
    exact_mod_cast h
  rw [hl, Cb (fun j => (narayana (w + 1) j : ℚ) * ((s + 1 + (w + 1) - j - 1).choose (w + 1 - 1) : ℚ)) w]
  simp only [Nat.add_sub_cancel]
  rcases s with _ | s
  · unfold cf; simp only [if_true, zero_add, Nat.choose_self, Nat.cast_one]
    rw [Finset.sum_eq_single 0]
    · rw [Cf]; simp
    · intro i hi' hi
      rw [Finset.mem_range] at hi'
      rw [Z (by omega)]; simp
    · simp
  · unfold cf
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [Cl _ _ _ (by omega)]
    rw [← Ch (fun α => E (w + 1) α 0 * (s.choose α : ℚ)) (w + 1) (w + 1 + 4) (by omega)
      (fun α hα => by rw [Bu _ _ _ (by omega)]; simp)]
    have hv : ∀ i ∈ Finset.range (w + 1), ((s + 1 + 1 + (w + 1) - (i + 1) - 1).choose w : ℚ) =
        ∑ k ∈ Finset.range (w + 1), (s.choose k : ℚ) * ((w + 1 - i).choose (w + 1 - 1 - k) : ℚ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := Nat.add_choose_eq s (w + 1 - i) w
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b : ℕ => s.choose a * (w + 1 - i).choose b) w] at this
      rw [show s + 1 + 1 + (w + 1) - (i + 1) - 1 = s + (w + 1 - i) by omega, this]
      push_cast
      exact Finset.sum_congr rfl fun k _ => rfl
    have hR : ∑ i ∈ Finset.range (w + 1), (narayana (w + 1) (i + 1) : ℚ) *
        ((s + 1 + 1 + (w + 1) - (i + 1) - 1).choose w : ℚ) =
        ∑ i ∈ Finset.range (w + 1), (narayana (w + 1) (i + 1) : ℚ) *
          ∑ k ∈ Finset.range (w + 1), (s.choose k : ℚ) * ((w + 1 - i).choose (w + 1 - 1 - k) : ℚ) :=
      Finset.sum_congr rfl fun i hi => by rw [hv i hi]
    rw [hR]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [I3 (w + 1) k hk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a271942.main :=
  P.Ck P.core
