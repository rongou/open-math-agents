import OMAStatements.S_mo_157736

/-!
# Proof of MO-157736: Expected maximum of independent Rademacher walks

Credit: @bdolan02 (Antigravity / Gemini 4 Neon)

Elementary self-contained proof of all three parts of `OMA.S_mo_157736.main`:
1. Exact two-walk formula `M 2 t = t * centralBinom t / 4^t`: rewriting `max x y = (x + y + |x - y|) / 2`,
   combining two independent walks into one of length `2*t`, grouping by Hamming weight, and
   telescoping `2 * (t - m) * C(2*t, m) = (m + 1) * C(2*t, m + 1) - m * C(2*t, m)`.
2. Superadditivity `M k s + M l t ≤ M (k * l) (s + t)`: reindexing rows as `Fin k × Fin l` and
   columns as `Fin s ⊕ Fin t`, selecting a maximizer `j*(y, i)` in each block of the second walk,
   averaging ties uniformly across maximizers of the projected first walk, and using swap symmetry.
3. Upper bound `M k t ≤ min t (sqrt (2 * t * log k))`: row bound `score ≤ t`, plus Jensen's
   inequality on `exp`, union bound over `k` rows, factorization of the Rademacher MGF into
   `(cosh lam)^t`, and `cosh x ≤ exp (x^2 / 2)`.
4. Lower bound `min (sqrt (t * log k) / 2) (sqrt 2 / 2 * t) ≤ M k t`: proved via the elementary
   inductive bound `5 / (16 * r + 4) ≤ (centralBinom r / 4^r)^2`, monotonicity in `k`, `M 3 1 = 3/4`,
   and superadditivity across the four regimes `k = 1`, `3^t ≤ k`, `2^t ≤ k < 3^t`, and `2 ≤ k < 2^t`.
-/

namespace MO157736Proof

open Finset Real OMA.S_mo_157736.RademacherRounds

section Basic

lemma score_neg {t : ℕ} (w : Fin t → Bool) : score (fun i => !(w i)) = -score w := by
  simp only [score, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = true <;> simp [h]

lemma score_le {t : ℕ} (w : Fin t → Bool) : score w ≤ (t : ℝ) := by
  calc
    score w = ∑ i : Fin t, (if w i then (1 : ℝ) else -1) := rfl
    _ ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ => by cases w i <;> norm_num
    _ = (t : ℝ) := by simp

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ c hc

lemma avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  unfold avg
  rw [Finset.sum_add_distrib, add_div]

lemma avg_neg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : avg (fun w => -f w) = -avg f := by
  unfold avg
  rw [Finset.sum_neg_distrib, neg_div]

lemma avg_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun w => c * f w) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_mul_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun w => f w * c) = avg f * c := by
  unfold avg
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_div_const {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    avg (fun w => f w / c) = avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

lemma avg_le_avg {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (Nat.cast_nonneg _)

lemma avg_finset_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma avg_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ × Ω₂ → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [← Finset.sum_div, div_div, mul_comm]

lemma avg_prod_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂] (f : Ω₁ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.1) = avg f := by
  rw [avg_prod]
  congr 1
  funext x
  exact avg_const (f x)

lemma avg_prod_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] (f : Ω₂ → ℝ) :
    avg (fun p : Ω₁ × Ω₂ => f p.2) = avg f := by
  rw [avg_prod]
  exact avg_const (avg f)

lemma avg_score_zero {t : ℕ} : avg (fun w : Fin t → Bool => score w) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun w i => !(w i)
      invFun := fun w i => !(w i)
      left_inv := fun w => by funext i; exact Bool.not_not (w i)
      right_inv := fun w => by funext i; exact Bool.not_not (w i) }
  have h1 : avg (fun w : Fin t → Bool => score (e w)) = avg (fun w : Fin t → Bool => score w) :=
    avg_equiv e (fun w => score w)
  have h2 : avg (fun w : Fin t → Bool => score (e w)) = -avg (fun w : Fin t → Bool => score w) := by
    have : (fun w : Fin t → Bool => score (e w)) = fun w => -score w := by
      funext w
      exact score_neg w
    rw [this, avg_neg]
  linarith

lemma best_eq_sup' {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    best f = Finset.univ.sup' Finset.univ_nonempty f := by
  unfold best
  rw [dif_pos Finset.univ_nonempty]

lemma le_best {I : Type*} [Fintype I] (f : I → ℝ) (i : I) : f i ≤ best f := by
  have : Nonempty I := ⟨i⟩
  rw [best_eq_sup']
  exact Finset.le_sup' f (Finset.mem_univ i)

lemma best_le {I : Type*} [Fintype I] [Nonempty I] {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) :
    best f ≤ c := by
  rw [best_eq_sup']
  exact Finset.sup'_le _ _ fun i _ => h i

lemma exists_best {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) : ∃ i : I, f i = best f := by
  rw [best_eq_sup']
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i, hi.symm⟩

lemma best_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → ℝ) :
    best (fun i => f (e i)) = best f := by
  by_cases hI : Nonempty I
  · have : Nonempty I := hI
    have : Nonempty J := ⟨e (Classical.arbitrary I)⟩
    apply le_antisymm
    · exact best_le fun i => le_best f (e i)
    · exact best_le fun j => by
        have h := le_best (fun i => f (e i)) (e.symm j)
        simpa using h
  · have h1 : ¬(Finset.univ : Finset I).Nonempty := by
      intro ⟨i, _⟩
      exact hI ⟨i⟩
    have h2 : ¬(Finset.univ : Finset J).Nonempty := by
      intro ⟨j, _⟩
      exact hI ⟨e.symm j⟩
    unfold best
    rw [dif_neg h1, dif_neg h2]

lemma best_fin1 (f : Fin 1 → ℝ) : best f = f 0 :=
  le_antisymm (best_le fun i => by fin_cases i; rfl) (le_best f 0)

lemma best_fin2 (f : Fin 2 → ℝ) : best f = max (f 0) (f 1) :=
  le_antisymm
    (best_le fun i => by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _)
    (max_le (le_best f 0) (le_best f 1))

def splitAtCoord {k : ℕ} {V : Type*} (i₀ : Fin k) :
    (Fin k → V) ≃ V × ({i : Fin k // i ≠ i₀} → V) where
  toFun a := (a i₀, fun i => a i.1)
  invFun p i := if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
  left_inv a := by
    funext i
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.2]

lemma avg_coord {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] (i₀ : Fin k) (f : V → ℝ) :
    avg (fun a : Fin k → V => f (a i₀)) = avg f := by
  have : Nonempty ({i : Fin k // i ≠ i₀} → V) := ⟨fun _ => Classical.arbitrary V⟩
  rw [← avg_equiv (splitAtCoord i₀).symm (fun a => f (a i₀))]
  have hfun : (fun p : V × ({i : Fin k // i ≠ i₀} → V) => f ((splitAtCoord i₀).symm p i₀)) =
      fun p => f p.1 := by
    funext p
    simp [splitAtCoord]
  rw [hfun]
  exact avg_prod_fst f

lemma M_one (t : ℕ) : M 1 t = 0 := by
  unfold M
  have hfun : (fun a : Fin 1 → Fin t → Bool => best (fun i => score (a i))) =
      fun a => score (a 0) := by
    funext a
    exact best_fin1 _
  rw [hfun, avg_coord (0 : Fin 1) (fun w => score w), avg_score_zero]

lemma M_three_one : M 3 1 = 3 / 4 := by
  unfold M
  let e : (Fin 3 → Bool) ≃ (Fin 3 → Fin 1 → Bool) :=
    { toFun := fun b i _ => b i
      invFun := fun a i => a i 0
      left_inv := fun b => by funext i; rfl
      right_inv := fun a => by
        funext i j
        fin_cases j
        rfl }
  rw [← avg_equiv e]
  have hpt : ∀ b : Fin 3 → Bool,
      best (fun i => score (e b i)) = if b = fun _ => false then (-1 : ℝ) else 1 := by
    intro b
    have hsc : ∀ i : Fin 3, score (e b i) = if b i then (1 : ℝ) else -1 := by
      intro i
      simp [score, e]
    simp_rw [hsc]
    split_ifs with hb
    · subst hb
      apply le_antisymm
      · exact best_le fun i => by simp
      · simpa using le_best (fun _ : Fin 3 => (-1 : ℝ)) 0
    · have hex : ∃ i : Fin 3, b i = true := by
        by_contra hno
        push Not at hno
        apply hb
        funext i
        cases hi : b i
        · rfl
        · exfalso; exact hno i hi
      obtain ⟨i₀, hi₀⟩ := hex
      apply le_antisymm
      · exact best_le fun i => by cases b i <;> norm_num
      · have hle := le_best (fun i : Fin 3 => if b i then (1 : ℝ) else -1) i₀
        simpa [hi₀] using hle
  simp_rw [hpt]
  unfold avg
  have hsum :
      (∑ b : Fin 3 → Bool, if b = fun _ => false then (-1 : ℝ) else 1) =
      (∑ b : Fin 3 → Bool, (1 : ℝ)) - 2 := by
    have hsplit : ∀ b : Fin 3 → Bool,
        (if b = fun _ => false then (-1 : ℝ) else 1) =
        (1 : ℝ) - (if b = fun _ => false then (2 : ℝ) else 0) := by
      intro b
      split_ifs <;> norm_num
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

lemma M_mono_left {k₁ k₂ t : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) : M k₁ t ≤ M k₂ t := by
  have : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  let hadd : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le hle
  let eIdx : Fin k₁ ⊕ Fin (k₂ - k₁) ≃ Fin k₂ := finSumFinEquiv.trans (finCongr hadd)
  let eArr : (Fin k₁ → Fin t → Bool) × (Fin (k₂ - k₁) → Fin t → Bool) ≃ (Fin k₂ → Fin t → Bool) :=
    { toFun := fun p j =>
        match eIdx.symm j with
        | Sum.inl i => p.1 i
        | Sum.inr i => p.2 i
      invFun := fun a => (fun i => a (eIdx (Sum.inl i)), fun i => a (eIdx (Sum.inr i)))
      left_inv := fun p => by
        ext i c <;> simp
      right_inv := fun a => by
        funext j c
        dsimp only
        cases h : eIdx.symm j with
        | inl i =>
          dsimp only
          rw [← h, Equiv.apply_symm_apply]
        | inr i =>
          dsimp only
          rw [← h, Equiv.apply_symm_apply] }
  unfold M
  rw [← avg_equiv eArr]
  have hle_pt : ∀ p : (Fin k₁ → Fin t → Bool) × (Fin (k₂ - k₁) → Fin t → Bool),
      best (fun i => score (p.1 i)) ≤ best (fun j => score (eArr p j)) := by
    intro p
    refine best_le fun i => ?_
    have h := le_best (fun j => score (eArr p j)) (eIdx (Sum.inl i))
    simpa [eArr] using h
  calc
    avg (fun a : Fin k₁ → Fin t → Bool => best (fun i => score (a i)))
      = avg (fun p : (Fin k₁ → Fin t → Bool) × (Fin (k₂ - k₁) → Fin t → Bool) =>
          best (fun i => score (p.1 i))) := (avg_prod_fst _).symm
    _ ≤ avg (fun p => best (fun j => score (eArr p j))) := avg_le_avg hle_pt

end Basic

section ExactTwo

lemma max_eq_half_add_abs (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma score_eq_two_mul_card_sub {n : ℕ} (w : Fin n → Bool) :
    score w = 2 * ((Finset.univ.filter (fun i : Fin n => w i = true)).card : ℝ) - (n : ℝ) := by
  have hpt : ∀ i : Fin n, (if w i then (1 : ℝ) else -1) =
      (if w i = true then (2 : ℝ) else 0) - 1 := by
    intro i
    cases w i <;> norm_num
  unfold score
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma sum_abs_score_two_mul (t : ℕ) :
    (∑ w : Fin (2 * t) → Bool, |score w|) = 2 * (t : ℝ) * (Nat.centralBinom t : ℝ) := by
  let eSet : (Fin (2 * t) → Bool) ≃ Finset (Fin (2 * t)) :=
    { toFun := fun w => Finset.univ.filter (fun i => w i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun w => by
        funext i
        cases hi : w i <;> simp [hi]
      right_inv := fun s => by
        ext i
        simp }
  have h1 : (∑ w : Fin (2 * t) → Bool, |score w|) =
      ∑ s : Finset (Fin (2 * t)), |2 * (s.card : ℝ) - 2 * (t : ℝ)| := by
    have hcomp := Equiv.sum_comp eSet (fun s : Finset (Fin (2 * t)) => |2 * (s.card : ℝ) - 2 * (t : ℝ)|)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [score_eq_two_mul_card_sub w]
    simp [eSet, Nat.cast_mul]
  rw [h1]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin (2 * t)))),
      s.card ∈ Finset.range (2 * t + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ 2 * t := by
      simpa using Finset.card_le_univ s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ m ∈ Finset.range (2 * t + 1),
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * t)) => s.card = m),
        |2 * (s.card : ℝ) - 2 * (t : ℝ)|) =
      (Nat.choose (2 * t) m : ℝ) * |2 * (m : ℝ) - 2 * (t : ℝ)| := by
    intro m _
    have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin (2 * t)) => s.card = m),
        |2 * (s.card : ℝ) - 2 * (t : ℝ)| = |2 * (m : ℝ) - 2 * (t : ℝ)| := by
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : Finset.univ.filter (fun s : Finset (Fin (2 * t)) => s.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin (2 * t))) := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber]
  let f : ℕ → ℝ := fun m => (Nat.choose (2 * t) m : ℝ) * |2 * (m : ℝ) - 2 * (t : ℝ)|
  change (∑ m ∈ Finset.range (2 * t + 1), f m) = 2 * (t : ℝ) * (Nat.centralBinom t : ℝ)
  have hrange : 2 * t + 1 = t + (t + 1) := by omega
  rw [hrange, Finset.sum_range_add, Finset.sum_range_succ']
  have hft : f (t + 0) = 0 := by
    simp [f]
  rw [hft, add_zero]
  have hsymm : (∑ j ∈ Finset.range t, f (t + (j + 1))) = ∑ m ∈ Finset.range t, f m := by
    rw [← Finset.sum_range_reflect f t]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjt : j < t := Finset.mem_range.mp hj
    have hidx : t - 1 - j ≤ 2 * t := by omega
    have hcomp : 2 * t - (t - 1 - j) = t + (j + 1) := by omega
    simp only [f]
    rw [← hcomp, Nat.choose_symm hidx]
    congr 1
    have hcast : ((2 * t - (t - 1 - j) : ℕ) : ℝ) = 2 * (t : ℝ) - ((t - 1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hidx, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    have hneg : 2 * (2 * (t : ℝ) - ((t - 1 - j : ℕ) : ℝ)) - 2 * (t : ℝ) =
        -(2 * ((t - 1 - j : ℕ) : ℝ) - 2 * (t : ℝ)) := by ring
    rw [hneg, abs_neg]
  rw [hsymm, ← two_mul]
  let g : ℕ → ℝ := fun m => (m : ℝ) * (Nat.choose (2 * t) m : ℝ)
  have htele : ∀ m ∈ Finset.range t, f m = g (m + 1) - g m := by
    intro m hm
    have hmt : m < t := Finset.mem_range.mp hm
    have hmtR : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt hmt
    have habs : |2 * (m : ℝ) - 2 * (t : ℝ)| = 2 * ((t : ℝ) - (m : ℝ)) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hnat : Nat.choose (2 * t) (m + 1) * (m + 1) = Nat.choose (2 * t) m * (2 * t - m) := by
      have h := Nat.choose_succ_right_eq (2 * t) m
      linarith
    have hreal : ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * t) (m + 1) : ℝ) =
        ((2 * t - m : ℕ) : ℝ) * (Nat.choose (2 * t) m : ℝ) := by
      have h' : (Nat.choose (2 * t) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * t) m : ℝ) * ((2 * t - m : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hsub : ((2 * t - m : ℕ) : ℝ) = 2 * (t : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ 2 * t), Nat.cast_mul, Nat.cast_ofNat]
    simp only [f, g, habs]
    rw [hreal, hsub]
    ring
  rw [Finset.sum_congr rfl htele, Finset.sum_range_sub g t]
  simp only [g, Nat.cast_zero, zero_mul, sub_zero, Nat.centralBinom_eq_two_mul_choose]
  ring

lemma M_two_eq (t : ℕ) : M 2 t = (t : ℝ) * (Nat.centralBinom t : ℝ) / 4 ^ t := by
  unfold M
  have hbest : (fun a : Fin 2 → Fin t → Bool => best (fun i => score (a i))) =
      fun a => (score (a 0) + score (a 1) + |score (a 0) - score (a 1)|) / 2 := by
    funext a
    rw [best_fin2, max_eq_half_add_abs]
  rw [hbest, avg_div_const, avg_add, avg_add]
  have h0 : avg (fun a : Fin 2 → Fin t → Bool => score (a 0)) = 0 := by
    rw [avg_coord (0 : Fin 2) (fun w => score w), avg_score_zero]
  have h1 : avg (fun a : Fin 2 → Fin t → Bool => score (a 1)) = 0 := by
    rw [avg_coord (1 : Fin 2) (fun w => score w), avg_score_zero]
  rw [h0, h1, zero_add, zero_add]
  let eIdx : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
    finSumFinEquiv.trans (finCongr (two_mul t).symm)
  let ePair : (Fin 2 → Fin t → Bool) ≃ (Fin (2 * t) → Bool) :=
    { toFun := fun a idx =>
        match eIdx.symm idx with
        | Sum.inl i => a 0 i
        | Sum.inr i => !(a 1 i)
      invFun := fun w k i =>
        if k = 0 then w (eIdx (Sum.inl i)) else !(w (eIdx (Sum.inr i)))
      left_inv := fun a => by
        funext k i
        fin_cases k
        · simp
        · simp
      right_inv := fun w => by
        funext idx
        dsimp only
        cases h : eIdx.symm idx with
        | inl i =>
          dsimp only
          simp only [ite_true]
          rw [← h, Equiv.apply_symm_apply]
        | inr i =>
          dsimp only
          simp only [one_ne_zero, ite_false, Bool.not_not]
          rw [← h, Equiv.apply_symm_apply] }
  have hscore_pair : ∀ a : Fin 2 → Fin t → Bool,
      score (ePair a) = score (a 0) - score (a 1) := by
    intro a
    have hl : (∑ i : Fin t, if ePair a (eIdx (Sum.inl i)) then (1 : ℝ) else -1) = score (a 0) := by
      unfold score
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ePair]
    have hr : (∑ i : Fin t, if ePair a (eIdx (Sum.inr i)) then (1 : ℝ) else -1) = -score (a 1) := by
      rw [← score_neg (a 1)]
      unfold score
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ePair]
    calc
      score (ePair a)
        = ∑ idx : Fin (2 * t), if ePair a idx then (1 : ℝ) else -1 := rfl
      _ = ∑ x : Fin t ⊕ Fin t, if ePair a (eIdx x) then (1 : ℝ) else -1 :=
          (Equiv.sum_comp eIdx _).symm
      _ = (∑ i : Fin t, if ePair a (eIdx (Sum.inl i)) then (1 : ℝ) else -1) +
          (∑ i : Fin t, if ePair a (eIdx (Sum.inr i)) then (1 : ℝ) else -1) :=
          Fintype.sum_sum_type _
      _ = score (a 0) - score (a 1) := by rw [hl, hr, sub_eq_add_neg]
  have habs_eq : avg (fun a : Fin 2 → Fin t → Bool => |score (a 0) - score (a 1)|) =
      avg (fun w : Fin (2 * t) → Bool => |score w|) := by
    rw [← avg_equiv ePair (fun w => |score w|)]
    congr 1
    funext a
    rw [hscore_pair a]
  rw [habs_eq]
  unfold avg
  rw [sum_abs_score_two_mul t]
  have hcard : (Fintype.card (Fin (2 * t) → Bool) : ℝ) = (4 : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [pow_mul]
    norm_num
  rw [hcard]
  ring

end ExactTwo

section Superadditivity

def splitAtRow {k l : ℕ} {W : Type*} (j₀ : Fin k → Fin l) :
    (Fin k → Fin l → W) ≃ (Fin k → W) × (∀ i : Fin k, {j : Fin l // j ≠ j₀ i} → W) where
  toFun x := (fun i => x i (j₀ i), fun i j => x i j.1)
  invFun p i j := if h : j = j₀ i then p.1 i else p.2 i ⟨j, h⟩
  left_inv x := by
    funext i j
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext i
    · simp
    · rename_i j
      simp [j.2]

lemma avg_proj_row {k l : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    (j₀ : Fin k → Fin l) (F : (Fin k → W) → ℝ) :
    avg (fun x : Fin k → Fin l → W => F (fun i => x i (j₀ i))) = avg F := by
  have : Nonempty (∀ i : Fin k, {j : Fin l // j ≠ j₀ i} → W) :=
    ⟨fun _ _ => Classical.arbitrary W⟩
  rw [← avg_equiv (splitAtRow j₀).symm]
  have hfun : (fun p : (Fin k → W) × (∀ i : Fin k, {j : Fin l // j ≠ j₀ i} → W) =>
      F (fun i => (splitAtRow j₀).symm p i (j₀ i))) = fun p => F p.1 := by
    funext p
    congr 1
    funext i
    simp [splitAtRow]
  rw [hfun]
  exact avg_prod_fst F

noncomputable def tieSet {k s : ℕ} (u : Fin k → Fin s → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => score (u i) = best (fun i' => score (u i')))

noncomputable def tieWt {k s : ℕ} (u : Fin k → Fin s → Bool) (i : Fin k) : ℝ :=
  if i ∈ tieSet u then 1 / ((tieSet u).card : ℝ) else 0

lemma tieSet_nonempty {k s : ℕ} (hk : 0 < k) (u : Fin k → Fin s → Bool) :
    (tieSet u).Nonempty := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := exists_best (fun i' => score (u i'))
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

lemma tieWt_nonneg {k s : ℕ} (u : Fin k → Fin s → Bool) (i : Fin k) : 0 ≤ tieWt u i := by
  unfold tieWt
  split_ifs
  · positivity
  · exact le_rfl

lemma sum_tieWt {k s : ℕ} (hk : 0 < k) (u : Fin k → Fin s → Bool) :
    (∑ i : Fin k, tieWt u i) = 1 := by
  unfold tieWt
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (tieSet u).card := Finset.card_pos.mpr (tieSet_nonempty hk u)
  have hne : ((tieSet u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp [hne]

lemma avg_tieWt {k s : ℕ} (hk : 0 < k) (i₀ : Fin k) :
    avg (fun u : Fin k → Fin s → Bool => tieWt u i₀) = 1 / (k : ℝ) := by
  have heq : ∀ i₁ i₂ : Fin k,
      avg (fun u : Fin k → Fin s → Bool => tieWt u i₁) =
      avg (fun u : Fin k → Fin s → Bool => tieWt u i₂) := by
    intro i₁ i₂
    let τ : Fin k ≃ Fin k := Equiv.swap i₁ i₂
    let e : (Fin k → Fin s → Bool) ≃ (Fin k → Fin s → Bool) :=
      { toFun := fun u i => u (τ i)
        invFun := fun u i => u (τ.symm i)
        left_inv := fun u => by funext i; simp
        right_inv := fun u => by funext i; simp }
    rw [← avg_equiv e (fun u => tieWt u i₂)]
    congr 1
    funext u
    have hbest : best (fun i => score (e u i)) = best (fun i => score (u i)) :=
      best_equiv τ (fun i => score (u i))
    have hmem : ∀ i : Fin k, i ∈ tieSet (e u) ↔ τ i ∈ tieSet u := by
      intro i
      simp only [tieSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbest]
      rfl
    have hcard : (tieSet (e u)).card = (tieSet u).card := by
      refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
      · intro i hi; exact (hmem i).mp hi
      · intro a _ b _ hab; exact τ.injective hab
      · intro b hb
        refine ⟨τ.symm b, ?_, τ.apply_symm_apply b⟩
        rw [hmem, τ.apply_symm_apply]
        exact hb
    have hmem2 : i₂ ∈ tieSet (e u) ↔ i₁ ∈ tieSet u := by
      rw [hmem]
      simp [τ]
    unfold tieWt
    rw [hcard]
    by_cases h1 : i₁ ∈ tieSet u
    · rw [if_pos h1, if_pos (hmem2.mpr h1)]
    · rw [if_neg h1, if_neg (mt hmem2.mp h1)]
  have hsum : (∑ i : Fin k, avg (fun u : Fin k → Fin s → Bool => tieWt u i)) = 1 := by
    rw [← avg_finset_sum]
    have hfun : (fun u : Fin k → Fin s → Bool => ∑ i : Fin k, tieWt u i) = fun _ => 1 := by
      funext u
      exact sum_tieWt hk u
    rw [hfun, avg_const]
  have hconst : (∑ i : Fin k, avg (fun u : Fin k → Fin s → Bool => tieWt u i)) =
      (k : ℝ) * avg (fun u : Fin k → Fin s → Bool => tieWt u i₀) := by
    calc
      (∑ i : Fin k, avg (fun u : Fin k → Fin s → Bool => tieWt u i))
        = ∑ _i : Fin k, avg (fun u : Fin k → Fin s → Bool => tieWt u i₀) :=
          Finset.sum_congr rfl fun i _ => heq i i₀
      _ = (k : ℝ) * avg (fun u : Fin k → Fin s → Bool => tieWt u i₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [hconst] at hsum
  exact eq_div_of_mul_eq hk0 (by linarith)

lemma M_add_mul {k l s t : ℕ} (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let eRow : Fin k × Fin l ≃ Fin (k * l) := finProdFinEquiv
  let eCol : Fin s ⊕ Fin t ≃ Fin (s + t) := finSumFinEquiv
  let pack :
      (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) ≃
      (Fin (k * l) → Fin (s + t) → Bool) :=
    { toFun := fun xy r c =>
        match eCol.symm c with
        | Sum.inl p => xy.1 (eRow.symm r).1 (eRow.symm r).2 p
        | Sum.inr q => xy.2 (eRow.symm r).1 (eRow.symm r).2 q
      invFun := fun a =>
        (fun i j p => a (eRow (i, j)) (eCol (Sum.inl p)),
         fun i j q => a (eRow (i, j)) (eCol (Sum.inr q)))
      left_inv := fun xy => by
        ext i j p <;> simp
      right_inv := fun a => by
        funext r c
        dsimp only
        cases hc : eCol.symm c with
        | inl p =>
          dsimp only
          rw [Equiv.apply_symm_apply, ← hc, Equiv.apply_symm_apply]
        | inr q =>
          dsimp only
          rw [Equiv.apply_symm_apply, ← hc, Equiv.apply_symm_apply] }
  have hscore_pack : ∀ (x : Fin k → Fin l → Fin s → Bool) (y : Fin k → Fin l → Fin t → Bool)
      (p : Fin k × Fin l),
      score (pack (x, y) (eRow p)) = score (x p.1 p.2) + score (y p.1 p.2) := by
    intro x y p
    unfold score
    rw [← Equiv.sum_comp eCol, Fintype.sum_sum_type]
    simp [pack]
  have hbest_pack : ∀ (x : Fin k → Fin l → Fin s → Bool) (y : Fin k → Fin l → Fin t → Bool),
      best (fun r => score (pack (x, y) r)) =
      best (fun p : Fin k × Fin l => score (x p.1 p.2) + score (y p.1 p.2)) := by
    intro x y
    rw [← best_equiv eRow (fun r => score (pack (x, y) r))]
    congr 1
    funext p
    exact hscore_pack x y p
  have hinner : ∀ y : Fin k → Fin l → Fin t → Bool,
      M k s + (1 / (k : ℝ)) * ∑ i : Fin k, best (fun j => score (y i j)) ≤
      avg (fun x : Fin k → Fin l → Fin s → Bool => best (fun r => score (pack (x, y) r))) := by
    intro y
    let jStar : Fin k → Fin l := fun i => Classical.choose (exists_best (fun j => score (y i j)))
    have hjStar : ∀ i : Fin k, score (y i (jStar i)) = best (fun j => score (y i j)) :=
      fun i => Classical.choose_spec (exists_best (fun j => score (y i j)))
    let proj : (Fin k → Fin l → Fin s → Bool) → (Fin k → Fin s → Bool) :=
      fun x i => x i (jStar i)
    have hpt : ∀ x : Fin k → Fin l → Fin s → Bool,
        best (fun i => score (proj x i)) +
          ∑ i : Fin k, tieWt (proj x) i * best (fun j => score (y i j)) ≤
        best (fun r => score (pack (x, y) r)) := by
      intro x
      rw [hbest_pack x y]
      have hsum1 : (∑ i : Fin k, tieWt (proj x) i) = 1 := sum_tieWt hk (proj x)
      have hlhs : best (fun i => score (proj x i)) +
            ∑ i : Fin k, tieWt (proj x) i * best (fun j => score (y i j)) =
          ∑ i : Fin k, tieWt (proj x) i *
            (best (fun i' => score (proj x i')) + best (fun j => score (y i j))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      rw [hlhs]
      calc
        (∑ i : Fin k, tieWt (proj x) i *
            (best (fun i' => score (proj x i')) + best (fun j => score (y i j))))
          ≤ ∑ i : Fin k, tieWt (proj x) i *
              best (fun p : Fin k × Fin l => score (x p.1 p.2) + score (y p.1 p.2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ∈ tieSet (proj x)
            · apply mul_le_mul_of_nonneg_left _ (tieWt_nonneg (proj x) i)
              have h1 : score (proj x i) = best (fun i' => score (proj x i')) :=
                (Finset.mem_filter.mp hi).2
              rw [← h1, ← hjStar i]
              exact le_best (fun p : Fin k × Fin l => score (x p.1 p.2) + score (y p.1 p.2))
                (i, jStar i)
            · simp [tieWt, hi]
        _ = best (fun p : Fin k × Fin l => score (x p.1 p.2) + score (y p.1 p.2)) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
    have havg := avg_le_avg hpt
    rw [avg_add, avg_finset_sum] at havg
    have hterm1 : avg (fun x : Fin k → Fin l → Fin s → Bool => best (fun i => score (proj x i))) =
        M k s := avg_proj_row jStar (fun u => best (fun i => score (u i)))
    have hterm2 : ∀ i : Fin k,
        avg (fun x : Fin k → Fin l → Fin s → Bool =>
          tieWt (proj x) i * best (fun j => score (y i j))) =
        (1 / (k : ℝ)) * best (fun j => score (y i j)) := by
      intro i
      rw [avg_mul_const, avg_proj_row jStar (fun u => tieWt u i), avg_tieWt hk i]
    rw [hterm1, Finset.sum_congr rfl fun i _ => hterm2 i, ← Finset.mul_sum] at havg
    exact havg
  have houter := avg_le_avg hinner
  rw [avg_add, avg_const, avg_const_mul, avg_finset_sum] at houter
  have hMlt : ∀ i : Fin k,
      avg (fun y : Fin k → Fin l → Fin t → Bool => best (fun j => score (y i j))) = M l t := by
    intro i
    exact avg_coord i (fun w : Fin l → Fin t → Bool => best (fun j => score (w j)))
  rw [Finset.sum_congr rfl fun i _ => hMlt i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at houter
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hsimp : (1 / (k : ℝ)) * ((k : ℝ) * M l t) = M l t := by
    field_simp [hk0]
  rw [hsimp] at houter
  have hMkl : avg (fun y : Fin k → Fin l → Fin t → Bool =>
      avg (fun x : Fin k → Fin l → Fin s → Bool => best (fun r => score (pack (x, y) r)))) =
      M (k * l) (s + t) := by
    let eSwap :
        (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) ≃
        (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) :=
      Equiv.prodComm _ _
    let F : (Fin (k * l) → Fin (s + t) → Bool) → ℝ := fun a => best (fun r => score (a r))
    have h1 : avg (fun y : Fin k → Fin l → Fin t → Bool =>
          avg (fun x : Fin k → Fin l → Fin s → Bool => F (pack (x, y)))) =
        avg (fun yx : (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) =>
          F (pack (eSwap yx))) :=
      (avg_prod (fun yx : (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) =>
        F (pack (eSwap yx)))).symm
    have h2 : avg (fun yx : (Fin k → Fin l → Fin t → Bool) × (Fin k → Fin l → Fin s → Bool) =>
          F (pack (eSwap yx))) =
        avg (fun xy : (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) =>
          F (pack xy)) :=
      avg_equiv eSwap (fun xy => F (pack xy))
    have h3 : avg (fun xy : (Fin k → Fin l → Fin s → Bool) × (Fin k → Fin l → Fin t → Bool) =>
          F (pack xy)) = avg F :=
      avg_equiv pack F
    exact h1.trans (h2.trans h3)
  rw [hMkl] at houter
  exact houter

lemma M_pow_ge {k r : ℕ} (hk : 0 < k) :
    ∀ m : ℕ, 0 < m → (m : ℝ) * M k r ≤ M (k ^ m) (m * r)
  | 0, hm => (Nat.not_lt_zero 0 hm).elim
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := M_pow_ge (r := r) hk (m + 1) (Nat.succ_pos m)
    have hstep := M_add_mul (k := k ^ (m + 1)) (l := k) (s := (m + 1) * r) (t := r)
      (pow_pos hk (m + 1)) hk
    have hpow : k ^ (m + 1) * k = k ^ (m + 2) := (pow_succ k (m + 1)).symm
    have hmul : (m + 1) * r + r = (m + 2) * r := by ring
    rw [hpow, hmul] at hstep
    push_cast at ih ⊢
    linarith

lemma M_two_three_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * M 2 1 + (b : ℝ) * M 3 1 ≤ M (2 ^ a * 3 ^ b) (a + b) := by
  have h1 := M_pow_ge (k := 2) (r := 1) (by norm_num) a ha
  have h2 := M_pow_ge (k := 3) (r := 1) (by norm_num) b hb
  have h3 := M_add_mul (k := 2 ^ a) (l := 3 ^ b) (s := a) (t := b)
    (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)
  simp only [mul_one] at h1 h2
  linarith

lemma M_balanced_two {m q a : ℕ} (ha : 0 < a) (ham : a < m) :
    (a : ℝ) * M 2 (q + 1) + ((m - a : ℕ) : ℝ) * M 2 q ≤ M (2 ^ m) (m * q + a) := by
  have hma : 0 < m - a := Nat.sub_pos_of_lt ham
  have h1 := M_pow_ge (k := 2) (r := q + 1) (by norm_num) a ha
  have h2 := M_pow_ge (k := 2) (r := q) (by norm_num) (m - a) hma
  have h3 := M_add_mul (k := 2 ^ a) (l := 2 ^ (m - a))
    (s := a * (q + 1)) (t := (m - a) * q)
    (pow_pos (by norm_num) a) (pow_pos (by norm_num) (m - a))
  have hpow : 2 ^ a * 2 ^ (m - a) = 2 ^ m := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt ham)]
  have hlen : a * (q + 1) + (m - a) * q = m * q + a := by
    have : a + (m - a) = m := Nat.add_sub_of_le (le_of_lt ham)
    zify [le_of_lt ham]
    ring
  rw [hpow, hlen] at h3
  linarith

end Superadditivity

section UpperBound

lemma M_le_t {k t : ℕ} (hk : 0 < k) : M k t ≤ (t : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold M
  calc
    avg (fun a : Fin k → Fin t → Bool => best (fun i => score (a i)))
      ≤ avg (fun _ : Fin k → Fin t → Bool => (t : ℝ)) :=
        avg_le_avg fun a => best_le fun i => score_le (a i)
    _ = (t : ℝ) := avg_const (t : ℝ)

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let g : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
  have hderiv : ∀ y : ℝ, HasDerivAt g (y * Real.sinh y) y := by
    intro y
    have h1 := (hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)
    have h2 : HasDerivAt g (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
      h1.sub (Real.hasDerivAt_sinh y)
    convert h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hderiv y).continuousAt).continuousOn
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y).deriv]
      have hsh : 0 ≤ Real.sinh y := by
        rw [Real.sinh_eq]
        have hle : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hy])
        linarith
      exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp hy)) hsh
  have hg : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at hg
  linarith

lemma cosh_le_exp_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  rw [← Real.cosh_eq]
  let h : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2)) * Real.cosh y
  have hderiv : ∀ y : ℝ,
      HasDerivAt h (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
    intro y
    have hpow : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y := by
      have hp : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-(((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2)) y :=
        ((hasDerivAt_pow 2 y).div_const 2).neg
      convert hp using 1
      norm_num
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
        (Real.exp (-(y ^ 2 / 2)) * (-y)) y :=
      (Real.hasDerivAt_exp _).comp y hpow
    have hprod : HasDerivAt h
        (Real.exp (-(y ^ 2 / 2)) * (-y) * Real.cosh y +
          Real.exp (-(y ^ 2 / 2)) * Real.sinh y) y :=
      hexp.mul (Real.hasDerivAt_cosh y)
    convert hprod using 1
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hderiv y).continuousAt).continuousOn
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y).deriv]
      have hsub : Real.sinh y - y * Real.cosh y ≤ 0 :=
        sub_nonpos.mpr (sinh_le_mul_cosh (le_of_lt (Set.mem_Ioi.mp hy)))
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hsub
  have hh : h x ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hh
  have hmul : Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) ≤
      Real.exp (x ^ 2 / 2) * 1 :=
    mul_le_mul_of_nonneg_left hh (le_of_lt (Real.exp_pos _))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

lemma avg_exp_score (t : ℕ) (lam : ℝ) :
    avg (fun w : Fin t → Bool => Real.exp (lam * score w)) =
    ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
  unfold avg
  have hterm : ∀ w : Fin t → Bool,
      Real.exp (lam * score w) = ∏ i : Fin t, Real.exp (lam * (if w i then (1 : ℝ) else -1)) := by
    intro w
    unfold score
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hterm]
  have hprod :
      (∑ w : Fin t → Bool, ∏ i : Fin t, Real.exp (lam * (if w i then (1 : ℝ) else -1))) =
      ∏ _i : Fin t, ∑ b : Bool, Real.exp (lam * (if b then (1 : ℝ) else -1)) := by
    exact (Fintype.prod_sum (fun (_ : Fin t) (b : Bool) =>
      Real.exp (lam * (if b then (1 : ℝ) else -1)))).symm
  rw [hprod]
  have hbool : (∑ b : Bool, Real.exp (lam * (if b then (1 : ℝ) else -1))) =
      Real.exp lam + Real.exp (-lam) := by
    rw [Fintype.sum_bool]
    simp
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbool,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [div_pow]

lemma M_le_sqrt_two_mul_log {k t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    M k t ≤ Real.sqrt (2 * (t : ℝ) * Real.log (k : ℝ)) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [M_one]
    exact Real.sqrt_nonneg _
  · have hk2 : 2 ≤ k := by omega
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hkR
    let lam : ℝ := Real.sqrt (2 * Real.log (k : ℝ) / (t : ℝ))
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hlam_sq : lam ^ 2 = 2 * Real.log (k : ℝ) / (t : ℝ) :=
      Real.sq_sqrt (by positivity)
    let N : ℝ := (Fintype.card (Fin k → Fin t → Bool) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN_pos
    have hjensen : Real.exp (lam * M k t) ≤
        avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => score (a i)))) := by
      have hconv := convexOn_exp.map_sum_le
        (t := (Finset.univ : Finset (Fin k → Fin t → Bool)))
        (w := fun _ => 1 / N)
        (p := fun a => lam * best (fun i => score (a i)))
        (fun _ _ => by positivity)
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [N]
          have hN_ne' : (Fintype.card (Fin k → Fin t → Bool) : ℝ) ≠ 0 := hN_ne
          field_simp [hN_ne'])
        (fun _ _ => Set.mem_univ _)
      have hlhs : (∑ a : Fin k → Fin t → Bool, (1 / N) • (lam * best (fun i => score (a i)))) =
          lam * M k t := by
        simp only [smul_eq_mul, one_div]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        unfold M avg
        dsimp only [N]
        ring
      have hrhs : (∑ a : Fin k → Fin t → Bool,
            (1 / N) • Real.exp (lam * best (fun i => score (a i)))) =
          avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * best (fun i => score (a i)))) := by
        simp only [smul_eq_mul, one_div]
        rw [← Finset.mul_sum]
        unfold avg
        dsimp only [N]
        ring
      rw [hlhs, hrhs] at hconv
      exact hconv
    have hunion : avg (fun a : Fin k → Fin t → Bool =>
          Real.exp (lam * best (fun i => score (a i)))) ≤
        avg (fun a : Fin k → Fin t → Bool => ∑ i : Fin k, Real.exp (lam * score (a i))) := by
      refine avg_le_avg fun a => ?_
      obtain ⟨i₀, hi₀⟩ := exists_best (fun i => score (a i))
      rw [← hi₀]
      exact Finset.single_le_sum (f := fun i : Fin k => Real.exp (lam * score (a i)))
        (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i₀)
    have hmgf : avg (fun a : Fin k → Fin t → Bool =>
          ∑ i : Fin k, Real.exp (lam * score (a i))) =
        (k : ℝ) * ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
      rw [avg_finset_sum]
      have hcoord : ∀ i : Fin k,
          avg (fun a : Fin k → Fin t → Bool => Real.exp (lam * score (a i))) =
          ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := by
        intro i
        rw [avg_coord i (fun w => Real.exp (lam * score w)), avg_exp_score t lam]
      rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hcosh_pow : ((Real.exp lam + Real.exp (-lam)) / 2) ^ t ≤
        (Real.exp (lam ^ 2 / 2)) ^ t := by
      refine pow_le_pow_left₀ ?_ (cosh_le_exp_half_sq (le_of_lt hlam_pos)) t
      positivity
    have hexp_bound : (k : ℝ) * (Real.exp (lam ^ 2 / 2)) ^ t =
        Real.exp (Real.log (k : ℝ) + (t : ℝ) * (lam ^ 2 / 2)) := by
      rw [Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
    have hall : Real.exp (lam * M k t) ≤
        Real.exp (Real.log (k : ℝ) + (t : ℝ) * (lam ^ 2 / 2)) := by
      calc
        Real.exp (lam * M k t)
          ≤ avg (fun a : Fin k → Fin t → Bool => ∑ i : Fin k, Real.exp (lam * score (a i))) :=
            le_trans hjensen hunion
        _ = (k : ℝ) * ((Real.exp lam + Real.exp (-lam)) / 2) ^ t := hmgf
        _ ≤ (k : ℝ) * (Real.exp (lam ^ 2 / 2)) ^ t :=
            mul_le_mul_of_nonneg_left hcosh_pow (Nat.cast_nonneg k)
        _ = Real.exp (Real.log (k : ℝ) + (t : ℝ) * (lam ^ 2 / 2)) := hexp_bound
    have hlin : lam * M k t ≤ Real.log (k : ℝ) + (t : ℝ) * (lam ^ 2 / 2) :=
      Real.exp_le_exp.mp hall
    have hrhs_eq : Real.log (k : ℝ) + (t : ℝ) * (lam ^ 2 / 2) = 2 * Real.log (k : ℝ) := by
      rw [hlam_sq]
      field_simp [ne_of_gt htR]
      ring
    rw [hrhs_eq] at hlin
    have hprod_eq : lam * Real.sqrt (2 * (t : ℝ) * Real.log (k : ℝ)) = 2 * Real.log (k : ℝ) := by
      dsimp only [lam]
      rw [← Real.sqrt_mul (by positivity)]
      have harg : 2 * Real.log (k : ℝ) / (t : ℝ) * (2 * (t : ℝ) * Real.log (k : ℝ)) =
          (2 * Real.log (k : ℝ)) ^ 2 := by
        field_simp [ne_of_gt htR]
      rw [harg, Real.sqrt_sq (by linarith)]
    rw [← hprod_eq] at hlin
    exact le_of_mul_le_mul_left hlin hlam_pos

end UpperBound

section LowerBound

lemma centralBinom_succ_rel (r : ℕ) :
    (Nat.centralBinom (r + 1) : ℝ) / 4 ^ (r + 1) =
    ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) * ((Nat.centralBinom r : ℝ) / 4 ^ r) := by
  have hnat : (r + 1) * Nat.centralBinom (r + 1) = 2 * (2 * r + 1) * Nat.centralBinom r := by
    have h := Nat.succ_mul_centralBinom_succ r
    omega
  have hreal : ((r : ℝ) + 1) * (Nat.centralBinom (r + 1) : ℝ) =
      2 * (2 * (r : ℝ) + 1) * (Nat.centralBinom r : ℝ) := by
    exact_mod_cast hnat
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h2r2 : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  rw [pow_succ]
  field_simp [h2r2, h4]
  linarith

lemma centralBinom_sq_lower : ∀ r : ℕ, 1 ≤ r →
    5 / (16 * (r : ℝ) + 4) ≤ ((Nat.centralBinom r : ℝ) / 4 ^ r) ^ 2
  | 0, hr => (Nat.not_succ_le_zero 0 hr).elim
  | 1, _ => by
    have hcb1 : Nat.centralBinom 1 = 2 := by decide
    rw [hcb1]
    norm_num
  | r + 2, _ => by
    have ih := centralBinom_sq_lower (r + 1) (Nat.succ_pos r)
    rw [centralBinom_succ_rel (r + 1), mul_pow]
    have h1 : ((2 * ((r + 1 : ℕ) : ℝ) + 1) / (2 * ((r + 1 : ℕ) : ℝ) + 2)) ^ 2 *
          (5 / (16 * ((r + 1 : ℕ) : ℝ) + 4)) ≤
        ((2 * ((r + 1 : ℕ) : ℝ) + 1) / (2 * ((r + 1 : ℕ) : ℝ) + 2)) ^ 2 *
          ((Nat.centralBinom (r + 1) : ℝ) / 4 ^ (r + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    refine le_trans ?_ h1
    set x : ℝ := ((r + 1 : ℕ) : ℝ)
    have hx : (1 : ℝ) ≤ x := by
      dsimp only [x]
      push_cast
      linarith
    have hden1 : 0 < 16 * (x + 1) + 4 := by linarith
    have hden2 : 0 < (2 * x + 2) ^ 2 := by positivity
    have hden3 : 0 < 16 * x + 4 := by linarith
    have hcast : ((r + 2 : ℕ) : ℝ) = x + 1 := by
      simp [x]
      ring
    rw [hcast, div_pow, ← mul_div_mul_comm, div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
    nlinarith

lemma M_two_nonneg (r : ℕ) : 0 ≤ M 2 r := by
  rw [M_two_eq]
  positivity

lemma M_two_sq_lower {r : ℕ} (hr : 1 ≤ r) :
    5 * (r : ℝ) ^ 2 / (16 * (r : ℝ) + 4) ≤ (M 2 r) ^ 2 := by
  rw [M_two_eq, mul_div_assoc (r : ℝ), mul_pow]
  have h := centralBinom_sq_lower r hr
  calc
    5 * (r : ℝ) ^ 2 / (16 * (r : ℝ) + 4)
      = (r : ℝ) ^ 2 * (5 / (16 * (r : ℝ) + 4)) := by ring
    _ ≤ (r : ℝ) ^ 2 * ((Nat.centralBinom r : ℝ) / 4 ^ r) ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma M_two_ge_half_sqrt {r : ℕ} (hr : 1 ≤ r) : Real.sqrt (r : ℝ) / 2 ≤ M 2 r := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : (Real.sqrt (r : ℝ) / 2) ^ 2 ≤ (M 2 r) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    refine le_trans ?_ (M_two_sq_lower hr)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2) (by linarith : 0 < 16 * (r : ℝ) + 4)]
    nlinarith
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (M_two_nonneg r)] at habs
  exact habs

lemma M_nonneg {k t : ℕ} (hk : 0 < k) : 0 ≤ M k t := by
  calc
    (0 : ℝ) = M 1 t := (M_one t).symm
    _ ≤ M k t := M_mono_left (by norm_num) hk

lemma log_two_lt : Real.log 2 < 7 / 10 := by
  linarith [Real.log_two_lt_d9]

lemma log_three_halves_le : Real.log (3 / 2) ≤ 1 / 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  linarith

lemma log_three_lt : Real.log 3 < 11 / 10 := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h1 : (3 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 11 := by norm_num
  have h2 : (2718 / 1000 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h2' : (2718 / 1000 : ℝ) ^ 11 < (Real.exp (11 / 10)) ^ 10 := by
    rw [← Real.exp_nat_mul] at h2 ⊢
    convert h2 using 2
    norm_num
  have h3 : (3 : ℝ) ^ 10 < (Real.exp (11 / 10)) ^ 10 := lt_trans h1 h2'
  have h4 : (3 : ℝ) < Real.exp (11 / 10) :=
    lt_of_pow_lt_pow_left₀ 10 (le_of_lt (Real.exp_pos _)) h3
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4

lemma log_seven_lt : Real.log 7 < 2 := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h1 : (7 : ℝ) < (2718 / 1000 : ℝ) ^ 2 := by norm_num
  have h2 : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h2' : (2718 / 1000 : ℝ) ^ 2 < Real.exp 2 := by
    rw [← Real.exp_nat_mul] at h2
    convert h2 using 2
    norm_num
  have h3 : (7 : ℝ) < Real.exp 2 := lt_trans h1 h2'
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h3

lemma half_sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 4 * y ^ 2) :
    Real.sqrt x / 2 ≤ y := by
  have hle : Real.sqrt x ≤ 2 * y := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  linarith

lemma M_lower_case_ge_three_pow {k t : ℕ} (ht : 0 < t) (h3 : 3 ^ t ≤ k) :
    Real.sqrt 2 / 2 * (t : ℝ) ≤ M k t := by
  have hmono : M (3 ^ t) t ≤ M k t := M_mono_left (pow_pos (by norm_num) t) h3
  have hpow := M_pow_ge (k := 3) (r := 1) (by norm_num) t ht
  simp only [mul_one, M_three_one] at hpow
  have hsqrt : Real.sqrt 2 / 2 ≤ 3 / 4 := by
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hmul : Real.sqrt 2 / 2 * (t : ℝ) ≤ (t : ℝ) * (3 / 4) := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  exact le_trans hmul (le_trans hpow hmono)

lemma M_lower_case_mid {k t : ℕ} (ht : 0 < t) (h2 : 2 ^ t ≤ k) (h3 : k < 3 ^ t) :
    Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ M k t := by
  have hkpos : 0 < k := lt_of_lt_of_le (pow_pos (by norm_num) t) h2
  by_cases ht1 : t = 1
  · subst ht1
    have hk2 : k = 2 := by omega
    subst hk2
    have hM21 : M 2 1 = 1 / 2 := by
      rw [M_two_eq]
      have hcb1 : Nat.centralBinom 1 = 2 := by decide
      rw [hcb1]
      norm_num
    rw [hM21]
    apply half_sqrt_le_of_sq (by norm_num)
    have hlt := log_two_lt
    norm_num
    linarith
  · have ht2 : 2 ≤ t := by omega
    let S : Finset ℕ := (Finset.range t).filter (fun b => 2 ^ (t - b) * 3 ^ b ≤ k)
    have h0S : 0 ∈ S := by
      simp [S, ht, h2]
    let b : ℕ := S.max' ⟨0, h0S⟩
    have hbS : b ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hbt : b < t := Finset.mem_range.mp (Finset.mem_filter.mp hbS).1
    have hble : 2 ^ (t - b) * 3 ^ b ≤ k := (Finset.mem_filter.mp hbS).2
    have hbgt : k < 2 ^ (t - b - 1) * 3 ^ (b + 1) := by
      by_contra hnot
      push Not at hnot
      by_cases hb1 : b + 1 = t
      · have hsub0 : t - b - 1 = 0 := by omega
        rw [hsub0, hb1] at hnot
        simp at hnot
        omega
      · have hb1lt : b + 1 < t := by omega
        have hmem : b + 1 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb1lt, ?_⟩
          have heq : t - (b + 1) = t - b - 1 := by omega
          rw [heq]
          exact hnot
        have hle_max := Finset.le_max' S (b + 1) hmem
        omega
    have hM21 : M 2 1 = 1 / 2 := by
      rw [M_two_eq]
      have hcb1 : Nat.centralBinom 1 = 2 := by decide
      rw [hcb1]
      norm_num
    have hMlb : (2 * (t : ℝ) + (b : ℝ)) / 4 ≤ M k t := by
      by_cases hb0 : b = 0
      · have h1 := M_pow_ge (k := 2) (r := 1) (by norm_num) t ht
        have h2' := M_mono_left (t := t) (pow_pos (by norm_num) t) h2
        simp only [mul_one, hM21] at h1
        rw [hb0]
        have : (2 * (t : ℝ) + ((0 : ℕ) : ℝ)) / 4 = (t : ℝ) * (1 / 2) := by
          simp
          ring
        rw [this]
        exact le_trans h1 h2'
      · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        have htbpos : 0 < t - b := Nat.sub_pos_of_lt hbt
        have h1 := M_two_three_pow htbpos hbpos
        have hadd : t - b + b = t := Nat.sub_add_cancel (le_of_lt hbt)
        rw [hadd, hM21, M_three_one] at h1
        have h2' := M_mono_left (t := t)
          (mul_pos (pow_pos (by norm_num) (t - b)) (pow_pos (by norm_num) b)) hble
        have hcast : ((t - b : ℕ) : ℝ) = (t : ℝ) - (b : ℝ) := Nat.cast_sub (le_of_lt hbt)
        rw [hcast] at h1
        linarith
    have hk_lt_real : (k : ℝ) < (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (b + 1) := by
      have hcast : (k : ℝ) < (2 : ℝ) ^ (t - b - 1) * (3 : ℝ) ^ (b + 1) := by
        exact_mod_cast hbgt
      have hpow_eq : (2 : ℝ) ^ (t - b - 1) * (3 : ℝ) ^ (b + 1) =
          (2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (b + 1) := by
        rw [div_pow]
        have hmul : (2 : ℝ) ^ (t - b - 1) * (2 : ℝ) ^ (b + 1) = (2 : ℝ) ^ t := by
          rw [← pow_add]
          congr 1
          omega
        have hne : (2 : ℝ) ^ (b + 1) ≠ 0 := by positivity
        field_simp [hne]
        linarith [mul_comm ((2 : ℝ) ^ (t - b - 1)) ((3 : ℝ) ^ (b + 1)),
          show (2 : ℝ) ^ (t - b - 1) * (3 : ℝ) ^ (b + 1) * (2 : ℝ) ^ (b + 1) =
            (2 : ℝ) ^ (t - b - 1) * (2 : ℝ) ^ (b + 1) * (3 : ℝ) ^ (b + 1) by ring, hmul]
      rw [← hpow_eq]
      exact hcast
    have hlogk : Real.log (k : ℝ) ≤ (t : ℝ) * (7 / 10) + ((b : ℝ) + 1) * (1 / 2) := by
      have hlt : Real.log (k : ℝ) < Real.log ((2 : ℝ) ^ t * (3 / 2 : ℝ) ^ (b + 1)) :=
        Real.log_lt_log (Nat.cast_pos.mpr hkpos) hk_lt_real
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlt
      have hl2 := log_two_lt
      have hl32 := log_three_halves_le
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hb0 : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
      push_cast at hlt
      nlinarith
    apply half_sqrt_le_of_sq (M_nonneg hkpos)
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hsq1 : (t : ℝ) * Real.log (k : ℝ) ≤ 4 * ((2 * (t : ℝ) + (b : ℝ)) / 4) ^ 2 := by
      nlinarith
    have hsq2 : ((2 * (t : ℝ) + (b : ℝ)) / 4) ^ 2 ≤ (M k t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMlb 2
    nlinarith

lemma M_lower_m1 {k t : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (ht2 : 2 ≤ t) :
    Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ M k t := by
  have hkpos : 0 < k := by omega
  have hlogk : Real.log (k : ℝ) ≤ 11 / 10 := by
    have hle : Real.log (k : ℝ) ≤ Real.log 3 :=
      Real.log_le_log (Nat.cast_pos.mpr hkpos) (by exact_mod_cast hk3)
    linarith [log_three_lt]
  have hM : M 2 t ≤ M k t := M_mono_left (by norm_num) hk2
  have hsq : 5 * (t : ℝ) ^ 2 / (16 * (t : ℝ) + 4) ≤ (M k t) ^ 2 :=
    le_trans (M_two_sq_lower (by omega)) (pow_le_pow_left₀ (M_two_nonneg t) hM 2)
  apply half_sqrt_le_of_sq (M_nonneg hkpos)
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden : 0 < 16 * (t : ℝ) + 4 := by linarith
  have hkey : (t : ℝ) * (11 / 10) ≤ 4 * (5 * (t : ℝ) ^ 2 / (16 * (t : ℝ) + 4)) := by
    rw [← mul_div_assoc 4, le_div_iff₀ hden]
    nlinarith
  nlinarith

lemma M_lower_m2 {k t : ℕ} (hk4 : 4 ≤ k) (hk7 : k ≤ 7) (ht3 : 3 ≤ t) :
    Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ M k t := by
  have hkpos : 0 < k := by omega
  have hlogk : Real.log (k : ℝ) ≤ 2 := by
    have hle : Real.log (k : ℝ) ≤ Real.log 7 :=
      Real.log_le_log (Nat.cast_pos.mpr hkpos) (by exact_mod_cast hk7)
    linarith [log_seven_lt]
  have hM4 : M 4 t ≤ M k t := M_mono_left (by norm_num) hk4
  set q : ℕ := t / 2
  have hq1 : 1 ≤ q := by omega
  have hsplit : M 2 q + M 2 (t - q) ≤ M 4 t := by
    have h := M_add_mul (k := 2) (l := 2) (s := q) (t := t - q) (by norm_num) (by norm_num)
    have hadd : q + (t - q) = t := by omega
    rw [hadd] at h
    simpa using h
  have hMsum : M 2 q + M 2 (t - q) ≤ M k t := le_trans hsplit hM4
  apply half_sqrt_le_of_sq (M_nonneg hkpos)
  have hgoal : (t : ℝ) / 2 ≤ (M 2 q + M 2 (t - q)) ^ 2 := by
    by_cases heven : t % 2 = 0
    · have htq : t - q = q := by omega
      have ht_eq : (t : ℝ) = 2 * (q : ℝ) := by
        have : t = 2 * q := by omega
        exact_mod_cast this
      rw [htq, ht_eq]
      have hsq := M_two_sq_lower hq1
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hden : 0 < 16 * (q : ℝ) + 4 := by linarith
      have hkey : (q : ℝ) ≤ 4 * (5 * (q : ℝ) ^ 2 / (16 * (q : ℝ) + 4)) := by
        rw [mul_div_assoc', le_div_iff₀ hden]
        nlinarith
      nlinarith
    · have htq : t - q = q + 1 := by omega
      have ht_eq : (t : ℝ) = 2 * (q : ℝ) + 1 := by
        have : t = 2 * q + 1 := by omega
        exact_mod_cast this
      rw [htq, ht_eq]
      set u : ℝ := M 2 q
      set v : ℝ := M 2 (q + 1)
      have hu0 : 0 ≤ u := M_two_nonneg q
      have hv0 : 0 ≤ v := M_two_nonneg (q + 1)
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hu2 : 5 * (q : ℝ) ^ 2 / (16 * (q : ℝ) + 4) ≤ u ^ 2 := M_two_sq_lower hq1
      have hv2 : 5 * ((q : ℝ) + 1) ^ 2 / (16 * (q : ℝ) + 20) ≤ v ^ 2 := by
        have h := M_two_sq_lower (r := q + 1) (by omega)
        push_cast at h
        have h1 : 16 * ((q : ℝ) + 1) + 4 = 16 * (q : ℝ) + 20 := by ring
        rw [h1] at h
        exact h
      have huv : 5 * (q : ℝ) * ((q : ℝ) + 1) / (16 * (q : ℝ) + 12) ≤ u * v := by
        have hsq_prod : (5 * (q : ℝ) * ((q : ℝ) + 1) / (16 * (q : ℝ) + 12)) ^ 2 ≤ (u * v) ^ 2 := by
          rw [mul_pow]
          have hmul := mul_le_mul hu2 hv2 (by positivity) (sq_nonneg u)
          refine le_trans ?_ hmul
          rw [div_pow, ← mul_div_mul_comm,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have habs := sq_le_sq.mp hsq_prod
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg hu0 hv0)] at habs
        exact habs
      have hden1 : 0 < 16 * (q : ℝ) + 4 := by linarith
      have hden2 : 0 < 16 * (q : ℝ) + 20 := by linarith
      have hden3 : 0 < 16 * (q : ℝ) + 12 := by linarith
      have halg : (2 * (q : ℝ) + 1) / 2 ≤
          5 * (q : ℝ) ^ 2 / (16 * (q : ℝ) + 4) +
          5 * ((q : ℝ) + 1) ^ 2 / (16 * (q : ℝ) + 20) +
          2 * (5 * (q : ℝ) * ((q : ℝ) + 1) / (16 * (q : ℝ) + 12)) := by
        have hdiff_nonneg : 0 ≤
            2 * (5 * (q : ℝ) ^ 2 * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) +
              5 * ((q : ℝ) + 1) ^ 2 * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 12) +
              10 * (q : ℝ) * ((q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20)) -
            (2 * (q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) := by
          have hpoly :
              2 * (5 * (q : ℝ) ^ 2 * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) +
                5 * ((q : ℝ) + 1) ^ 2 * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 12) +
                10 * (q : ℝ) * ((q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20)) -
              (2 * (q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) =
              800 + 12416 * ((q : ℝ) - 1) + 20352 * ((q : ℝ) - 1) ^ 2 +
              11264 * ((q : ℝ) - 1) ^ 3 + 2048 * ((q : ℝ) - 1) ^ 4 := by ring
          rw [hpoly]
          have hq1' : 0 ≤ (q : ℝ) - 1 := by linarith
          positivity
        have hprod_pos : 0 < 2 * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) := by
          positivity
        rw [← sub_nonneg]
        have hcomb :
            5 * (q : ℝ) ^ 2 / (16 * (q : ℝ) + 4) +
            5 * ((q : ℝ) + 1) ^ 2 / (16 * (q : ℝ) + 20) +
            2 * (5 * (q : ℝ) * ((q : ℝ) + 1) / (16 * (q : ℝ) + 12)) -
            (2 * (q : ℝ) + 1) / 2 =
            (2 * (5 * (q : ℝ) ^ 2 * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12) +
              5 * ((q : ℝ) + 1) ^ 2 * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 12) +
              10 * (q : ℝ) * ((q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20)) -
              (2 * (q : ℝ) + 1) * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12)) /
            (2 * (16 * (q : ℝ) + 4) * (16 * (q : ℝ) + 20) * (16 * (q : ℝ) + 12)) := by
          field_simp [ne_of_gt hden1, ne_of_gt hden2, ne_of_gt hden3]
          ring
        rw [hcomb]
        exact div_nonneg hdiff_nonneg (le_of_lt hprod_pos)
      nlinarith
  have hsqM : (M 2 q + M 2 (t - q)) ^ 2 ≤ (M k t) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (M_two_nonneg q) (M_two_nonneg (t - q))) hMsum 2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

lemma M_lower_m_ge3 {k t m : ℕ} (hm3 : 3 ≤ m) (hmt : m < t)
    (hlow : 2 ^ m ≤ k) (hhigh : k < 2 ^ (m + 1)) :
    Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ M k t := by
  have hkpos : 0 < k := lt_of_lt_of_le (pow_pos (by norm_num) m) hlow
  set q : ℕ := t / m
  set a : ℕ := t % m
  have hq1 : 1 ≤ q := by
    have : 0 < t / m := Nat.div_pos (le_of_lt hmt) (by omega)
    omega
  have ham : a < m := Nat.mod_lt t (by omega)
  have ht_eq_nat : m * q + a = t := Nat.div_add_mod t m
  have hM2m : M (2 ^ m) t ≤ M k t := M_mono_left (pow_pos (by norm_num) m) hlow
  have hcomb_M : (a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - a : ℕ) : ℝ) * Real.sqrt (q : ℝ) ≤
      2 * M k t := by
    by_cases ha0 : a = 0
    · have ht_mq : m * q = t := by omega
      have h1 := M_pow_ge (k := 2) (r := q) (by norm_num) m (by omega)
      rw [ht_mq] at h1
      have h2 := M_two_ge_half_sqrt hq1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hcast : ((m - a : ℕ) : ℝ) = (m : ℝ) := by simp [ha0]
      rw [hcast, ha0]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      nlinarith
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      have h1 := M_balanced_two (m := m) (q := q) (a := a) hapos ham
      rw [ht_eq_nat] at h1
      have h2 := M_two_ge_half_sqrt (r := q + 1) (by omega)
      have h3 := M_two_ge_half_sqrt (r := q) hq1
      push_cast at h2
      have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hmaR : (0 : ℝ) ≤ ((m - a : ℕ) : ℝ) := Nat.cast_nonneg (m - a)
      nlinarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have haR : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hma_cast : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt ham)
  have htR : (t : ℝ) = (m : ℝ) * (q : ℝ) + (a : ℝ) := by exact_mod_cast ht_eq_nat.symm
  have hsqrt_prod : (q : ℝ) + 41 / 100 ≤ Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [Real.le_sqrt (by linarith) (by positivity)]
    nlinarith
  have hsq_expand :
      ((a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - a : ℕ) : ℝ) * Real.sqrt (q : ℝ)) ^ 2 =
      (a : ℝ) ^ 2 * ((q : ℝ) + 1) + ((m : ℝ) - (a : ℝ)) ^ 2 * (q : ℝ) +
      2 * (a : ℝ) * ((m : ℝ) - (a : ℝ)) * (Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1)) := by
    rw [hma_cast]
    have hsq1 : Real.sqrt ((q : ℝ) + 1) ^ 2 = (q : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
    calc
      ((a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m : ℝ) - (a : ℝ)) * Real.sqrt (q : ℝ)) ^ 2
        = (a : ℝ) ^ 2 * Real.sqrt ((q : ℝ) + 1) ^ 2 +
          ((m : ℝ) - (a : ℝ)) ^ 2 * Real.sqrt (q : ℝ) ^ 2 +
          2 * (a : ℝ) * ((m : ℝ) - (a : ℝ)) * (Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1)) := by
          ring
      _ = _ := by rw [hsq1, hsq2]
  have hma_nonneg : (0 : ℝ) ≤ (m : ℝ) - (a : ℝ) := by
    rw [← hma_cast]
    exact Nat.cast_nonneg _
  have hsq_lb1 :
      (m : ℝ) * (t : ℝ) - 9 / 50 * ((a : ℝ) * ((m : ℝ) - (a : ℝ))) ≤
      ((a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - a : ℕ) : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [hsq_expand]
    have hmul : 2 * (a : ℝ) * ((m : ℝ) - (a : ℝ)) * ((q : ℝ) + 41 / 100) ≤
        2 * (a : ℝ) * ((m : ℝ) - (a : ℝ)) * (Real.sqrt (q : ℝ) * Real.sqrt ((q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)
    rw [htR]
    nlinarith
  have h5am : 5 * ((a : ℝ) * ((m : ℝ) - (a : ℝ))) ≤ (m : ℝ) * (t : ℝ) := by
    rw [htR]
    have hmq : (m : ℝ) ≤ (m : ℝ) * (q : ℝ) := by nlinarith
    have h1 : (m : ℝ) * ((m : ℝ) + (a : ℝ)) ≤ (m : ℝ) * ((m : ℝ) * (q : ℝ) + (a : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 5 * ((a : ℝ) * ((m : ℝ) - (a : ℝ))) ≤ (m : ℝ) * ((m : ℝ) + (a : ℝ)) := by
      nlinarith [sq_nonneg ((m : ℝ) - 2 * (a : ℝ)), sq_nonneg (a : ℝ)]
    linarith
  have hsq_lb2 : (241 / 250 : ℝ) * ((m : ℝ) * (t : ℝ)) ≤ (2 * M k t) ^ 2 := by
    have h1 : (241 / 250 : ℝ) * ((m : ℝ) * (t : ℝ)) ≤
        ((a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - a : ℕ) : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
      linarith
    have h2 : ((a : ℝ) * Real.sqrt ((q : ℝ) + 1) + ((m - a : ℕ) : ℝ) * Real.sqrt (q : ℝ)) ^ 2 ≤
        (2 * M k t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcomb_M 2
    linarith
  have hlogk : Real.log (k : ℝ) ≤ (241 / 250 : ℝ) * (m : ℝ) := by
    have hklt : (k : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hhigh
    have hlt : Real.log (k : ℝ) < Real.log ((2 : ℝ) ^ (m + 1)) :=
      Real.log_lt_log (Nat.cast_pos.mpr hkpos) hklt
    rw [Real.log_pow] at hlt
    push_cast at hlt
    have hl2 := log_two_lt
    nlinarith
  apply half_sqrt_le_of_sq (M_nonneg hkpos)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

lemma M_lower {k t : ℕ} (hk : 0 < k) (ht : 0 < t) :
    min (Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2) (Real.sqrt 2 / 2 * (t : ℝ)) ≤ M k t := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [M_one]
    refine le_trans (min_le_left _ _) ?_
    simp
  · by_cases h3 : 3 ^ t ≤ k
    · exact le_trans (min_le_right _ _) (M_lower_case_ge_three_pow ht h3)
    · push Not at h3
      by_cases h2 : 2 ^ t ≤ k
      · exact le_trans (min_le_left _ _) (M_lower_case_mid ht h2 h3)
      · push Not at h2
        refine le_trans (min_le_left _ _) ?_
        have hk2 : 2 ≤ k := by omega
        set m : ℕ := Nat.log 2 k
        have hm1 : 1 ≤ m := by
          have : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
          exact this
        have hlow : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
        have hhigh : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
        have hmt : m < t := by
          have hpow : 2 ^ m < 2 ^ t := lt_of_le_of_lt hlow h2
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
        by_cases hm_eq1 : m = 1
        · rw [hm_eq1] at hhigh hmt
          exact M_lower_m1 hk2 (by omega) (by omega)
        · by_cases hm_eq2 : m = 2
          · rw [hm_eq2] at hlow hhigh hmt
            exact M_lower_m2 (by omega) (by omega) (by omega)
          · exact M_lower_m_ge3 (by omega) hmt hlow hhigh

lemma M_lower_of_log_le {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hlog : Real.log (k : ℝ) ≤ 2 * (t : ℝ)) :
    Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ M k t := by
  have h := M_lower hk ht
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hle : Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) / 2 ≤ Real.sqrt 2 / 2 * (t : ℝ) := by
    have hmul : (t : ℝ) * Real.log (k : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by nlinarith
    have hsq : Real.sqrt ((t : ℝ) * Real.log (k : ℝ)) ≤ Real.sqrt (2 * (t : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hmul
    have hrhs_sq : Real.sqrt (2 * (t : ℝ) ^ 2) = Real.sqrt 2 * (t : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ht0]
    rw [hrhs_sq] at hsq
    linarith
  rw [min_eq_left hle] at h
  exact h

end LowerBound

end MO157736Proof

theorem OMA.solution : type_of% @OMA.S_mo_157736.main := by
  refine ⟨?_, MO157736Proof.M_two_eq, fun _ _ _ _ hk hl => MO157736Proof.M_add_mul hk hl⟩
  intro k t hk ht
  exact ⟨MO157736Proof.M_lower hk ht,
    MO157736Proof.M_lower_of_log_le hk ht,
    le_min (MO157736Proof.M_le_t hk) (MO157736Proof.M_le_sqrt_two_mul_log hk ht)⟩
