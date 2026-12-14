import OMAStatements.S_mo_196155

/-
Crux (finite blocks in Davie's construction).
Put B = (Fin 4 → ZMod 2), Jₙ = (Fin n → B), and Gₙ = (Fin 5 → ZMod 2) × Jₙ.
There exist families Uₙ : Jₙ → Gₙ → ℝ and Vₙ : Jₙ₊₁ → Gₙ → ℝ for every
natural n, satisfying all of the following. Every average is uniform over
the displayed index type.
* For every n, j : Jₙ and g : Gₙ, |Uₙ j g| ≤ 1, and for every n,
  k : Jₙ₊₁ and g : Gₙ, |Vₙ k g| ≤ 1.
* For every n and j, k : Jₙ, avg over g : Gₙ of Uₙ j g × Uₙ k g is
  1 if j = k and 0 otherwise. For every n and j, k : Jₙ₊₁, avg over
  g : Gₙ of Vₙ j g × Vₙ k g is 1 if j = k and 0 otherwise.
* For every n, j : Jₙ and k : Jₙ₊₁, avg over g : Gₙ of Uₙ j g × Vₙ k g is 0.
* For every n and g, h : Gₙ, the absolute difference of avg over k : Jₙ₊₁
  of Vₙ k g × Vₙ k h and avg over j : Jₙ of Uₙ j g × Uₙ j h is at most 2(7/8)ⁿ.
* For every n, g : Gₙ and h : Gₙ₊₁, the absolute value of avg over k : Jₙ₊₁
  of Vₙ k g × Uₙ₊₁ k h is at most (7/8)ⁿ.
-/

open scoped BigOperators
open Set Filter
noncomputable section

private abbrev Bit := ZMod 2
private abbrev B := Fin 4 → Bit
private abbrev D := Fin 5 → Bit
private abbrev J (n : ℕ) := Fin n → B
private abbrev G (n : ℕ) := D × J n

private def avg {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (f : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

private theorem avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (r : ℝ) :
    avg (fun _ : ι => r) = r := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

private theorem avg_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h i)

private theorem avg_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem norm_avg_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ι → E) : ‖avg f‖ ≤ avg (fun i => ‖f i‖) := by
  rw [avg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private def sgn (x : Bit) : ℝ := if x = 0 then 1 else -1

private theorem bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sgn_add (x y : Bit) : sgn (x + y) = sgn x * sgn y := by
  rcases bit_zero_or_one x with rfl | rfl <;> rcases bit_zero_or_one y with rfl | rfl <;>
    simp [sgn, ZModModule.add_self]

private theorem sgn_norm (x : Bit) : ‖sgn x‖ = 1 := by
  unfold sgn
  split <;> norm_num

private theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | @insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add, ih]

private def dot {ι : Type*} [Fintype ι] (a b : ι → Bit) : Bit := ∑ i, a i * b i

private theorem dot_add_left {ι : Type*} [Fintype ι] (a b c : ι → Bit) :
    dot (a + b) c = dot a c + dot b c := by simp [dot, add_mul, Finset.sum_add_distrib]

private theorem dot_add_right {ι : Type*} [Fintype ι] (a b c : ι → Bit) :
    dot a (b + c) = dot a b + dot a c := by simp [dot, mul_add, Finset.sum_add_distrib]

private theorem dot_sum_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ι → Bit) (a : ι → Bit) : dot (∑ i, f i) a = ∑ i, dot (f i) a := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Bit) (i : ι) :
    dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply, mul_ite]

private def feature (b : B) : D :=
  ![b 0 * b 1, b 0 * b 2, b 0 * b 3, b 1 * b 2, b 1 * b 3]

private def mark (b : B) : Bit := b 2 * b 3

private def shift (b : B) : D := Fin.snoc b 1

private def phase (c : D) (s : Bit) (d : B) (b : B) : Bit :=
  dot (feature b) c + s * mark b + dot b d

private theorem phase_add (c c' : D) (s s' : Bit) (d d' : B) (b : B) :
    phase c s d b + phase c' s' d' b = phase (c + c') (s + s') (d + d') b := by
  simp only [phase, dot_add_right, add_mul]
  abel

private theorem phase_nonzero (c : D) (s : Bit) (d : B) (h : c ≠ 0 ∨ s ≠ 0) :
    ∃ b, phase c s d b ≠ 0 := by
  classical
  by_contra! H
  have hd : d = 0 := by
    funext i
    have hi := H (Pi.single i 1)
    fin_cases i <;>
      simpa [phase, dot, feature, mark, Fin.sum_univ_succ, Pi.single_apply] using hi
  subst d
  have h0 : c 0 = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![1, 1, 0, 0]
  have h1 : c 1 = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![1, 0, 1, 0]
  have h2 : c 2 = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![1, 0, 0, 1]
  have h3 : c 3 = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![0, 1, 1, 0]
  have h4 : c 4 = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![0, 1, 0, 1]
  have hs : s = 0 := by
    simpa [phase, dot, feature, mark, Fin.sum_univ_succ] using H ![0, 0, 1, 1]
  have hc : c = 0 := by
    funext i
    fin_cases i <;> assumption
  exact h.elim (fun h => h hc) (fun h => h hs)

private theorem local_bound (c : D) (s : Bit) (d : B) (h : c ≠ 0 ∨ s ≠ 0) :
    ‖avg (fun b => sgn (phase c s d b))‖ ≤ (7 / 8 : ℝ) := by
  classical
  obtain ⟨b, hb⟩ := phase_nonzero c s d h
  have hz : phase c s d 0 = 0 := by
    simp [phase, feature, mark, dot, Fin.sum_univ_succ]
  have hb0 : b ≠ 0 := by rintro rfl; exact hb hz
  let f : B → ℝ := fun t => sgn (phase c s d t)
  let S := (Finset.univ.erase 0).erase b
  have hcard : Fintype.card B = 16 := by norm_num [B, Bit, Fintype.card_fun, ZMod.card]
  have hS : S.card = 14 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ, hcard]
    · simp
    · simp [hb0]
  have hsum : ∑ t, f t = ∑ t ∈ S, f t := by
    have h₁ := Finset.sum_erase_add (s := (Finset.univ : Finset B)) f (Finset.mem_univ 0)
    have h₂ := Finset.sum_erase_add (s := (Finset.univ : Finset B).erase 0) f
      (show b ∈ (Finset.univ : Finset B).erase 0 by simp [hb0])
    change (∑ t ∈ S, f t) + f b = _ at h₂
    rw [← h₁, ← h₂]
    simp [f, sgn, hz, hb]
  change ‖avg f‖ ≤ _
  rw [avg, hsum, hcard, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (16 : ℝ)⁻¹ * ∑ i ∈ S, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = _ := by
      simp only [f, sgn_norm, Finset.sum_const, nsmul_eq_mul, mul_one, hS]
      norm_num

private theorem avg_eqv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → ℝ) :
    avg (fun i => f (e i)) = avg f := by simp [avg, Fintype.card_congr e, e.sum_comp]

private theorem avg_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i, j))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, mul_inv, smul_eq_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum]
  ring

private theorem avg_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : κ → ℝ) :
    avg (fun i : ι × κ => f i.1 * g i.2) = avg f * avg g := by
  rw [avg_prod]
  have hg (a : ℝ) : avg (fun j => a * g j) = a * avg g := by
    simp only [avg, smul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [hg, avg, smul_eq_mul, ← Finset.sum_mul]
  ring

private theorem avg_pi_prod {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : ι → κ → ℝ) :
    avg (fun a : ι → κ => ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg, smul_eq_mul, Fintype.card_fun, Nat.cast_pow, inv_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.prod_sum]

private theorem avg_init {n : ℕ} (f : B → ℝ) (g : J n → ℝ) :
    avg (fun k : J (n + 1) => f (k (Fin.last n)) * g (Fin.init k)) = avg f * avg g := by
  rw [← avg_eqv (Fin.snocEquiv (fun _ : Fin (n + 1) => B))]
  simpa [Fin.snocEquiv] using avg_product f g

private def pairing {n : ℕ} (a b : G n) : Bit :=
  dot a.1 b.1 + ∑ i, dot (a.2 i) (b.2 i)

private theorem pairing_add_right {n : ℕ} (a b c : G n) :
    pairing a (b + c) = pairing a b + pairing a c := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, dot_add_right,
    Finset.sum_add_distrib]
  abel

private theorem pairing_add_left {n : ℕ} (a b c : G n) :
    pairing (a + b) c = pairing a c + pairing b c := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, dot_add_left,
    Finset.sum_add_distrib]
  abel

private theorem dot_zero_right {ι : Type*} [Fintype ι] (a : ι → Bit) :
    dot a 0 = 0 := by simp [dot]

private theorem dot_zero_left {ι : Type*} [Fintype ι] (a : ι → Bit) :
    dot 0 a = 0 := by simp [dot]

private theorem pairing_detect {n : ℕ} (a : G n) (h : a ≠ 0) : ∃ b, pairing a b ≠ 0 := by
  classical
  by_contra! H
  apply h
  ext i j
  · simpa [pairing, dot_single, dot_zero_right] using H (Pi.single i 1, 0)
  · let z : J n := Pi.single i (Pi.single j 1)
    have he (k : Fin n) : dot (a.2 k) (z k) =
        if k = i then a.2 i j else 0 := by
      by_cases hk : k = i
      · subst k; simp [z, dot_single]
      · simp [z, Pi.single_apply, hk, dot_zero_right]
    simpa [pairing, he, dot_zero_right] using H (0, z)

private theorem avg_character {n : ℕ} (a : G n) :
    avg (fun b => sgn (pairing a b)) = if a = 0 then 1 else 0 := by
  classical
  split_ifs with ha
  · subst a
    simp [pairing, dot, sgn, avg_const]
  · obtain ⟨b, hb⟩ := pairing_detect a ha
    have he := avg_eqv (Equiv.addRight b) (fun c => sgn (pairing a c))
    have hf (c : G n) : sgn (pairing a (c + b)) = -sgn (pairing a c) := by
      rw [pairing_add_right, sgn_add]
      simp [sgn, hb]
    change avg (fun c => sgn (pairing a (c + b))) = _ at he
    simp_rw [hf, avg, Finset.sum_neg_distrib, smul_neg] at he
    unfold avg
    linarith

private def label {n : ℕ} (j : J n) : G n := (∑ i, feature (j i), j)

private def labelNext {n : ℕ} (k : J (n + 1)) : G n :=
  label (Fin.init k) + (shift (k (Fin.last n)), 0)

private def U (n : ℕ) (j : J n) (g : G n) : ℝ :=
  sgn (pairing (label j) g + ∑ i, mark (j i))

private def V (n : ℕ) (k : J (n + 1)) (g : G n) : ℝ :=
  sgn (pairing (labelNext k) g)

private theorem label_injective (n : ℕ) : Function.Injective (@label n) :=
  fun _ _ h => congrArg Prod.snd h

private theorem labelNext_injective (n : ℕ) : Function.Injective (@labelNext n) := by
  intro j k h
  have hinit : Fin.init j = Fin.init k := by simpa [labelNext, label] using congrArg Prod.snd h
  have ht : shift (j (Fin.last n)) = shift (k (Fin.last n)) := by
    simpa [labelNext, hinit] using congrArg Prod.fst h
  apply Fin.snocEquiv (fun _ : Fin (n + 1) => B) |>.symm.injective
  exact Prod.ext (funext fun i => by simpa [shift] using congrFun ht i.castSucc) hinit

private theorem label_disjoint {n : ℕ} (j : J n) (k : J (n + 1)) : label j ≠ labelNext k := by
  intro h
  have hinit : j = Fin.init k := by simpa [labelNext, label] using congrArg Prod.snd h
  subst j
  have ht := congrArg (fun t : G n => t.1 4) h
  have hlast : shift (k (Fin.last n)) 4 = 1 := Fin.snoc_last _ _
  simp [labelNext, label, hlast] at ht

private theorem sgn_inner {n : ℕ} (a b : G n) (r s : Bit) :
    avg (fun g => sgn (pairing a g + r) * sgn (pairing b g + s)) =
      if a = b then sgn (r + s) else 0 := by
  classical
  have hf (g : G n) : sgn (pairing a g + r) * sgn (pairing b g + s) =
      sgn (r + s) * sgn (pairing (a + b) g) := by
    simp only [← sgn_add, pairing_add_left]
    congr 1
    abel
  have hab : a + b = 0 ↔ a = b := by
    rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  simp_rw [hf, avg, ← Finset.mul_sum, smul_eq_mul]
  rw [mul_left_comm]
  change sgn (r + s) * avg (fun g => sgn (pairing (a + b) g)) = _
  by_cases h : a = b
  · rw [avg_character, if_pos (hab.mpr h), mul_one, if_pos h]
  · have h' : a + b ≠ 0 := fun hh => h (hab.mp hh)
    simp [avg_character, h', h]

private theorem local_product_bound {n : ℕ} (c : D) (s : Bit) (a : J n)
    (hs : c ≠ 0 ∨ s ≠ 0) :
    ‖avg (fun j : J n => sgn (∑ i, phase c s (a i) (j i)))‖ ≤ (7/8 : ℝ)^n := by
  simp_rw [sgn_sum]
  rw [avg_pi_prod (fun (i : Fin n) (b : B) => sgn (phase c s (a i) b))]
  simp only [Real.norm_eq_abs, Finset.abs_prod]
  simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => local_bound c s (a i) hs)

private theorem phase_label {n : ℕ} (j : J n) (g : G n) (s : Bit) :
    pairing (label j) g + s * (∑ i, mark (j i)) =
      ∑ i, phase g.1 s (g.2 i) (j i) := by
  simp only [pairing, label, phase, dot_sum_left, Finset.sum_add_distrib, Finset.mul_sum]
  abel

private theorem phase_labelNext {n : ℕ} (k : J (n + 1)) (g : G n) :
    pairing (labelNext k) g =
      dot (shift (k (Fin.last n))) g.1 + ∑ i, phase g.1 0 (g.2 i) (k i.castSucc) := by
  rw [labelNext, pairing_add_left]
  have h := phase_label (Fin.init k) g 0
  simp only [zero_mul, add_zero] at h
  rw [h]
  simp [pairing, dot_zero_left, Fin.init, add_comm]

private theorem covariance {n : ℕ} (g h : G n) :
    ‖avg (fun k => V n k g * V n k h) - avg (fun j => U n j g * U n j h)‖ ≤
      2 * (7/8 : ℝ)^n := by
  let t := g + h
  have hV (k : J (n+1)) : V n k g * V n k h =
      sgn (dot (shift (k (Fin.last n))) t.1) *
        sgn (∑ i, phase t.1 0 (t.2 i) (k i.castSucc)) := by
    rw [V, V, ← sgn_add, ← pairing_add_right, phase_labelNext, sgn_add]
  have hU (j : J n) : U n j g * U n j h = sgn (∑ i, phase t.1 0 (t.2 i) (j i)) := by
    rw [U, U, ← sgn_add]
    rw [show pairing (label j) g + (∑ i, mark (j i)) +
        (pairing (label j) h + ∑ i, mark (j i)) = pairing (label j) t + 0 * (∑ i, mark (j i)) by
      rw [pairing_add_right, zero_mul, add_zero]
      rw [add_add_add_comm, ZModModule.add_self, add_zero], phase_label]
  simp_rw [hV, hU]
  let f (b : B) := sgn (dot (shift b) t.1)
  let e (j : J n) := sgn (∑ i, phase t.1 0 (t.2 i) (j i))
  change ‖avg (fun k : J (n+1) => f (k (Fin.last n)) * e (Fin.init k)) - avg e‖ ≤ _
  rw [avg_init f e]
  by_cases ht : t.1 = 0
  · have hf : avg f = 1 := by simp [f, ht, dot_zero_right, sgn, avg_const]
    rw [hf, one_mul, sub_self, norm_zero]
    positivity
  · have hb := local_product_bound t.1 0 t.2 (Or.inl ht)
    have ha : ‖avg (fun b => sgn (dot (shift b) t.1))‖ ≤ 1 :=
      (norm_avg_le _).trans (by rw [show (fun i => ‖sgn (dot (shift i) t.1)‖) = (fun _ : B => 1) from funext fun _ => sgn_norm _]; rw [avg_const])
    calc
      _ ≤ ‖avg (fun b => sgn (dot (shift b) t.1)) *
             avg (fun j : J n => sgn (∑ i, phase t.1 0 (t.2 i) (j i)))‖ +
           ‖avg (fun j : J n => sgn (∑ i, phase t.1 0 (t.2 i) (j i)))‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        linarith only [hb, mul_le_mul ha hb (norm_nonneg _) zero_le_one]

private theorem adjacent {n : ℕ} (g : G n) (h : G (n+1)) :
    ‖avg (fun k => V n k g * U (n+1) k h)‖ ≤ (7/8 : ℝ)^n := by
  have he (k : J (n+1)) : V n k g * U (n+1) k h =
      sgn (dot (shift (k (Fin.last n))) g.1 +
        phase h.1 1 (h.2 (Fin.last n)) (k (Fin.last n))) *
      sgn (∑ i, phase (g.1 + h.1) 1 (g.2 i + h.2 i.castSucc) (k i.castSucc)) := by
    rw [V, U, ← sgn_add, phase_labelNext,
      show pairing (label k) h + ∑ i, mark (k i) =
        ∑ i, phase h.1 1 (h.2 i) (k i) by simpa using phase_label k h 1,
      Fin.sum_univ_castSucc, ← sgn_add]
    congr 1
    have hp (i : Fin n) :
        phase (g.1 + h.1) 1 (g.2 i + h.2 i.castSucc) (k i.castSucc) =
          phase g.1 0 (g.2 i) (k i.castSucc) +
          phase h.1 1 (h.2 i.castSucc) (k i.castSucc) := by
      simpa only [zero_add] using
        (phase_add g.1 h.1 0 1 (g.2 i) (h.2 i.castSucc) (k i.castSucc)).symm
    simp_rw [hp, Finset.sum_add_distrib]
    abel
  simp_rw [he]
  let f (b : B) := sgn (dot (shift b) g.1 + phase h.1 1 (h.2 (Fin.last n)) b)
  let e (j : J n) := sgn (∑ i, phase (g.1 + h.1) 1 (g.2 i + h.2 i.castSucc) (j i))
  change ‖avg (fun k : J (n+1) => f (k (Fin.last n)) * e (Fin.init k))‖ ≤ _
  rw [avg_init f e, norm_mul]
  have ha : ‖avg (fun b => sgn (dot (shift b) g.1 + phase h.1 1 (h.2 (Fin.last n)) b))‖ ≤ 1 :=
    (norm_avg_le f).trans (by simp only [f, sgn_norm, avg_const, le_refl])
  have hb := local_product_bound (g.1 + h.1) 1 (fun i => g.2 i + h.2 i.castSucc)
    (Or.inr one_ne_zero)
  simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one

private theorem U_inner (n : ℕ) (j k : J n) :
    avg (fun g => U n j g * U n k g) = if j = k then 1 else 0 := by
  classical
  simp only [U, sgn_inner, (label_injective n).eq_iff]
  split <;> simp_all [sgn, ZModModule.add_self]

private theorem V_inner (n : ℕ) (j k : J (n+1)) :
    avg (fun g => V n j g * V n k g) = if j = k then 1 else 0 := by
  classical
  simpa [V, sgn_inner, (labelNext_injective n).eq_iff, sgn] using
    sgn_inner (labelNext j) (labelNext k) 0 0

private theorem UV_inner (n : ℕ) (j : J n) (k : J (n+1)) :
    avg (fun g => U n j g * V n k g) = 0 := by
  simpa [U, V, sgn_inner, label_disjoint] using
    sgn_inner (label j) (labelNext k) (∑ i, mark (j i)) 0

private structure Frame where
  U : ∀ n, J n → G n → ℝ
  V : ∀ n, J (n + 1) → G n → ℝ
  U_bound : ∀ n j g, ‖U n j g‖ ≤ 1
  V_bound : ∀ n j g, ‖V n j g‖ ≤ 1
  U_inner : ∀ n j k, avg (fun g => U n j g * U n k g) = if j = k then 1 else 0
  V_inner : ∀ n j k, avg (fun g => V n j g * V n k g) = if j = k then 1 else 0
  UV_inner : ∀ n j k, avg (fun g => U n j g * V n k g) = 0
  covariance : ∀ n (g h : G n),
    ‖avg (fun k => V n k g * V n k h) - avg (fun j => U n j g * U n j h)‖ ≤
      2 * (7/8 : ℝ)^n
  adjacent : ∀ n (g : G n) (h : G (n+1)),
    ‖avg (fun k => V n k g * U (n+1) k h)‖ ≤ (7/8 : ℝ)^n

private local instance : TopologicalSpace (Sigma G) := ⊥
private local instance : DiscreteTopology (Sigma G) := ⟨rfl⟩

private abbrev Ambient := BoundedContinuousFunction (Sigma G) ℝ

private def inBlock (n : ℕ) (f : G n → ℝ) (p : Sigma G) : ℝ :=
  if h : p.1 = n then f (h ▸ p.2) else 0

private theorem inBlock_self (n : ℕ) (f : G n → ℝ) (g : G n) :
    inBlock n f ⟨n, g⟩ = f g := by simp [inBlock]

private theorem inBlock_other {m n : ℕ} (h : m ≠ n) (f : G n → ℝ) (g : G m) :
    inBlock n f ⟨m, g⟩ = 0 := by simp [inBlock, h]

private def generatorFun (d : Frame) : (p : Sigma J) → Sigma G → ℝ
  | ⟨0, j⟩ => inBlock 0 (d.U 0 j)
  | ⟨n+1, j⟩ => fun g => inBlock (n+1) (d.U (n+1) j) g + inBlock n (d.V n j) g

private theorem gen_self (d : Frame) (n : ℕ) (j : J n) (g : G n) :
    generatorFun d ⟨n, j⟩ ⟨n, g⟩ = d.U n j g := by
  cases n with
  | zero => exact inBlock_self _ _ _
  | succ n =>
    simp [generatorFun, inBlock_self, inBlock_other (Nat.succ_ne_self n)]

private theorem gen_next (d : Frame) (n : ℕ) (j : J (n+1)) (g : G n) :
    generatorFun d ⟨n+1, j⟩ ⟨n, g⟩ = d.V n j g := by
  simp [generatorFun, inBlock_self, inBlock_other (Nat.ne_of_lt (Nat.lt_succ_self n))]

private theorem gen_other (d : Frame) {m n : ℕ} (hm : m ≠ n) (hn : m + 1 ≠ n)
    (j : J n) (g : G m) : generatorFun d ⟨n, j⟩ ⟨m, g⟩ = 0 := by
  cases n with
  | zero => exact inBlock_other hm _ _
  | succ n =>
    have hh : m ≠ n := by omega
    simp [generatorFun, inBlock_other hm, inBlock_other hh]

private theorem generatorFun_bound (d : Frame) (p : Sigma J) (g : Sigma G) :
    ‖generatorFun d p g‖ ≤ 1 := by
  rcases p with ⟨n, j⟩
  rcases g with ⟨m, g⟩
  by_cases h : m = n
  · subst n
    rw [gen_self]
    exact d.U_bound _ _ _
  by_cases h' : m + 1 = n
  · subst n
    rw [gen_next]
    exact d.V_bound _ _ _
  · simp [gen_other d h h']

private def generator (d : Frame) (p : Sigma J) : Ambient :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (generatorFun d p) 1
    (generatorFun_bound d p)

private def counterSpace (d : Frame) : Submodule ℝ Ambient :=
  (Submodule.span ℝ (range (generator d))).topologicalClosure

private instance (d : Frame) : NormedAddCommGroup (counterSpace d) := inferInstance
private instance (d : Frame) : NormedSpace ℝ (counterSpace d) := inferInstance

private instance (d : Frame) : CompleteSpace (counterSpace d) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private def x (d : Frame) (n : ℕ) (j : J n) : counterSpace d :=
  ⟨generator d ⟨n, j⟩, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))⟩

private theorem x_bound (d : Frame) (n : ℕ) (j : J n) : ‖x d n j‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 (generatorFun_bound d ⟨n, j⟩)

private def coeff (n : ℕ) (w : G n → ℝ) : Ambient →L[ℝ] ℝ :=
  avg (fun g => w g • BoundedContinuousFunction.evalCLM ℝ ⟨n, g⟩)

private theorem coeff_apply (n : ℕ) (w : G n → ℝ) (y : Ambient) :
    coeff n w y = avg (fun g => w g * y ⟨n, g⟩) := by
  simp [coeff, avg, smul_eq_mul]

private theorem coeff_bound (n : ℕ) (w : G n → ℝ) (hw : ∀ g, ‖w g‖ ≤ 1)
    (y : Ambient) : ‖coeff n w y‖ ≤ ‖y‖ := by
  rw [coeff_apply]
  refine (norm_avg_le _).trans ((avg_mono fun g => ?_).trans (le_of_eq (avg_const ‖y‖)))
  rw [norm_mul]
  simpa using mul_le_mul (hw g) (BoundedContinuousFunction.norm_coe_le_norm (f := y) ⟨n, g⟩)
    (norm_nonneg _) zero_le_one

private theorem left_generator (d : Frame) (n : ℕ) (j : J n) (m : ℕ) (k : J m) :
    coeff n (d.U n j) (generator d ⟨m, k⟩) =
      if h : m = n then if h ▸ k = j then 1 else 0 else 0 := by
  classical
  rw [coeff_apply]
  change avg (fun g => d.U n j g * generatorFun d ⟨m, k⟩ ⟨n, g⟩) = _
  by_cases h : m = n
  · subst m
    simp only [gen_self, d.U_inner, dite_true]
    by_cases h : j = k <;> simp [h, eq_comm]
  by_cases h' : n + 1 = m
  · subst m
    simp [gen_next, d.UV_inner]
  · simp [gen_other d (Ne.symm h) h', h, avg_const]

private theorem right_generator (d : Frame) (n : ℕ) (j : J (n+1)) (m : ℕ) (k : J m) :
    coeff n (d.V n j) (generator d ⟨m, k⟩) =
      if h : m = n + 1 then if h ▸ k = j then 1 else 0 else 0 := by
  classical
  rw [coeff_apply]
  change avg (fun g => d.V n j g * generatorFun d ⟨m, k⟩ ⟨n, g⟩) = _
  by_cases h : m = n + 1
  · subst m
    simp only [gen_next, d.V_inner, dite_true]
    by_cases h : j = k <;> simp [h, eq_comm]
  by_cases h' : n = m
  · subst m
    simp only [gen_self, dif_neg h]
    simpa [mul_comm] using d.UV_inner n k j
  · simp [gen_other d h' (Ne.symm h), h, avg_const]

private def α (d : Frame) (n : ℕ) (j : J n) : counterSpace d →L[ℝ] ℝ :=
  (coeff n (d.U n j)).comp (counterSpace d).subtypeL

private theorem α_bound (d : Frame) (n : ℕ) (j : J n) (y : counterSpace d) :
    ‖α d n j y‖ ≤ ‖y‖ := coeff_bound _ _ (d.U_bound n j) y

private theorem α_one (d : Frame) (n : ℕ) (j : J n) : α d n j (x d n j) = 1 := by
  change coeff n (d.U n j) (generator d ⟨n, j⟩) = _
  simp [left_generator]

private theorem α_next (d : Frame) (n : ℕ) (j : J (n+1)) (y : counterSpace d) :
    α d (n+1) j y = coeff n (d.V n j) y := by
  change coeff (n+1) (d.U (n+1) j) y = _
  apply ContinuousLinearMap.eqOn_closure_span _ y.2
  rintro _ ⟨⟨m, k⟩, rfl⟩
  rw [left_generator, right_generator]

private theorem α_vanish_span (d : Frame) (y : Ambient)
    (hy : y ∈ Submodule.span ℝ (range (generator d))) :
    ∀ᶠ n in atTop, ∀ j : J n, coeff n (d.U n j) y = 0 := by
  refine Submodule.span_induction (p := fun y _ => ∀ᶠ n in atTop,
    ∀ j : J n, coeff n (d.U n j) y = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨m, k⟩, rfl⟩
    filter_upwards [eventually_gt_atTop m] with n hn j
    simp [left_generator, ne_of_lt hn]
  · exact Eventually.of_forall fun n j => map_zero _
  · intro a b _ _ ha hb
    filter_upwards [ha, hb] with n ha hb j
    simp [ha j, hb j]
  · intro a b _ hb
    filter_upwards [hb] with n hb j
    simp [hb j]

private theorem α_vanish (d : Frame) (y : counterSpace d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : J n, ‖α d n j y‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp y.2 ε hε
  filter_upwards [α_vanish_span d z hz] with n hn j
  change ‖coeff n (d.U n j) y‖ < ε
  have he : coeff n (d.U n j) (↑y - z) = coeff n (d.U n j) y := by simp [hn j]
  rw [← he]
  exact (coeff_bound n _ (d.U_bound n j) _).trans_lt (by simpa [dist_eq_norm] using hd)

private theorem α_uniform (d : Frame) (K : Set (counterSpace d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j : J n, ∀ y ∈ K, ‖α d n j y‖ < ε := by
  obtain ⟨S, -, hS, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
    (ε/2) (by positivity)
  have hh : ∀ᶠ n in atTop, ∀ z ∈ S, ∀ j, ‖α d n j z‖ < ε/2 :=
    (eventually_all_finite hS).2 (fun z _ => α_vanish d z _ (by positivity))
  filter_upwards [hh] with n hn j y hy
  have hy' := hcover hy
  simp only [mem_iUnion, Metric.mem_ball] at hy'
  obtain ⟨z, hz, hdist⟩ := hy'
  calc
    ‖α d n j y‖ = ‖α d n j (y-z) + α d n j z‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖α d n j (y-z)‖ + ‖α d n j z‖ := norm_add_le _ _
    _ < ε := by
      have h1 := α_bound d n j (y-z)
      have h2 := hn z hz j
      have h3 : ‖y-z‖ < ε/2 := (dist_eq_norm y z).symm ▸ hdist
      linarith

private def trace (d : Frame) (T : counterSpace d →L[ℝ] counterSpace d) (n : ℕ) : ℝ :=
  avg (fun j => α d n j (T (x d n j)))

private theorem trace_small (d : Frame) (T : counterSpace d →L[ℝ] counterSpace d)
    (K : Set (counterSpace d)) (hK : IsCompact K)
    (hT : ∀ n j, T (x d n j) ∈ K) :
    ∀ᶠ n in atTop, ‖trace d T n‖ ≤ 1/4 := by
  filter_upwards [α_uniform d K hK (1/4) (by norm_num)] with n hn
  exact (norm_avg_le _).trans ((avg_mono fun j => (hn j _ (hT n j)).le).trans
    (le_of_eq (avg_const (1/4))))

private def η (d : Frame) (n : ℕ) (g : G n) : counterSpace d :=
  avg (fun k => d.V n k g • x d (n+1) k) - avg (fun j => d.U n j g • x d n j)

private theorem eval_avg {d : Frame} {ι : Type*} [Fintype ι]
    (f : ι → counterSpace d) (h : Sigma G) :
    ((avg f : counterSpace d) : Ambient) h = avg (fun i => (f i : Ambient) h) := by
  change (BoundedContinuousFunction.evalCLM ℝ h).comp (counterSpace d).subtypeL (avg f) = _
  simp [avg, map_sum]

private theorem η_bound (d : Frame) (n : ℕ) (g : G n) :
    ‖η d n g‖ ≤ 3 * (7/8 : ℝ)^n := by
  have hq : 0 ≤ (7/8 : ℝ)^n := by positivity
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  rintro ⟨m, h⟩
  change ‖((avg (fun k => d.V n k g • x d (n+1) k) : counterSpace d) : Ambient) ⟨m, h⟩ -
    ((avg (fun j => d.U n j g • x d n j) : counterSpace d) : Ambient) ⟨m, h⟩‖ ≤ _
  rw [eval_avg, eval_avg]
  change ‖avg (fun k => d.V n k g * generatorFun d ⟨n+1, k⟩ ⟨m,h⟩) -
    avg (fun j => d.U n j g * generatorFun d ⟨n,j⟩ ⟨m,h⟩)‖ ≤ _
  by_cases hm : m = n
  · subst m
    simp only [gen_self, gen_next]
    exact (d.covariance n g h).trans (by linarith)
  by_cases hm' : m = n+1
  · subst m
    have hh : n + 1 + 1 ≠ n := by omega
    simp only [gen_self, gen_other d hm hh, mul_zero, avg_const, sub_zero]
    exact (d.adjacent n g h).trans (by linarith)
  by_cases hm'' : m + 1 = n
  · subst n
    have hh : m + 1 + 1 ≠ m + 1 := by omega
    simp only [gen_next, gen_other d (by omega : m ≠ m+1+1) (by omega : m+1 ≠ m+1+1),
      mul_zero, avg_const, zero_sub, norm_neg]
    simp_rw [mul_comm (d.U (m+1) _ g)]
    refine (d.adjacent m h g).trans ?_
    rw [pow_succ]
    have : 0 ≤ (7/8 : ℝ)^m := by positivity
    linarith
  · have hh : m + 1 ≠ n + 1 := by omega
    simp only [gen_other d hm hm'', gen_other d hm' hh, mul_zero, avg_const, sub_zero, norm_zero]
    positivity

private theorem avg_sub {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, mul_sub]

private theorem avg_map {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (f : ι → X) : L (avg f) = avg (fun i => L (f i)) := by
  simp [avg, map_sum]

private theorem avg_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_comm ((Fintype.card ι : ℝ)⁻¹), Finset.sum_comm]

private theorem trace_step (d : Frame) (T : counterSpace d →L[ℝ] counterSpace d) (n : ℕ) :
    trace d T (n+1) - trace d T n =
      avg (fun g : G n => (T (η d n g) : Ambient) ⟨n,g⟩) := by
  let e (g : G n) := (BoundedContinuousFunction.evalCLM ℝ ⟨n, g⟩).comp (counterSpace d).subtypeL
  let f (k : J (n+1)) (g : G n) := d.V n k g * e g (T (x d (n+1) k))
  let h (j : J n) (g : G n) := d.U n j g * e g (T (x d n j))
  have h₁ : trace d T (n+1) = avg (fun k => avg (f k)) := by
    simp only [trace, α_next, coeff_apply]
    rfl
  have h₂ : trace d T n = avg (fun j => avg (h j)) := by
    simp only [trace, α, ContinuousLinearMap.comp_apply, coeff_apply]
    rfl
  have hs (g : G n) : e g (T (η d n g)) = avg (fun k => f k g) - avg (fun j => h j g) := by
    let L := (e g).comp T
    change L (η d n g) = _
    rw [η, map_sub L, avg_map L, avg_map L]
    simp only [map_smul, smul_eq_mul, L, f, h, ContinuousLinearMap.comp_apply]
  rw [h₁, h₂, avg_swap f, avg_swap h, ← avg_sub]
  exact congrArg avg (funext fun g => (hs g).symm)

private theorem trace_sub_id (d : Frame) (T : counterSpace d →L[ℝ] counterSpace d) (n : ℕ) :
    trace d (T - ContinuousLinearMap.id ℝ (counterSpace d)) n = trace d T n - 1 := by
  simp only [trace, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub, α_one]
  rw [avg_sub, avg_const]

private def ψ (d : Frame) (n : ℕ) (g : G n) : counterSpace d := (16/15 : ℝ)^n • η d n g

private theorem ψ_bound (d : Frame) (n : ℕ) (g : G n) :
    ‖ψ d n g‖ ≤ 3 * (14/15 : ℝ)^n := by
  rw [ψ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (16/15 : ℝ)^n * (3 * (7/8 : ℝ)^n) :=
      mul_le_mul_of_nonneg_left (η_bound d n g) (by positivity)
    _ = _ := by rw [mul_comm _ (3 * _), mul_assoc, ← mul_pow]; norm_num

private theorem η_rescale (d : Frame) (n : ℕ) (g : G n) :
    η d n g = (15/16 : ℝ)^n • ψ d n g := by
  rw [ψ, smul_smul, ← mul_pow]
  norm_num

private theorem ψ_compact (d : Frame) :
    IsCompact (insert 0 (range (fun p : Sigma G => ψ d p.1 p.2))) := by
  apply Filter.Tendsto.isCompact_insert_range_of_cofinite
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 14/15)
    (by norm_num : (14/15:ℝ) < 1)).const_mul 3
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  apply Filter.eventually_cofinite.mpr
  have hfin : (⋃ n ∈ (↑(Finset.range N) : Set ℕ),
      range (Sigma.mk n : G n → Sigma G)).Finite :=
    (Finset.range N).finite_toSet.biUnion (fun n _ => finite_range _)
  refine hfin.subset ?_
  rintro ⟨n, g⟩ hg
  have hn : n < N := by
    by_contra! hn
    apply hg
    change dist (ψ d n g) 0 < ε
    exact (dist_zero_right _).trans_lt ((ψ_bound _ _ _).trans_lt (hN _ hn))
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨Finset.mem_range.2 hn, mem_range_self g⟩⟩

private theorem trace_initial (d : Frame)
    (S : counterSpace d →L[ℝ] counterSpace d) (e : ℝ)
    (hx : ∀ j : J 0, ‖S (x d 0 j)‖ ≤ e) : ‖trace d S 0‖ ≤ e := by
  change ‖avg (fun j : J 0 => α d 0 j (S (x d 0 j)))‖ ≤ e
  calc
    _ ≤ avg (fun j : J 0 => ‖α d 0 j (S (x d 0 j))‖) := norm_avg_le _
    _ ≤ avg (fun _ : J 0 => e) := avg_mono fun j =>
      (α_bound d 0 j (S (x d 0 j))).trans (hx j)
    _ = e := avg_const e

private theorem trace_increment (d : Frame)
    (S : counterSpace d →L[ℝ] counterSpace d) (e : ℝ) (n : ℕ)
    (hψ : ∀ g : G n, ‖S (ψ d n g)‖ ≤ e) :
    ‖trace d S (n+1) - trace d S n‖ ≤ e * (15/16 : ℝ)^n := by
  rw [trace_step]
  let f (g : G n) := (S (η d n g) : Ambient) ⟨n, g⟩
  change ‖avg f‖ ≤ _
  calc
    _ ≤ avg (fun g => ‖f g‖) := norm_avg_le f
    _ ≤ avg (fun _ : G n => e * (15/16 : ℝ)^n) := by
      apply avg_mono
      intro g
      have hb : ‖f g‖ ≤ ‖S (η d n g)‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (f := (S (η d n g) : Ambient)) ⟨n,g⟩
      refine hb.trans ?_
      rw [η_rescale, map_smul S, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ g) (by positivity)
    _ = _ := avg_const _

private theorem trace_control (d : Frame)
    (S : counterSpace d →L[ℝ] counterSpace d)
    (hx : ∀ j : J 0, ‖S (x d 0 j)‖ ≤ 1/40)
    (hψ : ∀ n (g : G n), ‖S (ψ d n g)‖ ≤ 1/40)
    (n : ℕ) : ‖trace d S n‖ ≤ (17 - 16 * (15/16 : ℝ)^n) / 40 := by
  induction n with
  | zero =>
    convert trace_initial d S (1/40) hx using 1 <;> norm_num
  | succ n ih =>
    calc
      _ = ‖(trace d S (n+1) - trace d S n) + trace d S n‖ := by rw [sub_add_cancel]
      _ ≤ ‖trace d S (n+1) - trace d S n‖ + ‖trace d S n‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [pow_succ]
        linarith only [ih, trace_increment d S (1/40) n (hψ n)]

private theorem no_approximation (d : Frame) :
    ¬ (∀ (ε : ℝ), 0 < ε → ∀ K : Set (counterSpace d), IsCompact K →
      ∃ T : counterSpace d →L[ℝ] counterSpace d,
        (∃ D : Set (counterSpace d), IsCompact D ∧ ∀ z, ‖z‖ ≤ 1 → T z ∈ D) ∧
        ∀ z ∈ K, ‖T z - z‖ < ε) := by
  intro H
  let K : Set (counterSpace d) :=
    insert 0 (range (fun p : Sigma G => ψ d p.1 p.2)) ∪ range (x d 0)
  have hK : IsCompact K := (ψ_compact d).union (finite_range _).isCompact
  obtain ⟨T, ⟨D, hD, hTD⟩, hp⟩ := H (1/40) (by norm_num) K hK
  let S : counterSpace d →L[ℝ] counterSpace d := T - ContinuousLinearMap.id ℝ (counterSpace d)
  have hx (j : J 0) : ‖S (x d 0 j)‖ ≤ 1/40 := by
    have hm : x d 0 j ∈ K := Or.inr (mem_range_self j)
    exact (hp (x d 0 j) hm).le
  have hψ (n : ℕ) (g : G n) : ‖S (ψ d n g)‖ ≤ 1/40 := by
    have hm : ψ d n g ∈ K := Or.inl (Or.inr ⟨⟨n, g⟩, rfl⟩)
    exact (hp (ψ d n g) hm).le
  obtain ⟨n, hn⟩ := (trace_small d T D hD (fun n j => hTD _ (x_bound d n j))).exists
  have ha := trace_control d S hx hψ n
  change ‖trace d (T - ContinuousLinearMap.id ℝ (counterSpace d)) n‖ ≤ _ at ha
  rw [trace_sub_id] at ha
  have hb := norm_add_le (trace d T n) (-(trace d T n - 1))
  have hc : trace d T n + -(trace d T n - 1) = 1 := by ring
  rw [hc, norm_neg, norm_one] at hb
  linarith only [ha, hb, hn, show 0 ≤ (15/16 : ℝ)^n by positivity]

private def davieFrame : Frame where
  U := U
  V := V
  U_bound _ _ _ := (sgn_norm _).le
  V_bound _ _ _ := (sgn_norm _).le
  U_inner := U_inner
  V_inner := V_inner
  UV_inner := UV_inner
  covariance _ := covariance
  adjacent _ := adjacent

private theorem lip_sum {D Y ι : Type*} [PseudoMetricSpace D] [NormedAddCommGroup Y]
    (s : Finset ι) (f : ι → D → Y) (c : ι → NNReal)
    (h : ∀ i ∈ s, LipschitzWith (c i) (f i)) :
    LipschitzWith (∑ i ∈ s, c i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : Y) : LipschitzWith 0 (fun _ : D => 0))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem compact_lipschitz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ε : ℝ) (hε : 0 < ε) (K : Set X) (hK : IsCompact K) :
    ∃ (T : X → X) (C : NNReal), LipschitzWith C T ∧
      IsCompact (closure (Set.range T)) ∧ ∀ x ∈ K, ‖T x - x‖ < ε := by
  classical
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨S, -, hS, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded
    (r / 2) (by positivity)
  letI := hS.fintype
  let m := Fintype.card S
  let e : Fin m ≃ S := (Fintype.equivFin S).symm
  let c (i : ℕ) : X := if hi : i < m then (e ⟨i, hi⟩ : X) else 0
  let b (i : ℕ) (x : X) : ℝ := max 0 ((2 / r) * (r - dist x (c i)))
  let C : NNReal := (2 / r).toNNReal
  have hC : (C : ℝ) = 2 / r := Real.coe_toNNReal _ (by positivity)
  have hb (i : ℕ) : LipschitzWith C (b i) := by
    have ht : LipschitzWith 1 (fun x : X => r - dist x (c i)) := by
      simpa using (LipschitzWith.const r).sub (LipschitzWith.dist_left (c i))
    have hmul : LipschitzWith C (fun y : ℝ => (2 / r) * y) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [hC, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / r)]
    simpa [b, Function.comp_def] using (hmul.comp ht).const_max 0
  let a (i : ℕ) (x : X) := min (∑ j ∈ Finset.range i, b j x) 1
  let w (i : ℕ) (x : X) := a (i + 1) x - a i x
  let L (i : ℕ) : NNReal := ∑ j ∈ Finset.range i, C
  have ha (i : ℕ) : LipschitzWith (L i) (a i) :=
    (lip_sum (Finset.range i) b (fun _ => C) (fun j _ => hb j)).min_const 1
  have hw (i : ℕ) : LipschitzWith (L (i + 1) + L i) (w i) := (ha _).sub (ha _)
  have ha0 (i : ℕ) (x : X) : 0 ≤ a i x :=
    le_min (Finset.sum_nonneg fun _ _ => le_max_left _ _) zero_le_one
  have ha1 (i : ℕ) (x : X) : a i x ≤ 1 := min_le_right _ _
  have hw0 (i : ℕ) (x : X) : 0 ≤ w i x := by
    apply sub_nonneg.mpr
    apply min_le_min_right
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have hw1 (i : ℕ) (x : X) : w i x ≤ 1 :=
    (sub_le_self _ (ha0 i x)).trans (ha1 _ _)
  have hw_far (i : ℕ) (x : X) (hi : r ≤ dist x (c i)) : w i x = 0 := by
    have hbi : b i x = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr hi))
    simp [w, a, Finset.sum_range_succ, hbi]
  have hsum (x : X) (hx : x ∈ K) : ∑ j ∈ Finset.range m, w j x = 1 := by
    have hs := hcover hx
    simp only [mem_iUnion, Metric.mem_ball] at hs
    obtain ⟨y, hy, hxy⟩ := hs
    let i := e.symm ⟨y, hy⟩
    have hci : c i = y := by simp [c, i, (e.symm ⟨y, hy⟩).isLt]
    have hib : 1 ≤ b i x := by
      apply le_max_of_le_right
      rw [hci, div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    have ham : a m x = 1 := by
      apply min_eq_right
      exact hib.trans (Finset.single_le_sum (f := fun j => b j x)
        (fun _ _ => le_max_left _ _) (Finset.mem_range.mpr i.isLt))
    have htel (n : ℕ) : ∑ j ∈ Finset.range n, w j x = a n x := by
      induction n with
      | zero => simp [a]
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp [w]
    rw [htel, ham]
  let T (x : X) : X := ∑ i ∈ Finset.range m, w i x • c i
  have hsml (i : ℕ) : LipschitzWith ‖c i‖₊ (fun t : ℝ => t • c i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← sub_smul, norm_smul, coe_nnnorm]
    exact le_of_eq (mul_comm _ _)
  refine ⟨T, _, lip_sum _ _ _ (fun i _ => (hsml i).comp (hw i)), ?_, ?_⟩
  · let cube : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 1)
    let F (u : Fin m → ℝ) : X := ∑ i : Fin m, u i • c i
    have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
    have hF : Continuous F := by fun_prop
    have hFF := hcube.image hF
    apply hFF.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hFF.isClosed
    rintro _ ⟨x, rfl⟩
    refine ⟨(fun i : Fin m => w i x), ?_, ?_⟩
    · exact fun i _ => ⟨hw0 i x, hw1 i x⟩
    · simp only [F, T, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  · intro x hx
    have heq : T x - x = ∑ i ∈ Finset.range m, w i x • (c i - x) := by
      simp only [T, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum x hx, one_smul]
    rw [heq]
    calc
      ‖∑ i ∈ Finset.range m, w i x • (c i - x)‖ ≤
        ∑ i ∈ Finset.range m, ‖w i x • (c i - x)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, w i x * r := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i x), ← dist_eq_norm]
        by_cases h : r ≤ dist x (c i)
        · simp [hw_far i x h]
        · exact mul_le_mul_of_nonneg_left (by simpa [dist_comm] using le_of_lt (lt_of_not_ge h))
            (hw0 i x)
      _ = r := by rw [← Finset.sum_mul, hsum x hx, one_mul]
      _ < ε := by dsimp [r]; linarith

universe r s

private theorem down_isometry {X : Type*} [NormedAddCommGroup X] :
    Isometry (ULift.down : ULift.{s} X → X) := by
  apply Isometry.of_dist_eq
  intros
  rfl

private theorem up_isometry {X : Type*} [NormedAddCommGroup X] :
    Isometry (ULift.up : X → ULift.{s} X) := by
  apply Isometry.of_dist_eq
  intros
  rfl

private abbrev liftRealField : DenselyNormedField (ULift.{r} ℝ) where
  __ := ULift.field
  __ := ULift.normedAddCommGroup
  norm_mul x y := norm_mul x.down y.down
  lt_norm_lt a b ha hab := by
    obtain ⟨x, hx⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
    exact ⟨ULift.up x, hx⟩

private instance liftReal : RCLike (ULift.{r} ℝ) where
  toDenselyNormedField := liftRealField
  toStarRing := starRingOfComm
  toNormedAlgebra := (inferInstance : NormedAlgebra ℝ (ULift.{r} ℝ))
  toCompleteSpace := (inferInstance : CompleteSpace (ULift.{r} ℝ))
  re := (AddEquiv.ulift : ULift.{r} ℝ ≃+ ℝ).toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    change ULift.up z.down + 0 * 0 = z
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0 * 0
    simp
  mul_im_ax z w := by
    change (0 : ℝ) = z.down * 0 + 0 * w.down
    simp
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := neg_zero.symm
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    simp only [sq, Real.norm_eq_abs, ← abs_mul, abs_mul_self, mul_zero, add_zero]
  mul_im_I_ax := by intros; exact mul_zero _
  toPartialOrder := inferInstance
  le_iff_re_im := (and_iff_left rfl).symm
  toDecidableEq := Classical.decEq _

private def realDown : ULift.{r} ℝ →+* ℝ where
  toFun := ULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private instance liftSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace (ULift.{r} ℝ) (ULift.{s} X) where
  toModule := Module.compHom (ULift.{s} X) realDown
  norm_smul_le c y := norm_smul_le c.down y.down

private def lowerMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ULift.{s} X →L[ULift.{r} ℝ] ULift.{s} X) : X →L[ℝ] X where
  toFun y := (T (ULift.up y)).down
  map_add' y z := congrArg ULift.down (map_add T (ULift.up y) (ULift.up z))
  map_smul' c y := congrArg ULift.down (map_smul T (ULift.up c) (ULift.up y))
  cont := down_isometry.continuous.comp (T.continuous.comp up_isometry.continuous)

private theorem lift_approximation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (H : OMA.S_mo_196155.HasApproximationProperty (ULift.{r} ℝ) (ULift.{s} X))
    (ε : ℝ) (hε : 0 < ε) (K : Set X) (hK : IsCompact K) :
    ∃ T : X →L[ℝ] X, (∃ D : Set X, IsCompact D ∧ ∀ z, ‖z‖ ≤ 1 → T z ∈ D) ∧
      ∀ z ∈ K, ‖T z - z‖ < ε := by
  obtain ⟨T, hT, hp⟩ := H ε hε (ULift.up '' K) (hK.image up_isometry.continuous)
  letI : NormedSpace (ULift.{r} ℝ) T.toLinearMap.range :=
    { toModule := T.toLinearMap.range.module
      norm_smul_le := fun c y => norm_smul_le c.down y.val.down }
  letI : FiniteDimensional (ULift.{r} ℝ) T.toLinearMap.range := hT
  haveI : ProperSpace T.toLinearMap.range :=
    FiniteDimensional.proper_rclike (ULift.{r} ℝ) T.toLinearMap.range
  let f : T.toLinearMap.range → X := fun y => (y : ULift.{s} X).down
  have hf : Continuous f := down_isometry.continuous.comp continuous_subtype_val
  refine ⟨lowerMap T, ⟨f '' Metric.closedBall (0 : T.toLinearMap.range) ‖T‖,
    (isCompact_closedBall _ _).image hf, ?_⟩, ?_⟩
  · intro z hz
    refine ⟨⟨T (ULift.up z), ⟨ULift.up z, rfl⟩⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (T.le_opNorm _).trans
      (by simpa only [ULift.norm_up, mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg T))
  · intro z hz
    exact hp (ULift.up z) (mem_image_of_mem _ hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196155.main) := by
  intro h
  have hAP := (h (ULift ℝ) (ULift (counterSpace davieFrame))).mpr compact_lipschitz
  exact no_approximation davieFrame (lift_approximation hAP)
