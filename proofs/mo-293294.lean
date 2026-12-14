import OMAStatements.S_mo_293294
import Mathlib.Topology.Order.Lattice

open OMA.S_mo_293294

namespace OMA.P_mo_293294
open Finset

lemma bern_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) : 0 ≤ bern x b := by
  cases b <;> simp [bern] <;> linarith

lemma mass_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (u : Fin n → Bool) :
    0 ≤ mass p u :=
  prod_nonneg fun i _ => bern_nonneg (hp i).1 (hp i).2 _

lemma risk_nonneg {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ risk p q := by
  unfold risk
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro u _
  exact le_min (mass_nonneg p hp u)
    (mass_nonneg _ (fun i => ⟨by linarith [(hq i).2], by linarith [(hq i).1]⟩) u)

lemma pair (a b p q q' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hq : q ≤ q') (hq' : q' ≤ 1 - p) :
    min (p * a) ((1 - q) * b) + min ((1 - p) * a) (q * b) ≤
      min (p * a) ((1 - q') * b) + min ((1 - p) * a) (q' * b) := by
  rcases le_or_gt (p * a) ((1 - q') * b) with h | h
  · have e1 : min (p * a) ((1 - q) * b) = p * a := min_eq_left (by nlinarith)
    rw [e1, min_eq_left h]
    have : min ((1 - p) * a) (q * b) ≤ min ((1 - p) * a) (q' * b) :=
      min_le_min le_rfl (by nlinarith)
    linarith
  · have hba : b ≤ a := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_left (show p ≤ 1 - q' by linarith) ha,
        mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 1 - q' by linarith)]
    have h2 : q' * b ≤ (1 - p) * a := by
      nlinarith [mul_le_mul_of_nonneg_left hba (show 0 ≤ 1 - p by linarith),
        mul_nonneg hb (show 0 ≤ 1 - p - q' by linarith)]
    rw [min_eq_right h.le, min_eq_right h2]
    have := min_le_right (p * a) ((1 - q) * b)
    have := min_le_right ((1 - p) * a) (q * b)
    nlinarith

lemma mass_split {n : ℕ} (p : Fin n → ℝ) (u : Fin n → Bool) (j : Fin n) :
    mass p u = bern (p j) (u j) * ∏ i ∈ univ.erase j, bern (p i) (u i) :=
  (mul_prod_erase univ (fun i => bern (p i) (u i)) (mem_univ j)).symm

lemma risk_coord {n : ℕ} (p r : Fin n → ℝ) (j : Fin n) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (h1 : r j ≤ c) (h2 : c ≤ 1 - p j) :
    risk p r ≤ risk p (Function.update r j c) := by
  classical
  obtain ⟨r', hr'⟩ : ∃ r', r' = Function.update r j c := ⟨_, rfl⟩
  rw [← hr']
  obtain ⟨σ, hσdef⟩ : ∃ σ : (Fin n → Bool) → (Fin n → Bool),
      σ = fun u => Function.update u j (!u j) := ⟨_, rfl⟩
  have hσ : Function.Involutive σ := by
    intro u; funext i
    by_cases hi : i = j
    · subst hi; simp [hσdef]
    · simp [hσdef, Function.update_of_ne hi]
  obtain ⟨H, hH⟩ : ∃ H : (Fin n → ℝ) → (Fin n → Bool) → ℝ,
      H = fun q u => min (mass p u) (mass (fun i => 1 - q i) u) := ⟨_, rfl⟩
  have key : ∀ q : Fin n → ℝ, 2 * ∑ u, H q u = ∑ u, (H q u + H q (σ u)) := by
    intro q
    rw [sum_add_distrib, two_mul]
    congr 1
    exact (Equiv.sum_comp (Function.Involutive.toPerm σ hσ) (H q)).symm
  have term : ∀ u, H r u + H r (σ u) ≤ H r' u + H r' (σ u) := by
    intro u
    have e1 : ∀ (q : Fin n → ℝ), ∏ i ∈ univ.erase j, bern (q i) (σ u i) =
        ∏ i ∈ univ.erase j, bern (q i) (u i) :=
      fun q => prod_congr rfl fun i hi => by
        simp [hσdef, Function.update_of_ne (ne_of_mem_erase hi)]
    have e2 : ∏ i ∈ univ.erase j, bern (1 - r' i) (u i) =
        ∏ i ∈ univ.erase j, bern (1 - r i) (u i) :=
      prod_congr rfl fun i hi => by rw [hr', Function.update_of_ne (ne_of_mem_erase hi)]
    have e3 : ∏ i ∈ univ.erase j, bern (1 - r' i) (σ u i) =
        ∏ i ∈ univ.erase j, bern (1 - r i) (u i) := by
      rw [e1 (fun i => 1 - r' i), e2]
    have e4 : ∏ i ∈ univ.erase j, bern (1 - r i) (σ u i) =
        ∏ i ∈ univ.erase j, bern (1 - r i) (u i) := e1 (fun i => 1 - r i)
    have e5 : ∏ i ∈ univ.erase j, bern (p i) (σ u i) =
        ∏ i ∈ univ.erase j, bern (p i) (u i) := e1 p
    have hσj : σ u j = !u j := by simp [hσdef]
    have hr'j : r' j = c := by simp [hr']
    have hA : 0 ≤ ∏ i ∈ univ.erase j, bern (p i) (u i) :=
      prod_nonneg fun i _ => bern_nonneg (hp i).1 (hp i).2 _
    have hB : 0 ≤ ∏ i ∈ univ.erase j, bern (1 - r i) (u i) :=
      prod_nonneg fun i _ => bern_nonneg (by linarith [(hr i).2]) (by linarith [(hr i).1]) _
    have hP := pair _ _ (p j) (r j) c hA hB (hp j).1 (hr j).1 h1 h2
    rw [hH]
    simp only [mass_split _ _ j, e2, e3, e4, e5, hσj, hr'j]
    generalize ∏ i ∈ univ.erase j, bern (p i) (u i) = A at hP ⊢
    generalize ∏ i ∈ univ.erase j, bern (1 - r i) (u i) = B at hP ⊢
    cases hu : u j <;>
      simp only [bern, Bool.not_true, Bool.not_false, sub_sub_cancel, Bool.false_eq_true,
        if_true, if_false] <;> linarith
  have hsum : ∑ u, H r u ≤ ∑ u, H r' u := by
    have := sum_le_sum (fun u (_ : u ∈ (univ : Finset (Fin n → Bool))) => term u)
    rw [← key r, ← key r'] at this
    linarith
  have hr1 : risk p r = (∑ u, H r u) / 2 := by rw [hH]; rfl
  have hr2 : risk p r' = (∑ u, H r' u) / 2 := by rw [hH]; rfl
  rw [hr1, hr2]
  linarith

lemma risk_mono {n : ℕ} (p q q' : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q' i ∧ q' i ≤ 1 - p i) : risk p q ≤ risk p q' := by
  classical
  have hs : ∀ s : Finset (Fin n),
      risk p q ≤ risk p (fun i => if i ∈ s then q' i else q i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      refine ih.trans ?_
      have e : (fun i => if i ∈ insert j s then q' i else q i) =
          Function.update (fun i => if i ∈ s then q' i else q i) j (q' j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Function.update_of_ne hi, hi]
      rw [e]
      apply risk_coord p _ j (q' j) hp
      · intro i
        have := hq i
        have := hp i
        split_ifs <;> constructor <;> linarith
      · simpa [hj] using (hq j).2.1
      · exact (hq j).2.2
  simpa using hs univ

lemma bern_cont {X : Type*} [TopologicalSpace X] (g : X → ℝ) (hg : Continuous g) (b : Bool) :
    Continuous fun x => bern (g x) b := by
  cases b <;> simp [bern] <;> fun_prop

lemma exists_min {n : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ x : Fin n → Rate, ∀ y : Fin n → Rate,
      risk (fun i => (x i : ℝ)) (fun i => f (x i)) ≤
        risk (fun i => (y i : ℝ)) (fun i => f (y i)) := by
  have hc : ∀ i : Fin n, Continuous fun y : Fin n → Rate => f (y i) :=
    fun i => hf.comp_continuous (continuous_subtype_val.comp (continuous_apply i))
      (fun y => (y i).2)
  have hF : Continuous fun y : Fin n → Rate =>
      risk (fun i => (y i : ℝ)) (fun i => f (y i)) := by
    unfold risk mass
    refine Continuous.div_const (continuous_finset_sum _ fun u _ => Continuous.min ?_ ?_) _
    · exact continuous_finset_prod _ fun i _ =>
        bern_cont (fun y : Fin n → Rate => ((y i : Rate) : ℝ))
          (continuous_subtype_val.comp (continuous_apply i)) _
    · exact continuous_finset_prod _ fun i _ =>
        bern_cont (fun y : Fin n → Rate => 1 - f (y i)) (continuous_const.sub (hc i)) _
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => ⟨0, by norm_num⟩, Set.mem_univ _⟩ hF.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

lemma env_ge {L : Finset (ℝ × ℝ)} {l : ℝ × ℝ} (hl : l ∈ L) (y : ℝ) :
    l.1 * y + l.2 ≤ envelope L y := by
  unfold envelope
  exact le_sup' (fun l : ℝ × ℝ => l.1 * y + l.2) (mem_insert_of_mem hl)

lemma env_zero_le (L : Finset (ℝ × ℝ)) (y : ℝ) : 0 ≤ envelope L y := by
  unfold envelope
  have := le_sup' (fun l : ℝ × ℝ => l.1 * y + l.2) (mem_insert_self ((0:ℝ), (0:ℝ)) L)
  simpa using this

lemma env_le {L : Finset (ℝ × ℝ)} {y c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ l ∈ L, l.1 * y + l.2 ≤ c) : envelope L y ≤ c := by
  unfold envelope
  refine sup'_le _ _ fun l hl => ?_
  rcases mem_insert.mp hl with rfl | hl
  · simpa using h0
  · exact h l hl

lemma env_convex (L : Finset (ℝ × ℝ)) {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    envelope L (a * x + b * y) ≤ a * envelope L x + b * envelope L y := by
  have h0 := env_zero_le L x
  have h1 := env_zero_le L y
  apply env_le (by positivity)
  intro l hl
  have e : l.1 * (a * x + b * y) + l.2 = a * (l.1 * x + l.2) + b * (l.1 * y + l.2) := by
    linear_combination (-l.2) * hab
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (env_ge hl x) ha,
    mul_le_mul_of_nonneg_left (env_ge hl y) hb]

lemma env_cont (L : Finset (ℝ × ℝ)) : Continuous (envelope L) := by
  unfold envelope
  exact Continuous.finset_sup'_apply _ (fun l _ => by fun_prop)

lemma hconv_lemma {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {u v w : ℝ}
    (hu : 0 ≤ u) (hw : w ≤ 1) (huv : u ≤ v) (hvw : v ≤ w) :
    f v * (w - u) ≤ f u * (w - v) + f w * (v - u) := by
  rcases eq_or_lt_of_le huv with rfl | huv'
  · simp
  rcases eq_or_lt_of_le hvw with rfl | hvw'
  · simp
  have hwu : 0 < w - u := by linarith
  have hne : w - u ≠ 0 := hwu.ne'
  have h := hf.2 (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu, by linarith⟩)
    (show w ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith, hw⟩)
    (div_nonneg (by linarith : (0:ℝ) ≤ w - v) hwu.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ v - u) hwu.le)
    (by field_simp; ring)
  have harg : (w - v) / (w - u) * u + (v - u) / (w - u) * w = v := by
    field_simp; ring
  simp only [smul_eq_mul] at h
  rw [harg] at h
  have h2 := mul_le_mul_of_nonneg_right h hwu.le
  have e : ((w - v) / (w - u) * f u + (v - u) / (w - u) * f w) * (w - u) =
      f u * (w - v) + f w * (v - u) := by
    field_simp
  linarith

lemma line_facts {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {a b m y : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hm : m * (b - a) = f b - f a)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (a ≤ y → y ≤ b → f y ≤ f a + m * (y - a)) ∧
      (y ≤ a ∨ b ≤ y → f a + m * (y - a) ≤ f y) := by
  have key : (f a + m * (y - a)) * (b - a) = f a * (b - y) + f b * (y - a) := by
    linear_combination (y - a) * hm
  have hba : 0 < b - a := by linarith
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · have := hconv_lemma hf ha hb h1 h2
    refine le_of_mul_le_mul_right ?_ hba
    rw [key]; linarith
  · refine le_of_mul_le_mul_right ?_ hba
    rw [key]
    rcases h with h | h
    · have := hconv_lemma hf hy0 hb h hab.le
      nlinarith
    · have := hconv_lemma hf ha hy1 hab.le h
      nlinarith

lemma exists_env {n : ℕ} {θ : ℝ} {f : ℝ → ℝ} (hC : Curve θ f) (x : Fin n → Rate) :
    ∃ L : Finset (ℝ × ℝ), L.card ≤ n + 2 ∧ envelope L 0 = 1 ∧ envelope L θ = θ ∧
      envelope L 1 = 0 ∧ (∀ i, envelope L (x i) = f (x i)) ∧
      ∀ y, 0 ≤ y → y ≤ 1 → f y ≤ envelope L y := by
  classical
  obtain ⟨hθ0, hθ1, -, hf, hf0, hfθ, hf1, hfr⟩ := hC
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℝ,
      S = insert 0 (insert θ (insert 1 (univ.image fun i => (x i : ℝ)))) := ⟨_, rfl⟩
  have hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    simp only [hSdef, mem_insert, mem_image, mem_univ, true_and] at hs
    rcases hs with rfl | rfl | rfl | ⟨i, rfl⟩
    · norm_num
    · constructor <;> linarith
    · norm_num
    · exact (x i).2
  have h0S : (0:ℝ) ∈ S := by simp [hSdef]
  have h1S : (1:ℝ) ∈ S := by simp [hSdef]
  have hθS : θ ∈ S := by simp [hSdef]
  have hxS : ∀ i, ((x i : ℝ)) ∈ S := fun i => by simp [hSdef]
  obtain ⟨succ, hsucc_mem, hsucc_gt, hsucc_le⟩ : ∃ succ : ℝ → ℝ, (∀ a, succ a ∈ S) ∧
      (∀ a, a < 1 → a < succ a) ∧ (∀ a s, s ∈ S → a < s → succ a ≤ s) := by
    refine ⟨fun a => (insert 1 (S.filter fun s => a < s)).min' (insert_nonempty _ _),
      fun a => ?_, fun a ha => ?_, fun a s hs has => ?_⟩
    · have := min'_mem (insert 1 (S.filter fun s => a < s)) (insert_nonempty _ _)
      rcases mem_insert.mp this with h | h
      · show (insert 1 (S.filter fun s => a < s)).min' (insert_nonempty _ _) ∈ S
        rw [h]; exact h1S
      · exact (mem_filter.mp h).1
    · have := min'_mem (insert 1 (S.filter fun s => a < s)) (insert_nonempty _ _)
      rcases mem_insert.mp this with h | h
      · show a < (insert 1 (S.filter fun s => a < s)).min' (insert_nonempty _ _)
        rw [h]; exact ha
      · exact (mem_filter.mp h).2
    · exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs, has⟩))
  obtain ⟨slope, hslope⟩ : ∃ slope : ℝ → ℝ,
      ∀ a, a < 1 → slope a * (succ a - a) = f (succ a) - f a :=
    ⟨fun a => (f (succ a) - f a) / (succ a - a), fun a ha =>
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hsucc_gt a ha).ne')⟩
  obtain ⟨L, hL⟩ : ∃ L : Finset (ℝ × ℝ),
      L = (S.filter fun s => s < 1).image fun a => (slope a, f a - slope a * a) := ⟨_, rfl⟩
  have hmemL : ∀ a ∈ S, a < 1 → (slope a, f a - slope a * a) ∈ L := fun a ha ha1 => by
    rw [hL]; exact mem_image_of_mem _ (mem_filter.mpr ⟨ha, ha1⟩)
  have hline : ∀ a ∈ S, a < 1 → ∀ y, 0 ≤ y → y ≤ 1 →
      (a ≤ y → y ≤ succ a → f y ≤ f a + slope a * (y - a)) ∧
      (y ≤ a ∨ succ a ≤ y → f a + slope a * (y - a) ≤ f y) := fun a ha ha1 y hy0 hy1 =>
    line_facts hf (hS a ha).1 (hsucc_gt a ha1) (hS _ (hsucc_mem a)).2 (hslope a ha1) hy0 hy1
  have hval : ∀ s ∈ S, envelope L s = f s := by
    intro s hs
    apply le_antisymm
    · apply env_le (hfr s (hS s hs)).1
      intro l hl
      rw [hL] at hl
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      obtain ⟨haS, ha1⟩ := mem_filter.mp ha
      dsimp only
      have := (hline a haS ha1 s (hS s hs).1 (hS s hs).2).2 (by
        by_cases h : a < s
        · exact Or.inr (hsucc_le a s hs h)
        · exact Or.inl (not_lt.mp h))
      linarith
    · rcases lt_or_eq_of_le (hS s hs).2 with h | h
      · have := env_ge (hmemL s hs h) s
        dsimp only at this
        linarith
      · rw [h, hf1]; exact env_zero_le L 1
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hS3 : S.card ≤ n + 3 := by
      rw [hSdef]
      have := card_image_le (s := (univ : Finset (Fin n))) (f := fun i => (x i : ℝ))
      simp only [card_univ, Fintype.card_fin] at this
      have h1 := card_insert_le (1:ℝ) (univ.image fun i => (x i : ℝ))
      have h2 := card_insert_le θ (insert 1 (univ.image fun i => (x i : ℝ)))
      have h3 := card_insert_le (0:ℝ) (insert θ (insert 1 (univ.image fun i => (x i : ℝ))))
      omega
    have hc1 : L.card ≤ (S.filter fun s => s < 1).card := by rw [hL]; exact card_image_le
    have hc2 : (S.filter fun s => s < 1).card ≤ (S.erase 1).card :=
      card_le_card (fun s hs => mem_erase.mpr ⟨(mem_filter.mp hs).2.ne, (mem_filter.mp hs).1⟩)
    have hc3 := card_erase_of_mem h1S
    omega
  · rw [hval 0 h0S, hf0]
  · rw [hval θ hθS, hfθ]
  · rw [hval 1 h1S, hf1]
  · intro i; exact hval _ (hxS i)
  · intro y hy0 hy1
    rcases lt_or_eq_of_le hy1 with hy | rfl
    · have hne : (S.filter fun s => s ≤ y).Nonempty := ⟨0, mem_filter.mpr ⟨h0S, hy0⟩⟩
      obtain ⟨a, haF, hamax⟩ : ∃ a ∈ S.filter (fun s => s ≤ y),
          ∀ s ∈ S.filter (fun s => s ≤ y), s ≤ a :=
        ⟨_, max'_mem _ hne, fun s hs => le_max' _ s hs⟩
      obtain ⟨haS, hay⟩ := mem_filter.mp haF
      have ha1 : a < 1 := lt_of_le_of_lt hay hy
      have hyb : y ≤ succ a := by
        by_contra hc
        push_neg at hc
        have : succ a ≤ a := hamax _ (mem_filter.mpr ⟨hsucc_mem a, hc.le⟩)
        linarith [hsucc_gt a ha1]
      have := (hline a haS ha1 y hy0 hy1).1 hay hyb
      have h2 := env_ge (hmemL a haS ha1) y
      dsimp only at h2
      linarith
    · rw [hf1]; exact env_zero_le L 1

end OMA.P_mo_293294

open OMA.P_mo_293294
theorem OMA.solution : type_of% @OMA.S_mo_293294.main := by
  intro n _ t
  constructor
  · rintro ⟨θ, f, hC, ht⟩
    obtain ⟨x, hx⟩ := exists_min (n := n) f hC.2.2.1
    obtain ⟨L, hcard, h0, hθ, h1, hxi, hge⟩ := exists_env hC x
    refine ⟨θ, L, x, hC.1, hC.2.1, hcard, h0, hθ, h1, fun z => ?_⟩
    have hfr := hC.2.2.2.2.2.2.2
    have hsep : risk (fun i => (x i : ℝ)) (fun i => f (x i)) ≤ separateError n f := by
      unfold separateError
      exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hx y)
    have hcom : commonError n f ≤ risk (fun _ : Fin n => (z : ℝ)) (fun _ => f z) := by
      unfold commonError
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact risk_nonneg _ _ (fun _ => w.2) (fun _ => hfr w w.2)
      · exact ⟨z, rfl⟩
    have hmono : risk (fun _ : Fin n => (z : ℝ)) (fun _ => f z) ≤
        risk (fun _ : Fin n => (z : ℝ)) (fun _ => envelope L z) := by
      apply risk_mono _ _ _ (fun _ => z.2)
      intro _
      refine ⟨(hfr z z.2).1, hge z z.2.1 z.2.2, ?_⟩
      have := env_convex L (x := 0) (y := 1) (a := 1 - (z : ℝ)) (b := z)
        (by linarith [z.2.2]) z.2.1 (by ring)
      rw [show (1 - (z : ℝ)) * 0 + z * 1 = z by ring, h0, h1] at this
      linarith
    simp only [hxi]
    unfold gain at ht
    linarith
  · rintro ⟨θ, L, x, hθ0, hθ1, -, h0, hθ, h1, hz⟩
    have hrange : ∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ envelope L y ∧ envelope L y ≤ 1 := by
      intro y hy0 hy1
      refine ⟨env_zero_le L y, ?_⟩
      have := env_convex L (x := 0) (y := 1) (a := 1 - y) (b := y)
        (by linarith) hy0 (by ring)
      rw [show (1 - y) * 0 + y * 1 = y by ring, h0, h1] at this
      linarith
    refine ⟨θ, envelope L, ⟨hθ0, hθ1, (env_cont L).continuousOn,
      ⟨convex_Icc 0 1, fun a _ b _ p q hp hq hpq => by
        simpa only [smul_eq_mul] using env_convex L hp hq hpq⟩,
      h0, hθ, h1, fun y hy => hrange y hy.1 hy.2⟩, ?_⟩
    have hsep : separateError n (envelope L) ≤
        risk (fun i => (x i : ℝ)) (fun i => envelope L (x i)) := by
      unfold separateError
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact risk_nonneg _ _ (fun i => (w i).2) (fun i => hrange _ (w i).2.1 (w i).2.2)
      · exact ⟨x, rfl⟩
    have hcom : t + risk (fun i => (x i : ℝ)) (fun i => envelope L (x i)) ≤
        commonError n (envelope L) := by
      unfold commonError
      exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hz z)
    unfold gain
    linarith
