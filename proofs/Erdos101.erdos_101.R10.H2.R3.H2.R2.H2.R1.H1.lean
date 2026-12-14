import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1

namespace OMAHelp101

lemma card_le (U : Finset (Fin 3 → ℝ))
    (hm : ∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4)
    (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    (U.filter (fun u => α * u 0 + β * u 1 + γ * (1 - u 2) = 0)).card ≤ 4 := by
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg β]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg α]
  set r := Real.sqrt (α ^ 2 + β ^ 2) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hpos.le
  have hunit : ∀ σ : ℝ, σ ^ 2 = 1 → (σ * α / r) ^ 2 + (σ * β / r) ^ 2 = 1 := by
    intro σ hσ
    rw [div_pow, div_pow, ← add_div, hr2, mul_pow, mul_pow, hσ]
    field_simp
  have key : ∀ σ : ℝ, σ ≠ 0 →
      U.filter (fun u => α * u 0 + β * u 1 + γ * (1 - u 2) = 0) =
      U.filter (fun u => ![σ * α / r, σ * β / r, σ * γ / r] 0 * u 0 +
        ![σ * α / r, σ * β / r, σ * γ / r] 1 * u 1 +
        ![σ * α / r, σ * β / r, σ * γ / r] 2 * (1 - u 2) = 0) := by
    intro σ hσ
    apply Finset.filter_congr
    intro u _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have : σ * α / r * u 0 + σ * β / r * u 1 + σ * γ / r * (1 - u 2) =
        (σ * (α * u 0 + β * u 1 + γ * (1 - u 2))) / r := by ring
    rw [this, div_eq_zero_iff, mul_eq_zero]
    constructor
    · intro h; exact Or.inl (Or.inr h)
    · intro h
      rcases h with (h | h) | h
      · exact absurd h hσ
      · exact h
      · exact absurd h hr.ne'
  by_cases hs : 0 < α ∨ (α = 0 ∧ 0 < β)
  · rw [key 1 one_ne_zero]
    apply hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨hunit 1 (by norm_num), ?_⟩
    rcases hs with hs | ⟨h0, h1⟩
    · left; rw [one_mul]; exact div_pos hs hr
    · right; rw [one_mul, one_mul, h0, zero_div]; exact ⟨rfl, div_pos h1 hr⟩
  · rw [key (-1) (by norm_num)]
    apply hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨hunit (-1) (by norm_num), ?_⟩
    push_neg at hs
    rcases lt_trichotomy α 0 with ha | ha | ha
    · left; apply div_pos _ hr; linarith
    · right
      have hb := hs.2 ha
      have hb' : β ≠ 0 := by rcases h with h | h; exact absurd ha h; exact h
      have : β < 0 := lt_of_le_of_ne hb hb'
      refine ⟨by rw [ha]; simp, ?_⟩
      apply div_pos _ hr; linarith
    · exact absurd (hs.1) (not_le.mpr ha)

lemma normal_unique (n n' : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hn' : n' 0 ^ 2 + n' 1 ^ 2 = 1 ∧ (0 < n' 0 ∨ (n' 0 = 0 ∧ 0 < n' 1)))
    (x1 y1 x2 y2 : ℝ) (hd : x1 ≠ x2 ∨ y1 ≠ y2)
    (h1 : n 0 * x1 + n 1 * y1 + n 2 = 0) (h2 : n 0 * x2 + n 1 * y2 + n 2 = 0)
    (h1' : n' 0 * x1 + n' 1 * y1 + n' 2 = 0) (h2' : n' 0 * x2 + n' 1 * y2 + n' 2 = 0) :
    n = n' := by
  have e : n 0 * (x2 - x1) + n 1 * (y2 - y1) = 0 := by linarith
  have e' : n' 0 * (x2 - x1) + n' 1 * (y2 - y1) = 0 := by linarith
  have c0 : (n 0 * n' 1 - n' 0 * n 1) * (x2 - x1) = 0 := by
    linear_combination n' 1 * e - n 1 * e'
  have c1 : (n 0 * n' 1 - n' 0 * n 1) * (y2 - y1) = 0 := by
    linear_combination n 0 * e' - n' 0 * e
  have cr : n 0 * n' 1 - n' 0 * n 1 = 0 := by
    rcases hd with hd | hd
    · exact (mul_eq_zero.mp c0).resolve_right (sub_ne_zero.mpr (Ne.symm hd))
    · exact (mul_eq_zero.mp c1).resolve_right (sub_ne_zero.mpr (Ne.symm hd))
  set l := n 0 * n' 0 + n 1 * n' 1 with hl
  have q0 : n' 0 = l * n 0 := by
    linear_combination (-(n' 0)) * hn.1 - n 1 * cr
  have q1 : n' 1 = l * n 1 := by
    linear_combination (-(n' 1)) * hn.1 + n 0 * cr
  have ll : l ^ 2 = 1 := by
    have := hn'.1
    rw [q0, q1] at this
    linear_combination this - l ^ 2 * hn.1
  have l1 : l = 1 := by
    have : (l - 1) * (l + 1) = 0 := by linear_combination ll
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exfalso
      have hl' : l = -1 := by linarith
      rw [hl'] at q0 q1
      rcases hn.2 with a | ⟨a, b⟩
      · rcases hn'.2 with c | ⟨c, d⟩ <;> linarith
      · rcases hn'.2 with c | ⟨c, d⟩
        · linarith
        · linarith
  rw [l1, one_mul] at q0 q1
  have q2 : n' 2 = n 2 := by rw [q0, q1] at h1'; linarith
  funext i
  fin_cases i
  · exact q0.symm
  · exact q1.symm
  · exact q2.symm

lemma line_iff (u : Fin 3 → ℝ) (hu : u 2 < 1) (a b t : ℝ) :
    u 1 / (1 - u 2) = a * ((u 0 + t * u 1) / (1 - u 2)) + b ↔
      u 1 = a * (u 0 + t * u 1) + b * (1 - u 2) := by
  have hs : (1 - u 2) ≠ 0 := by linarith
  have key : a * ((u 0 + t * u 1) / (1 - u 2)) + b =
      (a * (u 0 + t * u 1) + b * (1 - u 2)) / (1 - u 2) := by
    field_simp
  rw [key, div_left_inj' hs]

lemma plane_iff (u : Fin 3 → ℝ) (hu : u 2 < 1) (α β γ : ℝ) :
    α * (u 0 / (1 - u 2)) + β * (u 1 / (1 - u 2)) + γ = 0 ↔
      α * u 0 + β * u 1 + γ * (1 - u 2) = 0 := by
  have hs : (1 - u 2) ≠ 0 := by linarith
  have key : α * (u 0 / (1 - u 2)) + β * (u 1 / (1 - u 2)) + γ =
      (α * u 0 + β * u 1 + γ * (1 - u 2)) / (1 - u 2) := by
    field_simp
  rw [key, div_eq_zero_iff]
  constructor
  · intro h; rcases h with h | h; exact h; exact absurd h hs
  · intro h; exact Or.inl h

lemma f_inj (t : ℝ) (u v : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (hX : (u 0 + t * u 1) / (1 - u 2) = (v 0 + t * v 1) / (1 - v 2))
    (hY : u 1 / (1 - u 2) = v 1 / (1 - v 2)) : u = v := by
  have su : 0 < 1 - u 2 := by linarith [hu.2]
  have sv : 0 < 1 - v 2 := by linarith [hv.2]
  have ex : ∀ w : Fin 3 → ℝ, 0 < 1 - w 2 →
      w 0 / (1 - w 2) = (w 0 + t * w 1) / (1 - w 2) - t * (w 1 / (1 - w 2)) := by
    intro w _
    rw [add_div, mul_div_assoc]; ring
  have hx : u 0 / (1 - u 2) = v 0 / (1 - v 2) := by rw [ex u su, ex v sv, hX, hY]
  set a := u 0 / (1 - u 2) with ha
  set b := u 1 / (1 - u 2) with hb
  have u0 : u 0 = a * (1 - u 2) := by rw [ha]; field_simp
  have u1 : u 1 = b * (1 - u 2) := by rw [hb]; field_simp
  have v0 : v 0 = a * (1 - v 2) := by rw [hx]; field_simp
  have v1 : v 1 = b * (1 - v 2) := by rw [hY]; field_simp
  have K : 0 < a ^ 2 + b ^ 2 + 1 := by positivity
  have eu : (1 - u 2) * ((1 - u 2) * (a ^ 2 + b ^ 2 + 1) - 2) = 0 := by
    have := hu.1; rw [u0, u1] at this; linear_combination this
  have ev : (1 - v 2) * ((1 - v 2) * (a ^ 2 + b ^ 2 + 1) - 2) = 0 := by
    have := hv.1; rw [v0, v1] at this; linear_combination this
  have eu' := (mul_eq_zero.mp eu).resolve_left su.ne'
  have ev' := (mul_eq_zero.mp ev).resolve_left sv.ne'
  have e2 : u 2 = v 2 := by
    have : ((1 - u 2) - (1 - v 2)) * (a ^ 2 + b ^ 2 + 1) = 0 := by linear_combination eu' - ev'
    have := (mul_eq_zero.mp this).resolve_right K.ne'
    linarith
  funext i
  fin_cases i
  · show u 0 = v 0; rw [u0, v0, e2]
  · show u 1 = v 1; rw [u1, v1, e2]
  · exact e2

end OMAHelp101

open OMAHelp101 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1.H1 := by
  intro U D hs hm hd t cut hc hstrip
  have hlo : ∀ n ∈ D, ∃ u, u ∈ U ∧ n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
      (u 0 + t * u 1) / (1 - u 2) < cut 0 := by
    intro n hn
    have h := hstrip n hn 0
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [h]; norm_num)
    rw [Finset.mem_filter] at hu
    exact ⟨u, hu.1, hu.2.1, hu.2.2⟩
  have hhi : ∀ n ∈ D, ∃ u, u ∈ U ∧ n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
      cut 2 ≤ (u 0 + t * u 1) / (1 - u 2) := by
    intro n hn
    by_contra hcon
    push_neg at hcon
    have h := hstrip n hn 2
    have h4 := (hd n hn).2
    rw [Finset.filter_congr (fun u hu => by
      show (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        (u 0 + t * u 1) / (1 - u 2) < cut 2) ↔ n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
      exact ⟨fun h => h.1, fun h => ⟨h, hcon u hu h⟩⟩)] at h
    rw [h4] at h
    simp at h
  choose! lo hlo using hlo
  choose! hi hhi using hhi
  let f : (Fin 3 → ℝ) → ℝ × ℝ := fun u => ((u 0 + t * u 1) / (1 - u 2), u 1 / (1 - u 2))
  have finj : Set.InjOn f U := by
    intro u hu v hv huv
    simp only [f, Prod.mk.injEq] at huv
    exact f_inj t u v (hs u hu) (hs v hv) huv.1 huv.2
  have hfilt : ∀ (p : ℝ × ℝ → Prop) [DecidablePred p],
      (U.image f).filter p = (U.filter (fun u => p (f u))).image f := by
    intro p _
    rw [Finset.filter_image]
  have c01 : cut 0 < cut 2 := hc (by decide)
  refine ⟨U.image f, D.image (fun n => (f (lo n), f (hi n))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn finj
  · apply Finset.card_image_of_injOn
    intro n hn n' hn' hnn
    simp only [Prod.mk.injEq] at hnn
    have el := finj (hlo n hn).1 (hlo n' hn').1 hnn.1
    have eh := finj (hhi n hn).1 (hhi n' hn').1 hnn.2
    set p := lo n
    set q := hi n
    have hp := hs p (hlo n hn).1
    have hq := hs q (hhi n hn).1
    apply normal_unique n n' (hd n hn).1 (hd n' hn').1
      (p 0 / (1 - p 2)) (p 1 / (1 - p 2)) (q 0 / (1 - q 2)) (q 1 / (1 - q 2))
    · by_contra hcon
      push_neg at hcon
      have h1 := (hlo n hn).2.2
      have h2 := (hhi n hn).2.2
      have : (p 0 + t * p 1) / (1 - p 2) = (q 0 + t * q 1) / (1 - q 2) := by
        rw [add_div, add_div, mul_div_assoc, mul_div_assoc, hcon.1, hcon.2]
      linarith
    · exact (plane_iff p hp.2 _ _ _).mpr (hlo n hn).2.1
    · exact (plane_iff q hq.2 _ _ _).mpr (hhi n hn).2.1
    · rw [plane_iff p hp.2]; rw [el]; exact (hlo n' hn').2.1
    · rw [plane_iff q hq.2]; rw [eh]; exact (hhi n' hn').2.1
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨n, hn, rfl⟩ := he
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f (hlo n hn).1, Finset.mem_image_of_mem f (hhi n hn).1⟩
  · intro a b
    rw [hfilt]
    refine Finset.card_image_le.trans ?_
    have := card_le U hm a (a * t - 1) b (by
      by_cases ha : a = 0
      · right; rw [ha]; norm_num
      · left; exact ha)
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply Finset.filter_congr
    intro u hu
    show u 1 / (1 - u 2) = a * ((u 0 + t * u 1) / (1 - u 2)) + b ↔ _
    rw [line_iff u (hs u hu).2]
    constructor <;> intro h <;> linarith
  · intro x
    rw [hfilt]
    refine Finset.card_image_le.trans ?_
    have := card_le U hm 1 t (-x) (Or.inl one_ne_zero)
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply Finset.filter_congr
    intro u hu
    show (u 0 + t * u 1) / (1 - u 2) = x ↔ _
    have hs' : (1 - u 2) ≠ 0 := by linarith [(hs u hu).2]
    rw [div_eq_iff hs']
    constructor <;> intro h <;> linarith
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨n, hn, rfl⟩ := he
    have hl := hlo n hn
    have hh := hhi n hn
    have hlt : (lo n 0 + t * lo n 1) / (1 - lo n 2) < (hi n 0 + t * hi n 1) / (1 - hi n 2) := by
      linarith [hl.2.2, hh.2.2]
    refine ⟨hlt, ?_⟩
    set c := n 1 - t * n 0 with hcdef
    have hcne : c ≠ 0 := by
      intro hc0
      have hn0 : n 0 ≠ 0 := by
        intro h0
        have : n 1 = 0 := by rw [hcdef, h0] at hc0; linarith
        have := (hd n hn).1.1
        rw [h0, ‹n 1 = 0›] at this; norm_num at this
      have k : ∀ u : Fin 3 → ℝ, u 2 < 1 → n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 →
          (u 0 + t * u 1) / (1 - u 2) = -n 2 / n 0 := by
        intro u hu hpl
        have hs' : (1 - u 2) ≠ 0 := by linarith
        have hn1 : n 1 = t * n 0 := by linarith
        rw [div_eq_div_iff hs' hn0]
        rw [hn1] at hpl
        linear_combination hpl
      have := k (lo n) (hs _ hl.1).2 hl.2.1
      have := k (hi n) (hs _ hh.1).2 hh.2.1
      linarith [hl.2.2, hh.2.2]
    have M : ∀ u : Fin 3 → ℝ, u 2 < 1 →
        (u 1 / (1 - u 2) = (-n 0 / c) * ((u 0 + t * u 1) / (1 - u 2)) + (-n 2 / c) ↔
          n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      intro u hu
      rw [line_iff u hu]
      have key : c * ((-n 0 / c) * (u 0 + t * u 1) + (-n 2 / c) * (1 - u 2)) =
          -n 0 * (u 0 + t * u 1) - n 2 * (1 - u 2) := by
        field_simp
        ring
      rw [← mul_right_inj' hcne, key, hcdef]
      constructor <;> intro h <;> linarith
    refine ⟨-n 0 / c, -n 2 / c, (M _ (hs _ hl.1).2).mpr hl.2.1,
      (M _ (hs _ hh.1).2).mpr hh.2.1, ?_⟩
    rw [hfilt, Finset.card_image_of_injOn (finj.mono (Finset.filter_subset _ _))]
    rw [← (hd n hn).2]
    congr 1
    apply Finset.filter_congr
    intro u hu
    exact M u (hs u hu).2
