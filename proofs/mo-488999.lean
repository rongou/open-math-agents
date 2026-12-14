import OMAStatements.S_mo_488999
import Mathlib
open Set
namespace OMA_Helpers

open Set Function

-- Pack counts ordered, nonoverlapping pairs that satisfy the separation relation.
private def Pack (R : ℝ → ℝ → Prop) (a b : ℝ) : ℕ → Prop
  | 0 => True
  | n + 1 => ∃ x y, a ≤ x ∧ y ≤ b ∧ x ≤ y ∧ R x y ∧ Pack R y b n

private theorem pack_mono {R} {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d)
    {n : ℕ} (h : Pack R a b n) : Pack R c d n := by
  induction n generalizing a c with
  | zero => trivial
  | succ n ih =>
    obtain ⟨x, y, hx, hy, hxy, hr, h⟩ := h
    exact ⟨x, y, ha.trans hx, hy.trans hb, hxy, hr, ih le_rfl h⟩

private theorem pack_add {R} {a b c : ℝ} (hab : a ≤ b) {m n : ℕ}
    (hm : Pack R a b m) (hn : Pack R b c n) (hbc : b ≤ c) :
    Pack R a c (m + n) := by
  induction m generalizing a with
  | zero => simpa only [Nat.zero_add] using pack_mono hab le_rfl hn
  | succ m ih =>
    obtain ⟨x, y, hx, hy, hxy, hr, hm⟩ := hm
    rw [Nat.succ_add]
    exact ⟨x, y, hx, hy.trans hbc, hxy, hr, ih hy hm⟩

private theorem pack_split {R} {a b c : ℝ} (hab : a ≤ b) (_hbc : b ≤ c)
    {n : ℕ} (h : Pack R a c n) :
    ∃ l r, Pack R a b l ∧ Pack R b c r ∧ n ≤ l + r + 1 := by
  induction n generalizing a with
  | zero => exact ⟨0, 0, trivial, trivial, by omega⟩
  | succ n ih =>
    obtain ⟨x, y, hx, hy, hxy, hr, h⟩ := h
    by_cases hxb : b ≤ x
    · exact ⟨0, n + 1, trivial, ⟨x, y, hxb, hy, hxy, hr, h⟩, by omega⟩
    by_cases hyb : y ≤ b
    · obtain ⟨l, r, hl, hr', hn⟩ := ih hyb h
      exact ⟨l + 1, r, ⟨x, y, hx, hyb, hxy, hr, hl⟩, hr', by omega⟩
    · exact ⟨0, n, trivial, pack_mono (le_of_not_ge hyb) le_rfl h, by omega⟩

private theorem pack_gap {R} {δ a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x y, a ≤ x → y ≤ b → x ≤ y → R x y → δ ≤ y - x)
    {n : ℕ} (h : Pack R a b n) : (n : ℝ) * δ ≤ b - a := by
  induction n generalizing a with
  | zero => simpa using sub_nonneg.mpr hab
  | succ n ih =>
    obtain ⟨x, y, hx, hy, hxy, hr, h⟩ := h
    have := hg x y hx hy hxy hr
    have := ih hy (fun x' y' hx' => hg x' y' (hx.trans (hxy.trans hx'))) h
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

private noncomputable def cost (R : ℝ → ℝ → Prop) (a b : ℝ) : ℕ :=
  sSup {n | Pack R a b n}

private theorem cost_spec {R} (h : ∀ a b, BddAbove {n | Pack R a b n}) (a b : ℝ) :
    Pack R a b (cost R a b) :=
  Nat.sSup_mem ⟨0, trivial⟩ (h a b)

private theorem cost_le {R a b k} (h : ∀ n, Pack R a b n → n ≤ k) :
    cost R a b ≤ k :=
  csSup_le ⟨0, trivial⟩ h

private theorem le_cost {R} (h : ∀ a b, BddAbove {n | Pack R a b n})
    {a b n} (hn : Pack R a b n) : n ≤ cost R a b :=
  le_csSup (h a b) hn

private theorem pack_bdd {R} {δ : ℝ} (hδ : 0 < δ)
    {a b : ℝ} (hg : ∀ x y, a ≤ x → y ≤ b → x ≤ y → R x y → δ ≤ y - x) :
    BddAbove {n | Pack R a b n} := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨k, fun n hn => ?_⟩
  change Pack R a b n at hn
  cases n with
  | zero => omega
  | succ n =>
    have hn' := hn
    obtain ⟨x, y, hx, hy, hxy, _, _⟩ := hn'
    have hgap := pack_gap (hx.trans (hxy.trans hy)) hg hn
    have hk' := (div_lt_iff₀ hδ).mp hk
    exact_mod_cast (lt_of_mul_lt_mul_right (hgap.trans_lt hk') hδ.le).le

private theorem cost_bounds {R} (h : ∀ a b, BddAbove {n | Pack R a b n})
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    cost R a b + cost R b c ≤ cost R a c ∧
    cost R a c ≤ cost R a b + cost R b c + 1 := by
  refine ⟨le_cost h (pack_add hab (cost_spec h a b) (cost_spec h b c) hbc), ?_⟩
  obtain ⟨l, r, hl, hr, hn⟩ := pack_split hab hbc (cost_spec h a c)
  exact hn.trans (by have := le_cost h hl; have := le_cost h hr; omega)

private theorem pack_shift {R} {t : ℝ} (hp : ∀ x y, R (x + t) (y + t) ↔ R x y)
    (a b : ℝ) (n : ℕ) : Pack R (a + t) (b + t) n ↔ Pack R a b n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨x, y, hx, hy, hxy, hr, hn⟩
      have ex : x - t + t = x := sub_add_cancel x t
      have ey : y - t + t = y := sub_add_cancel y t
      refine ⟨x - t, y - t, by linarith, by linarith, by linarith, ?_, ?_⟩
      · apply (hp _ _).mp
        simpa only [ex, ey] using hr
      · apply (ih (y - t)).mp
        simpa only [ey] using hn
    · rintro ⟨x, y, hx, hy, hxy, hr, hn⟩
      exact ⟨x + t, y + t, by linarith, by linarith, by linarith,
        (hp x y).mpr hr, (ih y).mpr hn⟩

private theorem cost_shift {R} {t : ℝ} (hp : ∀ x y, R (x + t) (y + t) ↔ R x y)
    (a b : ℝ) : cost R (a + t) (b + t) = cost R a b := by
  unfold cost
  congr 1
  ext n
  exact pack_shift hp a b n

private theorem pack_pull {R} {F : ℝ → ℝ} (hF : Continuous F)
    (hR : ∀ x y, R (F x) (F y) → R x y) (hs : ∀ x y, R x y → R y x)
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} (h : Pack R (min (F a) (F b)) (max (F a) (F b)) n) :
    Pack R a b n := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    by_cases hd : F a ≤ F b
    · rw [min_eq_left hd, max_eq_right hd] at h
      obtain ⟨x, y, hx, hy, hxy, hr, hn⟩ := h
      obtain ⟨s, hs', rfl⟩ := intermediate_value_Icc hab hF.continuousOn
        (show x ∈ Icc (F a) (F b) from ⟨hx, hxy.trans hy⟩)
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hs'.2 hF.continuousOn
        (show y ∈ Icc (F s) (F b) from ⟨hxy, hy⟩)
      exact ⟨s, t, hs'.1, ht.2, ht.1, hR _ _ hr, ih ht.2
        (by simpa only [min_eq_left hy, max_eq_right hy] using hn)⟩
    · have hd' := le_of_not_ge hd
      rw [min_eq_right hd', max_eq_left hd'] at h
      obtain ⟨x, y, hx, hy, hxy, hr, hn⟩ := h
      obtain ⟨s, hs', rfl⟩ := intermediate_value_Icc' hab hF.continuousOn
        (show x ∈ Icc (F b) (F a) from ⟨hx, hxy.trans hy⟩)
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hs'.1 hF.continuousOn
        (show y ∈ Icc (F s) (F a) from ⟨hxy, hy⟩)
      have hh := ih ht.1 (by simpa only [min_eq_right hy, max_eq_left hy] using hn)
      have hh' : Pack R t b 1 := ⟨t, s, le_rfl, hs'.2, ht.2, hR _ _ (hs _ _ hr), trivial⟩
      simpa only [Nat.succ_eq_add_one] using pack_add ht.1 hh hh' (ht.2.trans hs'.2)

open Real

private noncomputable def q (x : ℝ) : Circle := Circle.exp ((2 * π) * x)

private theorem q_cont : Continuous q :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem q_eq {x y : ℝ} : q x = q y ↔ ∃ k : ℤ, x = y + k := by
  unfold q
  rw [Circle.exp_eq_exp]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · have hh : (2 * π) * x = (2 * π) * (y + (k : ℝ)) := by linear_combination hk
    exact mul_left_cancel₀ (by positivity : 2 * π ≠ 0) hh
  · rw [hk]
    ring

private theorem q_add (x y : ℝ) : q (x + y) = q x * q y := by
  simp only [q, mul_add, Circle.exp_add]

private theorem q_per : Periodic q 1 := fun x => q_eq.mpr ⟨1, by simp⟩

private theorem q_inj {x y : ℝ} (h₁ : x - y < 1) (h₂ : y - x < 1)
    (h : q x = q y) : x = y := by
  obtain ⟨k, hk⟩ := q_eq.mp h
  have ha : (-1 : ℝ) < k := by linarith
  have hb : (k : ℝ) < 1 := by linarith
  have ha' : (-1 : ℤ) < k := by exact_mod_cast ha
  have hb' : k < 1 := by exact_mod_cast hb
  have : k = 0 := by omega
  simpa [this] using hk

private theorem q_arg (z : Circle) : q ((z : ℂ).arg / (2 * π)) = z := by
  unfold q
  have h : (2 * π) * ((z : ℂ).arg / (2 * π)) = (z : ℂ).arg := by
    field_simp [Real.pi_ne_zero]
  rw [h, Circle.exp_arg]

private theorem q_surj : Surjective q := fun z => ⟨_, q_arg z⟩

-- Cutting at a point outside the image gives a periodic real lift of width less than one.
private theorem q_lift {f : Circle → Circle} (hf : Continuous f) {c : ℝ}
    (hc : q c ∉ range f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x, q (F x) = f (q x)) ∧
      (∀ x, F x ∈ Ioo c (c + 1)) ∧ Periodic F 1 := by
  let k := q (c + 1 / 2)
  let z : ℝ → Circle := fun x => k⁻¹ * f (q x)
  have hz : Continuous z := continuous_const.mul (hf.comp q_cont)
  have harg : ∀ x, (z x : ℂ).arg ≠ π := by
    intro x h
    apply hc
    refine ⟨q x, ?_⟩
    have hh : q (1 / 2) = z x := by
      convert Circle.exp_arg (z x) using 1
      unfold q
      rw [h]
      congr 1
      ring
    have hk : q (c + 1 / 2) * q (1 / 2) = q c := by
      rw [← q_add, show c + 1 / 2 + 1 / 2 = c + 1 by ring, q_per c]
    rw [← hk, hh]
    change f (q x) = k * (k⁻¹ * f (q x))
    group
  let F : ℝ → ℝ := fun x => c + 1 / 2 + (z x : ℂ).arg / (2 * π)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hz' := continuous_subtype_val.comp hz
    have hh : Continuous fun x => (z x : ℂ).arg := by
      apply Complex.continuousOn_arg.comp_continuous hz'
      intro x
      exact Complex.mem_slitPlane_iff_arg.mpr ⟨harg x, by
        intro he
        change (z x : ℂ) = 0 at he
        have hn := Circle.norm_coe (z x)
        simp [he] at hn⟩
    exact continuous_const.add (hh.div_const _)
  · intro x
    change q (c + 1 / 2 + (z x : ℂ).arg / (2 * π)) = f (q x)
    rw [q_add, q_arg]
    change k * (k⁻¹ * f (q x)) = f (q x)
    group
  · intro x
    have h₁ := Complex.neg_pi_lt_arg (z x : ℂ)
    have h₂ := lt_of_le_of_ne (Complex.arg_le_pi (z x : ℂ)) (harg x)
    have ht : 0 < 2 * π := by positivity
    change c < c + 1 / 2 + _ ∧ c + 1 / 2 + _ < c + 1
    constructor
    · have h' : -(1 / 2 : ℝ) < (z x : ℂ).arg / (2 * π) := by
        apply (lt_div_iff₀ ht).mpr
        linarith
      linarith
    · have h' : (z x : ℂ).arg / (2 * π) < 1 / 2 := by
        apply (div_lt_iff₀ ht).mpr
        linarith
      linarith
  · intro x
    dsimp [F, z]
    rw [q_per x]

private def act (f : Fin 2 → Circle → Circle) : List (Fin 2) → Circle → Circle
  | [] => id
  | i :: w => f i ∘ act f w

private theorem act_append (f) (v w : List (Fin 2)) :
    act f (v ++ w) = act f v ∘ act f w := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append, act, ih, Function.comp_assoc]

private theorem act_cont {f} (hf : ∀ i, Continuous (f i)) (w : List (Fin 2)) :
    Continuous (act f w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (hf i).comp ih

private theorem act_ofFn (f) {n : ℕ} (w : Fin n → Fin 2) :
    act f (List.ofFn w) = OMA.S_mo_488999.comp f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_mo_488999.comp, List.ofFn_succ, List.foldr_cons, act]
    rw [ih]
    rfl

private theorem act_replicate (f) (i : Fin 2) (n : ℕ) :
    act f (List.replicate n i) = (f i)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, act, ih, iterate_succ']

private def Shrinks (f : Fin 2 → Circle → Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ w : Fin n → Fin 2,
    Metric.diam (range (OMA.S_mo_488999.comp f w)) < ε

private theorem long_small {f} (h : Shrinks f) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ w : List (Fin 2), n ≤ w.length → ∀ x y,
      dist (act f w x) (act f w y) < ε := by
  obtain ⟨n, hn⟩ := h ε hε
  refine ⟨n, fun w hw x y => ?_⟩
  have hprefix (v : List (Fin 2)) (hv : v.length = n) (x y : Circle) :
      dist (act f v x) (act f v y) < ε := by
    subst n
    have hs := hn v.get
    rw [← act_ofFn, List.ofFn_get] at hs
    exact (Metric.dist_le_diam_of_mem ((Bornology.isBounded_univ.mpr inferInstance).subset (subset_univ _))
      (mem_range_self x) (mem_range_self y)).trans_lt hs
  have hlen : (w.take n).length = n := by simp [Nat.min_eq_left hw]
  rw [← List.take_append_drop n w, act_append]
  exact hprefix _ hlen _ _

-- A pair is separated if some word sends its two points at least ε apart.
private def Bad (f : Fin 2 → Circle → Circle) (ε x y : ℝ) : Prop :=
  ∃ w : List (Fin 2), ε ≤ dist (act f w (q x)) (act f w (q y))

private theorem bad_bdd {f} (hf : ∀ i, Continuous (f i)) (h : Shrinks f)
    {ε : ℝ} (hε : 0 < ε) (a b : ℝ) : BddAbove {n | Pack (Bad f ε) a b n} := by
  obtain ⟨N, hN⟩ := long_small h ε hε
  let ι := Σ n : Fin N, Fin n.val → Fin 2
  let H : ℝ → ι → Circle := fun x i => act f (List.ofFn i.2) (q x)
  have hH : Continuous H := continuous_pi fun i => (act_cont hf _).comp q_cont
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hH.continuousOn) ε hε
  apply pack_bdd hδ
  intro x y hx hy hxy
  rintro ⟨w, hw⟩
  have hw' : w.length < N := by
    by_contra! hle
    exact (hN w hle _ _).not_ge hw
  by_contra! hxy'
  have hHxy := hd x (show x ∈ Icc a b from ⟨hx, hxy.trans hy⟩)
    y (show y ∈ Icc a b from ⟨hx.trans hxy, hy⟩)
    (show dist x y < δ by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)] using hxy')
  have hh := (dist_le_pi_dist (H x) (H y) (⟨⟨w.length, hw'⟩, w.get⟩ : ι)).trans_lt hHxy
  exact (by simpa only [H, List.ofFn_get] using hh : _ < ε).not_ge hw

private theorem bad_large (f) (n : ℕ) {a b : ℝ} (hab : a < b) (hw : b - a < 1) :
    ∃ ε > 0, ∀ δ ≤ ε, Pack (Bad f δ) a b n := by
  induction n generalizing a with
  | zero => exact ⟨1, by norm_num, fun _ _ => trivial⟩
  | succ n ih =>
    let m := (a + b) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    obtain ⟨ε, hε, he⟩ := ih hmb (by linarith)
    have hd : 0 < dist (q a) (q m) := dist_pos.mpr fun h =>
      ham.ne (q_inj (by linarith) (by linarith) h)
    exact ⟨min ε (dist (q a) (q m)), lt_min hε hd, fun δ hδ =>
      ⟨a, m, le_rfl, hmb.le, ham.le, ⟨[], hδ.trans (min_le_right _ _)⟩,
        he δ (hδ.trans (min_le_left _ _))⟩⟩
private theorem cost_mono {R} (h : ∀ a b, BddAbove {n | Pack R a b n})
    {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) : cost R a b ≤ cost R c d :=
  le_cost h (pack_mono ha hb (cost_spec h a b))

private noncomputable def span (R : ℝ → ℝ → Prop) (a b : ℝ) : ℕ :=
  cost R (min a b) (max a b)

private theorem span_comm (R) (a b : ℝ) : span R a b = span R b a := by
  simp only [span, min_comm, max_comm]

private theorem span_triangle {R} (h : ∀ a b, BddAbove {n | Pack R a b n})
    (a b c : ℝ) : span R a c ≤ span R a b + span R b c + 1 := by
  wlog hac : a ≤ c generalizing a c
  · have hh := this c a (le_of_not_ge hac)
    rw [span_comm R c a, span_comm R c b, span_comm R b a] at hh
    omega
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · simpa only [span, min_eq_left hab, min_eq_left hbc, min_eq_left hac,
        max_eq_right hab, max_eq_right hbc, max_eq_right hac] using (cost_bounds h hab hbc).2
    · have hh : span R a c ≤ span R a b := by
        simpa only [span, min_eq_left hab, min_eq_left hac, max_eq_right hab,
          max_eq_right hac] using cost_mono h (le_refl a) (le_of_not_ge hbc)
      omega
  · have hb := le_of_not_ge hab
    have hh : span R a c ≤ span R b c := by
      simpa only [span, min_eq_left hac, min_eq_left (hb.trans hac), max_eq_right hac,
        max_eq_right (hb.trans hac)] using cost_mono h hb (le_refl c)
    omega

private theorem cost_rot {R} (h : ∀ a b, BddAbove {n | Pack R a b n})
    (hp : ∀ x y, R (x + 1) (y + 1) ↔ R x y)
    {s u : ℝ} (hsu : s ≤ u) (hus : u ≤ s + 1) :
    cost R u (u + 1) ≤ cost R s (s + 1) + 1 := by
  have hh := (cost_bounds h hus (add_le_add_left hsu 1)).2
  rw [cost_shift hp s u] at hh
  have := (cost_bounds h hsu hus).1
  omega

private structure Lift (f : Circle → Circle) where
  F : ℝ → ℝ
  cont : Continuous F
  follows : ∀ x, q (F x) = f (q x)
  per : Periodic F 1
  lo : ℝ
  hi : ℝ
  range_eq : range F = Icc lo hi
  width : hi - lo < 1

private theorem image_interval {F : ℝ → ℝ} (hF : Continuous F) {l r : ℝ} (hlr : l ≤ r) :
    ∃ j k, j ≤ k ∧ F '' Icc l r = Icc j k := by
  have hh := eq_Icc_of_connected_compact (isConnected_Icc hlr |>.image F hF.continuousOn)
    (isCompact_Icc.image hF)
  exact ⟨_, _, (nonempty_Icc.mp (hh ▸ (nonempty_Icc.mpr hlr).image F)), hh⟩

private theorem make_lift {f : Circle → Circle} (hf : Continuous f) {c : ℝ}
    (hc : q c ∉ range f) : ∃ L : Lift f, c < L.lo ∧ L.hi < c + 1 := by
  obtain ⟨F, hF, hq, hh, hp⟩ := q_lift hf hc
  obtain ⟨a, b, _, hab⟩ := image_interval hF (show (0 : ℝ) ≤ 0 + 1 by norm_num)
  rw [hp.image_Icc (by norm_num)] at hab
  obtain ⟨x, hx⟩ := hab.symm.subset (left_mem_Icc.mpr ((nonempty_Icc).mp
    (hab ▸ range_nonempty F)))
  obtain ⟨y, hy⟩ := hab.symm.subset (right_mem_Icc.mpr ((nonempty_Icc).mp
    (hab ▸ range_nonempty F)))
  have ha := hx ▸ (hh x).1
  have hb := hy ▸ (hh y).2
  exact ⟨⟨F, hF, hq, hp, a, b, hab, by linarith⟩, ha, hb⟩

private theorem lift_mem {f} (L : Lift f) (x : ℝ) : L.F x ∈ Icc L.lo L.hi :=
  L.range_eq ▸ mem_range_self x

private theorem lift_le {f} (L : Lift f) : L.lo ≤ L.hi :=
  (lift_mem L 0).1.trans (lift_mem L 0).2

private theorem lift_image {f} (L : Lift f) : q '' Icc L.lo L.hi = range f := by
  rw [← L.range_eq, ← range_comp]
  have h : q ∘ L.F = f ∘ q := funext L.follows
  rw [h, range_comp, q_surj.range_eq, image_univ]

private theorem lift_turns {f} (L : Lift f) (s : ℝ) :
    ∃ u v, s ≤ u ∧ u ≤ v ∧ v ≤ s + 1 ∧
      min (L.F u) (L.F v) = L.lo ∧ max (L.F u) (L.F v) = L.hi := by
  have hh := (L.per.image_Icc (by norm_num : (0 : ℝ) < 1) s).trans L.range_eq
  obtain ⟨x, hx, ex⟩ := hh.symm.subset (left_mem_Icc.mpr (lift_le L))
  obtain ⟨y, hy, ey⟩ := hh.symm.subset (right_mem_Icc.mpr (lift_le L))
  by_cases hxy : x ≤ y
  · exact ⟨x, y, hx.1, hxy, hy.2, by rw [ex, ey, min_eq_left (lift_le L)],
      by rw [ex, ey, max_eq_right (lift_le L)]⟩
  · exact ⟨y, x, hy.1, le_of_not_ge hxy, hx.2, by rw [ex, ey, min_eq_right (lift_le L)],
      by rw [ex, ey, max_eq_left (lift_le L)]⟩

private theorem lift_cover {f g} (A : Lift f) (B : Lift g) {c : ℝ}
    (hc : c ∈ Icc A.lo A.hi) (hB : c < B.lo ∧ B.hi < c + 1)
    (hcover : range f ∪ range g = univ) :
    B.lo ≤ A.hi ∧ A.lo + 1 ≤ B.hi := by
  have hgap : Ioo A.hi (A.lo + 1) ⊆ Icc B.lo B.hi := by
    intro x hx
    have hx' : q x ∈ range f ∪ range g := by rw [hcover]; trivial
    rcases hx' with h | h
    · obtain ⟨y, hy, hq⟩ := (lift_image A).symm.subset h
      have := q_inj (x := y) (y := x) (by linarith [hy.2, hx.1])
        (by linarith [hy.1, hx.2]) hq
      linarith [hy.2, hx.1]
    · obtain ⟨y, hy, hq⟩ := (lift_image B).symm.subset h
      have hcy : c < y := hB.1.trans_le hy.1
      have hyc : y < c + 1 := hy.2.trans_lt hB.2
      have hx1 := hx.1
      have hx2 := hx.2
      have hc1 := hc.1
      have hc2 := hc.2
      have e := q_inj (x := y) (y := x) (by linarith) (by linarith) hq
      simpa only [e] using hy
  have hwidth := A.width
  have hs : Icc A.hi (A.lo + 1) ⊆ Icc B.lo B.hi := by
    rw [← closure_Ioo (by linarith : A.hi ≠ A.lo + 1)]
    exact closure_minimal hgap isClosed_Icc
  exact Icc_subset_Icc_iff (by linarith) |>.mp hs

private theorem traverse_loss {R F} (h : ∀ a b, BddAbove {n | Pack R a b n})
    (hF : Continuous F) (hr : ∀ x y, R (F x) (F y) → R x y)
    (hs : ∀ x y, R x y → R y x) {u v l r j k : ℝ}
    (hul : u ≤ l) (hlr : l ≤ r) (hrv : r ≤ v)
    (hj : j ≤ F l) (hk : F l ≤ k) (hj' : j ≤ F r) (hk' : F r ≤ k) :
    span R (F u) (F v) + cost R l r ≤ cost R u v + cost R j k + 2 := by
  have h₁ := span_triangle h (F u) (F l) (F v)
  have h₂ := span_triangle h (F l) (F r) (F v)
  have h₃ : span R (F u) (F l) ≤ cost R u l :=
    le_cost h (pack_pull hF hr hs hul (cost_spec h _ _))
  have h₄ : span R (F r) (F v) ≤ cost R r v :=
    le_cost h (pack_pull hF hr hs hrv (cost_spec h _ _))
  have h₅ : span R (F l) (F r) ≤ cost R j k :=
    cost_mono h (le_min hj hj') (max_le hk hk')
  have h₆ := (cost_bounds h hul (hlr.trans hrv)).1
  have h₇ := (cost_bounds h hlr hrv).1
  omega

-- One traversal of the image passes through the chosen interval, and another avoids it.
private theorem turn_loss {f R} (L : Lift f)
    (h : ∀ a b, BddAbove {n | Pack R a b n})
    (hr : ∀ x y, R (L.F x) (L.F y) → R x y)
    (hs : ∀ x y, R x y → R y x)
    (hp : ∀ x y, R (x + 1) (y + 1) ↔ R x y)
    {s u v l r j k : ℝ} (hsu : s ≤ u) (huv : u ≤ v) (hvs : v ≤ s + 1)
    (hmin : min (L.F u) (L.F v) = L.lo) (hmax : max (L.F u) (L.F v) = L.hi)
    (hsl : s ≤ l) (hlr : l ≤ r) (hrs : r ≤ s + 1)
    (hu : u ∉ Ioo l r) (hv : v ∉ Ioo l r)
    (hJ : L.F '' Icc l r = Icc j k) :
    2 * cost R L.lo L.hi + cost R l r ≤ cost R s (s + 1) + cost R j k + 3 := by
  have hvu : v ≤ u + 1 := hvs.trans (add_le_add_left hsu 1)
  have e₁ : span R (L.F u) (L.F v) = cost R L.lo L.hi := by rw [span, hmin, hmax]
  have e₂ : span R (L.F v) (L.F (u + 1)) = cost R L.lo L.hi := by
    rw [L.per u, span_comm, e₁]
  have h₁ : cost R L.lo L.hi ≤ cost R u v := by
    rw [← e₁]
    exact le_cost h (pack_pull L.cont hr hs huv (cost_spec h _ _))
  have h₂ : cost R L.lo L.hi ≤ cost R v (u + 1) := by
    rw [← e₂]
    exact le_cost h (pack_pull L.cont hr hs hvu (cost_spec h _ _))
  have h₃ := (cost_bounds h huv hvu).1
  have h₄ := cost_rot h hp hsu (huv.trans hvs)
  have hj : L.F l ∈ Icc j k := hJ ▸ mem_image_of_mem L.F (left_mem_Icc.mpr hlr)
  have hk : L.F r ∈ Icc j k := hJ ▸ mem_image_of_mem L.F (right_mem_Icc.mpr hlr)
  have hn {u v l r : ℝ} := traverse_loss h L.cont hr hs (u := u) (v := v)
    (l := l) (r := r) (j := j) (k := k)
  by_cases hru : r ≤ u
  · have hh := hn (v := u + 1) (show v ≤ l + 1 by linarith) (add_le_add_left hlr 1)
      (add_le_add_left hru 1) (by simpa only [L.per l] using hj.1)
      (by simpa only [L.per l] using hj.2) (by simpa only [L.per r] using hk.1)
      (by simpa only [L.per r] using hk.2)
    rw [e₂, cost_shift hp l r] at hh
    omega
  · have hul : u ≤ l := by
      by_contra! h'
      exact hu ⟨h', lt_of_not_ge hru⟩
    by_cases hrv : r ≤ v
    · have hh := hn hul hlr hrv hj.1 hj.2 hk.1 hk.2
      rw [e₁] at hh
      omega
    · have hvl : v ≤ l := by
        by_contra! h'
        exact hv ⟨h', lt_of_not_ge hrv⟩
      have hh := hn hvl hlr (hrs.trans (add_le_add_left hsu 1)) hj.1 hj.2 hk.1 hk.2
      rw [e₂] at hh
      omega
private theorem bad_period (f) (ε x y : ℝ) :
    Bad f ε (x + 1) (y + 1) ↔ Bad f ε x y := by
  simp only [Bad, q_per x, q_per y]

private theorem bad_symm {f ε} (x y : ℝ) : Bad f ε x y → Bad f ε y x := by
  rintro ⟨w, hw⟩
  exact ⟨w, by rwa [dist_comm]⟩

private theorem bad_pull {f ε} {i : Fin 2} (L : Lift (f i)) (x y : ℝ) :
    Bad f ε (L.F x) (L.F y) → Bad f ε x y := by
  rintro ⟨w, hw⟩
  refine ⟨w ++ [i], ?_⟩
  simpa only [act_append, Function.comp_apply, act, id_eq, ← L.follows] using hw

private theorem bad_zero {f ε j} (hε : 0 < ε) : cost (Bad f ε) j j = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply cost_le
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨x, y, hx, hy, hxy, ⟨w, hw⟩, _⟩ := hn
    have e : x = y := by linarith
    simp [e] at hw
    linarith

private theorem double_cost {f ε i} (L : Lift (f i))
    (h : ∀ a b, BddAbove {n | Pack (Bad f ε) a b n}) (s : ℝ) :
    2 * cost (Bad f ε) L.lo L.hi ≤ cost (Bad f ε) s (s + 1) + 1 := by
  obtain ⟨u, v, hsu, huv, hvs, hmin, hmax⟩ := lift_turns L s
  have he₁ : Pack (Bad f ε) (min (L.F u) (L.F v)) (max (L.F u) (L.F v))
      (cost (Bad f ε) L.lo L.hi) := by
    simpa only [hmin, hmax] using cost_spec h L.lo L.hi
  have he₂ : Pack (Bad f ε) (min (L.F v) (L.F (u + 1))) (max (L.F v) (L.F (u + 1)))
      (cost (Bad f ε) L.lo L.hi) := by
    simpa only [L.per u, min_comm, max_comm] using he₁
  have hvu : v ≤ u + 1 := by linarith
  have h₃ := le_cost h (pack_add huv (pack_pull L.cont (bad_pull L) bad_symm huv he₁)
    (pack_pull L.cont (bad_pull L) bad_symm hvu he₂) hvu)
  have h₄ := cost_rot h (bad_period f ε) hsu (huv.trans hvs)
  omega

private theorem missing {f} (h : Shrinks f) (i : Fin 2) : ∃ t : ℝ, q t ∉ range (f i) := by
  by_contra! hsurj
  have hs : Surjective (f i) := fun z => by
    obtain ⟨t, rfl⟩ := q_surj z
    exact hsurj t
  have hd : 0 < dist (q 0) (q (1 / 2)) := by
    apply dist_pos.mpr
    intro he
    have := q_inj (x := 0) (y := 1 / 2) (by norm_num) (by norm_num) he
    norm_num at this
  obtain ⟨n, hn⟩ := long_small h _ hd
  have hss : Surjective (act f (List.replicate n i)) := by
    rw [act_replicate]
    exact hs.iterate n
  obtain ⟨x, hx⟩ := hss (q 0)
  obtain ⟨y, hy⟩ := hss (q (1 / 2))
  have hh := hn (List.replicate n i) (by simp) x y
  rw [hx, hy] at hh
  exact lt_irrefl _ hh

private theorem next_images {F : ℝ → ℝ} {a b : ℝ} (hF : ∀ x, F x ∈ Icc a b) :
    ∀ n : ℕ, (F^[n + 1]) '' Icc a b ⊆ (F^[n]) '' Icc a b := by
  intro n
  rw [iterate_succ, image_comp]
  apply image_mono
  rintro _ ⟨x, _, rfl⟩
  exact hF x

private theorem free_interval {l r : ℝ} (hlr : l < r) (u v : ℝ) :
    ∃ t, l < t ∧ t ≤ r ∧ u ∉ Ioo l t ∧ v ∉ Ioo l t := by
  let t := min r (min (if l < u then u else r) (if l < v then v else r))
  have h₁ : l < if l < u then u else r := by split <;> assumption
  have h₂ : l < if l < v then v else r := by split <;> assumption
  have ht := lt_min hlr (lt_min h₁ h₂)
  have hu : t ≤ if l < u then u else r := (min_le_right _ _).trans (min_le_left _ _)
  have hv : t ≤ if l < v then v else r := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t, ht, min_le_left _ _, fun hh => hh.2.not_ge (by simpa [hh.1] using hu),
    fun hh => hh.2.not_ge (by simpa [hh.1] using hv)⟩
-- The bounded-loss argument follows Vejnar, The Circle as a Topological Fractal.
-- https://arxiv.org/abs/2609.21611
private theorem impossible (f : Fin 2 → Circle → Circle) (hf : ∀ i, Continuous (f i))
    (hcover : range (f 0) ∪ range (f 1) = univ) (h : Shrinks f) : False := by
  classical
  obtain ⟨t, ht⟩ := missing h 0
  obtain ⟨A, _, _⟩ := make_lift (hf 0) ht
  let a := A.lo
  let b := A.hi
  have hab : a ≤ b := lift_le A
  have hwidth : b - a < 1 := A.width
  obtain ⟨s, hs⟩ := missing h 1
  have hh : q s ∈ range (f 0) ∪ range (f 1) := by rw [hcover]; trivial
  have hh' : q s ∈ range (f 0) := hh.resolve_right hs
  obtain ⟨c, hc, he⟩ := (lift_image A).symm.subset hh'
  obtain ⟨B, hB⟩ := make_lift (hf 1) (show q c ∉ range (f 1) by rwa [he])
  obtain ⟨hBl, hBr⟩ := lift_cover A B hc hB hcover
  have hab' : a < b := by linarith [B.width]
  obtain ⟨u, v, hua, huv, hva, hmin, hmax⟩ := lift_turns A a
  have ub_loss {l r j k : ℝ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
      (hu : u ∉ Ioo l r) (hv : v ∉ Ioo l r) (hJ : A.F '' Icc l r = Icc j k) :
      ∀ ε > 0, cost (Bad f ε) l r ≤ cost (Bad f ε) j k + 6 := by
    intro ε hε
    have H := bad_bdd hf h hε
    have h₁ := turn_loss A H (bad_pull A) bad_symm (bad_period f ε) hua huv hva
      hmin hmax hal hlr (by linarith) hu hv hJ
    have h₂ := double_cost B H a
    have hc₁ := (cost_bounds H hab (show b ≤ a + 1 by linarith)).2
    have hc₂ : cost (Bad f ε) b (a + 1) ≤ cost (Bad f ε) B.lo B.hi := cost_mono H hBl hBr
    change 2 * cost (Bad f ε) a b + cost (Bad f ε) l r ≤ cost (Bad f ε) a (a + 1) + cost (Bad f ε) j k + 3 at h₁
    omega
  have no_flat {l r j : ℝ} (hal : a ≤ l) (hrb : r ≤ b) (hlr : l < r)
      (hflat : ∀ x ∈ Icc l r, A.F x = j) : False := by
    obtain ⟨t, hlt, htr, hu, hv⟩ := free_interval hlr u v
    have hm : A.F '' Icc l t = Icc j j := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have ey := hflat y ⟨hy.1, hy.2.trans htr⟩
        simp [ey]
      · intro hx
        have ex : x = j := le_antisymm hx.2 hx.1
        exact ⟨l, ⟨le_rfl, hlt.le⟩, (hflat l ⟨le_rfl, hlr.le⟩).trans ex.symm⟩
    obtain ⟨ε, hε, hpack⟩ := bad_large f 7 hlt (by linarith)
    have h₁ := ub_loss hal hlt.le (htr.trans hrb) hu hv hm ε hε
    have h₂ := le_cost (bad_bdd hf h hε) (hpack ε le_rfl)
    rw [bad_zero hε] at h₁
    omega
  let J : ℕ → Set ℝ := fun n => (A.F^[n]) '' Icc a b
  have hnext (n : ℕ) : J (n + 1) = A.F '' J n := by
    unfold J
    rw [iterate_succ', image_comp]
  have hnest (n : ℕ) : J (n + 1) ⊆ J n := next_images (lift_mem A) n
  have hz : J 0 = Icc a b := by simp [J]
  have hsub (n : ℕ) : J n ⊆ Icc a b := by
    induction n with
    | zero => rw [hz]
    | succ n ih => exact (hnest n).trans ih
  choose l r hlr hJ using fun n => image_interval (A.cont.iterate n) hab
  change ∀ n, J n = Icc (l n) (r n) at hJ
  have hend (n : ℕ) : a ≤ l n ∧ r n ≤ b :=
    (Icc_subset_Icc_iff (hlr n)).mp (hJ n ▸ hsub n)
  have hpos (n : ℕ) : l n < r n := by
    induction n with
    | zero =>
      have he := (hJ 0).symm.trans hz
      have h₁ := (Icc_subset_Icc_iff hab).mp he.symm.subset
      linarith [h₁.1, h₁.2]
    | succ n ih =>
      by_contra! hle
      have he : l (n + 1) = r (n + 1) := le_antisymm (hlr _) hle
      apply no_flat (hend n).1 (hend n).2 ih (j := l (n + 1))
      intro x hx
      have hx' : A.F x ∈ J (n + 1) := hnext n ▸ mem_image_of_mem A.F ((hJ n).symm ▸ hx)
      have hh := (hJ (n + 1)) ▸ hx'
      exact le_antisymm (he ▸ hh.2) hh.1
  have Jsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ x ∈ J n, ∀ y ∈ J n, dist (q x) (q y) < ε := by
    obtain ⟨N, hN⟩ := long_small h ε hε
    refine ⟨N, fun n hn x hx y hy => ?_⟩
    obtain ⟨x', _, rfl⟩ := hx
    obtain ⟨y', _, rfl⟩ := hy
    have eqn := (show Semiconj q A.F (f 0) from A.follows).iterate_right n
    change dist (q ((A.F^[n]) x')) (q ((A.F^[n]) y')) < ε
    rw [eqn x', eqn y', ← act_replicate]
    exact hN _ (by simpa using hn) _ _
  have Jstrict (n : ℕ) : J (n + 1) ≠ J n := by
    intro he
    have hconst (m : ℕ) : J (n + m) = J n := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.add_succ, hnext, ih, ← hnext, he]
    have hn := (hend n)
    have hp := hpos n
    have hd : 0 < dist (q (l n)) (q (r n)) :=
      dist_pos.mpr fun hq => hp.ne (q_inj (by linarith) (by linarith) hq)
    obtain ⟨N, hN⟩ := Jsmall _ hd
    exact lt_irrefl _ (hN (n + N) (by omega) (l n)
      (by rw [hconst, hJ]; exact left_mem_Icc.mpr (hlr n)) (r n)
      (by rw [hconst, hJ]; exact right_mem_Icc.mpr (hlr n)))
  have haF := (lift_mem A a).1
  have hbF := (lift_mem A b).2
  obtain ⟨p, hp, ep⟩ := intermediate_value_Icc hab (continuous_id.sub A.cont).continuousOn
    (show (0 : ℝ) ∈ Icc (a - A.F a) (b - A.F b) from
      ⟨sub_nonpos.mpr haF, sub_nonneg.mpr hbF⟩)
  have hfix : IsFixedPt A.F p := by
    change p - A.F p = 0 at ep
    change A.F p = p
    linarith
  have hpin (n : ℕ) : p ∈ J n := ⟨p, hp, hfix.iterate n⟩
  let D (x : ℝ) := if q x = q p then 1 else dist (q x) (q p)
  have hD (x : ℝ) : 0 < D x := by
    unfold D
    split_ifs with hh
    · norm_num
    · exact dist_pos.mpr hh
  obtain ⟨n, hn⟩ := Jsmall _ (lt_min (hD u) (hD v))
  have avoid {x : ℝ} (hx : x = u ∨ x = v) (hext : A.F x = a ∨ A.F x = b) :
      x ∉ Ioo (l n) (r n) := by
    intro hx'
    have hxn : x ∈ J n := (hJ n).symm ▸ (show x ∈ Icc (l n) (r n) from
      ⟨hx'.1.le, hx'.2.le⟩)
    have hd := hn n le_rfl x hxn p (hpin n)
    have hm : min (D u) (D v) ≤ D x := by
      rcases hx with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hq : q x = q p := by
      by_contra hq
      have hh := hd.trans_le hm
      simp only [D, if_neg hq, lt_self_iff_false] at hh
    have hxp := hsub n hxn
    have e : x = p := q_inj (by linarith [hxp.2, hp.1]) (by linarith [hp.2, hxp.1]) hq
    have he : A.F x = x := by rw [e]; exact hfix
    have hh := hend n
    rcases hext with e' | e' <;> linarith [hh.1, hh.2, hx'.1, hx'.2]
  have hext : (A.F u = a ∨ A.F u = b) ∧ (A.F v = a ∨ A.F v = b) := by
    rcases le_total (A.F u) (A.F v) with hh | hh
    · exact ⟨Or.inl (by simpa [min_eq_left hh] using hmin),
        Or.inr (by simpa [max_eq_right hh] using hmax)⟩
    · exact ⟨Or.inr (by simpa [max_eq_left hh] using hmax),
        Or.inl (by simpa [min_eq_right hh] using hmin)⟩
  have himage : A.F '' Icc (l n) (r n) = Icc (l (n + 1)) (r (n + 1)) := by
    rw [← hJ n, ← hnext, hJ]
  have hle : l n ≤ l (n + 1) ∧ r (n + 1) ≤ r n :=
    (Icc_subset_Icc_iff (hlr _)).mp (by simpa only [hJ] using hnest n)
  have hstrict : l n < l (n + 1) ∨ r (n + 1) < r n := by
    by_contra! hn'
    apply Jstrict n
    rw [hJ, hJ, le_antisymm hle.1 hn'.1, le_antisymm hle.2 hn'.2]
  have hbound := ub_loss (hend n).1 (hlr n) (hend n).2 (avoid (Or.inl rfl) hext.1)
    (avoid (Or.inr rfl) hext.2) himage
  rcases hstrict with hl | hr
  · obtain ⟨ε, hε, hp'⟩ := bad_large f 7 hl (by linarith [(hend n).1, (hend (n + 1)).2, hlr (n + 1)])
    have H := bad_bdd hf h hε
    have h₁ := le_cost H (hp' ε le_rfl)
    have h₂ := (cost_bounds H hle.1 (hlr (n + 1))).1
    have h₃ := cost_mono H (le_refl (l n)) hle.2
    have h₄ := hbound ε hε
    omega
  · obtain ⟨ε, hε, hp'⟩ := bad_large f 7 hr (by linarith [(hend n).2, (hend (n + 1)).1, hlr (n + 1)])
    have H := bad_bdd hf h hε
    have h₁ := le_cost H (hp' ε le_rfl)
    have h₂ := (cost_bounds H (hlr (n + 1)) hle.2).1
    have h₃ := cost_mono H hle.1 (le_refl (r n))
    have h₄ := hbound ε hε
    omega

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488999.main) := by
  rintro ⟨f, hf, hc, h⟩
  exact OMA_Helpers.impossible f hf hc h
