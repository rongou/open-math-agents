import OMAStatements.S_mo_472744
import Mathlib

namespace OMA.Aux472744
open OMA.S_mo_472744

abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

section Bary
variable {X : Type} [TopologicalSpace X] (C : ConvexOperations X)

noncomputable def W2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : Weights 2 :=
  ⟨![s, 1 - s], ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_two]⟩⟩

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min t 1)
lemma clamp_nonneg (t : ℝ) : 0 ≤ clamp t := le_max_left _ _
lemma clamp_le_one (t : ℝ) : clamp t ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma clamp_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp t = t := by
  unfold clamp; rw [min_eq_left h1, max_eq_right h0]
lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- binary combination, weight `t` on `x` -/
noncomputable def m (t : ℝ) (x y : X) : X :=
  C.combine 2 (W2 (clamp t) (clamp_nonneg t) (clamp_le_one t)) ![x, y]

noncomputable def W3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    Weights 3 :=
  ⟨![a, b, c], ⟨fun i => by fin_cases i <;> simpa, by simp [Fin.sum_univ_three, h]⟩⟩

/-- ternary combination -/
noncomputable def c3 (a b c : ℝ) (x y z : X) : X :=
  if h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 then
    C.combine 3 (W3 a b c h.1 h.2.1 h.2.2.1 h.2.2.2) ![x, y, z]
  else x

lemma m_eq (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x y : X) :
    m C t x y = C.combine 2 (W2 t h0 h1) ![x, y] := by
  unfold m; congr 1; apply Subtype.ext; simp [W2, clamp_of h0 h1]

lemma m_one (x y : X) : m C 1 x y = x := by
  rw [m_eq C 1 zero_le_one le_rfl]; exact C.endpoint _ _ (by simp [W2])

lemma m_idem (t : ℝ) (x : X) : m C t x x = x := by
  have := C.idempotent (W2 (clamp t) (clamp_nonneg t) (clamp_le_one t)) x
  unfold m; convert this using 2; funext i; fin_cases i <;> rfl

lemma m_comm (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (x y : X) :
    m C t x y = m C (1 - t) y x := by
  rw [m_eq C t h0 h1, m_eq C (1 - t) (by linarith) (by linarith)]
  have := C.permute 2 (Equiv.swap 0 1) (W2 t h0 h1) (W2 (1 - t) (by linarith) (by linarith)) ![x, y]
    (fun i => by fin_cases i <;> simp [W2])
  rw [← this]; congr 1; funext i; fin_cases i <;> rfl

lemma m_zero (x y : X) : m C 0 x y = y := by
  rw [m_comm C 0 le_rfl zero_le_one]; simpa using m_one C y x

lemma c3_eq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (x y z : X) :
    c3 C a b c x y z = C.combine 3 (W3 a b c ha hb hc h) ![x, y, z] := by
  unfold c3; rw [dif_pos ⟨ha, hb, hc, h⟩]

/-- flatten -/
lemma flat2 (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x y z : X) :
    m C s (m C t x y) z = c3 C (t * s) ((1 - t) * s) (1 - s) x y z := by
  rw [m_eq C s hs0 hs1, m_eq C t ht0 ht1,
    c3_eq C _ _ _ (mul_nonneg ht0 hs0) (mul_nonneg (by linarith) hs0) (by linarith) (by ring)]
  rw [C.flatten 2 (W2 s hs0 hs1) (W2 t ht0 ht1) (W3 (t * s) ((1 - t) * s) (1 - s) (mul_nonneg ht0 hs0)
    (mul_nonneg (by linarith) hs0) (by linarith) (by ring)) ![x, y] z
    (fun i => by fin_cases i <;> simp [W2, W3] <;> ring) (by simp [W2, W3])]
  congr 1; funext i; fin_cases i <;> rfl

lemma c3_swap12 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (x y z : X) :
    c3 C a b c x y z = c3 C a c b x z y := by
  rw [c3_eq C a b c ha hb hc h, c3_eq C a c b ha hc hb (by linarith)]
  have := C.permute 3 (Equiv.swap 1 2) (W3 a b c ha hb hc h) (W3 a c b ha hc hb (by linarith)) ![x, y, z]
    (fun i => by fin_cases i <;> rfl)
  rw [← this]; congr 1; funext i; fin_cases i <;> rfl

lemma c3_cyc (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (x y z : X) :
    c3 C a b c x y z = c3 C c a b z x y := by
  rw [c3_eq C a b c ha hb hc h, c3_eq C c a b hc ha hb (by linarith)]
  have h2 := C.permute 3 (finRotate 3) (W3 c a b hc ha hb (by linarith)) (W3 a b c ha hb hc h) ![z, x, y]
    (fun i => by fin_cases i <;> rfl)
  rw [← h2]; congr 1; funext i; fin_cases i <;> rfl

lemma flat2rev (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1)
    (hab : 0 < a + b) (x y z : X) :
    c3 C a b c x y z = m C (a + b) (m C (a / (a + b)) x y) z := by
  rw [flat2 C _ _ (div_nonneg ha hab.le) ((div_le_one hab).2 (by linarith)) hab.le (by linarith)]
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : (1 - a / (a + b)) * (a + b) = b := by field_simp; ring
  rw [e1, e2]; congr 1; linarith

lemma c3_ab0 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (x y z : X) :
    c3 C a b 0 x y z = m C a x y := by
  have := flat2 C a 1 ha (by linarith) zero_le_one le_rfl x y z
  rw [m_one] at this; rw [this]; congr 1 <;> ring_nf; linarith

lemma c3_a0c (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c = 1) (x y z : X) :
    c3 C a 0 c x y z = m C a x z := by
  rw [c3_swap12 C a 0 c ha le_rfl hc (by linarith), c3_ab0 C a c ha hc h]

lemma c3_dup (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) (x y : X) :
    c3 C a b c x y y = m C a x y := by
  rcases eq_or_lt_of_le hc with hc0 | hcp
  · subst hc0; exact c3_ab0 C a b ha hb (by linarith) x y y
  rw [c3_cyc C a b c ha hb hc h, c3_cyc C c a b hc ha hb (by linarith),
    flat2rev C b c a hb hc ha (by linarith) (by linarith), m_idem,
    m_comm C (b + c) (by linarith) (by linarith)]
  congr 1; linarith

lemma dup (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : X) :
    m C s (m C t x y) y = m C (s * t) x y := by
  rw [flat2 C t s ht0 ht1 hs0 hs1, c3_dup C _ _ _ (mul_nonneg ht0 hs0)
    (mul_nonneg (by linarith) hs0) (by linarith) (by ring), mul_comm]

lemma continuous_W2c : Continuous (fun t : ℝ => W2 (clamp t) (clamp_nonneg t) (clamp_le_one t)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [W2] using continuous_clamp
  · simp only [W2]; exact continuous_const.sub continuous_clamp

lemma continuous_m : Continuous (fun q : ℝ × X × X => m C q.1 q.2.1 q.2.2) := by
  have h := C.continuous_combine 2 le_rfl
  have : Continuous (fun q : ℝ × X × X =>
      ((W2 (clamp q.1) (clamp_nonneg _) (clamp_le_one _)), (![q.2.1, q.2.2] : Fin 2 → X))) := by
    refine (continuous_W2c.comp continuous_fst).prodMk ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using continuous_snd.fst
    · simpa using continuous_snd.snd
  exact h.comp this

lemma continuous_m_t (x y : X) : Continuous (fun t : ℝ => m C t x y) :=
  (continuous_m C).comp (continuous_id.prodMk (continuous_const (y := (x, y))))

lemma sub1 (u v w r : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y z : X) :
    c3 C u v w (m C r x y) y z = c3 C (u * r) (u * (1 - r) + v) w x y z := by
  have huv : 0 < u + v := by linarith
  have hq0 : 0 ≤ u / (u + v) := by positivity
  have hq1 : u / (u + v) ≤ 1 := (div_le_one huv).2 (by linarith)
  rw [flat2rev C u v w hu.le hv hw h huv, dup C _ _ hq0 hq1 hr0 hr1,
    flat2 C _ _ (mul_nonneg hq0 hr0) (by nlinarith) huv.le (by linarith)]
  have e1 : u / (u + v) * r * (u + v) = u * r := by field_simp
  have e2 : (1 - u / (u + v) * r) * (u + v) = u * (1 - r) + v := by field_simp; ring
  rw [e1, e2]; congr 1; linarith

lemma sub2 (u v w r : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h : u + v + w = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x y z : X) :
    c3 C u v w (m C r x z) y z = c3 C (u * r) v (u * (1 - r) + w) x y z := by
  rw [c3_swap12 C u v w hu.le hv hw h, sub1 C u w v r hu hw hv (by linarith) hr0 hr1,
    c3_swap12 C (u * r) (u * (1 - r) + w) v (by positivity) (by nlinarith) hv (by linarith)]

lemma shift (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (x y z : X) (hr : m C r x y = m C r x z)
    (α β : ℝ) (hα : 0 < α) (hαr : α ≤ r) (hβ : α * (1 - r) / r ≤ β) (hαβ : α + β ≤ 1) :
    c3 C α β (1 - α - β) x y z =
      c3 C α (β - α * (1 - r) / r) (1 - α - β + α * (1 - r) / r) x y z := by
  have hu : 0 < α / r := by positivity
  have hv : 0 ≤ β - α * (1 - r) / r := by linarith
  have hw : 0 ≤ 1 - α - β := by linarith
  have hs : α / r + (β - α * (1 - r) / r) + (1 - α - β) = 1 := by field_simp; ring
  have h1 := sub1 C (α / r) _ _ r hu hv hw hs hr0.le hr1.le x y z
  have h2 := sub2 C (α / r) _ _ r hu hv hw hs hr0.le hr1.le x y z
  rw [hr] at h1
  have e1 : α / r * r = α := by field_simp
  have e2 : α / r * (1 - r) + (β - α * (1 - r) / r) = β := by field_simp; ring
  have e3 : α / r * (1 - r) + (1 - α - β) = 1 - α - β + α * (1 - r) / r := by field_simp; ring
  rw [e1, e2] at h1; rw [e1, e3] at h2
  rw [← h1, h2]

lemma shift_iter (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (x y z : X) (hr : m C r x y = m C r x z)
    (α : ℝ) (hα : 0 < α) (hαr : α ≤ r) (k : ℕ) (hk : α + k * (α * (1 - r) / r) ≤ 1) :
    c3 C α (k * (α * (1 - r) / r)) (1 - α - k * (α * (1 - r) / r)) x y z =
      c3 C α 0 (1 - α) x y z := by
  have hδ : 0 ≤ α * (1 - r) / r := by
    apply div_nonneg _ hr0.le; nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    rw [shift C r hr0 hr1 x y z hr α _ hα hαr (by nlinarith) (by linarith)]
    have : (k + 1 : ℝ) * (α * (1 - r) / r) - α * (1 - r) / r = k * (α * (1 - r) / r) := by ring
    rw [this, ← ih (by nlinarith)]; congr 1; ring

lemma cancel [T2Space X] (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (x y z : X)
    (h : m C s x y = m C s x z) : y = z := by
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · subst h0; rwa [m_zero, m_zero] at h
  set r := s
  have key : ∀ k : ℕ, 1 ≤ k → m C (r / (r + k * (1 - r))) x y = m C (r / (r + k * (1 - r))) x z := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : 0 < r + k * (1 - r) := by nlinarith
    set α := r / (r + k * (1 - r)) with hαdef
    have hα : 0 < α := by positivity
    have hαr : α ≤ r := by
      have h1 : 1 ≤ r + k * (1 - r) := by nlinarith
      rw [hαdef, div_le_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
    have hsum : α + k * (α * (1 - r) / r) = 1 := by
      rw [hαdef]; field_simp
    have := shift_iter C r hpos hs1 x y z h α hα hαr k hsum.le
    have e : 1 - α - k * (α * (1 - r) / r) = 0 := by linarith
    rw [e, c3_ab0 C α _ hα.le (by nlinarith [hsum]) (by linarith),
      c3_a0c C α (1 - α) hα.le (by linarith) (by ring)] at this
    exact this
  have hlim : Filter.Tendsto (fun k : ℕ => r / (r + (k + 1 : ℕ) * (1 - r))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => r + (k + 1 : ℕ) * (1 - r)) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_add_const_left
      apply Filter.Tendsto.atTop_mul_const (by linarith)
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.const_div_atTop r
  have cy := ((continuous_m_t C x y).tendsto 0).comp hlim
  have cz := ((continuous_m_t C x z).tendsto 0).comp hlim
  simp only [Function.comp_def, m_zero] at cy cz
  have : (fun k : ℕ => m C (r / (r + (k + 1 : ℕ) * (1 - r))) x y) =
      (fun k : ℕ => m C (r / (r + (k + 1 : ℕ) * (1 - r))) x z) :=
    funext fun k => key (k + 1) (by omega)
  rw [this] at cy
  exact tendsto_nhds_unique cy cz

lemma c3_congr {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (x y z : X) :
    c3 C a b c x y z = c3 C a' b' c' x y z := by subst h1 h2 h3; rfl

lemma c3_001 (x y z : X) : c3 C 0 0 1 x y z = z := by
  rw [c3_a0c C 0 1 le_rfl zero_le_one (by ring), m_zero]

lemma cancel' [T2Space X] (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x x' c : X)
    (h : m C s x c = m C s x' c) : x = x' := by
  rw [m_comm C s hs0.le hs1, m_comm C s hs0.le hs1] at h
  exact cancel C (1 - s) (by linarith) (by linarith) c x x' h

lemma qq (w1 w2 c : X) (e1 e2 α β : ℝ) (he1 : 0 < e1) (he1' : e1 ≤ 1) (he2 : 0 < e2) (he2' : e2 ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h1 : 1 - α = (1 - e2) * β) (h2 : 1 - β = (1 - e1) * α) :
    m C α (m C (1 - e1) w1 c) w2 = m C β (m C (1 - e2) w2 c) w1 := by
  rw [flat2 C _ _ (by linarith) (by linarith) hα0 hα1, flat2 C _ _ (by linarith) (by linarith) hβ0 hβ1]
  have a1 : 0 ≤ (1 - (1 - e1)) * α := by nlinarith [mul_nonneg he1.le hα0]
  have a2 : 0 ≤ (1 - e1) * α := by nlinarith [mul_nonneg (sub_nonneg.2 he1') hα0]
  have b1 : 0 ≤ (1 - (1 - e2)) * β := by nlinarith [mul_nonneg he2.le hβ0]
  have b2 : 0 ≤ (1 - e2) * β := by nlinarith [mul_nonneg (sub_nonneg.2 he2') hβ0]
  rw [c3_swap12 C ((1 - e1) * α) ((1 - (1 - e1)) * α) (1 - α) a2 a1 (by linarith) (by ring),
      c3_cyc C ((1 - e2) * β) ((1 - (1 - e2)) * β) (1 - β) b2 b1 (by linarith) (by ring)]
  apply c3_congr <;> linarith

lemma comb_id (t s1 s2 : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1)
    (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (x1 x2 c : X) :
    m C t (m C s1 x1 c) (m C s2 x2 c) =
      c3 C (t * s1) ((1 - t) * s2) (t * (1 - s1) + (1 - t) * (1 - s2)) x1 x2 c := by
  rw [m_comm C t ht0.le ht1, flat2 C s2 (1 - t) hs20 hs21 (by linarith) (by linarith),
    c3_cyc C _ _ _ (by nlinarith) (by nlinarith) (by linarith) (by ring),
    sub2 C _ _ _ s1 (by linarith) (by nlinarith) (by nlinarith) (by ring) hs10 hs11]
  apply c3_congr <;> ring

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- functional graph closed under combinations -/
def GOK (G : Set (X × V)) : Prop :=
  (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (m C t p.1 q.1, t • p.2 + (1 - t) • q.2) ∈ G)

lemma forced_consistent (G : Set (X × V)) (hG : GOK C G) (c : X) (p1 q1 p2 q2 : X × V)
    (hp1 : p1 ∈ G) (hq1 : q1 ∈ G) (hp2 : p2 ∈ G) (hq2 : q2 ∈ G) (e1 e2 : ℝ)
    (he1 : 0 < e1) (he1' : e1 ≤ 1) (he2 : 0 < e2) (he2' : e2 ≤ 1)
    (h1 : q1.1 = m C (1 - e1) p1.1 c) (h2 : q2.1 = m C (1 - e2) p2.1 c) :
    e1⁻¹ • (q1.2 - (1 - e1) • p1.2) = e2⁻¹ • (q2.2 - (1 - e2) • p2.2) := by
  have hden : 0 < e2 + e1 * (1 - e2) := by nlinarith
  set β := e1 / (e2 + e1 * (1 - e2)) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hden]; nlinarith
  set α := 1 - (1 - e2) * β with hα
  have hα1 : α ≤ 1 := by rw [hα]; nlinarith
  have rel1 : 1 - α = (1 - e2) * β := by rw [hα]; ring
  have rel2 : 1 - β = (1 - e1) * α := by
    rw [hα, hβ]; field_simp; ring
  have key : e1 * α = e2 * β := by nlinarith
  have hα0 : 0 < α := by
    have : 0 < e2 * β := by positivity
    by_contra hh; push Not at hh; nlinarith
  have hq := qq C p1.1 p2.1 c e1 e2 α β he1 he1' he2 he2' hα0.le hα1 hβ0.le hβ1 rel1 rel2
  have r1 := hG.2 q1 hq1 p2 hp2 α hα0.le hα1
  have r2 := hG.2 q2 hq2 p1 hp1 β hβ0.le hβ1
  have heq := hG.1 _ r1 _ r2 (by simp only; rw [h1, h2, hq])
  simp only at heq
  rw [rel1, rel2] at heq
  have hAB : α • (q1.2 - (1 - e1) • p1.2) = β • (q2.2 - (1 - e2) • p2.2) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    have e3 : α * (1 - e1) = (1 - e1) * α := by ring
    have e4 : β * (1 - e2) = (1 - e2) * β := by ring
    rw [e3, e4, sub_eq_sub_iff_add_eq_add, add_comm (β • q2.2), heq, add_comm]
  calc e1⁻¹ • (q1.2 - (1 - e1) • p1.2) = (e1 * α)⁻¹ • (α • (q1.2 - (1 - e1) • p1.2)) := by
        rw [smul_smul]; congr 1; field_simp
    _ = (e2 * β)⁻¹ • (β • (q2.2 - (1 - e2) • p2.2)) := by rw [key, hAB]
    _ = e2⁻¹ • (q2.2 - (1 - e2) • p2.2) := by rw [smul_smul]; congr 1; field_simp

lemma ext_wd [T2Space X] (G : Set (X × V)) (hG : GOK C G) (c : X) (v : V)
    (hv : ∀ p ∈ G, ∀ q ∈ G, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → q.1 = m C (1 - ε) p.1 c →
      v = ε⁻¹ • (q.2 - (1 - ε) • p.2))
    (p p' : X × V) (hp : p ∈ G) (hp' : p' ∈ G) (s s' : ℝ) (hs1 : s ≤ 1) (hs0' : 0 ≤ s')
    (hlt : s' < s) (h : m C s p.1 c = m C s' p'.1 c) :
    s • p.2 + (1 - s) • v = s' • p'.2 + (1 - s') • v := by
  have hs : 0 < s := by linarith
  have hq0 : 0 ≤ s' / s := by positivity
  have hq1 : s' / s ≤ 1 := (div_le_one hs).2 hlt.le
  have hz : m C s (m C (s' / s) p'.1 c) c = m C s' p'.1 c := by
    rw [dup C s (s' / s) hs.le hs1 hq0 hq1]; congr 1; field_simp
  have hx : p.1 = m C (1 - (1 - s' / s)) p'.1 c := by
    rw [sub_sub_cancel]; exact (cancel' C s hs hs1 _ _ c (hz.trans h.symm)).symm
  have hε : 0 < 1 - s' / s := by linarith [(div_lt_one hs).2 hlt]
  have hv' := hv p' hp' p hp (1 - s' / s) hε (by linarith) hx
  have hev : (1 - s' / s) • v = p.2 - (1 - (1 - s' / s)) • p'.2 := by
    rw [hv', smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have key : (s - s') • v = s • p.2 - s' • p'.2 := by
    have e1 : s - s' = s * (1 - s' / s) := by field_simp
    have e2 : s * (1 - (1 - s' / s)) = s' := by field_simp; ring
    rw [e1, mul_smul, hev, smul_sub, smul_smul, e2]
  have : s • p.2 + (1 - s) • v - (s' • p'.2 + (1 - s') • v) = s • p.2 - s' • p'.2 - (s - s') • v := by
    module
  rw [← sub_eq_zero, this, key, sub_self]

def extG (G : Set (X × V)) (c : X) (v : V) : Set (X × V) :=
  {r | ∃ p ∈ G, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ r = (m C s p.1 c, s • p.2 + (1 - s) • v)}

lemma sub_extG (G : Set (X × V)) (c : X) (v : V) : G ⊆ extG C G c v := by
  intro p hp; exact ⟨p, hp, 1, zero_le_one, le_rfl, by simp [m_one]⟩

lemma extG_GOK [T2Space X] (G : Set (X × V)) (hG : GOK C G) (c : X) (v : V)
    (hv : ∀ p ∈ G, ∀ q ∈ G, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → q.1 = m C (1 - ε) p.1 c →
      v = ε⁻¹ • (q.2 - (1 - ε) • p.2)) : GOK C (extG C G c v) := by
  constructor
  · rintro _ ⟨p1, hp1, s1, h10, h11, rfl⟩ _ ⟨p2, hp2, s2, h20, h21, rfl⟩ h
    simp only at h ⊢
    rcases lt_trichotomy s1 s2 with hl | he | hg
    · exact (ext_wd C G hG c v hv p2 p1 hp2 hp1 s2 s1 h21 h10 hl h.symm).symm
    · subst he
      rcases eq_or_lt_of_le h10 with h0 | hpos
      · subst h0; simp
      · rw [hG.1 p1 hp1 p2 hp2 (cancel' C s1 hpos h11 _ _ c h)]
    · exact ext_wd C G hG c v hv p1 p2 hp1 hp2 s1 s2 h11 h20 hg h
  · rintro _ ⟨p1, hp1, s1, h10, h11, rfl⟩ _ ⟨p2, hp2, s2, h20, h21, rfl⟩ t ht0 ht1
    simp only
    rcases eq_or_lt_of_le ht0 with h0 | htp
    · subst h0
      refine ⟨p2, hp2, s2, h20, h21, ?_⟩
      rw [m_zero]; simp
    rw [comb_id C t s1 s2 htp ht1 h10 h11 h20 h21]
    set σ := t * s1 + (1 - t) * s2 with hσ
    have hσ0 : 0 ≤ σ := by positivity
    rcases eq_or_lt_of_le hσ0 with hz | hσp
    · have a1 : t * s1 = 0 := by nlinarith [mul_nonneg ht0 h10, mul_nonneg (sub_nonneg.2 ht1) h20]
      have a2 : (1 - t) * s2 = 0 := by nlinarith [mul_nonneg ht0 h10, mul_nonneg (sub_nonneg.2 ht1) h20]
      have hs1 : s1 = 0 := by
        rcases mul_eq_zero.1 a1 with h | h
        · linarith
        · exact h
      refine ⟨p1, hp1, 0, le_rfl, zero_le_one, ?_⟩
      rw [a1, a2]
      have e : t * (1 - s1) + (1 - t) * (1 - s2) = 1 := by nlinarith
      rw [e, c3_001, m_zero, hs1]
      have e2 : (1 - t) * (1 - s2) = 1 - t := by nlinarith
      simp only [Prod.mk.injEq, true_and]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, e2, a2]
      subst hs1
      simp only [mul_zero, zero_smul, sub_zero, mul_one, zero_add, one_smul]
      rw [← add_smul]; simp
    · set κ := t * s1 / σ with hκ
      have hκ0 : 0 ≤ κ := by positivity
      have hκ1 : κ ≤ 1 := by
        rw [hκ, div_le_one hσp]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) h20]
      have hσ1 : σ ≤ 1 := by nlinarith
      refine ⟨(m C κ p1.1 p2.1, κ • p1.2 + (1 - κ) • p2.2), hG.2 p1 hp1 p2 hp2 κ hκ0 hκ1, σ,
        hσ0, hσ1, ?_⟩
      have e1 : σ * κ = t * s1 := by rw [hκ]; field_simp
      have e2 : σ * (1 - κ) = (1 - t) * s2 := by rw [mul_sub, e1, hσ]; ring
      simp only [Prod.mk.injEq]
      constructor
      · have q1 : 0 ≤ t * s1 := by positivity
        have q2 : 0 ≤ (1 - t) * s2 := mul_nonneg (sub_nonneg.2 ht1) h20
        have q3 : 0 ≤ t * (1 - s1) + (1 - t) * (1 - s2) :=
          add_nonneg (mul_nonneg ht0 (sub_nonneg.2 h11)) (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h21))
        have q4 : 0 < t * s1 + (1 - t) * s2 := by rw [← hσ]; exact hσp
        rw [flat2rev C _ _ _ q1 q2 q3 (by ring) q4]
      · rw [smul_add σ, smul_smul σ κ, smul_smul σ (1 - κ), e1, e2, hσ]
        module

theorem separation [T2Space X] (a b : X) (hab : a ≠ b) :
    ∃ g : X → ℝ, (∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      g (m C t x y) = t * g x + (1 - t) * g y) ∧ g a ≠ g b := by
  let G1 : Set (X × ℝ) := {(a, 0)}
  have hG1 : GOK C G1 := by
    constructor
    · rintro p rfl q rfl _; rfl
    · rintro p rfl q rfl t _ _
      simp only [Set.mem_singleton_iff, m_idem, smul_zero, add_zero, G1]
  have hv1 : ∀ p ∈ G1, ∀ q ∈ G1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → q.1 = m C (1 - ε) p.1 b →
      (1 : ℝ) = ε⁻¹ • (q.2 - (1 - ε) • p.2) := by
    rintro p rfl q rfl ε hε hε1 h
    exfalso; apply hab
    simp only at h
    exact cancel C (1 - ε) (by linarith) (by linarith) a a b ((m_idem C _ a).trans h)
  set G0 := extG C G1 b 1 with hG0
  have hab0 : (a, (0 : ℝ)) ∈ G0 := sub_extG C G1 b 1 rfl
  have hbb1 : (b, (1 : ℝ)) ∈ G0 := ⟨(a, 0), rfl, 0, le_rfl, zero_le_one, by simp [m_zero]⟩
  let S : Set (Set (X × ℝ)) := {G | GOK C G ∧ G0 ⊆ G}
  obtain ⟨M, -, hMmax⟩ := zorn_subset_nonempty S (fun c hcS hch hne => by
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro p ⟨s1, hs1, hp⟩ q ⟨s2, hs2, hq⟩ h
      rcases hch.total hs1 hs2 with h12 | h21
      · exact (hcS hs2).1.1 p (h12 hp) q hq h
      · exact (hcS hs1).1.1 p hp q (h21 hq) h
    · rintro p ⟨s1, hs1, hp⟩ q ⟨s2, hs2, hq⟩ t ht0 ht1
      rcases hch.total hs1 hs2 with h12 | h21
      · exact ⟨s2, hs2, (hcS hs2).1.2 p (h12 hp) q hq t ht0 ht1⟩
      · exact ⟨s1, hs1, (hcS hs1).1.2 p hp q (h21 hq) t ht0 ht1⟩
    · obtain ⟨s, hs⟩ := hne
      exact (hcS hs).2.trans (Set.subset_sUnion_of_mem hs)) G0 ⟨extG_GOK C G1 hG1 b 1 hv1, le_rfl⟩
  have hM := hMmax.prop
  have hdom : ∀ x : X, ∃ u : ℝ, (x, u) ∈ M := by
    intro x0
    by_contra hno
    push Not at hno
    have hv : ∃ v : ℝ, ∀ p ∈ M, ∀ q ∈ M, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → q.1 = m C (1 - ε) p.1 x0 →
        v = ε⁻¹ • (q.2 - (1 - ε) • p.2) := by
      by_cases hdep : ∃ p ∈ M, ∃ q ∈ M, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ q.1 = m C (1 - ε) p.1 x0
      · obtain ⟨p1, hp1, q1, hq1, e1, he1, he1', h1⟩ := hdep
        exact ⟨e1⁻¹ • (q1.2 - (1 - e1) • p1.2), fun p hp q hq ε hε hε' h =>
          forced_consistent C M hM.1 x0 p1 q1 p q hp1 hq1 hp hq e1 ε he1 he1' hε hε' h1 h⟩
      · push Not at hdep
        exact ⟨0, fun p hp q hq ε hε hε' h => absurd h (hdep p hp q hq ε hε hε')⟩
    obtain ⟨v, hv⟩ := hv
    have hM' : extG C M x0 v ∈ S := ⟨extG_GOK C M hM.1 x0 v hv, hM.2.trans (sub_extG C M x0 v)⟩
    have hsub := hMmax.2 hM' (sub_extG C M x0 v)
    have hmem : (x0, v) ∈ extG C M x0 v :=
      ⟨(a, 0), hM.2 hab0, 0, le_rfl, zero_le_one, by simp [m_zero]⟩
    exact hno v (hsub hmem)
  choose g hg using hdom
  refine ⟨g, fun x y t ht0 ht1 => ?_, ?_⟩
  · have h1 := hM.1.2 _ (hg x) _ (hg y) t ht0 ht1
    exact (hM.1.1 _ (hg _) _ h1 rfl).trans (by simp [smul_eq_mul])
  · have ha := hM.1.1 _ (hg a) _ (hM.2 hab0) rfl
    have hb := hM.1.1 _ (hg b) _ (hM.2 hbb1) rfl
    simp only at ha hb
    rw [ha, hb]; norm_num

def AffAll (F : X → V) : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F (m C t x y) = t • F x + (1 - t) • F y

lemma thresh (W : Set X) (hW : IsOpen W) (w0 : X) (hw0 : w0 ∈ W) (c : X) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → m C (1 - ε) w0 c ∈ W := by
  have hc := (continuous_m_t C w0 c).continuousAt (x := 1)
  have : (fun t : ℝ => m C t w0 c) ⁻¹' W ∈ nhds (1 : ℝ) :=
    hc.preimage_mem_nhds (by rw [m_one]; exact hW.mem_nhds hw0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun ε hε hε0 => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have : ε ≤ δ / 2 := hε0.trans (min_le_left _ _)
  rw [show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε]; linarith

lemma mix_left (ε t : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w c d : X) :
    m C (1 - ε) w (m C t c d) = m C t (m C (1 - ε) w c) (m C (1 - ε) w d) := by
  rw [m_comm C (1 - ε) (by linarith) (by linarith), m_comm C (1 - ε) (by linarith) (by linarith) w c,
    m_comm C (1 - ε) (by linarith) (by linarith) w d, sub_sub_cancel]
  rcases eq_or_lt_of_le ht0 with h0 | htp
  · subst h0; simp [m_zero]
  rw [comb_id C t ε ε htp ht1 hε0.le hε1 hε0.le hε1, flat2 C t ε ht0 ht1 hε0.le hε1]
  apply c3_congr <;> ring

theorem extend [T2Space X] (W : Set X) (hWo : IsOpen W)
    (hWc : ∀ x ∈ W, ∀ y ∈ W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → m C t x y ∈ W) (hWne : W.Nonempty)
    (f : X → V) (hf : ∀ x ∈ W, ∀ y ∈ W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (m C t x y) = t • f x + (1 - t) • f y) :
    ∃ F : X → V, AffAll C F ∧ ∀ x ∈ W, F x = f x := by
  obtain ⟨w0, hw0⟩ := hWne
  let G : Set (X × V) := {r | r.1 ∈ W ∧ r.2 = f r.1}
  have hG : GOK C G := by
    constructor
    · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ h; rw [hp, hq, h]
    · rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ t ht0 ht1
      exact ⟨hWc _ hp1 _ hq1 t ht0 ht1, by simp only; rw [hf _ hp1 _ hq1 t ht0 ht1, hp2, hq2]⟩
  choose ε0 hε0 hε01 hε0W using thresh C W hWo w0 hw0
  let F : X → V := fun c => (ε0 c)⁻¹ • (f (m C (1 - ε0 c) w0 c) - (1 - ε0 c) • f w0)
  have hF : ∀ c ε, 0 < ε → ε ≤ 1 → m C (1 - ε) w0 c ∈ W →
      F c = ε⁻¹ • (f (m C (1 - ε) w0 c) - (1 - ε) • f w0) := by
    intro c ε hε hε1 hp
    exact forced_consistent C G hG c (w0, f w0) (_, f (m C (1 - ε0 c) w0 c)) (w0, f w0)
      (_, f (m C (1 - ε) w0 c)) ⟨hw0, rfl⟩ ⟨hε0W c _ (hε0 c) le_rfl, rfl⟩ ⟨hw0, rfl⟩ ⟨hp, rfl⟩
      (ε0 c) ε (hε0 c) (hε01 c) hε hε1 rfl rfl
  refine ⟨F, fun c d t ht0 ht1 => ?_, fun x hx => ?_⟩
  · set ε := min (ε0 c) (min (ε0 d) (ε0 (m C t c d))) with hε
    have hεp : 0 < ε := lt_min (hε0 c) (lt_min (hε0 d) (hε0 _))
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (hε01 c)
    have pc := hε0W c ε hεp (min_le_left _ _)
    have pd := hε0W d ε hεp ((min_le_right _ _).trans (min_le_left _ _))
    have pe := hε0W (m C t c d) ε hεp ((min_le_right _ _).trans (min_le_right _ _))
    rw [hF c ε hεp hε1 pc, hF d ε hεp hε1 pd, hF _ ε hεp hε1 pe, mix_left C ε t hεp hε1 ht0 ht1,
      hf _ pc _ pd t ht0 ht1]
    module
  · have hp := hε0W x (ε0 x) (hε0 x) le_rfl
    have := hf w0 hw0 x hx (1 - ε0 x) (by linarith [hε01 x]) (by linarith [hε0 x])
    simp only [F]; rw [this, sub_sub_cancel]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hε0 x).ne', one_smul]

theorem affine_unique [T2Space X] (W : Set X) (hWo : IsOpen W) (hWne : W.Nonempty)
    (F1 F2 : X → V) (h1 : AffAll C F1) (h2 : AffAll C F2) (h : ∀ x ∈ W, F1 x = F2 x) : F1 = F2 := by
  obtain ⟨w0, hw0⟩ := hWne
  funext c
  obtain ⟨ε, hε, hε1, hW⟩ := thresh C W hWo w0 hw0 c
  have e := h _ (hW ε hε le_rfl)
  rw [h1 _ _ _ (by linarith) (by linarith), h2 _ _ _ (by linarith) (by linarith), h w0 hw0,
    sub_sub_cancel] at e
  have := add_left_cancel e
  have := congrArg (fun v => ε⁻¹ • v) this
  simpa [smul_smul, inv_mul_cancel₀ hε.ne'] using this

theorem affine_inj [T2Space X] (W : Set X) (hWo : IsOpen W) (hWne : W.Nonempty)
    (F : X → V) (hF : AffAll C F) (hinj : Set.InjOn F W) : Function.Injective F := by
  obtain ⟨w0, hw0⟩ := hWne
  intro c d hcd
  obtain ⟨ε1, hε1, hε11, hW1⟩ := thresh C W hWo w0 hw0 c
  obtain ⟨ε2, hε2, hε21, hW2⟩ := thresh C W hWo w0 hw0 d
  set ε := min ε1 ε2
  have hεp : 0 < ε := lt_min hε1 hε2
  have pc := hW1 ε hεp (min_le_left _ _)
  have pd := hW2 ε hεp (min_le_right _ _)
  have hε1' : ε ≤ 1 := (min_le_left _ _).trans hε11
  have e : m C (1 - ε) w0 c = m C (1 - ε) w0 d := by
    apply hinj pc pd
    rw [hF _ _ _ (by linarith) (by linarith), hF _ _ _ (by linarith) (by linarith), hcd]
  rw [m_comm C (1 - ε) (by linarith) (by linarith), m_comm C (1 - ε) (by linarith) (by linarith) w0 d,
    sub_sub_cancel] at e
  exact cancel' C ε hεp hε1' c d w0 e

end Bary

open Filter Topology TopologicalSpace

structure LC where
  cover : Set (Set S2)
  ops : ∀ U : cover, ConvexOperations (↥U.val)
  hopen : ∀ U : cover, IsOpen U.val
  hcov : ∀ x : S2, ∃ U : cover, x ∈ U.val
  compat : ∀ (U V : cover) (n : ℕ) (w : Weights n) (p : Fin n → S2)
      (hU : ∀ i, p i ∈ U.val) (hV : ∀ i, p i ∈ V.val),
        (ops U |>.combine n w (fun i => ⟨p i, hU i⟩)).val =
          (ops V |>.combine n w (fun i => ⟨p i, hV i⟩)).val

namespace LC
variable (L : LC) (V : Type) [AddCommGroup V] [Module ℝ V]

lemma compat2 (U U' : L.cover) (t : ℝ) (a b : S2) (ha : a ∈ U.val) (hb : b ∈ U.val)
    (ha' : a ∈ U'.val) (hb' : b ∈ U'.val) :
    (m (L.ops U) t ⟨a, ha⟩ ⟨b, hb⟩).val = (m (L.ops U') t ⟨a, ha'⟩ ⟨b, hb'⟩).val := by
  have := L.compat U U' 2 (W2 (clamp t) (clamp_nonneg t) (clamp_le_one t)) ![a, b]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
  unfold m
  convert this using 3 <;> (funext i; fin_cases i <;> rfl)

def IA (U : L.cover) (F : S2 → V) : Prop :=
  AffAll (L.ops U) (fun x : ↥U.val => F x.val) ∧ Set.InjOn F U.val

def Good (x : S2) (φ : Germ (𝓝 x) V) : Prop :=
  ∃ U : L.cover, x ∈ U.val ∧ ∃ F : S2 → V, L.IA V U F ∧ φ = (F : Germ (𝓝 x) V)

def Et := {e : Σ x : S2, Germ (𝓝 x) V // L.Good V e.1 e.2}

variable {V}
def proj (e : L.Et V) : S2 := e.1.1

def NS (O : Set S2) (F : S2 → V) : Set (L.Et V) := {e | e.1.1 ∈ O ∧ e.1.2 = (F : Germ (𝓝 e.1.1) V)}

variable (V) in
def Bset : Set (Set (L.Et V)) := {s | ∃ O F, IsOpen O ∧ s = L.NS O F}

instance : TopologicalSpace (L.Et V) := generateFrom (L.Bset V)

lemma germ_eq_near {x : S2} {F G : S2 → V} (h : (F : Germ (𝓝 x) V) = G) :
    ∃ Q, IsOpen Q ∧ x ∈ Q ∧ Set.EqOn F G Q := by
  rw [Germ.coe_eq] at h
  obtain ⟨Q, hQ, hQo, hxQ⟩ := eventually_nhds_iff.1 h
  exact ⟨Q, hQo, hxQ, hQ⟩

lemma germ_eq_of_eqOn {y : S2} {F G : S2 → V} {Q : Set S2} (hQ : IsOpen Q) (hy : y ∈ Q)
    (h : Set.EqOn F G Q) : (F : Germ (𝓝 y) V) = G :=
  Germ.coe_eq.2 (eventually_of_mem (hQ.mem_nhds hy) h)

lemma isBasis : IsTopologicalBasis (L.Bset V) where
  exists_subset_inter := by
    rintro _ ⟨O1, F1, hO1, rfl⟩ _ ⟨O2, F2, hO2, rfl⟩ e ⟨⟨h1, g1⟩, ⟨h2, g2⟩⟩
    obtain ⟨Q, hQ, hxQ, hEq⟩ := germ_eq_near (g1.symm.trans g2)
    refine ⟨L.NS (O1 ∩ O2 ∩ Q) F1, ⟨_, F1, (hO1.inter hO2).inter hQ, rfl⟩, ⟨⟨⟨h1, h2⟩, hxQ⟩, g1⟩, ?_⟩
    rintro e' ⟨⟨⟨h1', h2'⟩, hQ'⟩, g'⟩
    exact ⟨⟨h1', g'⟩, ⟨h2', g'.trans (germ_eq_of_eqOn hQ hQ' hEq)⟩⟩
  sUnion_eq := by
    ext e; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    obtain ⟨U, hx, F, hF, hφ⟩ := e.2
    exact ⟨L.NS Set.univ F, ⟨_, F, isOpen_univ, rfl⟩, trivial, hφ⟩
  eq_generateFrom := rfl

lemma isOpen_NS (O : Set S2) (hO : IsOpen O) (F : S2 → V) : IsOpen (L.NS O F) :=
  isOpen_generateFrom_of_mem ⟨O, F, hO, rfl⟩

variable (V) in
def Sheet (U : L.cover) := {F : ↥U.val → V // AffAll (L.ops U) F ∧ Function.Injective F}

open Classical in
noncomputable def ext {U : L.cover} (i : L.Sheet V U) : S2 → V := fun y => if h : y ∈ U.val then i.1 ⟨y, h⟩ else 0

lemma ext_IA {U : L.cover} (i : L.Sheet V U) : L.IA V U (L.ext i) := by
  constructor
  · intro x y t ht0 ht1
    simp only [ext, dif_pos (Subtype.prop _)]
    exact i.2.1 x y t ht0 ht1
  · intro a ha b hb hab
    simp only [ext, dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (i.2.2 hab)

def mkE (y : S2) (F : S2 → V) (h : L.Good V y (F : Germ (𝓝 y) V)) : L.Et V := ⟨⟨y, F⟩, h⟩

lemma exh (U : L.cover) (e : L.Et V) (he : e.1.1 ∈ U.val) :
    ∃ i : L.Sheet V U, e ∈ L.NS U.val (L.ext i) := by
  obtain ⟨U', hyU', F', ⟨hA, hI⟩, hφ⟩ := e.2
  set y := e.1.1
  let W : Set ↥U.val := {z | z.val ∈ U'.val}
  have hWo : IsOpen W := (L.hopen U').preimage continuous_subtype_val
  have hWc : ∀ x ∈ W, ∀ z ∈ W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → m (L.ops U) t x z ∈ W := by
    intro x hx z hz t _ _
    show (m (L.ops U) t x z).val ∈ U'.val
    rw [L.compat2 U U' t x.val z.val x.2 z.2 hx hz]; exact Subtype.prop _
  let f : ↥U.val → V := fun z => F' z.val
  have hf : ∀ x ∈ W, ∀ z ∈ W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (m (L.ops U) t x z) = t • f x + (1 - t) • f z := by
    intro x hx z hz t ht0 ht1
    simp only [f]
    rw [L.compat2 U U' t x.val z.val x.2 z.2 hx hz]
    exact hA ⟨x.val, hx⟩ ⟨z.val, hz⟩ t ht0 ht1
  obtain ⟨F, hFA, hFW⟩ := extend (L.ops U) W hWo hWc ⟨⟨y, he⟩, hyU'⟩ f hf
  have hFi : Function.Injective F := by
    apply affine_inj (L.ops U) W hWo ⟨⟨y, he⟩, hyU'⟩ F hFA
    intro a ha b hb hab
    rw [hFW a ha, hFW b hb] at hab
    exact Subtype.ext (hI ha hb hab)
  refine ⟨⟨F, hFA, hFi⟩, he, ?_⟩
  rw [hφ]
  apply germ_eq_of_eqOn ((L.hopen U).inter (L.hopen U')) ⟨he, hyU'⟩
  intro z ⟨hz, hz'⟩
  simp only [ext, dif_pos hz]
  exact (hFW ⟨z, hz⟩ hz').symm

lemma NS_inj {U : L.cover} (F : S2 → V) : Set.InjOn L.proj (L.NS U.val F) := by
  rintro ⟨⟨x1, φ1⟩, h1⟩ ⟨-, g1⟩ ⟨⟨x2, φ2⟩, h2⟩ ⟨-, g2⟩ hp
  simp only [proj] at hp g1 g2
  subst hp; subst g1; subst g2; rfl

lemma NS_open_iff {U : L.cover} (i : L.Sheet V U) {W : Set S2} (hW : W ⊆ U.val) :
    IsOpen W ↔ IsOpen (L.proj ⁻¹' W ∩ L.NS U.val (L.ext i)) := by
  have hset : L.proj ⁻¹' W ∩ L.NS U.val (L.ext i) = L.NS W (L.ext i) := by
    ext e; simp only [Set.mem_inter_iff, Set.mem_preimage, proj, NS, Set.mem_setOf_eq]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hW h1, h3⟩⟩
  rw [hset]
  refine ⟨fun h => L.isOpen_NS W h _, fun h => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyU := hW hy
  let e := L.mkE y (L.ext i) ⟨U, hyU, _, L.ext_IA i, rfl⟩
  have he : e ∈ L.NS W (L.ext i) := ⟨hy, rfl⟩
  obtain ⟨b, ⟨O, G, hO, rfl⟩, ⟨hyO, hg⟩, hbS⟩ := (L.isBasis (V := V)).mem_nhds_iff.1 (h.mem_nhds he)
  obtain ⟨Q, hQ, hyQ, hEq⟩ := germ_eq_near hg
  have hmem : O ∩ Q ∩ U.val ∈ 𝓝 y := ((hO.inter hQ).inter (L.hopen U)).mem_nhds ⟨⟨hyO, hyQ⟩, hyU⟩
  refine Filter.mem_of_superset hmem ?_
  rintro z ⟨⟨hzO, hzQ⟩, hzU⟩
  have : L.mkE z (L.ext i) ⟨U, hzU, _, L.ext_IA i, rfl⟩ ∈ L.NS O G :=
    ⟨hzO, germ_eq_of_eqOn hQ hzQ hEq⟩
  exact (hbS this).1

theorem isCovering : IsCoveringMap (L.proj (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := L.hcov x
  letI : TopologicalSpace (L.Sheet V U) := ⊥
  haveI : DiscreteTopology (L.Sheet V U) := ⟨rfl⟩
  rcases isEmpty_or_nonempty (L.Sheet V U) with hι | hι
  · have hpre : L.proj (V := V) ⁻¹' U.val = ∅ := by
      ext e; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro he; obtain ⟨i, -⟩ := L.exh U e he; exact hι.false i
    exact (IsEvenlyCovered.of_preimage_eq_empty (L.Sheet V U) ((L.hopen U).mem_nhds hxU)
      hpre).to_isEvenlyCovered_preimage
  · obtain ⟨i0⟩ := hι
    haveI : Nonempty (L.Sheet V U) := ⟨i0⟩
    haveI : Nonempty (S2 → L.Et V) := ⟨fun _ => L.mkE x (L.ext i0) ⟨U, hxU, _, L.ext_IA i0, rfl⟩⟩
    have oi : ∀ i : L.Sheet V U, ∀ {W : Set S2}, W ⊆ U.val →
        (IsOpen W ↔ IsOpen (L.proj ⁻¹' W ∩ L.NS U.val (L.ext i))) := fun i W hW => L.NS_open_iff i hW
    have inj : ∀ i : L.Sheet V U, (L.NS U.val (L.ext i)).InjOn L.proj := fun i => L.NS_inj _
    have surj : ∀ i : L.Sheet V U, (L.NS U.val (L.ext i)).SurjOn L.proj U.val := fun i y hy =>
      ⟨L.mkE y (L.ext i) ⟨U, hy, _, L.ext_IA i, rfl⟩, ⟨hy, rfl⟩, rfl⟩
    have disj : Pairwise (fun i j : L.Sheet V U =>
        Disjoint (L.NS U.val (L.ext i)) (L.NS U.val (L.ext j))) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro e ⟨he, gi⟩ ⟨-, gj⟩
      apply hij
      obtain ⟨Q, hQ, hyQ, hEq⟩ := germ_eq_near (gi.symm.trans gj)
      apply Subtype.ext
      apply affine_unique (L.ops U) {z : ↥U.val | z.val ∈ Q} (hQ.preimage continuous_subtype_val)
        ⟨⟨_, he⟩, hyQ⟩ _ _ i.2.1 j.2.1
      intro z hz
      have := hEq hz
      simp only [ext, dif_pos z.2] at this
      exact this
    have exh : L.proj ⁻¹' U.val ⊆ ⋃ i : L.Sheet V U, L.NS U.val (L.ext i) := fun e he =>
      Set.mem_iUnion.2 (L.exh U e he)
    let t := IsOpen.trivializationDiscrete (f := L.proj) (fun i : L.Sheet V U => L.NS U.val (L.ext i))
      U.val (L.hopen U) oi inj surj disj exh
    exact (IsEvenlyCovered.of_trivialization (t := t) (by simpa [t] using hxU)).to_isEvenlyCovered_preimage

end LC

section Line
variable {X : Type} [TopologicalSpace X] [T2Space X] (C : ConvexOperations X)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma line_core (G : X → V) (hA : AffAll C G) (hI : Function.Injective G) (p0 d : V) (hd : d ≠ 0)
    (c x : X) (xs : ℕ → X) (hx : Tendsto xs atTop (𝓝 x)) (μc : ℝ) (μ : ℕ → ℝ)
    (hc : G c = p0 + μc • d) (hμ : ∀ n, G (xs n) = p0 + μ n • d) (r : ℝ) (hr : 0 < r)
    (hge : ∀ n, μc + r ≤ μ n) :
    ∃ μs : ℝ, G x = p0 + μs • d ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 μs) := by
  set t : ℕ → ℝ := fun n => 1 - r / (μ n - μc) with ht
  have hpos : ∀ n, 0 < μ n - μc := fun n => by linarith [hge n]
  have ht0 : ∀ n, 0 ≤ t n := fun n => by
    simp only [ht]; rw [sub_nonneg, div_le_one (hpos n)]; linarith [hge n]
  have ht1 : ∀ n, t n < 1 := fun n => by
    simp only [ht]; have := div_pos hr (hpos n); linarith
  have hz : ∀ n, G (m C (t n) c (xs n)) = p0 + (μc + r) • d := by
    intro n
    rw [hA _ _ _ (ht0 n) (ht1 n).le, hc, hμ n]
    have hne := (hpos n).ne'
    have e : t n * μc + (1 - t n) * μ n = μc + r := by
      simp only [ht]; field_simp; ring
    rw [← e]; module
  have hconst : ∀ n, m C (t n) c (xs n) = m C (t 0) c (xs 0) := fun n =>
    hI ((hz n).trans (hz 0).symm)
  obtain ⟨ts, hts, φ, hφ, hφt⟩ := isCompact_Icc.tendsto_subseq
    (fun n => (⟨ht0 n, (ht1 n).le⟩ : t n ∈ Set.Icc (0:ℝ) 1))
  have hlim : Tendsto (fun n => m C (t (φ n)) c (xs (φ n))) atTop (𝓝 (m C ts c x)) := by
    have h2 : Tendsto (fun n => (t (φ n), c, xs (φ n))) atTop (𝓝 (ts, c, x)) :=
      hφt.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hx.comp hφ.tendsto_atTop))
    exact ((continuous_m C).tendsto _).comp h2
  have hzx : m C (t 0) c (xs 0) = m C ts c x := by
    have : (fun n => m C (t (φ n)) c (xs (φ n))) = fun _ => m C (t 0) c (xs 0) :=
      funext fun n => hconst _
    rw [this] at hlim; exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hts1 : ts < 1 := by
    rcases lt_or_eq_of_le hts.2 with h | h
    · exact h
    exfalso; rw [h, m_one] at hzx
    have h3 := hz 0; rw [hzx, hc] at h3
    have h4 := smul_left_injective ℝ hd (add_left_cancel h3)
    linarith
  have hne : (1 - ts) ≠ 0 := by linarith
  refine ⟨μc + r / (1 - ts), ?_, φ, hφ, ?_⟩
  · have h5 := hA c x ts hts.1 hts.2
    rw [← hzx, hz 0, hc] at h5
    apply smul_right_injective V hne
    show (1 - ts) • G x = (1 - ts) • (p0 + (μc + r / (1 - ts)) • d)
    have e : (1 - ts) * (μc + r / (1 - ts)) = (1 - ts) * μc + r := by field_simp
    rw [smul_add, smul_smul, e]
    linear_combination (norm := module) (-1 : ℝ) • h5
  · have e : μ ∘ φ = fun n => μc + r / (1 - t (φ n)) := by
      funext n
      have := (hpos (φ n)).ne'
      simp only [Function.comp, ht, sub_sub_cancel]
      field_simp; ring
    rw [e]
    exact tendsto_const_nhds.add (tendsto_const_nhds.div (tendsto_const_nhds.sub hφt) hne)

lemma line_core2 (G : X → V) (hA : AffAll C G) (hI : Function.Injective G) (p0 d : V) (hd : d ≠ 0)
    (c x : X) (xs : ℕ → X) (hx : Tendsto xs atTop (𝓝 x)) (μc : ℝ) (μ : ℕ → ℝ)
    (hc : G c = p0 + μc • d) (hμ : ∀ n, G (xs n) = p0 + μ n • d) (r : ℝ) (hr : 0 < r)
    (hfar : ∀ n, r ≤ |μ n - μc|) :
    ∃ μs : ℝ, G x = p0 + μs • d ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 μs) := by
  by_cases hfreq : ∃ᶠ n in atTop, μc + r ≤ μ n
  · obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨μs, h1, φ, hφ, h2⟩ := line_core C G hA hI p0 d hd c x (xs ∘ ψ)
      (hx.comp hψ.tendsto_atTop) μc (μ ∘ ψ) hc (fun n => hμ _) r hr hψP
    exact ⟨μs, h1, ψ ∘ φ, hψ.comp hφ, h2⟩
  · rw [not_frequently] at hfreq
    have hfreq2 : ∃ᶠ n in atTop, -μc + r ≤ -μ n := by
      refine (hfreq.mono fun n hn => ?_).frequently
      have := hfar n
      rcases le_abs'.1 this with h | h <;> linarith
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hfreq2
    obtain ⟨μs, h1, φ, hφ, h2⟩ := line_core C G hA hI p0 (-d) (neg_ne_zero.2 hd) c x (xs ∘ ψ)
      (hx.comp hψ.tendsto_atTop) (-μc) (fun n => -μ (ψ n)) (by rw [hc, neg_smul_neg])
      (fun n => by simp only [Function.comp, neg_smul_neg]; exact hμ _) r hr hψP
    refine ⟨-μs, by rw [h1, smul_neg, neg_smul], ψ ∘ φ, hψ.comp hφ, ?_⟩
    have := h2.neg
    convert this using 1
    funext n; simp [Function.comp]

lemma line_cc (G : X → V) (hA : AffAll C G) (hI : Function.Injective G) (p0 d : V) (hd : d ≠ 0)
    (x : X) (xs : ℕ → X) (hx : Tendsto xs atTop (𝓝 x)) (μ : ℕ → ℝ)
    (hμ : ∀ n, G (xs n) = p0 + μ n • d) :
    ∃ μs : ℝ, G x = p0 + μs • d ∧ Tendsto μ atTop (𝓝 μs) := by
  have hex : ∃ μs : ℝ, G x = p0 + μs • d := by
    by_cases h1 : ∃ r > 0, ∃ᶠ n in atTop, r ≤ |μ n - μ 0|
    · obtain ⟨r, hr, hfr⟩ := h1
      obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hfr
      obtain ⟨μs, h, -⟩ := line_core2 C G hA hI p0 d hd (xs 0) x (xs ∘ ψ)
        (hx.comp hψ.tendsto_atTop) (μ 0) (μ ∘ ψ) (hμ 0) (fun n => hμ _) r hr hψP
      exact ⟨μs, h⟩
    · push Not at h1
      have hT : Tendsto μ atTop (𝓝 (μ 0)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        exact (h1 ε hε).mono fun n hn => by rw [Real.dist_eq]; exact hn
      by_cases h2 : ∃ k, μ k ≠ μ 0
      · obtain ⟨k, hk⟩ := h2
        have hr : 0 < |μ k - μ 0| / 2 := by
          have := abs_pos.2 (sub_ne_zero.2 hk); linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 hT) _ hr)
        obtain ⟨μs, h, -⟩ := line_core2 C G hA hI p0 d hd (xs k) x (fun n => xs (n + N))
          ((tendsto_add_atTop_iff_nat N).2 hx) (μ k) (fun n => μ (n + N)) (hμ k)
          (fun n => hμ _) _ hr (fun n => by
            have := hN (n + N) (by omega)
            rw [Real.dist_eq] at this
            have h3 := abs_sub_abs_le_abs_sub (μ k - μ 0) (μ (n + N) - μ 0)
            rw [abs_sub_comm (μ (n+N)) (μ k)]
            have e : μ k - μ 0 - (μ (n + N) - μ 0) = μ k - μ (n + N) := by ring
            rw [e] at h3; linarith)
        exact ⟨μs, h⟩
      · push Not at h2
        have hc : ∀ n, xs n = xs 0 := fun n => hI (by rw [hμ, hμ, h2 n])
        have : x = xs 0 := by
          have : xs = fun _ => xs 0 := funext hc
          rw [this] at hx; exact tendsto_nhds_unique hx tendsto_const_nhds
        exact ⟨μ 0, by rw [this, hμ]⟩
  obtain ⟨μs, hμs⟩ := hex
  refine ⟨μs, hμs, ?_⟩
  by_contra hnt
  rw [Metric.tendsto_nhds] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hfr⟩ := hnt
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨μs', h1, φ, hφ, h2⟩ := line_core2 C G hA hI p0 d hd x x (xs ∘ ψ)
    (hx.comp hψ.tendsto_atTop) μs (μ ∘ ψ) hμs (fun n => hμ _) ε hε
    (fun n => by have := hψP n; rw [Real.dist_eq] at this; exact this)
  have he : μs' = μs := smul_left_injective ℝ hd (add_left_cancel (h1.symm.trans hμs))
  have hlim : Tendsto (fun n => |(μ ∘ ψ ∘ φ) n - μs|) atTop (𝓝 |μs' - μs|) :=
    (h2.sub tendsto_const_nhds).abs
  have := ge_of_tendsto' hlim (fun n => by
    have := hψP (φ n); rw [Real.dist_eq] at this; exact this)
  rw [he, sub_self, abs_zero] at this; linarith

end Line

open scoped unitInterval

lemma lift_unique' {F : I → ℂ} {L1 L2 : I → ℂ} (h1 : Continuous L1) (h2 : Continuous L2)
    (e1 : ∀ u, Complex.exp (L1 u) = F u) (e2 : ∀ u, Complex.exp (L2 u) = F u) (h0 : L1 0 = L2 0) :
    L1 = L2 := by
  have := Complex.isCoveringMap_exp.eq_of_comp_eq h1 h2 ?_ 0 h0
  · exact this
  · funext u; simp [e1, e2]

noncomputable def eθ (θ : I) : ℂ := Complex.exp (((2 * Real.pi * (θ : ℝ) : ℝ) : ℂ) * Complex.I)

lemma eθ_cont : Continuous eθ := by unfold eθ; fun_prop

lemma eθ_norm (θ : I) : ‖eθ θ‖ = 1 := by unfold eθ; exact Complex.norm_exp_ofReal_mul_I _

lemma eθ_zero : eθ 0 = 1 := by simp [eθ]
lemma eθ_one : eθ 1 = 1 := by
  simp only [eθ, Set.Icc.coe_one, mul_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem wind_contra (G : I × I → ℂ) (hG : Continuous G) (hne : ∀ x, G x ≠ 0)
    (hper : ∀ s, G (s, 0) = G (s, 1)) (h0 : ∀ θ, G (0, θ) = G (0, 0))
    (r : ℝ) (h1 : ∀ θ : I, G (1, θ) = (r : ℂ) * eθ θ) : False := by
  have cov := Complex.isCoveringMap_exp
  set p : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, z.exp_ne_zero⟩ with hp
  let H : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨G (y.2, y.1), hne _⟩,
      Continuous.subtype_mk (hG.comp (continuous_snd.prodMk continuous_fst)) _⟩
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun s => H (0, s), by fun_prop⟩
  have hγ : γ 0 = p (Complex.log (G (0, 0))) := by
    apply Subtype.ext; simp [γ, H, p, Complex.exp_log (hne (0, 0))]
  let f0 := cov.liftPath γ _ hγ
  have H0 : ∀ s, H (0, s) = p (f0 s) := fun s =>
    (congr_fun (cov.liftPath_lifts γ _ hγ) s).symm
  let L := cov.liftHomotopy H f0 H0
  have hL : ∀ y, Complex.exp (L y) = G (y.2, y.1) := fun y => by
    have := congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f0 H0) y)
    exact this
  have Lc : Continuous L := L.continuous
  have W0 : L (1, 0) = L (0, 0) := by
    have := lift_unique' (F := fun u => G (0, u)) (L1 := fun u => L (u, 0))
      (L2 := fun _ => L (0, 0))
      (Lc.comp (continuous_id.prodMk continuous_const)) continuous_const
      (fun u => hL (u, 0)) (fun u => by rw [hL]; exact (h0 u).symm) rfl
    exact congr_fun this 1
  have W1 : L (1, 1) = L (0, 1) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    have := lift_unique' (F := fun u => G (1, u)) (L1 := fun u => L (u, 1))
      (L2 := fun u => L (0, 1) + ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I)
      (Lc.comp (continuous_id.prodMk continuous_const)) (by fun_prop)
      (fun u => hL (u, 1)) ?_ (by simp)
    · have h := congr_fun this 1; simpa using h
    · intro u
      rw [Complex.exp_add, hL]
      simp only
      rw [h1 u, h1 0, eθ_zero]
      simp [eθ]
  have hexpW : ∀ s, Complex.exp (L (1, s) - L (0, s)) = 1 := by
    intro s; rw [Complex.exp_sub, hL, hL]; simp only
    rw [← hper s, div_self (hne _)]
  let h : I → ℝ := fun s => (L (1, s) - L (0, s)).im / (2 * Real.pi)
  have hc : Continuous h := by
    have : Continuous fun s : I => L (1, s) - L (0, s) :=
      (Lc.comp (continuous_const.prodMk continuous_id)).sub
        (Lc.comp (continuous_const.prodMk continuous_id))
    exact (Complex.continuous_im.comp this).div_const _
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh0 : h 0 = 0 := by simp only [h, W0]; simp
  have hh1 : h 1 = 1 := by
    simp only [h, W1]; simp
  obtain ⟨s, hs⟩ : (1 / 2 : ℝ) ∈ Set.range h := by
    apply intermediate_value_univ 0 1 hc
    rw [hh0, hh1]; constructor <;> norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexpW s)
  simp only [h, hn] at hs
  have : (n : ℝ) = 1 / 2 := by
    rw [← hs]; simp
  have h2 : (2 * n : ℝ) = 1 := by rw [this]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem planar_near_id (r : ℝ) (hr : 0 < r) (g : ℂ → ℂ) (hg : ContinuousOn g (Metric.closedBall 0 r))
    (hclose : ∀ w ∈ Metric.closedBall (0:ℂ) r, ‖g w - w‖ < r) :
    ∃ w ∈ Metric.closedBall (0:ℂ) r, g w = 0 := by
  by_contra hcon
  push Not at hcon
  let wpt : I × I → ℂ := fun x => ((min (2 * (x.1 : ℝ)) 1 * r : ℝ) : ℂ) * eθ x.2
  let u : I → ℝ := fun s => min 1 (2 - 2 * (s : ℝ))
  let G : I × I → ℂ := fun x =>
    ((1 - u x.1 : ℝ) : ℂ) * ((r : ℂ) * eθ x.2) + ((u x.1 : ℝ) : ℂ) * g (wpt x)
  have wc : Continuous wpt := by
    have := eθ_cont
    simp only [wpt]; fun_prop
  have wmem : ∀ x, wpt x ∈ Metric.closedBall (0:ℂ) r := by
    intro x
    have h0 : 0 ≤ (x.1 : ℝ) := x.1.2.1
    have hm0 : 0 ≤ min (2 * (x.1 : ℝ)) 1 := le_min (by linarith) zero_le_one
    have : min (2 * (x.1 : ℝ)) 1 ≤ 1 := min_le_right _ _
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [wpt]
    rw [norm_mul, eθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hm0 hr.le)]
    nlinarith
  have gc : Continuous fun x => g (wpt x) := hg.comp_continuous wc wmem
  have uc : Continuous u := by simp only [u]; fun_prop
  have Gc : Continuous G := by
    have e2 : Continuous fun x : I × I => eθ x.2 := eθ_cont.comp continuous_snd
    have u1 : Continuous fun x : I × I => u x.1 := uc.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub u1)).mul
      (continuous_const.mul e2)).add ((Complex.continuous_ofReal.comp u1).mul gc)
  have Gne : ∀ x, G x ≠ 0 := by
    intro x hx
    have hs0 : 0 ≤ (x.1 : ℝ) := x.1.2.1
    have hs1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
    by_cases hlt : 2 * (x.1 : ℝ) < 1
    · have hu : u x.1 = 1 := by simp only [u]; rw [min_eq_left]; linarith
      simp only [G, hu] at hx
      simp at hx
      exact hcon _ (wmem x) hx
    · have hw : wpt x = (r : ℂ) * eθ x.2 := by
        simp only [wpt]; rw [min_eq_right (by linarith)]; simp
      set w := (r : ℂ) * eθ x.2 with hwdef
      have hwn : ‖w‖ = r := by
        simp [hwdef, eθ_norm, abs_of_pos hr]
      have hu0 : 0 ≤ u x.1 := by simp only [u]; apply le_min <;> linarith
      have hu1 : u x.1 ≤ 1 := min_le_left _ _
      have key : G x = w + ((u x.1 : ℝ) : ℂ) * (g w - w) := by
        simp only [G, hw]; rw [hwdef]; push_cast; ring
      rw [key] at hx
      have hcl := hclose w (by rw [← hw]; exact wmem x)
      have : ‖w‖ = ‖((u x.1 : ℝ) : ℂ) * (g w - w)‖ := by
        have h3 := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hx)
        simp only [norm_neg] at h3; exact h3
      rw [hwn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0] at this
      have : u x.1 * ‖g w - w‖ ≤ ‖g w - w‖ := by
        have := norm_nonneg (g w - w); nlinarith
      linarith
  apply wind_contra G Gc Gne _ _ r _
  · intro s; simp only [G, wpt, eθ_zero, eθ_one]
  · intro θ; simp [G, wpt, u]
  · intro θ; simp [G, wpt, u]

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma exists_frame (P : E3) (hP : ‖P‖ = 1) :
    ∃ e1 e2 : E3, inner ℝ e1 e1 = 1 ∧ inner ℝ e2 e2 = 1 ∧ inner ℝ e1 e2 = 0 ∧
      inner ℝ e1 P = 0 ∧ inner ℝ e2 P = 0 ∧
      ∀ z, z = inner ℝ e1 z • e1 + inner ℝ e2 z • e2 + inner ℝ P z • P := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hP0 : P ≠ 0 := by intro h; simp [h] at hP
  set K := (ℝ ∙ P)ᗮ
  have hK : Module.finrank ℝ K = 2 := Submodule.finrank_orthogonal_span_singleton hP0
  let b : OrthonormalBasis (Fin 2) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  have hmem : ∀ i, inner ℝ P (b i : E3) = 0 := fun i =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (b i).2
  have hmem' : ∀ i, inner ℝ (b i : E3) P = 0 := fun i => by rw [real_inner_comm]; exact hmem i
  have hon := b.orthonormal
  have hn : ∀ i, inner ℝ (b i : E3) (b i) = 1 := by
    intro i; rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, hon.1 i]; norm_num
  have h01 : inner ℝ (b 0 : E3) (b 1) = 0 := by
    rw [← Submodule.coe_inner]; exact hon.2 (by decide)
  refine ⟨b 0, b 1, hn 0, hn 1, h01, hmem' 0, hmem' 1, ?_⟩
  intro z
  have hq : z - inner ℝ P z • P ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hP]; ring
  have hs := b.sum_repr ⟨_, hq⟩
  have hs' := congrArg (Subtype.val) hs
  simp only [Submodule.coe_sum, Submodule.coe_smul, Fin.sum_univ_two,
    OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, inner_sub_right, inner_smul_right,
    hmem', mul_zero, sub_zero] at hs'
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at hs'
  rw [hs']; abel



lemma est_real (re im t a1 a2 c δ ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2)
    (hs : re ^ 2 + im ^ 2 ≤ (ρ / 2) ^ 2) (tlow : 1 - (re ^ 2 + im ^ 2) ≤ t)
    (hb : δ ^ 2 = (a1 - t * re) ^ 2 + (a2 - t * im) ^ 2 + (c - t) ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ < ρ / 4) :
    13 / 16 < c ∧ (a1 - re * c) ^ 2 + (a2 - im * c) ^ 2 < ((ρ / 2) * c) ^ 2 := by
  have hs' : re ^ 2 + im ^ 2 ≤ 1 / 16 := by nlinarith
  have hγ : (c - t) ^ 2 ≤ δ ^ 2 := by
    have := sq_nonneg (a1 - t * re); have := sq_nonneg (a2 - t * im); linarith
  have hc : 13 / 16 < c := by
    have h1 : |c - t| ≤ δ := by rw [← abs_of_nonneg hδ0]; exact sq_le_sq.1 hγ
    have := (abs_le.1 h1).1
    linarith
  refine ⟨hc, ?_⟩
  have e1' : a1 - re * c = (a1 - t * re) - re * (c - t) := by ring
  have e2' : a2 - im * c = (a2 - t * im) - im * (c - t) := by ring
  have hA : (a1 - t * re) ^ 2 + (a2 - t * im) ^ 2 ≤ δ ^ 2 := by
    have := sq_nonneg (c - t); linarith
  have hB : (re ^ 2 + im ^ 2) * (c - t) ^ 2 ≤ (1/16) * δ ^ 2 :=
    mul_le_mul hs' hγ (sq_nonneg _) (by norm_num)
  have hbound : (a1 - re * c) ^ 2 + (a2 - im * c) ^ 2 ≤ 2 * δ ^ 2 + 2 * (1/16) * δ ^ 2 := by
    rw [e1', e2']
    nlinarith [sq_nonneg ((a1 - t * re) + re * (c - t)), sq_nonneg ((a2 - t * im) + im * (c - t))]
  have h3 : δ ^ 2 < (ρ / 4) ^ 2 := by nlinarith
  have hc2 : (13/16) ^ 2 < c ^ 2 := by nlinarith
  have h4 : (ρ / 2) ^ 2 * (13/16) ^ 2 ≤ (ρ / 2) ^ 2 * c ^ 2 :=
    mul_le_mul_of_nonneg_left hc2.le (sq_nonneg _)
  nlinarith

theorem sphere_near_id (p : S2) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (f : S2 → S2)
    (hf : ContinuousOn f (Metric.closedBall p ρ))
    (hclose : ∀ z ∈ Metric.closedBall p ρ, dist (f z) z < ρ / 4) :
    ∃ z ∈ Metric.closedBall p ρ, f z = p := by
  set P : E3 := (p : E3) with hPdef
  have hP : ‖P‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  obtain ⟨e1, e2, h11, h22, h12, h1P, h2P, hdec⟩ := exists_frame P hP
  have hPP : inner ℝ P P = 1 := by rw [real_inner_self_eq_norm_sq, hP]; norm_num
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact h12
  have hP1 : inner ℝ P e1 = 0 := by rw [real_inner_comm]; exact h1P
  have hP2 : inner ℝ P e2 = 0 := by rw [real_inner_comm]; exact h2P
  have nsq : ∀ z : E3, ‖z‖ ^ 2 = (inner ℝ e1 z) ^ 2 + (inner ℝ e2 z) ^ 2 + (inner ℝ P z) ^ 2 := by
    intro z
    have h := congrArg (fun y => inner ℝ z y) (hdec z)
    simp only [inner_add_right, inner_smul_right] at h
    rw [← real_inner_self_eq_norm_sq, h, real_inner_comm z e1, real_inner_comm z e2,
      real_inner_comm z P]
    ring
  -- the chart
  let v : ℂ → E3 := fun w => w.re • e1 + w.im • e2 + P
  have v1 : ∀ w, inner ℝ e1 (v w) = w.re := by
    intro w; simp only [v, inner_add_right, inner_smul_right, h11, h12, h1P]; ring
  have v2 : ∀ w, inner ℝ e2 (v w) = w.im := by
    intro w; simp only [v, inner_add_right, inner_smul_right, h21, h22, h2P]; ring
  have vP : ∀ w, inner ℝ P (v w) = 1 := by
    intro w; simp only [v, inner_add_right, inner_smul_right, hP1, hP2, hPP]; ring
  have vn : ∀ w, ‖v w‖ ^ 2 = ‖w‖ ^ 2 + 1 := by
    intro w; rw [nsq, v1, v2, vP, Complex.sq_norm, Complex.normSq_apply]; ring
  have vne : ∀ w, ‖v w‖ ≠ 0 := by
    intro w h; have := vn w; rw [h] at this; nlinarith [sq_nonneg ‖w‖]
  have vc : Continuous v := by
    simp only [v]; fun_prop
  let Φ : ℂ → S2 := fun w => ⟨‖v w‖⁻¹ • v w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (vne w)]⟩
  have Φc : Continuous Φ := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp vc).inv₀ vne).smul vc
  have Φ1 : ∀ w, inner ℝ e1 (Φ w : E3) = ‖v w‖⁻¹ * w.re := by
    intro w; simp only [Φ, inner_smul_right, v1]
  have Φ2 : ∀ w, inner ℝ e2 (Φ w : E3) = ‖v w‖⁻¹ * w.im := by
    intro w; simp only [Φ, inner_smul_right, v2]
  have ΦP : ∀ w, inner ℝ P (Φ w : E3) = ‖v w‖⁻¹ := by
    intro w; simp only [Φ, inner_smul_right, vP, mul_one]
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  -- basic facts on the disc
  have tbounds : ∀ w ∈ Metric.closedBall (0:ℂ) r,
      ‖w‖ ^ 2 ≤ r ^ 2 ∧ 0 < ‖v w‖⁻¹ ∧ 1 - ‖w‖ ^ 2 ≤ ‖v w‖⁻¹ ∧ ‖v w‖⁻¹ ≤ 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
    set t := ‖v w‖⁻¹ with ht
    have tpos : 0 < t := inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (vne w)))
    have hvt : ‖v w‖ * t = 1 := mul_inv_cancel₀ (vne w)
    have key : t ^ 2 * (‖w‖ ^ 2 + 1) = 1 := by
      rw [← vn w]; nlinarith [hvt]
    have t1 : t ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    refine ⟨hw2, tpos, ?_, t1⟩
    have t2 : t ^ 2 ≤ t := by nlinarith
    have t3 : t ^ 2 ≤ 1 := by nlinarith
    have t4 : 1 - ‖w‖ ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg ‖w‖]
    linarith
  have Φmem : ∀ w ∈ Metric.closedBall (0:ℂ) r, Φ w ∈ Metric.closedBall p ρ := by
    intro w hw
    obtain ⟨hw2, tpos, tlow, t1⟩ := tbounds w hw
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    have h := nsq ((Φ w : E3) - P)
    simp only [inner_sub_right, Φ1, Φ2, ΦP, h1P, h2P, hPP] at h
    set t := ‖v w‖⁻¹
    have key : t ^ 2 * (‖w‖ ^ 2 + 1) = 1 := by
      have hvt : ‖v w‖ * t = 1 := mul_inv_cancel₀ (vne w)
      rw [← vn w]; nlinarith [hvt]
    have hre : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hd : ‖(Φ w : E3) - P‖ ^ 2 = 2 - 2 * t := by
      rw [h]; linear_combination t ^ 2 * hre + key
    have hr2 : r ^ 2 = ρ ^ 2 / 4 := by rw [hr]; ring
    have h2 : ‖(Φ w : E3) - P‖ ^ 2 ≤ ρ ^ 2 := by
      rw [hd]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2
  -- the planar map
  let Ψ : E3 → ℂ := fun z =>
    (((inner ℝ e1 z : ℝ) : ℂ) + ((inner ℝ e2 z : ℝ) : ℂ) * Complex.I) / ((inner ℝ P z : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w => Ψ (f (Φ w) : E3)
  have est : ∀ w ∈ Metric.closedBall (0:ℂ) r,
      13 / 16 < inner ℝ P (f (Φ w) : E3) ∧ ‖g w - w‖ < r := by
    intro w hw
    obtain ⟨hw2, tpos, tlow, t1⟩ := tbounds w hw
    have hδ := hclose (Φ w) (Φmem w hw)
    rw [Subtype.dist_eq, dist_eq_norm] at hδ
    have hb : ‖(f (Φ w) : E3) - (Φ w : E3)‖ ^ 2 =
        (inner ℝ e1 (f (Φ w) : E3) - ‖v w‖⁻¹ * w.re) ^ 2 +
        (inner ℝ e2 (f (Φ w) : E3) - ‖v w‖⁻¹ * w.im) ^ 2 +
        (inner ℝ P (f (Φ w) : E3) - ‖v w‖⁻¹) ^ 2 := by
      rw [nsq, inner_sub_right, inner_sub_right, inner_sub_right, Φ1, Φ2, ΦP]
    have hre : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hre] at hw2 tlow
    obtain ⟨hc, hlt⟩ := est_real w.re w.im ‖v w‖⁻¹ _ _ _ _ ρ hρ hρ1 hw2 tlow hb (norm_nonneg _) hδ
    refine ⟨hc, ?_⟩
    have hcne : ((inner ℝ P (f (Φ w) : E3) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : inner ℝ P (f (Φ w) : E3) ≠ 0)
    have hX : g w - w = (((inner ℝ e1 (f (Φ w) : E3) - w.re * inner ℝ P (f (Φ w) : E3) : ℝ) : ℂ) +
        ((inner ℝ e2 (f (Φ w) : E3) - w.im * inner ℝ P (f (Φ w) : E3) : ℝ) : ℂ) * Complex.I) /
        ((inner ℝ P (f (Φ w) : E3) : ℝ) : ℂ) := by
      simp only [g, Ψ]
      rw [eq_div_iff hcne, sub_mul, div_mul_cancel₀ _ hcne]
      apply Complex.ext <;> simp <;> ring
    rw [hX, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      div_lt_iff₀ (by linarith)]
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos hr0 (by linarith)).le
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_one, mul_zero, sub_zero, zero_add, add_zero]
    rw [hr]
    linarith [hlt]
  have gc : ContinuousOn g (Metric.closedBall 0 r) := by
    have hF : ContinuousOn (fun w => (f (Φ w) : E3)) (Metric.closedBall 0 r) :=
      continuous_subtype_val.comp_continuousOn (hf.comp Φc.continuousOn (fun w hw => Φmem w hw))
    have h1 : ContinuousOn (fun w => inner ℝ e1 (f (Φ w) : E3)) (Metric.closedBall 0 r) :=
      (continuous_const.inner continuous_id).comp_continuousOn hF
    have h2 : ContinuousOn (fun w => inner ℝ e2 (f (Φ w) : E3)) (Metric.closedBall 0 r) :=
      (continuous_const.inner continuous_id).comp_continuousOn hF
    have h3 : ContinuousOn (fun w => inner ℝ P (f (Φ w) : E3)) (Metric.closedBall 0 r) :=
      (continuous_const.inner continuous_id).comp_continuousOn hF
    apply ContinuousOn.div
    · exact (Complex.continuous_ofReal.comp_continuousOn h1).add
        ((Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)
    · exact Complex.continuous_ofReal.comp_continuousOn h3
    · intro w hw
      have := (est w hw).1
      exact_mod_cast (by linarith : inner ℝ P (f (Φ w) : E3) ≠ 0)
  obtain ⟨w, hw, hg0⟩ := planar_near_id r hr0 g gc (fun w hw => (est w hw).2)
  refine ⟨Φ w, Φmem w hw, ?_⟩
  have hc := (est w hw).1
  have hqn : ‖(f (Φ w) : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 (f (Φ w)).2
  set q : E3 := (f (Φ w) : E3) with hq
  have hcne : ((inner ℝ P q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : inner ℝ P q ≠ 0)
  simp only [g, Ψ] at hg0
  rw [div_eq_zero_iff] at hg0
  rcases hg0 with h | h
  · have ha1 : inner ℝ e1 q = 0 := by
      have := congrArg Complex.re h; simpa using this
    have ha2 : inner ℝ e2 q = 0 := by
      have := congrArg Complex.im h; simpa using this
    have hqd := hdec q
    rw [ha1, ha2, zero_smul, zero_smul, zero_add, zero_add] at hqd
    have hc1 : inner ℝ P q = 1 := by
      have h' := hqn
      rw [hqd, norm_smul, hP, mul_one, Real.norm_eq_abs] at h'
      rw [abs_of_pos (by linarith)] at h'
      exact h'
    apply Subtype.ext
    change q = P
    rw [hqd, hc1, one_smul]
  · exact absurd h hcne


namespace LC
variable (L : LC) {V : Type} [AddCommGroup V] [Module ℝ V]

lemma S2_not_isolated (x : S2) (s : Set S2) (hs : s ∈ 𝓝 x) : ∃ y ∈ s, y ≠ x := by
  by_contra h
  push Not at h
  have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  haveI : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 hconn
  have hopen : IsOpen ({x} : Set S2) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact Filter.mem_of_superset hs (fun y hy => h y hy)
  have hcl : IsClopen ({x} : Set S2) := ⟨isClosed_singleton, hopen⟩
  rcases isClopen_iff.1 hcl with h1 | h1
  · exact Set.singleton_ne_empty x h1
  · have hmem : -x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa using x.2
    have : (⟨-x.val, hmem⟩ : S2) ∈ ({x} : Set S2) := by rw [h1]; trivial
    rw [Set.mem_singleton_iff] at this
    have h2 : -x.val = x.val := congrArg Subtype.val this
    have h3 : x.val = 0 := by
      have : (2 : ℝ) • x.val = 0 := by rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have h4 := x.2
    rw [h3] at h4; simp at h4

lemma IP (U : L.cover) (x : S2) (hx : x ∈ U.val) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2)
    (hball : Metric.closedBall x ρ ⊆ U.val) (y : S2) (hy : y ∈ U.val) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ w : S2, ∃ hw : w ∈ Metric.closedBall x ρ,
      x = (m (L.ops U) t ⟨y, hy⟩ ⟨w, hball hw⟩).val := by
  classical
  let g : ℝ → S2 → S2 := fun t z =>
    if h : z ∈ U.val then (m (L.ops U) t ⟨y, hy⟩ ⟨z, h⟩).val else z
  have hgc : ContinuousOn (fun p : ℝ × S2 => g p.1 p.2) (Set.univ ×ˢ U.val) := by
    rw [continuousOn_iff_continuous_restrict]
    have : (Set.univ ×ˢ U.val).domRestrict (fun p : ℝ × S2 => g p.1 p.2) =
        fun p => (m (L.ops U) p.1.1 ⟨y, hy⟩ ⟨p.1.2, p.2.2⟩).val := by
      funext p; show g p.1.1 p.1.2 = _; simp only [g, dif_pos p.2.2]
    rw [this]
    apply continuous_subtype_val.comp
    exact (continuous_m (L.ops U)).comp
      (f := fun p : ↥(Set.univ ×ˢ U.val) => ((p.1.1 : ℝ), (⟨y, hy⟩ : ↥U.val), (⟨p.1.2, p.2.2⟩ : ↥U.val)))
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_const.prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  have hK : IsCompact (Metric.closedBall x ρ) := Metric.isClosed_closedBall.isCompact
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ Metric.closedBall x ρ, dist (g t z) z < ρ / 4 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hzU := hball hz
    have hca : ContinuousAt (fun p : ℝ × S2 => g p.1 p.2) (0, z) :=
      hgc.continuousAt (prod_mem_nhds Filter.univ_mem ((L.hopen U).mem_nhds hzU))
    have h0 : g 0 z = z := by simp only [g, dif_pos hzU, m_zero]
    have hd : ContinuousAt (fun p : ℝ × S2 => dist (g p.1 p.2) p.2) (0, z) :=
      hca.dist continuousAt_snd
    exact hd.eventually_lt continuousAt_const (by simp only [h0, dist_self]; positivity)
  obtain ⟨t, htc, ht01⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hgt : ContinuousOn (g t) (Metric.closedBall x ρ) :=
    hgc.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨trivial, hball hz⟩)
  obtain ⟨z, hz, hgz⟩ := sphere_near_id x ρ hρ hρ1 (g t) hgt htc
  refine ⟨t, ht01.1, ht01.2, z, hz, ?_⟩
  rw [← hgz]; simp only [g, dif_pos (hball hz)]

theorem no_dev (D : S2 → V)
    (hD : ∀ x : S2, ∃ U : L.cover, x ∈ U.val ∧ ∃ F : S2 → V, L.IA V U F ∧
      ∀ᶠ y in 𝓝 x, D y = F y) : False := by
  classical
  have hloc : ∀ x : S2, ∃ U : L.cover, ∃ F : S2 → V, L.IA V U F ∧ ∃ Q : Set S2, IsOpen Q ∧
      x ∈ Q ∧ Q ⊆ U.val ∧ ∀ y ∈ Q, D y = F y := by
    intro x
    obtain ⟨U, hxU, F, hF, hev⟩ := hD x
    obtain ⟨Q, hQ, hQo, hxQ⟩ := eventually_nhds_iff.1 (hev.and ((L.hopen U).mem_nhds hxU))
    exact ⟨U, F, hF, Q, hQo, hxQ, fun y hy => (hQ y hy).2, fun y hy => (hQ y hy).1⟩
  let a : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Ua, Fa, hFa, Qa, hQao, haQ, hQaU, hDa⟩ := hloc a
  obtain ⟨b, hbQ, hba⟩ := S2_not_isolated a Qa (hQao.mem_nhds haQ)
  set p0 := D a with hp0
  set d := D b - p0 with hd_def
  have hd : d ≠ 0 := by
    rw [hd_def, hDa b hbQ, hp0, hDa a haQ, sub_ne_zero]
    exact fun h => hba (hFa.2 (hQaU hbQ) (hQaU haQ) h)
  let Λ : Set S2 := {x | ∃ μ : ℝ, D x = p0 + μ • d}
  let lam : S2 → ℝ := fun x => if h : ∃ μ : ℝ, D x = p0 + μ • d then h.choose else 0
  have hlam : ∀ x ∈ Λ, D x = p0 + lam x • d := fun x hx => by
    show D x = p0 + (if h : ∃ μ : ℝ, D x = p0 + μ • d then h.choose else 0) • d
    rw [dif_pos (show ∃ μ : ℝ, D x = p0 + μ • d from hx)]; exact hx.choose_spec
  have hlam_unique : ∀ x μ, D x = p0 + μ • d → lam x = μ := fun x μ h =>
    smul_left_injective ℝ hd (add_left_cancel ((hlam x ⟨μ, h⟩).symm.trans h))
  have hseq : ∀ x : S2, ∀ xs : ℕ → S2, Tendsto xs atTop (𝓝 x) → (∀ n, xs n ∈ Λ) →
      x ∈ Λ ∧ Tendsto (lam ∘ xs) atTop (𝓝 (lam x)) := by
    intro x xs hx hxs
    obtain ⟨U, F, hF, Q, hQo, hxQ, hQU, hDQ⟩ := hloc x
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx.eventually (hQo.mem_nhds hxQ))
    let ys : ℕ → ↥U.val := fun n => ⟨xs (n + N), hQU (hN _ (by omega))⟩
    have hys : Tendsto ys atTop (𝓝 ⟨x, hQU hxQ⟩) := by
      rw [tendsto_subtype_rng]; exact (tendsto_add_atTop_iff_nat N).2 hx
    have hGinj : Function.Injective (fun z : ↥U.val => F z.val) := fun z1 z2 h =>
      Subtype.ext (hF.2 z1.2 z2.2 h)
    obtain ⟨μs, h1, h2⟩ := line_cc (L.ops U) (fun z : ↥U.val => F z.val) hF.1 hGinj p0 d hd
      ⟨x, hQU hxQ⟩ ys hys (fun n => lam (xs (n + N)))
      (fun n => by
        show F (xs (n + N)) = _
        rw [← hDQ _ (hN _ (by omega))]; exact hlam _ (hxs _))
    have hxΛ : D x = p0 + μs • d := by rw [hDQ x hxQ]; exact h1
    refine ⟨⟨μs, hxΛ⟩, ?_⟩
    rw [hlam_unique x μs hxΛ]
    exact (tendsto_add_atTop_iff_nat N).1 h2
  have hΛc : IsClosed Λ := IsSeqClosed.isClosed (fun xs x hxs hx => (hseq x xs hx hxs).1)
  have hlamc : ContinuousOn lam Λ := by
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
    intro xs hxs
    rw [tendsto_nhdsWithin_iff] at hxs
    obtain ⟨hxs1, hxs2⟩ := hxs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hxs2
    have := (hseq x (fun n => xs (n + N)) ((tendsto_add_atTop_iff_nat N).2 hxs1)
      (fun n => hN _ (by omega))).2
    exact (tendsto_add_atTop_iff_nat N).1 this
  have hKsub : derivedSet Λ ⊆ Λ := (isClosed_iff_derivedSet_subset Λ).1 hΛc
  have hKc : IsCompact (derivedSet Λ) := (isClosed_derivedSet Λ).isCompact
  have haccum : ∀ (U : L.cover) (F : S2 → V), L.IA V U F → ∀ Q : Set S2, IsOpen Q →
      Q ⊆ U.val → (∀ y ∈ Q, D y = F y) → ∀ v ∈ Q, ∀ u ∈ U.val, ∀ μu μv : ℝ,
      F u = p0 + μu • d → F v = p0 + μv • d → μu ≠ μv → v ∈ derivedSet Λ := by
    intro U F hF Q hQo hQU hDQ v hvQ u huU μu μv hu hv hne
    rw [mem_derivedSet, accPt_iff_nhds]
    intro W hW
    have hvU := hQU hvQ
    have hcont : Tendsto (fun s : ℝ => (m (L.ops U) s ⟨u, huU⟩ ⟨v, hvU⟩).val) (𝓝 0) (𝓝 v) := by
      have := (continuous_subtype_val.comp
        (continuous_m_t (L.ops U) ⟨u, huU⟩ ⟨v, hvU⟩)).tendsto 0
      have h0 : (m (L.ops U) 0 ⟨u, huU⟩ ⟨v, hvU⟩).val = v := by rw [m_zero]
      rw [Function.comp_apply, h0] at this; exact this
    have hev := hcont.eventually (Filter.inter_mem hW (hQo.mem_nhds hvQ))
    obtain ⟨s, hsW, hs01⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    set y := (m (L.ops U) s ⟨u, huU⟩ ⟨v, hvU⟩).val with hy
    have hFy : F y = p0 + (s * μu + (1 - s) * μv) • d := by
      have := hF.1 ⟨u, huU⟩ ⟨v, hvU⟩ s hs01.1.le hs01.2.le
      beta_reduce at this
      rw [hy, this, hu, hv]; module
    refine ⟨y, ⟨hsW.1, ⟨_, (hDQ y hsW.2).trans hFy⟩⟩, ?_⟩
    intro hyv
    have h1 : F y = F v := by rw [hyv]
    rw [hFy, hv] at h1
    have h2 := smul_left_injective ℝ hd (add_left_cancel h1)
    have h3 : s * (μu - μv) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith [hs01.1]
    · exact hne (by linarith)
  have haK : a ∈ derivedSet Λ := by
    refine haccum Ua Fa hFa Qa hQao hQaU hDa a haQ b (hQaU hbQ) 1 0 ?_ ?_ one_ne_zero
    · rw [← hDa b hbQ, one_smul, hd_def]; abel
    · rw [zero_smul, add_zero, ← hDa a haQ]
  obtain ⟨xm, hxmK, hmax⟩ := hKc.exists_isMaxOn ⟨a, haK⟩ (hlamc.mono hKsub)
  obtain ⟨U, F, hF, Q, hQo, hxQ, hQU, hDQ⟩ := hloc xm
  obtain ⟨ρ0, hρ0, hρ0Q⟩ := Metric.isOpen_iff.1 hQo xm hxQ
  set ρ := min (ρ0 / 2) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hcb : Metric.closedBall xm ρ ⊆ Q :=
    (Metric.closedBall_subset_ball (by have := min_le_left (ρ0 / 2) (1 / 2); linarith)).trans hρ0Q
  have hxmK' := hxmK
  rw [mem_derivedSet, accPt_iff_nhds] at hxmK'
  obtain ⟨y, ⟨hyB, hyΛ⟩, hyne⟩ := hxmK' (Metric.ball xm ρ) (Metric.ball_mem_nhds xm hρ)
  have hyQ : y ∈ Q := hcb (Metric.ball_subset_closedBall hyB)
  obtain ⟨t, ht0, ht1, w, hwB, hxw⟩ := L.IP U xm (hQU hxQ) ρ hρ hρ1 (hcb.trans hQU) y (hQU hyQ)
  have hwQ := hcb hwB
  have hxmΛ := hKsub hxmK
  have hFx : F xm = p0 + lam xm • d := (hDQ xm hxQ).symm.trans (hlam xm hxmΛ)
  have hFy : F y = p0 + lam y • d := (hDQ y hyQ).symm.trans (hlam y hyΛ)
  have haff := hF.1 ⟨y, hQU hyQ⟩ ⟨w, hcb.trans hQU hwB⟩ t ht0.le ht1.le
  beta_reduce at haff
  rw [← hxw, hFx, hFy] at haff
  have hne : (1 - t) ≠ 0 := by linarith
  have hFw : F w = p0 + ((lam xm - t * lam y) / (1 - t)) • d := by
    apply smul_right_injective V hne
    show (1 - t) • F w = (1 - t) • (p0 + ((lam xm - t * lam y) / (1 - t)) • d)
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hne]
    linear_combination (norm := module) (-1 : ℝ) • haff
  have hyx : lam y ≠ lam xm := by
    intro h
    apply hyne
    apply hF.2 (hQU hyQ) (hQU hxQ)
    rw [hFy, hFx, h]
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · -- w beats xm
    have hwK := haccum U F hF Q hQo hQU hDQ w hwQ xm (hQU hxQ) (lam xm) _ hFx hFw (by
      intro h
      have : (lam xm - t * lam y) = lam xm * (1 - t) := by
        field_simp at h; linarith
      nlinarith)
    have hlw : lam w = (lam xm - t * lam y) / (1 - t) :=
      hlam_unique w _ ((hDQ w hwQ).trans hFw)
    have := hmax hwK
    simp only [Set.mem_setOf_eq] at this
    rw [hlw, div_le_iff₀ (by linarith)] at this
    nlinarith
  · have hyK := haccum U F hF Q hQo hQU hDQ y hyQ xm (hQU hxQ) (lam xm) (lam y) hFx hFy
      (Ne.symm hyx)
    have := hmax hyK
    simp only [Set.mem_setOf_eq] at this
    linarith

end LC
open scoped unitInterval
open Real

noncomputable def ptv (s u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin (π * s) * cos (2 * π * u), sin (π * s) * sin (2 * π * u), cos (π * s)]

lemma ptv_apply (s u : ℝ) : (ptv s u) 0 = sin (π * s) * cos (2 * π * u) ∧
    (ptv s u) 1 = sin (π * s) * sin (2 * π * u) ∧ (ptv s u) 2 = cos (π * s) := by
  simp [ptv]

lemma ptv_mem (s u : ℝ) : ptv s u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := ptv_apply s u
  rw [h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs]
  have := sin_sq_add_cos_sq (π * s)
  have := sin_sq_add_cos_sq (2 * π * u)
  rw [show (sin (π * s) * cos (2 * π * u)) ^ 2 + (sin (π * s) * sin (2 * π * u)) ^ 2 + cos (π * s) ^ 2
    = sin (π * s) ^ 2 * (sin (2 * π * u) ^ 2 + cos (2 * π * u) ^ 2) + cos (π * s) ^ 2 by ring]
  simp [*]

noncomputable def pt (q : I × I) : S2 := ⟨ptv q.1 q.2, ptv_mem _ _⟩

lemma pt_cont : Continuous pt := by
  apply Continuous.subtype_mk
  unfold ptv
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  have hs : Continuous fun q : I × I => ((q.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
  have hu : Continuous fun q : I × I => ((q.2 : I) : ℝ) := continuous_subtype_val.comp continuous_snd
  fin_cases i <;> simp <;> fun_prop

lemma pt_eq_iff {q q' : I × I} : pt q = pt q' ↔ ptv q.1 q.2 = ptv q'.1 q'.2 := by
  simp [pt]

lemma pt_zero (u : I) : pt (0, u) = pt (0, 0) := by
  rw [pt_eq_iff]; simp [ptv]

lemma pt_one (u : I) : pt (1, u) = pt (1, 0) := by
  rw [pt_eq_iff]; simp [ptv]

lemma pt_per (s : I) : pt (s, 0) = pt (s, 1) := by
  rw [pt_eq_iff]; simp [ptv]

lemma ptv_eq {s u s' u' : ℝ} (h : ptv s u = ptv s' u') :
    sin (π * s) * cos (2 * π * u) = sin (π * s') * cos (2 * π * u') ∧
    sin (π * s) * sin (2 * π * u) = sin (π * s') * sin (2 * π * u') ∧ cos (π * s) = cos (π * s') := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [(ptv_apply _ _).1, (ptv_apply _ _).2.1, (ptv_apply _ _).2.2] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

lemma pt_fiber {q q' : I × I} (h : pt q = pt q') :
    q.1 = q'.1 ∧ ((q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1 ∨ q.2 = q'.2 ∨
      ((q.2 : ℝ) = 0 ∧ (q'.2 : ℝ) = 1) ∨ ((q.2 : ℝ) = 1 ∧ (q'.2 : ℝ) = 0)) := by
  obtain ⟨⟨s, hs0, hs1⟩, ⟨u, hu0, hu1⟩⟩ := q
  obtain ⟨⟨s', hs0', hs1'⟩, ⟨u', hu0', hu1'⟩⟩ := q'
  rw [pt_eq_iff] at h
  obtain ⟨e0, e1, e2⟩ := ptv_eq h
  simp only at e0 e1 e2 ⊢
  have hss : s = s' := by
    have := injOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩ ⟨by positivity, by nlinarith [pi_pos]⟩ e2
    have hp := pi_pos
    field_simp at this; linarith [this]
  subst hss
  refine ⟨rfl, ?_⟩
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · left; exact h0.symm
  rcases eq_or_lt_of_le hs1 with h1 | h1
  · right; left; exact h1
  right; right
  have hsin : 0 < sin (π * s) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have c := mul_left_cancel₀ hsin.ne' e0
  have sn := mul_left_cancel₀ hsin.ne' e1
  have hexp : Complex.exp ((2 * π * u : ℝ) * Complex.I) = Complex.exp ((2 * π * u' : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, c, sn]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hn' : (2 * π * u : ℝ) = 2 * π * u' + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hun : u = u' + n := by
    have hp := pi_pos
    have : 2 * π * (u - u' - n) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have : n = 0 ∨ n = 1 ∨ n = -1 := by
    have a : n ≤ 1 := by exact_mod_cast hn1
    have b : -1 ≤ n := by exact_mod_cast hn2
    omega
  rcases this with h | h | h <;> subst h
  · left; apply Subtype.ext; simp at hun; exact hun
  · right; right; push_cast at hun; constructor <;> linarith
  · right; left; push_cast at hun; constructor <;> linarith

lemma pt_surj : Function.Surjective pt := by
  rintro ⟨v, hv⟩
  have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hn
  try simp only [Real.norm_eq_abs, sq_abs] at hn
  set a := v 0; set b := v 1; set c := v 2
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn
    try dsimp only at h
    rw [Real.sq_sqrt (by positivity)] at h; linarith
  have hc1 : c ≤ 1 := by nlinarith
  have hc0 : -1 ≤ c := by nlinarith
  have hp := pi_pos
  set s := arccos c / π with hs
  have hs0 : 0 ≤ s := div_nonneg (arccos_nonneg c) hp.le
  have hs1 : s ≤ 1 := (div_le_one hp).2 (arccos_le_pi c)
  have hcos : cos (π * s) = c := by
    rw [hs, mul_div_cancel₀ _ hp.ne', cos_arccos hc0 hc1]
  have hsin : sin (π * s) = √(a ^ 2 + b ^ 2) := by
    rw [hs, mul_div_cancel₀ _ hp.ne', sin_arccos]; congr 1; linarith
  set z : ℂ := ⟨a, b⟩
  have hz : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z]; ring_nf
  have key : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ √(a ^ 2 + b ^ 2) * cos (2 * π * u) = a ∧
      √(a ^ 2 + b ^ 2) * sin (2 * π * u) = b := by
    by_cases h0 : z = 0
    · have ha : a = 0 := by simpa [z] using congrArg Complex.re h0
      have hb : b = 0 := by simpa [z] using congrArg Complex.im h0
      exact ⟨0, le_rfl, zero_le_one, by simp [ha, hb], by simp [ha, hb]⟩
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 h0
    set θ := Complex.arg z
    have hθ1 := Complex.arg_le_pi z
    have hθ0 := Complex.neg_pi_lt_arg z
    have hc : √(a ^ 2 + b ^ 2) * cos θ = a := by
      rw [Complex.cos_arg h0, ← hz]; field_simp; rfl
    have hsn : √(a ^ 2 + b ^ 2) * sin θ = b := by
      rw [Complex.sin_arg, ← hz]; field_simp; rfl
    by_cases hθ : 0 ≤ θ
    · refine ⟨θ / (2 * π), by positivity, ?_, ?_, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      · rw [show 2 * π * (θ / (2 * π)) = θ by field_simp]; exact hc
      · rw [show 2 * π * (θ / (2 * π)) = θ by field_simp]; exact hsn
    · push Not at hθ
      refine ⟨θ / (2 * π) + 1, ?_, ?_, ?_, ?_⟩
      · have : -1 / 2 < θ / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · have : θ / (2 * π) < 0 := div_neg_of_neg_of_pos hθ (by positivity)
        linarith
      · rw [show 2 * π * (θ / (2 * π) + 1) = θ + 2 * π by field_simp, cos_add_two_pi]; exact hc
      · rw [show 2 * π * (θ / (2 * π) + 1) = θ + 2 * π by field_simp, sin_add_two_pi]; exact hsn
  obtain ⟨u, hu0, hu1, hua, hub⟩ := key
  refine ⟨(⟨s, hs0, hs1⟩, ⟨u, hu0, hu1⟩), ?_⟩
  apply Subtype.ext
  show ptv s u = v
  ext i
  fin_cases i
  · simp [ptv, hsin, hua, a]
  · simp [ptv, hsin, hub, b]
  · simp [ptv, hcos, c]


open Filter Topology

namespace LC
variable (L : LC)

def Aff0 (U0 : L.cover) := {g : ↥U0.val → ℝ // ∀ x y : ↥U0.val, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  g (m (L.ops U0) t x y) = t * g x + (1 - t) * g y}

abbrev VV (U0 : L.cover) := L.Aff0 U0 → ℝ

open Classical in
noncomputable def F0 (U0 : L.cover) : S2 → L.VV U0 :=
  fun y g => if h : y ∈ U0.val then g.1 ⟨y, h⟩ else 0

lemma F0_IA (U0 : L.cover) : L.IA (L.VV U0) U0 (L.F0 U0) := by
  constructor
  · intro x y t ht0 ht1
    funext g
    simp only [F0, dif_pos (Subtype.prop _), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact g.2 x y t ht0 ht1
  · intro a ha b hb hab
    by_contra hne
    obtain ⟨g, hg, hgab⟩ := separation (L.ops U0) ⟨a, ha⟩ ⟨b, hb⟩
      (fun h => hne (congrArg Subtype.val h))
    have := congrFun hab ⟨g, hg⟩
    simp only [F0, dif_pos ha, dif_pos hb] at this
    exact hgab this

theorem develop : ∃ (U0 : L.cover) (D : S2 → L.VV U0), ∀ x : S2, ∃ U : L.cover, x ∈ U.val ∧
    ∃ F : S2 → L.VV U0, L.IA (L.VV U0) U F ∧ ∀ᶠ y in 𝓝 x, D y = F y := by
  obtain ⟨U0, hN⟩ := L.hcov (pt (0, 0))
  refine ⟨U0, ?_⟩
  have cov := L.isCovering (V := L.VV U0)
  let e0 : L.Et (L.VV U0) := L.mkE (pt (0, 0)) (L.F0 U0) ⟨U0, hN, _, L.F0_IA U0, rfl⟩
  let H : C(I × I, S2) := ⟨pt, pt_cont⟩
  have H0 : ∀ a : I, H (0, a) = L.proj ((ContinuousMap.const I e0) a) := fun a => pt_zero a
  let Lt := cov.liftHomotopy H (ContinuousMap.const I e0) H0
  have hlift : ∀ q, L.proj (Lt q) = pt q := fun q => congrFun (cov.liftHomotopy_lifts H _ H0) q
  have hz : ∀ u, Lt (0, u) = e0 := fun u => cov.liftHomotopy_zero H _ H0 u
  have hone : ∀ u, Lt (1, u) = Lt (1, 0) := by
    intro u
    exact cov.const_of_comp (g := fun u => Lt (1, u))
      (Lt.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a a' => by simp only [hlift, pt_one]) u 0
  have hper : ∀ s, Lt (s, 0) = Lt (s, 1) := by
    intro s
    have := cov.eq_of_comp_eq (g₁ := fun s => Lt (s, 0)) (g₂ := fun s => Lt (s, 1))
      (Lt.continuous.comp (continuous_id.prodMk continuous_const))
      (Lt.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => by simp only [Function.comp, hlift, pt_per]) 0 (by simp only [hz])
    exact congrFun this s
  have hfib : ∀ q q', pt q = pt q' → Lt q = Lt q' := by
    rintro ⟨s, u⟩ ⟨s', u'⟩ h
    obtain ⟨hs, hcase⟩ := pt_fiber h
    simp only at hs hcase
    subst hs
    rcases hcase with h0 | h1 | hu | ⟨hu0, hu1⟩ | ⟨hu1, hu0⟩
    · have : s = 0 := Subtype.ext h0
      subst this; rw [hz, hz]
    · have : s = 1 := Subtype.ext h1
      subst this; rw [hone, hone u']
    · rw [hu]
    · have e1 : u = 0 := Subtype.ext hu0
      have e2 : u' = 1 := Subtype.ext hu1
      subst e1 e2; exact hper s
    · have e1 : u = 1 := Subtype.ext hu1
      have e2 : u' = 0 := Subtype.ext hu0
      subst e1 e2; exact (hper s).symm
  let pre := Function.surjInv pt_surj
  have hpre : ∀ y, pt (pre y) = y := Function.surjInv_eq pt_surj
  refine ⟨fun y => Germ.value (Lt (pre y)).1.2, fun x => ?_⟩
  set e := Lt (pre x) with he
  have hex : e.1.1 = x := (hlift _).trans (hpre x)
  obtain ⟨U, hxU, F, hIA, hφ⟩ := e.2
  refine ⟨U, hex ▸ hxU, F, hIA, ?_⟩
  let Ω := Lt ⁻¹' (L.NS U.val F)
  have hΩ : IsOpen Ω := (L.isOpen_NS U.val (L.hopen U) F).preimage Lt.continuous
  have hK : IsClosed (pt '' Ωᶜ) :=
    (hΩ.isClosed_compl.isCompact.image pt_cont).isClosed
  have hxK : x ∉ pt '' Ωᶜ := by
    rintro ⟨q, hq, hqx⟩
    apply hq
    show Lt q ∈ L.NS U.val F
    rw [hfib q (pre x) (hqx.trans (hpre x).symm)]
    exact ⟨hxU, hφ⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
  have hq : pre y ∈ Ω := by
    by_contra hc; exact hy ⟨pre y, hc, hpre y⟩
  have h2 : (Lt (pre y)).1.2 = ((F : S2 → L.VV U0) : Germ (𝓝 (Lt (pre y)).1.1) (L.VV U0)) := hq.2
  have h1 : (Lt (pre y)).1.1 = y := (hlift _).trans (hpre y)
  show Germ.value (Lt (pre y)).1.2 = F y
  rw [h2, Germ.value_ofFun, h1]

end LC

end OMA.Aux472744

theorem OMA.solution : type_of% @OMA.S_mo_472744.main := by
  rintro ⟨cover, ops, hopen, hcov, compat⟩
  let L : OMA.Aux472744.LC := ⟨cover, ops, hopen, hcov, compat⟩
  obtain ⟨U0, D, hD⟩ := L.develop
  exact L.no_dev D hD

