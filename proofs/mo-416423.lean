import OMAStatements.S_mo_416423
import Mathlib

namespace OMA.P416423

open Set Metric

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def P (a b : ℝ) : E2 := !₂[a, b]

@[simp] lemma P0 (a b : ℝ) : P a b 0 = a := by simp [P]
@[simp] lemma P1 (a b : ℝ) : P a b 1 = b := by simp [P]

lemma dist_eq2 (x y : E2) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma contP : Continuous (fun q : ℝ × ℝ => P q.1 q.2) := by
  unfold P; fun_prop

lemma contP1 (x : ℝ) : Continuous (fun s : ℝ => P x s) := by
  unfold P; fun_prop

noncomputable def t (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma t_pos (n : ℕ) : 0 < t n := by unfold t; positivity

lemma t_le_one (n : ℕ) : t n ≤ 1 := by unfold t; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma t_lt {n m : ℕ} (h : n < m) : t m ≤ t n / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - n - 1, by omega⟩
  have hk : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn := t_pos n
  unfold t at *
  rw [pow_add, pow_add, pow_one]
  nlinarith

lemma t_le {n m : ℕ} (h : n ≤ m) : t m ≤ t n := by
  rcases h.lt_or_eq with h | rfl
  · have := t_lt h; have := t_pos n; linarith
  · exact le_rfl

lemma ne78 (m n : ℕ) : 7 / 8 * t m ≠ t n := by
  have := t_pos m
  rcases le_or_gt n m with h | h
  · have := t_le h; intro e; linarith
  · have := t_lt h; intro e; linarith

lemma ne98 (m n : ℕ) : 9 / 8 * t m ≠ t n := by
  have := t_pos m
  rcases le_or_gt m n with h | h
  · have := t_le h; intro e; linarith
  · have := t_lt h; intro e; linarith

def X : Set ℝ := insert 0 (range (fun n => 7 / 8 * t n)) ∪ insert 0 (range (fun n => 9 / 8 * t n))

lemma t_tendsto : Filter.Tendsto t Filter.atTop (nhds 0) := by
  unfold t; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma X_compact : IsCompact X := by
  apply IsCompact.union
  · apply Filter.Tendsto.isCompact_insert_range
    simpa using t_tendsto.const_mul (7 / 8 : ℝ)
  · apply Filter.Tendsto.isCompact_insert_range
    simpa using t_tendsto.const_mul (9 / 8 : ℝ)

lemma X_bound (x : ℝ) (hx : x ∈ X) : 0 ≤ x ∧ x ≤ 9 / 8 := by
  rcases hx with hx | hx <;> rcases hx with hx | ⟨n, rfl⟩
  · subst hx; norm_num
  · have := t_pos n; have := t_le_one n; constructor <;> nlinarith
  · subst hx; norm_num
  · have := t_pos n; have := t_le_one n; constructor <;> nlinarith

lemma X_ne (x : ℝ) (hx : x ∈ X) (n : ℕ) : x ≠ t n := by
  rcases hx with hx | hx <;> rcases hx with hx | ⟨m, rfl⟩
  · subst hx; exact (t_pos n).ne
  · exact ne78 m n
  · subst hx; exact (t_pos n).ne
  · exact ne98 m n

def Tup : Set E2 := (fun q : ℝ × ℝ => P q.1 q.2) '' (X ×ˢ Icc 1 2)
def Tdn : Set E2 := (fun q : ℝ × ℝ => P q.1 q.2) '' (X ×ˢ Icc (-2) (-1))
def Fr : Set E2 := (segment ℝ (P (-3) 2) (P 2 2) ∪ segment ℝ (P (-3) (-2)) (P (-3) 2)) ∪
  segment ℝ (P (-3) (-2)) (P 2 (-2))
def K : Set E2 := (Tup ∪ Tdn) ∪ Fr

lemma seg_coords {u v z : E2} (hz : z ∈ segment ℝ u v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z 0 = u 0 + θ * (v 0 - u 0) ∧ z 1 = u 1 + θ * (v 1 - u 1) := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  exact ⟨θ, h0, h1, by simp, by simp⟩

def C (z : E2) : Prop := (z 0 ∈ X ∧ 1 ≤ |z 1| ∧ |z 1| ≤ 2) ∨ (-3 ≤ z 0 ∧ z 0 ≤ 2 ∧ |z 1| = 2) ∨
  (z 0 = -3 ∧ |z 1| ≤ 2)

lemma K_C {z : E2} (hz : z ∈ K) : C z := by
  rcases hz with (hz | hz) | ((hz | hz) | hz)
  · obtain ⟨⟨x, s⟩, ⟨hx, hs1, hs2⟩, rfl⟩ := hz
    left; simp only [P0, P1]; refine ⟨hx, ?_, ?_⟩ <;> rw [abs_of_pos (by linarith)] <;> linarith
  · obtain ⟨⟨x, s⟩, ⟨hx, hs1, hs2⟩, rfl⟩ := hz
    left; simp only [P0, P1]; refine ⟨hx, ?_, ?_⟩ <;> rw [abs_of_neg (by linarith)] <;> linarith
  · obtain ⟨θ, h0, h1, e0, e1⟩ := seg_coords hz
    simp only [P0, P1] at e0 e1
    right; left; refine ⟨by nlinarith, by nlinarith, ?_⟩; rw [e1]; norm_num
  · obtain ⟨θ, h0, h1, e0, e1⟩ := seg_coords hz
    simp only [P0, P1] at e0 e1
    right; right; refine ⟨by linarith, ?_⟩; rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨θ, h0, h1, e0, e1⟩ := seg_coords hz
    simp only [P0, P1] at e0 e1
    right; left; refine ⟨by nlinarith, by nlinarith, ?_⟩; rw [e1]; norm_num

lemma notK {z : E2} (h : ¬ C z) : z ∉ K := fun hz => h (K_C hz)

lemma seg_compact (u v : E2) : IsCompact (segment ℝ u v) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

lemma K_compact : IsCompact K := by
  refine ((X_compact.prod isCompact_Icc).image contP |>.union
    ((X_compact.prod isCompact_Icc).image contP)).union ?_
  exact ((seg_compact _ _).union (seg_compact _ _)).union (seg_compact _ _)

lemma mem_seg_of {u v z : E2} (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (e0 : z 0 = u 0 + θ * (v 0 - u 0)) (e1 : z 1 = u 1 + θ * (v 1 - u 1)) :
    z ∈ segment ℝ u v := by
  rw [segment_eq_image']
  refine ⟨θ, ⟨h0, h1⟩, ?_⟩
  ext i; fin_cases i <;> simp [e0, e1]

lemma Fr_conn : IsPreconnected Fr := by
  have c1 := (convex_segment (𝕜 := ℝ) (P (-3) 2) (P 2 2)).isPreconnected
  have c2 := (convex_segment (𝕜 := ℝ) (P (-3) (-2)) (P (-3) 2)).isPreconnected
  have c3 := (convex_segment (𝕜 := ℝ) (P (-3) (-2)) (P 2 (-2))).isPreconnected
  have c12 := c1.union (P (-3) 2) (left_mem_segment _ _ _) (right_mem_segment _ _ _) c2
  exact c12.union (P (-3) (-2)) (Or.inr (left_mem_segment _ _ _)) (left_mem_segment _ _ _) c3

lemma top_mem (x : ℝ) (hx : x ∈ X) : P x 2 ∈ Fr := by
  obtain ⟨h0, h1⟩ := X_bound x hx
  left; left
  exact mem_seg_of ((x + 3) / 5) (by linarith) (by linarith) (by simp; ring) (by simp)

lemma bot_mem (x : ℝ) (hx : x ∈ X) : P x (-2) ∈ Fr := by
  obtain ⟨h0, h1⟩ := X_bound x hx
  right
  exact mem_seg_of ((x + 3) / 5) (by linarith) (by linarith) (by simp; ring) (by simp)

lemma K_conn : IsConnected K := by
  refine ⟨⟨P (-3) 2, Or.inr (Or.inl (Or.inl (left_mem_segment _ _ _)))⟩, ?_⟩
  apply isPreconnected_of_forall (P (-3) 2)
  intro y hy
  have hF : P (-3) 2 ∈ Fr := Or.inl (Or.inl (left_mem_segment _ _ _))
  rcases hy with (hy | hy) | hy
  · obtain ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ := hy
    refine ⟨Fr ∪ (fun s => P x s) '' Icc 1 2, ?_, Or.inl hF, Or.inr ⟨s, hs, rfl⟩, ?_⟩
    · rintro z (hz | ⟨s', hs', rfl⟩)
      · exact Or.inr hz
      · exact Or.inl (Or.inl ⟨(x, s'), ⟨hx, hs'⟩, rfl⟩)
    · exact Fr_conn.union (P x 2) (top_mem x hx) ⟨2, ⟨by norm_num, le_refl _⟩, rfl⟩
        (isPreconnected_Icc.image _ (contP1 x).continuousOn)
  · obtain ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ := hy
    refine ⟨Fr ∪ (fun s => P x s) '' Icc (-2) (-1), ?_, Or.inl hF, Or.inr ⟨s, hs, rfl⟩, ?_⟩
    · rintro z (hz | ⟨s', hs', rfl⟩)
      · exact Or.inr hz
      · exact Or.inl (Or.inr ⟨(x, s'), ⟨hx, hs'⟩, rfl⟩)
    · exact Fr_conn.union (P x (-2)) (bot_mem x hx) ⟨-2, ⟨le_refl _, by norm_num⟩, rfl⟩
        (isPreconnected_Icc.image _ (contP1 x).continuousOn)
  · exact ⟨Fr, fun z hz => Or.inr hz, hF, hy, Fr_conn⟩

lemma segP (u v : E2) : IsPreconnected (segment ℝ u v) := (convex_segment u v).isPreconnected

lemma eta (x : E2) : x = P (x 0) (x 1) := by
  ext i; fin_cases i <;> simp

lemma C_K {z : E2} (h : C z) : z ∈ K := by
  rcases h with ⟨hx, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h0, h1⟩
  · rcases le_or_gt 0 (z 1) with hz | hz
    · rw [abs_of_nonneg hz] at h1 h2
      left; left; exact ⟨(z 0, z 1), ⟨hx, h1, h2⟩, (eta z).symm⟩
    · rw [abs_of_neg hz] at h1 h2
      left; right; exact ⟨(z 0, z 1), ⟨hx, by linarith, by linarith⟩, (eta z).symm⟩
  · rcases abs_eq (by norm_num : (0:ℝ) ≤ 2) |>.mp h1 with e | e
    · right; left; left
      exact mem_seg_of ((z 0 + 3) / 5) (by linarith) (by linarith) (by simp; ring) (by simp [e])
    · right; right
      exact mem_seg_of ((z 0 + 3) / 5) (by linarith) (by linarith) (by simp; ring) (by simp [e])
  · rw [abs_le] at h1
    right; left; right
    exact mem_seg_of ((z 1 + 2) / 4) (by linarith) (by linarith) (by simp [h0]) (by simp; ring)

lemma segsub {u v : E2} (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ z : E2,
    z 0 = u 0 + θ * (v 0 - u 0) → z 1 = u 1 + θ * (v 1 - u 1) → ¬ C z) :
    segment ℝ u v ⊆ Kᶜ := by
  intro z hz
  obtain ⟨θ, h0, h1, e0, e1⟩ := seg_coords hz
  exact notK (h θ h0 h1 z e0 e1)

lemma notC_of_x {z : E2} (h : 2 < z 0 ∨ z 0 < -3) : ¬ C z := by
  rintro (⟨hx, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩)
  · have := X_bound _ hx; rcases h with h | h <;> linarith
  · rcases h with h | h <;> linarith
  · rcases h with h | h <;> linarith

lemma notC_of_y {z : E2} (h : 2 < |z 1|) : ¬ C z := by
  rintro (⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, h2⟩) <;> linarith

lemma compl_conn : IsConnected Kᶜ := by
  have h30 : P 3 0 ∉ K := notK (notC_of_x (by simp; norm_num))
  refine ⟨⟨P 3 0, h30⟩, ?_⟩
  apply isPreconnected_of_forall (P 3 0)
  intro w hw
  have hwC : ¬ C w := fun h => hw (C_K h)
  -- vertical segment at x = 3
  have v3 : ∀ y : ℝ, segment ℝ (P 3 y) (P 3 0) ⊆ Kᶜ := fun y =>
    segsub (fun θ _ _ z e0 _ => notC_of_x (Or.inl (by simp at e0; linarith)))
  rcases lt_or_ge 2 (w 0) with hx | hx
  · refine ⟨segment ℝ w (P 3 0), segsub ?_, right_mem_segment _ _ _, left_mem_segment _ _ _,
      segP _ _⟩
    intro θ h0 h1 z e0 _
    apply notC_of_x; left; simp at e0
    have hm : 0 < min (w 0 - 2) 1 := lt_min (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (w 0 - 2) 1) (by linarith : (0:ℝ) ≤ 1 - θ),
      mul_le_mul_of_nonneg_left (min_le_right (w 0 - 2) 1) h0]
  rcases lt_or_ge 2 |w 1| with hy | hy
  · refine ⟨segment ℝ w (P 3 (w 1)) ∪ segment ℝ (P 3 (w 1)) (P 3 0), ?_, Or.inr (right_mem_segment _ _ _),
      Or.inl (left_mem_segment _ _ _), (segP _ _).union _ (right_mem_segment _ _ _)
        (left_mem_segment _ _ _) (segP _ _)⟩
    refine Set.union_subset (segsub ?_) (v3 _)
    intro θ h0 h1 z _ e1
    apply notC_of_y; simp at e1; rw [e1]; simpa using hy
  rcases lt_or_ge (w 0) (-3) with hx3 | hx3
  · refine ⟨(segment ℝ w (P (w 0) 3) ∪ segment ℝ (P (w 0) 3) (P 3 3)) ∪ segment ℝ (P 3 3) (P 3 0),
      ?_, Or.inr (right_mem_segment _ _ _), Or.inl (Or.inl (left_mem_segment _ _ _)), ?_⟩
    · refine Set.union_subset (Set.union_subset (segsub ?_) (segsub ?_)) (v3 _)
      · intro θ h0 h1 z e0 _
        apply notC_of_x; right; simp at e0; linarith
      · intro θ h0 h1 z _ e1
        apply notC_of_y; simp at e1; rw [e1]; norm_num
    · exact ((segP _ _).union _ (right_mem_segment _ _ _) (left_mem_segment _ _ _) (segP _ _)).union
        _ (Or.inr (right_mem_segment _ _ _)) (left_mem_segment _ _ _) (segP _ _)
  -- the main region
  have hxne : w 0 ≠ -3 := fun e => hwC (Or.inr (Or.inr ⟨e, hy⟩))
  have hyne : |w 1| ≠ 2 := fun e => hwC (Or.inr (Or.inl ⟨hx3, hx, e⟩))
  have hX : w 0 ∈ X → |w 1| < 1 := fun hX => by
    by_contra hc; exact hwC (Or.inl ⟨hX, not_lt.mp hc, hy⟩)
  refine ⟨segment ℝ w (P (w 0) 0) ∪ segment ℝ (P (w 0) 0) (P 3 0), ?_, Or.inr (right_mem_segment _ _ _),
      Or.inl (left_mem_segment _ _ _), (segP _ _).union _ (right_mem_segment _ _ _)
        (left_mem_segment _ _ _) (segP _ _)⟩
  refine Set.union_subset (segsub ?_) (segsub ?_)
  · intro θ h0 h1 z e0 e1
    simp at e0 e1
    have hz1 : |z 1| ≤ |w 1| := by
      have e1' : z 1 = (1 - θ) * w 1 := by rw [e1]; ring
      rw [e1', abs_mul,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - θ)]
      nlinarith [abs_nonneg (w 1)]
    have hlt : |w 1| < 2 := lt_of_le_of_ne hy hyne
    rintro (⟨hzX, hz1', -⟩ | ⟨-, -, h2⟩ | ⟨h3, -⟩)
    · rw [e0] at hzX; have := hX hzX; linarith
    · linarith
    · exact hxne (by linarith)
  · intro θ h0 h1 z e0 e1
    simp at e0 e1
    rintro (⟨-, hz1', -⟩ | ⟨-, -, h2⟩ | ⟨h3, -⟩)
    · rw [e1] at hz1'; norm_num at hz1'
    · rw [e1] at h2; norm_num at h2
    · have : w 0 > -3 := lt_of_le_of_ne hx3 (Ne.symm hxne)
      nlinarith

lemma tipK (n : ℕ) (c y : ℝ) (hc : c = 7 / 8 ∨ c = 9 / 8) (hy : y = 1 ∨ y = -1) :
    P (c * t n) y ∈ K := by
  apply C_K; left
  simp only [P0, P1]
  refine ⟨?_, ?_, ?_⟩
  · rcases hc with rfl | rfl
    · exact Or.inl (Or.inr ⟨n, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, rfl⟩)
  · rcases hy with rfl | rfl <;> norm_num
  · rcases hy with rfl | rfl <;> norm_num

lemma L1 (n : ℕ) : 1 < infDist (P (t n) 0) K := by
  obtain ⟨k, hk, he⟩ := K_compact.exists_infDist_eq_dist
    ⟨_, tipK n (9 / 8) 1 (Or.inr rfl) (Or.inl rfl)⟩ (P (t n) 0)
  rw [he, dist_eq2, Real.lt_sqrt (by norm_num)]
  simp only [P0, P1]
  have ht := t_pos n
  have ht1 := t_le_one n
  rcases K_C hk with ⟨hx, h1, -⟩ | ⟨-, -, h2⟩ | ⟨h3, -⟩
  · have hne := X_ne _ hx n
    have : 0 < (t n - k 0) ^ 2 := by
      have : t n - k 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      positivity
    have : 1 ≤ (0 - k 1) ^ 2 := by
      rw [show (0 - k 1) ^ 2 = |k 1| ^ 2 by rw [sq_abs]; ring]; nlinarith
    linarith
  · have : (0 - k 1) ^ 2 = 4 := by
      rw [show (0 - k 1) ^ 2 = |k 1| ^ 2 by rw [sq_abs]; ring, h2]; norm_num
    nlinarith
  · rw [h3]; nlinarith

lemma L2 (n : ℕ) : infDist (P (t n) 0) K < 2 := by
  refine lt_of_le_of_lt (infDist_le_dist_of_mem (tipK n (9 / 8) 1 (Or.inr rfl) (Or.inl rfl))) ?_
  rw [dist_eq2, Real.sqrt_lt' (by norm_num)]
  simp only [P0, P1]
  have ht := t_pos n
  have ht1 := t_le_one n
  nlinarith

lemma ineq (a u v : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ^ 2 + v ^ 2 = a ^ 2) : (u - a) ^ 2 + (v - 1) ^ 2 ≤ 1 := by
  have hs : a ≤ u + v := by nlinarith [mul_nonneg hu hv]
  nlinarith [mul_le_mul_of_nonneg_left hs ha.le, mul_nonneg hv (sub_nonneg.mpr ha1)]

lemma L3 (n : ℕ) (z : E2) (hz : dist z (P (t n) 0) = t n / 8) : infDist z K ≤ 1 := by
  have ht := t_pos n
  have ht1 := t_le_one n
  set a := t n / 8 with ha
  have hapos : 0 < a := by positivity
  have ha1 : a ≤ 1 := by linarith
  rw [dist_eq2] at hz
  simp only [P0, P1] at hz
  have hsq : (z 0 - t n) ^ 2 + (z 1 - 0) ^ 2 = a ^ 2 := by
    rw [← hz, Real.sq_sqrt (by positivity)]
  have key : ∀ c y : ℝ, (c = 7 / 8 ∨ c = 9 / 8) → (y = 1 ∨ y = -1) →
      (z 0 - c * t n) ^ 2 + (z 1 - y) ^ 2 ≤ 1 → infDist z K ≤ 1 := by
    intro c y hc hy hle
    refine le_trans (infDist_le_dist_of_mem (tipK n c y hc hy)) ?_
    rw [dist_eq2]; simp only [P0, P1]
    rw [Real.sqrt_le_one]; exact hle
  rcases le_total 0 (z 0 - t n) with h0 | h0 <;> rcases le_total 0 (z 1) with h1 | h1
  · apply key (9 / 8) 1 (Or.inr rfl) (Or.inl rfl)
    have := ineq a (z 0 - t n) (z 1) hapos ha1 h0 h1 (by rw [← hsq]; ring)
    calc _ = (z 0 - t n - a) ^ 2 + (z 1 - 1) ^ 2 := by rw [ha]; ring
      _ ≤ 1 := this
  · apply key (9 / 8) (-1) (Or.inr rfl) (Or.inr rfl)
    have := ineq a (z 0 - t n) (- z 1) hapos ha1 h0 (by linarith) (by rw [← hsq]; ring)
    calc _ = (z 0 - t n - a) ^ 2 + (- z 1 - 1) ^ 2 := by rw [ha]; ring
      _ ≤ 1 := this
  · apply key (7 / 8) 1 (Or.inl rfl) (Or.inl rfl)
    have := ineq a (-(z 0 - t n)) (z 1) hapos ha1 (by linarith) h1 (by rw [← hsq]; ring)
    calc _ = (-(z 0 - t n) - a) ^ 2 + (z 1 - 1) ^ 2 := by rw [ha]; ring
      _ ≤ 1 := this
  · apply key (7 / 8) (-1) (Or.inl rfl) (Or.inr rfl)
    have := ineq a (-(z 0 - t n)) (- z 1) hapos ha1 (by linarith) (by linarith) (by rw [← hsq]; ring)
    calc _ = (-(z 0 - t n) - a) ^ 2 + (- z 1 - 1) ^ 2 := by rw [ha]; ring
      _ ≤ 1 := this

lemma L4 {n m : ℕ} (h : n ≠ m) : t n / 8 + t m / 8 ≤ dist (P (t m) 0) (P (t n) 0) := by
  rw [dist_eq2]; simp only [P0, P1]
  rw [show (t m - t n) ^ 2 + (0 - 0 : ℝ) ^ 2 = (t m - t n) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hn := t_pos n
  have hm := t_pos m
  rcases lt_or_gt_of_ne h with h | h
  · have := t_lt h
    rw [abs_of_neg (by linarith)]; linarith
  · have := t_lt h
    rw [abs_of_pos (by linarith)]; linarith

end OMA.P416423

open OMA.P416423 in
theorem OMA.solution : type_of% @OMA.S_mo_416423.main := by
  refine ⟨2, K, 1, 2, by norm_num, K_compact, K_conn, compl_conn, by norm_num, by norm_num, ?_⟩
  let pn : ℕ → {x : EuclideanSpace ℝ (Fin 2) | 1 < Metric.infDist x K ∧ Metric.infDist x K < 2} :=
    fun n => ⟨P (t n) 0, L1 n, L2 n⟩
  apply Infinite.of_injective (fun n => ConnectedComponents.mk (pn n))
  intro n m h
  by_contra hne
  have hmem : pn m ∈ connectedComponent (pn n) := ConnectedComponents.coe_eq_coe'.mp h.symm
  let U : Set {x : EuclideanSpace ℝ (Fin 2) | 1 < Metric.infDist x K ∧ Metric.infDist x K < 2} :=
    {z | dist (z : EuclideanSpace ℝ (Fin 2)) (P (t n) 0) < t n / 8}
  have hU : IsClopen U := by
    constructor
    · have : U = {z : {x : EuclideanSpace ℝ (Fin 2) | 1 < Metric.infDist x K ∧
          Metric.infDist x K < 2} | dist (z : EuclideanSpace ℝ (Fin 2)) (P (t n) 0) ≤ t n / 8} := by
        ext z
        simp only [U, Set.mem_ofPred_eq]
        refine ⟨fun hz => le_of_lt hz, fun hz => lt_of_le_of_ne hz (fun e => ?_)⟩
        have := L3 n _ e
        linarith [z.2.1]
      rw [this]
      exact isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const
    · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  have hpn : pn n ∈ U := by
    show dist (P (t n) 0) (P (t n) 0) < t n / 8
    rw [dist_self]; have := t_pos n; positivity
  have hsub := hU.connectedComponent_subset hpn hmem
  have h4 := L4 hne
  have := t_pos m
  change dist (P (t m) 0) (P (t n) 0) < t n / 8 at hsub
  linarith
