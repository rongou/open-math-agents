import OMAStatements.S_mo_452140

open Filter Topology Metric Set

namespace OMA.S_mo_452140.Proof


/-! ### Part 1: General Topology Primitives -/

lemma openness_restoration {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} {E : Set Y}
    (haccum : ∀ x ∈ E, x ∈ closure (f ⁻¹' {f x} \ E))
    (hopen : ∀ U : Set Y, IsOpen U → IsOpen (f '' (U \ E))) :
    IsOpenMap f := by
  intro U hU
  have heq : f '' U = f '' (U \ E) := by
    apply subset_antisymm
    · rintro z ⟨x, hxU, rfl⟩
      by_cases hxE : x ∈ E
      · have hcl := haccum x hxE
        rw [_root_.mem_closure_iff] at hcl
        obtain ⟨y, hyU, hyfib, hyE⟩ := hcl U hU hxU
        exact ⟨y, ⟨hyU, hyE⟩, hyfib⟩
      · exact ⟨x, ⟨hxU, hxE⟩, rfl⟩
    · exact image_mono sdiff_subset
  rw [heq]
  exact hopen U hU

lemma nonisolated_of_connected {X : Type*} [TopologicalSpace X] [T1Space X]
    {K : Set X} {x₀ z : X} (hK : IsConnected K) (hx₀ : x₀ ∈ K) (hz : z ∈ K) (hne : z ≠ x₀) :
    x₀ ∈ closure (K \ {x₀}) := by
  by_contra hnot
  rw [_root_.mem_closure_iff] at hnot
  push Not at hnot
  obtain ⟨U, hUopen, hx₀U, hUdisj⟩ := hnot
  have hsub : K ⊆ U ∪ ({x₀}ᶜ : Set X) := by
    intro y _
    by_cases hy : y = x₀
    · exact Or.inl (hy ▸ hx₀U)
    · exact Or.inr hy
  have hne1 : (K ∩ U).Nonempty := ⟨x₀, hx₀, hx₀U⟩
  have hne2 : (K ∩ ({x₀}ᶜ : Set X)).Nonempty := ⟨z, hz, hne⟩
  obtain ⟨w, hwK, hwU, hwnot⟩ :=
    hK.isPreconnected U ({x₀}ᶜ) hUopen isOpen_compl_singleton hsub hne1 hne2
  have hmem : w ∈ U ∩ (K \ {x₀}) := ⟨hwU, hwK, hwnot⟩
  rw [hUdisj] at hmem
  exact hmem

lemma isConnected_iInter_of_antitone {X : Type*} [MetricSpace X]
    {E : ℕ → Set X} (hanti : Antitone E)
    (hcomp : ∀ n, IsCompact (E n)) (hconn : ∀ n, IsConnected (E n)) :
    IsConnected (⋂ n, E n) := by
  have hK : IsCompact (⋂ n, E n) :=
    (hcomp 0).of_isClosed_subset (isClosed_iInter fun k => (hcomp k).isClosed) (iInter_subset E 0)
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
      (fun n => hanti (Nat.le_succ n)) (fun n => (hconn n).nonempty) (hcomp 0)
      (fun n => (hcomp n).isClosed),
    isPreconnected_closed_iff.2 fun a b ha hb hab ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  by_contra h
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hK.inter_right ha)
    (hK.inter_right hb) (Set.disjoint_left.2 fun z h1 h2 => h ⟨z, h1.1, h1.2, h2.2⟩)
  obtain ⟨m, hm⟩ := exists_subset_nhds_of_isCompact hanti.directed_ge hcomp fun z hz =>
    (hU.union hV).mem_nhds ((hab hz).imp (fun h => haU ⟨hz, h⟩) fun h => hbV ⟨hz, h⟩)
  obtain ⟨w, -, hwU, hwV⟩ := (hconn m).isPreconnected U V hU hV hm
    ⟨x, mem_iInter.1 hx.1 m, haU hx⟩ ⟨y, mem_iInter.1 hy.1 m, hbV hy⟩
  exact Set.disjoint_left.1 hUV hwU hwV

/-! ### Part 2A: Periodic Triangle Wave -/

noncomputable def tri (t : ℝ) : ℝ := 1 - |2 * Int.fract t - 1|

lemma tri_nonneg (t : ℝ) : 0 ≤ tri t := by
  unfold tri
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  have : |2 * Int.fract t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma tri_le_one (t : ℝ) : tri t ≤ 1 := by
  unfold tri
  linarith [abs_nonneg (2 * Int.fract t - 1)]

lemma tri_zero : tri 0 = 0 := by
  unfold tri
  norm_num

lemma tri_half : tri (1 / 2) = 1 := by
  unfold tri
  have h : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract_eq_self]
    norm_num
  rw [h]
  norm_num

lemma tri_add_int (t : ℝ) (k : ℤ) : tri (t + k) = tri t := by
  unfold tri
  rw [Int.fract_add_intCast]

lemma tri_eq_two_min (t : ℝ) : tri t = 2 * min (Int.fract t) (1 - Int.fract t) := by
  unfold tri
  by_cases h : Int.fract t ≤ 1 / 2
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · push Not at h
    rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

lemma tri_le_two_abs_sub_int (t : ℝ) (m : ℤ) : tri t ≤ 2 * |t - m| := by
  rw [tri_eq_two_min]
  set k : ℤ := ⌊t⌋
  have hfk : Int.fract t = t - k := rfl
  rcases le_or_gt m k with hmk | hkm
  · have h1 : (m : ℝ) ≤ k := Int.cast_le.mpr hmk
    have h2 : Int.fract t ≤ t - m := by linarith [hfk]
    have h3 : 0 ≤ t - m := le_trans (Int.fract_nonneg t) h2
    calc 2 * min (Int.fract t) (1 - Int.fract t)
        ≤ 2 * Int.fract t := by gcongr; exact min_le_left _ _
      _ ≤ 2 * (t - m) := by linarith
      _ = 2 * |t - m| := by rw [abs_of_nonneg h3]
  · have h1 : (k : ℝ) + 1 ≤ m := by
      have : k + 1 ≤ m := hkm
      exact_mod_cast this
    have h2 : 1 - Int.fract t ≤ m - t := by linarith [hfk]
    have h3 : 0 ≤ m - t := by linarith [Int.fract_lt_one t]
    calc 2 * min (Int.fract t) (1 - Int.fract t)
        ≤ 2 * (1 - Int.fract t) := by gcongr; exact min_le_right _ _
      _ ≤ 2 * (m - t) := by linarith
      _ = 2 * |t - m| := by rw [abs_sub_comm, abs_of_nonneg h3]

lemma exists_int_tri_eq (t : ℝ) : ∃ m : ℤ, tri t = 2 * |t - m| := by
  rw [tri_eq_two_min]
  set k : ℤ := ⌊t⌋
  have hfk : Int.fract t = t - k := rfl
  by_cases h : Int.fract t ≤ 1 / 2
  · refine ⟨k, ?_⟩
    rw [min_eq_left (by linarith), hfk, abs_of_nonneg (by linarith [Int.fract_nonneg t])]
  · push Not at h
    refine ⟨k + 1, ?_⟩
    rw [min_eq_right (by linarith), hfk]
    push_cast
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one t])]
    ring

lemma tri_lipschitz (s t : ℝ) : |tri s - tri t| ≤ 2 * |s - t| := by
  rw [abs_le]
  constructor
  · obtain ⟨m, hm⟩ := exists_int_tri_eq s
    have h1 := tri_le_two_abs_sub_int t m
    have h2 : |t - m| - |s - m| ≤ |s - t| := by
      have h3 := abs_sub_abs_le_abs_sub (t - (m : ℝ)) (s - (m : ℝ))
      have heq : (t - (m : ℝ)) - (s - (m : ℝ)) = t - s := by ring
      rw [heq, abs_sub_comm t s] at h3
      exact h3
    linarith
  · obtain ⟨m, hm⟩ := exists_int_tri_eq t
    have h1 := tri_le_two_abs_sub_int s m
    have h2 : |s - m| - |t - m| ≤ |s - t| := by
      have h3 := abs_sub_abs_le_abs_sub (s - (m : ℝ)) (t - (m : ℝ))
      have heq : (s - (m : ℝ)) - (t - (m : ℝ)) = s - t := by ring
      rw [heq] at h3
      exact h3
    linarith

lemma tri_surj_half (k : ℤ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ t ∈ Set.Icc ((k : ℝ) / 2) (((k + 1 : ℤ) : ℝ) / 2), tri t = u := by
  rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · subst hq
    refine ⟨(q : ℝ) + u / 2, ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    have h1 : tri ((q : ℝ) + u / 2) = tri (u / 2) := by
      rw [add_comm]; exact tri_add_int (u / 2) q
    rw [h1]
    unfold tri
    have hf : Int.fract (u / 2) = u / 2 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hf, abs_of_nonpos (by linarith)]
    ring
  · subst hq
    refine ⟨(q : ℝ) + 1 - u / 2, ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    by_cases hu : u = 0
    · subst hu
      have h1 : (q : ℝ) + 1 - 0 / 2 = 0 + ((q + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [h1, tri_add_int, tri_zero]
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have h1 : (q : ℝ) + 1 - u / 2 = (1 - u / 2) + (q : ℝ) := by ring
      rw [h1, tri_add_int]
      unfold tri
      have hf : Int.fract (1 - u / 2) = 1 - u / 2 :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hf, abs_of_nonneg (by linarith)]
      ring

/-! ### Part 2B: Recursive Parameters for Alternating Shears -/

noncomputable def lam : ℝ := 1 / 128

lemma lam_pos : 0 < lam := by unfold lam; norm_num

noncomputable def paramRec : ℕ → ℝ × ℝ × ℝ × ℝ × ℕ
  | 0 => (lam / 8, lam / 16, 4, 1, 1)
  | n + 1 =>
    let p := paramRec n
    let α_prev := p.1
    let β_prev := p.2.1
    let γ_prev := p.2.2.1
    let μ_prev := p.2.2.2.1
    let γ_cur := (3 / 4 : ℝ) * α_prev
    let μ_cur := μ_prev * (1 + 4 * γ_prev / α_prev)
    let ν_cur := max 13 (Nat.floor (3 * μ_cur * β_prev * (2 : ℝ) ^ (n + 2) / (8 * lam)) + 1)
    let α_cur := β_prev / (4 * (ν_cur : ℝ))
    let β_cur := α_cur / 2
    (α_cur, β_cur, γ_cur, μ_cur, ν_cur)

noncomputable def α (n : ℕ) : ℝ := (paramRec n).1
noncomputable def β (n : ℕ) : ℝ := (paramRec n).2.1
noncomputable def γ (n : ℕ) : ℝ := (paramRec n).2.2.1
noncomputable def μ (n : ℕ) : ℝ := (paramRec n).2.2.2.1
noncomputable def ν (n : ℕ) : ℕ := (paramRec n).2.2.2.2

lemma α_zero : α 0 = lam / 8 := rfl
lemma β_zero : β 0 = lam / 16 := rfl
lemma γ_zero : γ 0 = 4 := rfl
lemma μ_zero : μ 0 = 1 := rfl

lemma γ_succ (n : ℕ) : γ (n + 1) = (3 / 4 : ℝ) * α n := rfl
lemma μ_succ (n : ℕ) : μ (n + 1) = μ n * (1 + 4 * γ n / α n) := rfl
lemma ν_succ_ge_13 (n : ℕ) : 13 ≤ ν (n + 1) := le_max_left _ _
lemma α_succ (n : ℕ) : α (n + 1) = β n / (4 * (ν (n + 1) : ℝ)) := rfl
lemma β_eq (n : ℕ) : β n = α n / 2 := by
  cases n with
  | zero => unfold α β paramRec; ring
  | succ n => rfl

lemma param_pos (n : ℕ) : 0 < α n ∧ 0 < β n ∧ 0 < γ n ∧ 1 ≤ μ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [α_zero]; linarith [lam_pos]
    · rw [β_zero]; linarith [lam_pos]
    · rw [γ_zero]; norm_num
    · rw [μ_zero]
  | succ n ih =>
    rcases ih with ⟨hα, hβ, hγ, hμ⟩
    have hν : (13 : ℝ) ≤ (ν (n + 1) : ℝ) := by exact_mod_cast ν_succ_ge_13 n
    have hα' : 0 < α (n + 1) := by
      rw [α_succ]
      exact div_pos hβ (by linarith)
    have hβ' : 0 < β (n + 1) := by rw [β_eq]; linarith
    have hγ' : 0 < γ (n + 1) := by rw [γ_succ]; linarith
    have hμ' : 1 ≤ μ (n + 1) := by
      rw [μ_succ]
      have hratio : 0 < 4 * γ n / α n := div_pos (by linarith) hα
      nlinarith
    exact ⟨hα', hβ', hγ', hμ'⟩

lemma α_pos (n : ℕ) : 0 < α n := (param_pos n).1
lemma β_pos (n : ℕ) : 0 < β n := (param_pos n).2.1
lemma γ_pos (n : ℕ) : 0 < γ n := (param_pos n).2.2.1
lemma μ_ge_one (n : ℕ) : 1 ≤ μ n := (param_pos n).2.2.2
lemma μ_pos (n : ℕ) : 0 < μ n := lt_of_lt_of_le zero_lt_one (μ_ge_one n)

lemma α_succ_le (n : ℕ) : α (n + 1) ≤ α n / 100 := by
  rw [α_succ, β_eq]
  have hα : 0 < α n := α_pos n
  have hν : (13 : ℝ) ≤ (ν (n + 1) : ℝ) := by exact_mod_cast ν_succ_ge_13 n
  rw [div_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

lemma α_add_le (n k : ℕ) : α (n + k) ≤ (1 / 100 : ℝ) ^ k * α n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ]
    calc α (n + k + 1) ≤ α (n + k) / 100 := α_succ_le (n + k)
      _ ≤ ((1 / 100 : ℝ) ^ k * α n) / 100 := by linarith
      _ = (1 / 100 : ℝ) ^ k * (1 / 100) * α n := by ring

lemma three_halves_mul_lt (n : ℕ) : (3 / 2 : ℝ) * μ n * α n < lam / (2 : ℝ) ^ (n + 1) := by
  cases n with
  | zero =>
    rw [μ_zero, α_zero]
    unfold lam
    norm_num
  | succ n =>
    have hν_gt : 3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2) / (8 * lam) < (ν (n + 1) : ℝ) := by
      have h1 : (Nat.floor (3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2) / (8 * lam)) + 1 : ℕ) ≤ ν (n + 1) :=
        le_max_right _ _
      have h2 : 3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2) / (8 * lam) <
          (Nat.floor (3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2) / (8 * lam)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h3 : ((Nat.floor (3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2) / (8 * lam)) : ℝ) + 1) ≤ (ν (n + 1) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hν_pos : 0 < (ν (n + 1) : ℝ) := by
      have : (13 : ℝ) ≤ (ν (n + 1) : ℝ) := by exact_mod_cast ν_succ_ge_13 n
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    rw [α_succ]
    rw [div_lt_iff₀ (by linarith [lam_pos])] at hν_gt
    rw [lt_div_iff₀ hpow_pos]
    have : (3 / 2 : ℝ) * μ (n + 1) * (β n / (4 * (ν (n + 1) : ℝ))) * (2 : ℝ) ^ (n + 2)
        = (3 * μ (n + 1) * β n * (2 : ℝ) ^ (n + 2)) / (8 * (ν (n + 1) : ℝ)) := by ring
    rw [this, div_lt_iff₀ (by linarith)]
    linarith

lemma β_eq_four_mul_ν_mul_α (n : ℕ) : β n = (4 * ν (n + 1) : ℕ) * α (n + 1) := by
  rw [α_succ]
  have hν_pos : (ν (n + 1) : ℝ) ≠ 0 := by
    have : (13 : ℝ) ≤ (ν (n + 1) : ℝ) := by exact_mod_cast ν_succ_ge_13 n
    linarith
  push_cast
  field_simp

lemma γ_le_geom (n : ℕ) : γ (n + 1) ≤ (3 / 4 : ℝ) * (1 / 100 : ℝ) ^ n * α 0 := by
  rw [γ_succ]
  have h := α_add_le 0 n
  rw [zero_add] at h
  linarith

lemma summable_γ : Summable γ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => le_of_lt (γ_pos (n + 1))) γ_le_geom ?_
  have hg : Summable (fun n : ℕ => (1 / 100 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have := (hg.mul_left (3 / 4 : ℝ)).mul_right (α 0)
  simpa [mul_assoc] using this

/-! ### Part 2C: Sawtooth Waves and Alternating Shears on ℂ -/

noncomputable def φ (n : ℕ) (x : ℝ) : ℝ := γ n * tri (2 * x / α n)

lemma φ_nonneg (n : ℕ) (x : ℝ) : 0 ≤ φ n x :=
  mul_nonneg (le_of_lt (γ_pos n)) (tri_nonneg _)

lemma φ_le_γ (n : ℕ) (x : ℝ) : φ n x ≤ γ n := by
  unfold φ
  have := tri_le_one (2 * x / α n)
  nlinarith [γ_pos n]

lemma φ_zero (n : ℕ) : φ n 0 = 0 := by
  unfold φ
  simp [tri_zero]

lemma φ_quarter (n : ℕ) : φ n (α n / 4) = γ n := by
  unfold φ
  have hα : α n ≠ 0 := ne_of_gt (α_pos n)
  have heq : 2 * (α n / 4) / α n = 1 / 2 := by field_simp; norm_num
  rw [heq, tri_half, mul_one]

lemma φ_add_period (n : ℕ) (x : ℝ) (k : ℤ) : φ n (x + k * α n) = φ n x := by
  unfold φ
  have hα : α n ≠ 0 := ne_of_gt (α_pos n)
  have heq : 2 * (x + k * α n) / α n = 2 * x / α n + ((2 * k : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [heq, tri_add_int]

lemma φ_lipschitz (n : ℕ) (x y : ℝ) : |φ n x - φ n y| ≤ (4 * γ n / α n) * |x - y| := by
  unfold φ
  have hα : 0 < α n := α_pos n
  have hγ : 0 < γ n := γ_pos n
  rw [← mul_sub, abs_mul, abs_of_pos hγ]
  have h1 := tri_lipschitz (2 * x / α n) (2 * y / α n)
  have h2 : 2 * x / α n - 2 * y / α n = (2 / α n) * (x - y) := by ring
  rw [h2, abs_mul, abs_of_pos (div_pos two_pos hα)] at h1
  calc γ n * |tri (2 * x / α n) - tri (2 * y / α n)|
      ≤ γ n * (2 * (2 / α n * |x - y|)) := by gcongr
    _ = 4 * γ n / α n * |x - y| := by ring

lemma φ_continuous (n : ℕ) : Continuous (φ n) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set L : ℝ := 4 * γ n / α n
  have hL : 0 < L := div_pos (by linarith [γ_pos n]) (α_pos n)
  refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |φ n y - φ n x| ≤ L * |y - x| := φ_lipschitz n y x
    _ < L * (ε / L) := by gcongr
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)

lemma φ_surj_quarter (n : ℕ) (k : ℤ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ γ n) :
    ∃ x ∈ Set.Icc ((k : ℝ) * (α n / 4)) (((k + 1 : ℤ) : ℝ) * (α n / 4)), φ n x = v := by
  have hα : 0 < α n := α_pos n
  have hγ : 0 < γ n := γ_pos n
  have hu0 : 0 ≤ v / γ n := div_nonneg hv0 (le_of_lt hγ)
  have hu1 : v / γ n ≤ 1 := (div_le_one hγ).mpr hv1
  obtain ⟨t, ⟨ht1, ht2⟩, htri⟩ := tri_surj_half k hu0 hu1
  refine ⟨t * (α n / 2), ⟨?_, ?_⟩, ?_⟩
  · calc (k : ℝ) * (α n / 4) = ((k : ℝ) / 2) * (α n / 2) := by ring
      _ ≤ t * (α n / 2) := by gcongr
  · calc t * (α n / 2) ≤ (((k + 1 : ℤ) : ℝ) / 2) * (α n / 2) := by gcongr
      _ = ((k + 1 : ℤ) : ℝ) * (α n / 4) := by ring
  · unfold φ
    have heq : 2 * (t * (α n / 2)) / α n = t := by field_simp
    rw [heq, htri]
    field_simp

noncomputable def shearFun (n : ℕ) (z : ℂ) : ℂ :=
  if Even n then ⟨z.re, z.im + φ n z.re⟩ else ⟨z.re + φ n z.im, z.im⟩

noncomputable def shearInvFun (n : ℕ) (z : ℂ) : ℂ :=
  if Even n then ⟨z.re, z.im - φ n z.re⟩ else ⟨z.re - φ n z.im, z.im⟩

lemma shear_continuous (n : ℕ) : Continuous (shearFun n) := by
  unfold shearFun
  split_ifs
  · have h : Continuous fun z : ℂ =>
        ((z.re : ℂ) + ((z.im + φ n z.re : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).add
        ((Complex.continuous_ofReal.comp
          (Complex.continuous_im.add ((φ_continuous n).comp Complex.continuous_re))).mul
          continuous_const)
    convert h using 1; ext z; apply Complex.ext <;> simp
  · have h : Continuous fun z : ℂ =>
        (((z.re + φ n z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (Complex.continuous_re.add ((φ_continuous n).comp Complex.continuous_im))).add
        ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
    convert h using 1; ext z; apply Complex.ext <;> simp

lemma shearInv_continuous (n : ℕ) : Continuous (shearInvFun n) := by
  unfold shearInvFun
  split_ifs
  · have h : Continuous fun z : ℂ =>
        ((z.re : ℂ) + ((z.im - φ n z.re : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).add
        ((Complex.continuous_ofReal.comp
          (Complex.continuous_im.sub ((φ_continuous n).comp Complex.continuous_re))).mul
          continuous_const)
    convert h using 1; ext z; apply Complex.ext <;> simp
  · have h : Continuous fun z : ℂ =>
        (((z.re - φ n z.im : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (Complex.continuous_re.sub ((φ_continuous n).comp Complex.continuous_im))).add
        ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
    convert h using 1; ext z; apply Complex.ext <;> simp

noncomputable def s (n : ℕ) : ℂ ≃ₜ ℂ where
  toFun := shearFun n
  invFun := shearInvFun n
  left_inv z := by
    unfold shearFun shearInvFun
    split_ifs <;> apply Complex.ext <;> simp
  right_inv z := by
    unfold shearFun shearInvFun
    split_ifs <;> apply Complex.ext <;> simp
  continuous_toFun := shear_continuous n
  continuous_invFun := shearInv_continuous n

lemma s_apply (n : ℕ) (z : ℂ) : s n z = shearFun n z := rfl

lemma s_zero (n : ℕ) : s n 0 = 0 := by
  change shearFun n 0 = 0
  unfold shearFun
  split_ifs <;> apply Complex.ext <;> simp [φ_zero]

lemma s_symm_zero (n : ℕ) : (s n).symm 0 = 0 := by
  change shearInvFun n 0 = 0
  unfold shearInvFun
  split_ifs <;> apply Complex.ext <;> simp [φ_zero]

lemma s_lipschitz (n : ℕ) (u v : ℂ) :
    dist (s n u) (s n v) ≤ (1 + 4 * γ n / α n) * dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖shearFun n u - shearFun n v‖ ≤ (1 + 4 * γ n / α n) * ‖u - v‖
  unfold shearFun
  split_ifs
  · have hdecomp : (⟨u.re, u.im + φ n u.re⟩ : ℂ) - ⟨v.re, v.im + φ n v.re⟩
        = (u - v) + ⟨0, φ n u.re - φ n v.re⟩ := by
      apply Complex.ext <;> simp; ring
    rw [hdecomp]
    have hnorm : ‖(⟨0, φ n u.re - φ n v.re⟩ : ℂ)‖ = |φ n u.re - φ n v.re| := by
      have : (⟨0, φ n u.re - φ n v.re⟩ : ℂ) = ((φ n u.re - φ n v.re : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hre : |u.re - v.re| ≤ ‖u - v‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (u - v)
    have hlip := φ_lipschitz n u.re v.re
    have hratio : 0 ≤ 4 * γ n / α n := le_of_lt (div_pos (by linarith [γ_pos n]) (α_pos n))
    calc ‖(u - v) + ⟨0, φ n u.re - φ n v.re⟩‖
        ≤ ‖u - v‖ + ‖(⟨0, φ n u.re - φ n v.re⟩ : ℂ)‖ := norm_add_le _ _
      _ = ‖u - v‖ + |φ n u.re - φ n v.re| := by rw [hnorm]
      _ ≤ ‖u - v‖ + (4 * γ n / α n) * |u.re - v.re| := by linarith
      _ ≤ ‖u - v‖ + (4 * γ n / α n) * ‖u - v‖ := by gcongr
      _ = (1 + 4 * γ n / α n) * ‖u - v‖ := by ring
  · have hdecomp : (⟨u.re + φ n u.im, u.im⟩ : ℂ) - ⟨v.re + φ n v.im, v.im⟩
        = (u - v) + ((φ n u.im - φ n v.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hdecomp]
    have him : |u.im - v.im| ≤ ‖u - v‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (u - v)
    have hlip := φ_lipschitz n u.im v.im
    have hratio : 0 ≤ 4 * γ n / α n := le_of_lt (div_pos (by linarith [γ_pos n]) (α_pos n))
    calc ‖(u - v) + ((φ n u.im - φ n v.im : ℝ) : ℂ)‖
        ≤ ‖u - v‖ + ‖((φ n u.im - φ n v.im : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖u - v‖ + |φ n u.im - φ n v.im| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖u - v‖ + (4 * γ n / α n) * |u.im - v.im| := by linarith
      _ ≤ ‖u - v‖ + (4 * γ n / α n) * ‖u - v‖ := by gcongr
      _ = (1 + 4 * γ n / α n) * ‖u - v‖ := by ring

noncomputable def G : ℕ → (ℂ ≃ₜ ℂ)
  | 0 => Homeomorph.refl ℂ
  | n + 1 => (s n).trans (G n)

noncomputable def V (n : ℕ) : ℂ ≃ₜ ℂ := (G (n + 1)).symm

lemma G_zero_apply (z : ℂ) : G 0 z = z := rfl
lemma G_succ_apply (n : ℕ) (z : ℂ) : G (n + 1) z = G n (s n z) := rfl
lemma V_zero_apply (z : ℂ) : V 0 z = (s 0).symm z := rfl
lemma V_succ_apply (n : ℕ) (z : ℂ) : V (n + 1) z = (s (n + 1)).symm (V n z) := rfl

lemma G_at_zero (n : ℕ) : G n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [G_succ_apply, s_zero, ih]

lemma V_at_zero (n : ℕ) : V n 0 = 0 := by
  have := G_at_zero (n + 1)
  exact (G (n + 1)).injective (by simp [V, this])

lemma G_lipschitz (n : ℕ) (u v : ℂ) : dist (G n u) (G n v) ≤ μ n * dist u v := by
  induction n generalizing u v with
  | zero => simp [G_zero_apply, μ_zero]
  | succ n ih =>
    rw [G_succ_apply, G_succ_apply, μ_succ]
    calc dist (G n (s n u)) (G n (s n v))
        ≤ μ n * dist (s n u) (s n v) := ih _ _
      _ ≤ μ n * ((1 + 4 * γ n / α n) * dist u v) := by
          gcongr; exact le_of_lt (μ_pos n); exact s_lipschitz n u v
      _ = μ n * (1 + 4 * γ n / α n) * dist u v := by ring

lemma dist_V_succ_le (n : ℕ) (z : ℂ) : dist (V (n + 1) z) (V n z) ≤ γ (n + 1) := by
  rw [V_succ_apply, dist_eq_norm]
  set w := V n z
  change ‖shearInvFun (n + 1) w - w‖ ≤ γ (n + 1)
  unfold shearInvFun
  split_ifs
  · have h : (⟨w.re, w.im - φ (n + 1) w.re⟩ : ℂ) - w = ((-φ (n + 1) w.re : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [h, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (φ_nonneg _ _)]
    exact φ_le_γ _ _
  · have h : (⟨w.re - φ (n + 1) w.im, w.im⟩ : ℂ) - w = ((-φ (n + 1) w.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (φ_nonneg _ _)]
    exact φ_le_γ _ _

lemma norm_V_zero_sub_le (z : ℂ) : ‖V 0 z - z‖ ≤ γ 0 := by
  rw [V_zero_apply]
  change ‖shearInvFun 0 z - z‖ ≤ γ 0
  unfold shearInvFun
  have hev : Even 0 := ⟨0, rfl⟩
  rw [if_pos hev]
  have h : (⟨z.re, z.im - φ 0 z.re⟩ : ℂ) - z = ((-φ 0 z.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (φ_nonneg _ _)]
  exact φ_le_γ _ _

/-! ### Part 2D: Grid Cells, Stars, and the Three Geometric Estimates -/

noncomputable def wx (n : ℕ) : ℝ := if Even n then α n else β n
noncomputable def wy (n : ℕ) : ℝ := if Even n then β n else α n

lemma wx_pos (n : ℕ) : 0 < wx n := by unfold wx; split_ifs <;> [exact α_pos n; exact β_pos n]
lemma wy_pos (n : ℕ) : 0 < wy n := by unfold wy; split_ifs <;> [exact β_pos n; exact α_pos n]

lemma wx_add_wy (n : ℕ) : wx n + wy n = (3 / 2 : ℝ) * α n := by
  unfold wx wy
  split_ifs <;> rw [β_eq] <;> ring

def R (n : ℕ) (i j : ℤ) : Set ℂ :=
  {z : ℂ | (i : ℝ) * wx n ≤ z.re ∧ z.re ≤ ((i + 1 : ℤ) : ℝ) * wx n ∧
           (j : ℝ) * wy n ≤ z.im ∧ z.im ≤ ((j + 1 : ℤ) : ℝ) * wy n}

def block3 (n : ℕ) (i j : ℤ) : Set ℂ :=
  {z : ℂ | ((i - 1 : ℤ) : ℝ) * wx n ≤ z.re ∧ z.re ≤ ((i + 2 : ℤ) : ℝ) * wx n ∧
           ((j - 1 : ℤ) : ℝ) * wy n ≤ z.im ∧ z.im ≤ ((j + 2 : ℤ) : ℝ) * wy n}

def D (n : ℕ) (i j : ℤ) : Set ℂ := (G (n + 1)) '' R n i j
def star (n : ℕ) (i j : ℤ) : Set ℂ := (G (n + 1)) '' block3 n i j

noncomputable def gridIdx (n : ℕ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / wx n⌋, ⌊z.im / wy n⌋)

lemma mem_R_gridIdx (n : ℕ) (z : ℂ) : z ∈ R n (gridIdx n z).1 (gridIdx n z).2 := by
  unfold R gridIdx
  have hwx := wx_pos n
  have hwy := wy_pos n
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hwx).mp (Int.floor_le (z.re / wx n))
  · push_cast
    exact le_of_lt ((div_lt_iff₀ hwx).mp (Int.lt_floor_add_one (z.re / wx n)))
  · exact (le_div_iff₀ hwy).mp (Int.floor_le (z.im / wy n))
  · push_cast
    exact le_of_lt ((div_lt_iff₀ hwy).mp (Int.lt_floor_add_one (z.im / wy n)))

lemma mem_D_gridIdx (n : ℕ) (x : ℂ) :
    x ∈ D n (gridIdx n (V n x)).1 (gridIdx n (V n x)).2 := by
  exact ⟨V n x, mem_R_gridIdx n (V n x), (G (n + 1)).apply_symm_apply x⟩

lemma R_subset_block3 {n : ℕ} {i j i' j' : ℤ} (hi : |i' - i| ≤ 1) (hj : |j' - j| ≤ 1) :
    R n i' j' ⊆ block3 n i j := by
  intro z hz
  rcases hz with ⟨h1, h2, h3, h4⟩
  have hwx := wx_pos n
  have hwy := wy_pos n
  rw [abs_le] at hi hj
  have hi1 : ((i - 1 : ℤ) : ℝ) ≤ (i' : ℝ) := by exact_mod_cast (by omega : i - 1 ≤ i')
  have hi2 : ((i' + 1 : ℤ) : ℝ) ≤ ((i + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : i' + 1 ≤ i + 2)
  have hj1 : ((j - 1 : ℤ) : ℝ) ≤ (j' : ℝ) := by exact_mod_cast (by omega : j - 1 ≤ j')
  have hj2 : ((j' + 1 : ℤ) : ℝ) ≤ ((j + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ j + 2)
  exact ⟨le_trans (by gcongr) h1, le_trans h2 (by gcongr),
         le_trans (by gcongr) h3, le_trans h4 (by gcongr)⟩

lemma D_subset_star {n : ℕ} {i j i' j' : ℤ} (hi : |i' - i| ≤ 1) (hj : |j' - j| ≤ 1) :
    D n i' j' ⊆ star n i j :=
  image_mono (R_subset_block3 hi hj)

lemma mem_block3_iff_exists_R {n : ℕ} {i j : ℤ} {z : ℂ} :
    z ∈ block3 n i j ↔ ∃ i' j' : ℤ, |i' - i| ≤ 1 ∧ |j' - j| ≤ 1 ∧ z ∈ R n i' j' := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hwx := wx_pos n
    have hwy := wy_pos n
    have hi' : ∃ i' : ℤ, |i' - i| ≤ 1 ∧ (i' : ℝ) * wx n ≤ z.re ∧ z.re ≤ ((i' + 1 : ℤ) : ℝ) * wx n := by
      by_cases c1 : z.re ≤ (i : ℝ) * wx n
      · exact ⟨i - 1, by simp, h1, by push_cast; linarith⟩
      · by_cases c2 : z.re ≤ ((i + 1 : ℤ) : ℝ) * wx n
        · exact ⟨i, by simp, le_of_not_ge c1, c2⟩
        · exact ⟨i + 1, by simp, le_of_not_ge c2, by push_cast at h2 ⊢; linarith⟩
    have hj' : ∃ j' : ℤ, |j' - j| ≤ 1 ∧ (j' : ℝ) * wy n ≤ z.im ∧ z.im ≤ ((j' + 1 : ℤ) : ℝ) * wy n := by
      by_cases c1 : z.im ≤ (j : ℝ) * wy n
      · exact ⟨j - 1, by simp, h3, by push_cast; linarith⟩
      · by_cases c2 : z.im ≤ ((j + 1 : ℤ) : ℝ) * wy n
        · exact ⟨j, by simp, le_of_not_ge c1, c2⟩
        · exact ⟨j + 1, by simp, le_of_not_ge c2, by push_cast at h4 ⊢; linarith⟩
    obtain ⟨i', hi1, hi2, hi3⟩ := hi'
    obtain ⟨j', hj1, hj2, hj3⟩ := hj'
    exact ⟨i', j', hi1, hj1, hi2, hi3, hj2, hj3⟩
  · rintro ⟨i', j', hi, hj, hz⟩
    exact R_subset_block3 hi hj hz

lemma block3_isCompact (n : ℕ) (i j : ℤ) : IsCompact (block3 n i j) := by
  have heq : block3 n i j =
      Complex.equivRealProdLm.symm '' (Set.Icc (((i - 1 : ℤ) : ℝ) * wx n) (((i + 2 : ℤ) : ℝ) * wx n) ×ˢ
        Set.Icc (((j - 1 : ℤ) : ℝ) * wy n) (((j + 2 : ℤ) : ℝ) * wy n)) := by
    ext z
    simp only [block3, Set.mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
    · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      exact ⟨h1, h2, h3, h4⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

lemma block3_isConnected (n : ℕ) (i j : ℤ) : IsConnected (block3 n i j) := by
  have hwx := wx_pos n
  have hwy := wy_pos n
  have heq : block3 n i j =
      Complex.equivRealProdLm.symm '' (Set.Icc (((i - 1 : ℤ) : ℝ) * wx n) (((i + 2 : ℤ) : ℝ) * wx n) ×ˢ
        Set.Icc (((j - 1 : ℤ) : ℝ) * wy n) (((j + 2 : ℤ) : ℝ) * wy n)) := by
    ext z
    simp only [block3, Set.mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
    · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      exact ⟨h1, h2, h3, h4⟩
  rw [heq]
  have h1 : (((i - 1 : ℤ) : ℝ) * wx n) ≤ (((i + 2 : ℤ) : ℝ) * wx n) := by
    push_cast; nlinarith
  have h2 : (((j - 1 : ℤ) : ℝ) * wy n) ≤ (((j + 2 : ℤ) : ℝ) * wy n) := by
    push_cast; nlinarith
  exact ((isConnected_Icc h1).prod (isConnected_Icc h2)).image _
    Complex.equivRealProdCLM.symm.continuous.continuousOn

lemma star_isCompact (n : ℕ) (i j : ℤ) : IsCompact (star n i j) :=
  (block3_isCompact n i j).image (G (n + 1)).continuous

lemma star_isConnected (n : ℕ) (i j : ℤ) : IsConnected (star n i j) :=
  (block3_isConnected n i j).image _ (G (n + 1)).continuous.continuousOn

lemma D_inter_iff {n : ℕ} {i j i' j' : ℤ} :
    (D n i j ∩ D n i' j').Nonempty ↔ |i - i'| ≤ 1 ∧ |j - j'| ≤ 1 := by
  constructor
  · rintro ⟨w, ⟨z1, hz1, rfl⟩, ⟨z2, hz2, h2⟩⟩
    have hz : z2 = z1 := (G (n + 1)).injective h2
    subst hz
    have hwx := wx_pos n
    have hwy := wy_pos n
    have hi1 : (i : ℝ) ≤ (i' : ℝ) + 1 := by
      have : (i : ℝ) * wx n ≤ ((i' + 1 : ℤ) : ℝ) * wx n := le_trans hz1.1 hz2.2.1
      have := le_of_mul_le_mul_right this hwx
      push_cast at this; linarith
    have hi2 : (i' : ℝ) ≤ (i : ℝ) + 1 := by
      have : (i' : ℝ) * wx n ≤ ((i + 1 : ℤ) : ℝ) * wx n := le_trans hz2.1 hz1.2.1
      have := le_of_mul_le_mul_right this hwx
      push_cast at this; linarith
    have hj1 : (j : ℝ) ≤ (j' : ℝ) + 1 := by
      have : (j : ℝ) * wy n ≤ ((j' + 1 : ℤ) : ℝ) * wy n := le_trans hz1.2.2.1 hz2.2.2.2
      have := le_of_mul_le_mul_right this hwy
      push_cast at this; linarith
    have hj2 : (j' : ℝ) ≤ (j : ℝ) + 1 := by
      have : (j' : ℝ) * wy n ≤ ((j + 1 : ℤ) : ℝ) * wy n := le_trans hz2.2.2.1 hz1.2.2.2
      have := le_of_mul_le_mul_right this hwy
      push_cast at this; linarith
    have hi1' : i ≤ i' + 1 := by exact_mod_cast hi1
    have hi2' : i' ≤ i + 1 := by exact_mod_cast hi2
    have hj1' : j ≤ j' + 1 := by exact_mod_cast hj1
    have hj2' : j' ≤ j + 1 := by exact_mod_cast hj2
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨hi, hj⟩
    rw [abs_le] at hi hj
    refine ⟨G (n + 1) ⟨((max i i' : ℤ) : ℝ) * wx n, ((max j j' : ℤ) : ℝ) * wy n⟩, ?_, ?_⟩
    · refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left i i') (le_of_lt (wx_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le (by omega) (by omega : i' ≤ i + 1)) (le_of_lt (wx_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left j j') (le_of_lt (wy_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le (by omega) (by omega : j' ≤ j + 1)) (le_of_lt (wy_pos n))
    · refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right i i') (le_of_lt (wx_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le (by omega : i ≤ i' + 1) (by omega)) (le_of_lt (wx_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right j j') (le_of_lt (wy_pos n))
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le (by omega : j ≤ j' + 1) (by omega)) (le_of_lt (wy_pos n))

-- Estimate 1: Four-star containment!
lemma four_star_subset {n : ℕ} {i j p₀ q₀ p q : ℤ}
    (hmeet : (D (n + 1) p₀ q₀ ∩ D n i j).Nonempty)
    (hp : |p - p₀| ≤ 3) (hq : |q - q₀| ≤ 3) :
    D (n + 1) p q ⊆ star n i j := by
  rintro _ ⟨z, ⟨hz1, hz2, hz3, hz4⟩, rfl⟩
  refine ⟨s (n + 1) z, ?_, rfl⟩
  obtain ⟨_, ⟨z₀, ⟨h01, h02, h03, h04⟩, h₀⟩, ⟨u₀, ⟨hu1, hu2, hu3, hu4⟩, h₁⟩⟩ := hmeet
  rw [G_succ_apply] at h₀
  obtain rfl : s (n + 1) z₀ = u₀ := (G (n + 1)).injective (h₀.trans h₁.symm)
  rw [abs_le] at hp hq
  have := mul_le_mul_of_nonneg_right (Int.cast_le.2 (by omega : p₀ - 3 ≤ p) : ((p₀ - 3 : ℤ) : ℝ) ≤ p)
    (wx_pos (n + 1)).le
  have := mul_le_mul_of_nonneg_right (Int.cast_le.2 (by omega : p + 1 ≤ p₀ + 4) :
    ((p + 1 : ℤ) : ℝ) ≤ ((p₀ + 4 : ℤ) : ℝ)) (wx_pos (n + 1)).le
  have := mul_le_mul_of_nonneg_right (Int.cast_le.2 (by omega : q₀ - 3 ≤ q) : ((q₀ - 3 : ℤ) : ℝ) ≤ q)
    (wy_pos (n + 1)).le
  have := mul_le_mul_of_nonneg_right (Int.cast_le.2 (by omega : q + 1 ≤ q₀ + 4) :
    ((q + 1 : ℤ) : ℝ) ≤ ((q₀ + 4 : ℤ) : ℝ)) (wy_pos (n + 1)).le
  have := α_succ_le n; have := β_eq (n + 1); have := γ_succ n; have := β_eq n
  have := α_pos (n + 1); have := α_pos n
  have := φ_nonneg (n + 1) z.re; have := φ_le_γ (n + 1) z.re
  have := φ_nonneg (n + 1) z.im; have := φ_le_γ (n + 1) z.im
  have := φ_nonneg (n + 1) z₀.re; have := φ_le_γ (n + 1) z₀.re
  have := φ_nonneg (n + 1) z₀.im; have := φ_le_γ (n + 1) z₀.im
  by_cases h : Even n <;>
    simp only [block3, Set.mem_ofPred_eq, s_apply, shearFun, wx, wy, Nat.even_add_one, h,
      if_true, if_false, not_true, not_false_eq_true] at * <;> push_cast at * <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

-- Estimate 2: Adjacent cells in D_n are within lam / 2^(n+1)!
lemma neighbor_approx {n : ℕ} {i j i' j' : ℤ} (hi : |i' - i| ≤ 1) (hj : |j' - j| ≤ 1)
    {p : ℂ} (hp : p ∈ D n i j) :
    ∃ q ∈ D n i' j', dist p q < lam / (2 : ℝ) ^ (n + 1) := by
  rcases hp with ⟨z, hz, rfl⟩
  let δ : ℂ := ⟨((i' - i : ℤ) : ℝ) * wx n, ((j' - j : ℤ) : ℝ) * wy n⟩
  have hz' : z + δ ∈ R n i' j' := by
    rcases hz with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [δ, Complex.add_re, Complex.add_im] <;> push_cast at * <;> linarith
  refine ⟨G (n + 1) (z + δ), ⟨z + δ, hz', rfl⟩, ?_⟩
  rw [G_succ_apply, G_succ_apply]
  have hs_shift : s n (z + δ) = s n z + δ := by
    change shearFun n (z + δ) = shearFun n z + δ
    unfold shearFun
    split_ifs with hev
    · have hwx : wx n = α n := by unfold wx; rw [if_pos hev]
      apply Complex.ext
      · simp [δ]
      · simp only [δ, Complex.add_re, Complex.add_im, hwx]
        rw [φ_add_period]
        ring
    · have hwy : wy n = α n := by unfold wy; rw [if_neg hev]
      apply Complex.ext
      · simp only [δ, Complex.add_re, Complex.add_im, hwy]
        rw [φ_add_period]
        ring
      · simp [δ]
  rw [hs_shift]
  have hdist_δ : dist (s n z) (s n z + δ) ≤ wx n + wy n := by
    rw [dist_eq_norm]
    have heq : s n z - (s n z + δ) = -δ := by ring
    rw [heq, norm_neg]
    have hsplit : δ = (δ.re : ℂ) + (δ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    have h1 : ‖δ‖ ≤ |δ.re| + |δ.im| := by
      calc ‖δ‖ = ‖(δ.re : ℂ) + (δ.im : ℂ) * Complex.I‖ := by rw [← hsplit]
        _ ≤ ‖(δ.re : ℂ)‖ + ‖(δ.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |δ.re| + |δ.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have hre : |δ.re| ≤ wx n := by
      change |((i' - i : ℤ) : ℝ) * wx n| ≤ wx n
      rw [abs_mul, abs_of_pos (wx_pos n)]
      have : |((i' - i : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hi
      nlinarith [wx_pos n]
    have him : |δ.im| ≤ wy n := by
      change |((j' - j : ℤ) : ℝ) * wy n| ≤ wy n
      rw [abs_mul, abs_of_pos (wy_pos n)]
      have : |((j' - j : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hj
      nlinarith [wy_pos n]
    linarith
  calc dist (G n (s n z)) (G n (s n z + δ))
      ≤ μ n * dist (s n z) (s n z + δ) := G_lipschitz n _ _
    _ ≤ μ n * (wx n + wy n) := by gcongr; exact le_of_lt (μ_pos n)
    _ = (3 / 2 : ℝ) * μ n * α n := by rw [wx_add_wy]; ring
    _ < lam / (2 : ℝ) ^ (n + 1) := three_halves_mul_lt n

-- Estimate 3: Predecessor approximation (split by parity for fast compilation)!
lemma dist_le_of_re_im {z w : ℂ} {a b : ℝ} (h1 : |z.re - w.re| ≤ a) (h2 : |z.im - w.im| ≤ b) :
    dist z w ≤ a + b := by
  rw [dist_eq_norm]; exact (Complex.norm_le_abs_re_add_abs_im (z - w)).trans (add_le_add h1 h2)

lemma predecessor_approx_even {n : ℕ} (hev : Even n) (p q : ℤ) :
    ∃ i j : ℤ, (D n i j ∩ D (n + 1) p q).Nonempty ∧
      ∀ x ∈ D n i j, ∃ y ∈ D (n + 1) p q, dist x y < lam / (2 : ℝ) ^ (n + 1) := by
  have hαn := α_pos n
  have hα1 := α_pos (n + 1)
  have hβ1 := β_pos (n + 1)
  have hγ1 := γ_succ n
  have hβ_div := β_eq_four_mul_ν_mul_α n
  have hodd1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one]
  have hwx_n : wx n = α n := if_pos hev
  have hwy_n : wy n = β n := if_pos hev
  have hwx_1 : wx (n + 1) = β (n + 1) := if_neg hodd1
  have hwy_1 : wy (n + 1) = α (n + 1) := if_neg hodd1
  have hM : (0 : ℤ) < (4 * ν (n + 1) : ℕ) := by have := ν_succ_ge_13 n; omega
  have hband_lo : ((q / (4 * ν (n + 1) : ℕ) : ℤ) : ℝ) * β n ≤ (q : ℝ) * α (n + 1) := by
    rw [hβ_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.ediv_mul_le q hM.ne') hα1.le
  have hband_hi : ((q + 1 : ℤ) : ℝ) * α (n + 1) ≤ ((q / (4 * ν (n + 1) : ℕ) + 1 : ℤ) : ℝ) * β n := by
    rw [hβ_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.add_one_le_iff.2 (Int.lt_ediv_add_one_mul_self q hM)) hα1.le
  set a : ℝ := (p : ℝ) * β (n + 1) with ha
  set k : ℤ := ⌈4 * a / α n⌉
  have h4 : 4 * a / α n * α n = 4 * a := div_mul_cancel₀ _ hαn.ne'
  have hk_lo : a ≤ (k : ℝ) * (α n / 4) := by nlinarith [Int.le_ceil (4 * a / α n)]
  have hk_hi : ((k + 1 : ℤ) : ℝ) * (α n / 4) ≤ ((p + 1 : ℤ) : ℝ) * β (n + 1) + γ (n + 1) := by
    push_cast; nlinarith [Int.ceil_lt_add_one (4 * a / α n)]
  have h1 : (4 * (k / 4 : ℤ) : ℝ) ≤ k := by exact_mod_cast (by omega : 4 * (k / 4) ≤ k)
  have h2 : (k + 1 : ℝ) ≤ 4 * ((k / 4 : ℤ) + 1 : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 4 * (k / 4 + 1))
  have hi_lo : ((k / 4 : ℤ) : ℝ) * α n ≤ (k : ℝ) * (α n / 4) := by nlinarith
  have hi_hi : ((k + 1 : ℤ) : ℝ) * (α n / 4) ≤ ((k / 4 + 1 : ℤ) : ℝ) * α n := by push_cast; nlinarith
  have hproj : ∀ u : ℝ, a ≤ u → u ≤ ((p + 1 : ℤ) : ℝ) * β (n + 1) + γ (n + 1) →
      ∃ z' ∈ R (n + 1) p q, (s (n + 1) z').re = u := by
    intro u hu1 hu2
    push_cast at hu2
    obtain ⟨y, ⟨hy1, hy2⟩, hφy⟩ := φ_surj_quarter (n + 1) (4 * q) (v := min (u - a) (γ (n + 1)))
      (le_min (by linarith) (γ_pos _).le) (min_le_right _ _)
    have := le_min (by linarith : u - ((p : ℝ) + 1) * β (n + 1) ≤ u - a)
      (by linarith : u - ((p : ℝ) + 1) * β (n + 1) ≤ γ (n + 1))
    have := min_le_left (u - a) (γ (n + 1))
    refine ⟨⟨u - min (u - a) (γ (n + 1)), y⟩, ?_, ?_⟩
    · simp only [R, mem_ofPred_eq, hwx_1, hwy_1]
      push_cast at *
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp [s_apply, shearFun, hodd1, hφy]
  refine ⟨k / 4, q / (4 * ν (n + 1) : ℕ), ?_, ?_⟩
  · obtain ⟨z', hz', hre⟩ := hproj (k * (α n / 4)) hk_lo (by push_cast at hk_hi ⊢; linarith)
    refine ⟨G (n + 2) z', ⟨s (n + 1) z', ?_, rfl⟩, z', hz', rfl⟩
    rcases hz' with ⟨-, -, h5, h6⟩
    simp only [R, mem_ofPred_eq, hre, hwx_n, hwy_n, hwy_1] at *
    simp only [s_apply, shearFun, hodd1, if_false]
    push_cast at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro _ ⟨z, ⟨hz1, hz2, hz3, hz4⟩, rfl⟩
    obtain ⟨x', ⟨hx'1, hx'2⟩, hφx'⟩ :=
      φ_surj_quarter n k (v := φ n z.re) (φ_nonneg n z.re) (φ_le_γ n z.re)
    obtain ⟨z', hz', hre'⟩ := hproj x' (hk_lo.trans hx'1) (hx'2.trans hk_hi)
    refine ⟨G (n + 2) z', ⟨z', hz', rfl⟩, ?_⟩
    obtain ⟨-, -, h5, h6⟩ := hz'
    rw [G_succ_apply, G_succ_apply, G_succ_apply]
    simp only [s_apply, shearFun, hodd1, if_false] at hre'
    have hd : dist (s n z) (s n (s (n + 1) z')) ≤ α n + β n := by
      simp only [s_apply, shearFun, hodd1, hev, if_false, if_true, hre', hφx']
      simp only [hwx_n, hwy_n, hwy_1] at *
      push_cast at *
      apply dist_le_of_re_im <;> rw [abs_le] <;> constructor <;> dsimp only <;> linarith
    nlinarith [G_lipschitz n (s n z) (s n (s (n + 1) z')), μ_pos n, three_halves_mul_lt n, β_eq n]

lemma predecessor_approx_odd {n : ℕ} (hodd : Odd n) (p q : ℤ) :
    ∃ i j : ℤ, (D n i j ∩ D (n + 1) p q).Nonempty ∧
      ∀ x ∈ D n i j, ∃ y ∈ D (n + 1) p q, dist x y < lam / (2 : ℝ) ^ (n + 1) := by
  have hαn := α_pos n
  have hα1 := α_pos (n + 1)
  have hβ1 := β_pos (n + 1)
  have hγ1 := γ_succ n
  have hβ_div := β_eq_four_mul_ν_mul_α n
  have hev1 : Even (n + 1) := hodd.add_one
  have hev : ¬ Even n := Nat.not_even_iff_odd.2 hodd
  have hwx_n : wx n = β n := if_neg hev
  have hwy_n : wy n = α n := if_neg hev
  have hwx_1 : wx (n + 1) = α (n + 1) := if_pos hev1
  have hwy_1 : wy (n + 1) = β (n + 1) := if_pos hev1
  have hM : (0 : ℤ) < (4 * ν (n + 1) : ℕ) := by have := ν_succ_ge_13 n; omega
  have hband_lo : ((p / (4 * ν (n + 1) : ℕ) : ℤ) : ℝ) * β n ≤ (p : ℝ) * α (n + 1) := by
    rw [hβ_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.ediv_mul_le p hM.ne') hα1.le
  have hband_hi : ((p + 1 : ℤ) : ℝ) * α (n + 1) ≤ ((p / (4 * ν (n + 1) : ℕ) + 1 : ℤ) : ℝ) * β n := by
    rw [hβ_div, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Int.add_one_le_iff.2 (Int.lt_ediv_add_one_mul_self p hM)) hα1.le
  set a : ℝ := (q : ℝ) * β (n + 1) with ha
  set k : ℤ := ⌈4 * a / α n⌉
  have h4 : 4 * a / α n * α n = 4 * a := div_mul_cancel₀ _ hαn.ne'
  have hk_lo : a ≤ (k : ℝ) * (α n / 4) := by nlinarith [Int.le_ceil (4 * a / α n)]
  have hk_hi : ((k + 1 : ℤ) : ℝ) * (α n / 4) ≤ ((q + 1 : ℤ) : ℝ) * β (n + 1) + γ (n + 1) := by
    push_cast; nlinarith [Int.ceil_lt_add_one (4 * a / α n)]
  have h1 : (4 * (k / 4 : ℤ) : ℝ) ≤ k := by exact_mod_cast (by omega : 4 * (k / 4) ≤ k)
  have h2 : (k + 1 : ℝ) ≤ 4 * ((k / 4 : ℤ) + 1 : ℝ) := by
    exact_mod_cast (by omega : k + 1 ≤ 4 * (k / 4 + 1))
  have hi_lo : ((k / 4 : ℤ) : ℝ) * α n ≤ (k : ℝ) * (α n / 4) := by nlinarith
  have hi_hi : ((k + 1 : ℤ) : ℝ) * (α n / 4) ≤ ((k / 4 + 1 : ℤ) : ℝ) * α n := by push_cast; nlinarith
  have hproj : ∀ u : ℝ, a ≤ u → u ≤ ((q + 1 : ℤ) : ℝ) * β (n + 1) + γ (n + 1) →
      ∃ z' ∈ R (n + 1) p q, (s (n + 1) z').im = u := by
    intro u hu1 hu2
    push_cast at hu2
    obtain ⟨y, ⟨hy1, hy2⟩, hφy⟩ := φ_surj_quarter (n + 1) (4 * p) (v := min (u - a) (γ (n + 1)))
      (le_min (by linarith) (γ_pos _).le) (min_le_right _ _)
    have := le_min (by linarith : u - ((q : ℝ) + 1) * β (n + 1) ≤ u - a)
      (by linarith : u - ((q : ℝ) + 1) * β (n + 1) ≤ γ (n + 1))
    have := min_le_left (u - a) (γ (n + 1))
    refine ⟨⟨y, u - min (u - a) (γ (n + 1))⟩, ?_, ?_⟩
    · simp only [R, mem_ofPred_eq, hwx_1, hwy_1]
      push_cast at *
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · simp [s_apply, shearFun, hev1, hφy]
  refine ⟨p / (4 * ν (n + 1) : ℕ), k / 4, ?_, ?_⟩
  · obtain ⟨z', hz', hre⟩ := hproj (k * (α n / 4)) hk_lo (by push_cast at hk_hi ⊢; linarith)
    refine ⟨G (n + 2) z', ⟨s (n + 1) z', ?_, rfl⟩, z', hz', rfl⟩
    rcases hz' with ⟨h5, h6, -, -⟩
    simp only [R, mem_ofPred_eq, hre, hwx_n, hwy_n, hwx_1] at *
    simp only [s_apply, shearFun, hev1, if_true]
    push_cast at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro _ ⟨z, ⟨hz1, hz2, hz3, hz4⟩, rfl⟩
    obtain ⟨x', ⟨hx'1, hx'2⟩, hφx'⟩ :=
      φ_surj_quarter n k (v := φ n z.im) (φ_nonneg n z.im) (φ_le_γ n z.im)
    obtain ⟨z', hz', hre'⟩ := hproj x' (hk_lo.trans hx'1) (hx'2.trans hk_hi)
    refine ⟨G (n + 2) z', ⟨z', hz', rfl⟩, ?_⟩
    obtain ⟨h5, h6, -, -⟩ := hz'
    rw [G_succ_apply, G_succ_apply, G_succ_apply]
    simp only [s_apply, shearFun, hev1, if_true] at hre'
    have hd : dist (s n z) (s n (s (n + 1) z')) ≤ β n + α n := by
      simp only [s_apply, shearFun, hev1, hev, if_false, if_true, hre', hφx']
      simp only [hwx_n, hwy_n, hwx_1] at *
      push_cast at *
      apply dist_le_of_re_im <;> rw [abs_le] <;> constructor <;> dsimp only <;> linarith
    nlinarith [G_lipschitz n (s n z) (s n (s (n + 1) z')), μ_pos n, three_halves_mul_lt n, β_eq n]

lemma predecessor_approx (n : ℕ) (p q : ℤ) :
    ∃ i j : ℤ, (D n i j ∩ D (n + 1) p q).Nonempty ∧
      ∀ x ∈ D n i j, ∃ y ∈ D (n + 1) p q, dist x y < lam / (2 : ℝ) ^ (n + 1) := by
  rcases Nat.even_or_odd n with hev | hodd
  · exact predecessor_approx_even hev p q
  · exact predecessor_approx_odd hodd p q

/-! ### Part 2E: Continuous Decomposition Fibers `κ x` and Uniform Limit `ψ` -/

noncomputable def idx (n : ℕ) (x : ℂ) : ℤ × ℤ := gridIdx n (V n x)
def cell (n : ℕ) (x : ℂ) : Set ℂ := D n (idx n x).1 (idx n x).2
def E (n : ℕ) (x : ℂ) : Set ℂ := star n (idx n x).1 (idx n x).2
def κ (x : ℂ) : Set ℂ := ⋂ n, E n x

lemma mem_cell (n : ℕ) (x : ℂ) : x ∈ cell n x := mem_D_gridIdx n x

lemma cell_subset_E (n : ℕ) (x : ℂ) : cell n x ⊆ E n x :=
  D_subset_star (by simp) (by simp)

lemma mem_E (n : ℕ) (x : ℂ) : x ∈ E n x := cell_subset_E n x (mem_cell n x)

lemma mem_κ (x : ℂ) : x ∈ κ x := mem_iInter.mpr fun n => mem_E n x

lemma E_succ_subset (n : ℕ) (x : ℂ) : E (n + 1) x ⊆ E n x := by
  rintro y ⟨w, hw, rfl⟩
  rw [mem_block3_iff_exists_R] at hw
  obtain ⟨p, q, hp, hq, hwpq⟩ := hw
  have hmeet : (cell (n + 1) x ∩ cell n x).Nonempty := ⟨x, mem_cell (n + 1) x, mem_cell n x⟩
  exact four_star_subset hmeet (le_trans hp (by norm_num)) (le_trans hq (by norm_num)) ⟨w, hwpq, rfl⟩

lemma E_antitone (x : ℂ) : Antitone (fun n => E n x) :=
  antitone_nat_of_succ_le (fun n => E_succ_subset n x)

lemma E_isCompact (n : ℕ) (x : ℂ) : IsCompact (E n x) := star_isCompact n _ _

lemma E_isConnected (n : ℕ) (x : ℂ) : IsConnected (E n x) := star_isConnected n _ _

lemma κ_isConnected (x : ℂ) : IsConnected (κ x) :=
  isConnected_iInter_of_antitone (E_antitone x) (fun n => E_isCompact n x) (fun n => E_isConnected n x)

lemma cell_step_approx (n : ℕ) (x : ℂ) {z : ℂ} (hz : z ∈ cell n x) :
    ∃ w ∈ cell (n + 1) x, dist z w < 3 * lam / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨i₁, j₁, hmeet1, hpred⟩ := predecessor_approx n (idx (n + 1) x).1 (idx (n + 1) x).2
  obtain ⟨v, hv1, hvcell⟩ := hmeet1
  have hvE : v ∈ E n x := E_succ_subset n x (cell_subset_E (n + 1) x hvcell)
  rcases hvE with ⟨u, hu, rfl⟩
  rw [mem_block3_iff_exists_R] at hu
  obtain ⟨i₂, j₂, hi₂, hj₂, hu2⟩ := hu
  have hmeet12 : (D n i₁ j₁ ∩ D n i₂ j₂).Nonempty := ⟨G (n + 1) u, hv1, ⟨u, hu2, rfl⟩⟩
  obtain ⟨hi12, hj12⟩ := D_inter_iff.mp hmeet12
  obtain ⟨z₁, hz₁, hd1⟩ := neighbor_approx hi₂ hj₂ hz
  have hi21 : |i₁ - i₂| ≤ 1 := hi12
  have hj21 : |j₁ - j₂| ≤ 1 := hj12
  obtain ⟨z₂, hz₂, hd2⟩ := neighbor_approx hi21 hj21 hz₁
  obtain ⟨w, hw, hd3⟩ := hpred z₂ hz₂
  refine ⟨w, hw, ?_⟩
  have h3 : 3 * lam / (2 : ℝ) ^ (n + 1) =
      lam / (2 : ℝ) ^ (n + 1) + lam / (2 : ℝ) ^ (n + 1) + lam / (2 : ℝ) ^ (n + 1) := by ring
  linarith [dist_triangle z z₁ z₂, dist_triangle z z₂ w]

lemma cell_approx_κ (n : ℕ) (x : ℂ) {z : ℂ} (hz : z ∈ cell n x) :
    ∃ q ∈ κ x, dist z q ≤ 3 * lam / (2 : ℝ) ^ n := by
  let step : (k : ℕ) → (u : {v : ℂ // v ∈ cell (n + k) x}) →
      {v : ℂ // v ∈ cell (n + (k + 1)) x ∧ dist u.1 v < 3 * lam / (2 : ℝ) ^ (n + k + 1)} :=
    fun k u =>
      let h := cell_step_approx (n + k) x u.2
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let seq : (k : ℕ) → {u : ℂ // u ∈ cell (n + k) x} :=
    Nat.rec ⟨z, hz⟩ (fun k u => ⟨(step k u).1, (step k u).2.1⟩)
  have hseq0 : (seq 0).1 = z := rfl
  have hstep_dist : ∀ k, dist (seq k).1 (seq (k + 1)).1 ≤ (3 * lam / (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hlt : dist (seq k).1 (seq (k + 1)).1 < 3 * lam / (2 : ℝ) ^ (n + k + 1) := (step k (seq k)).2.2
    have heq : 3 * lam / (2 : ℝ) ^ (n + k + 1) = (3 * lam / (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by
      have hpow : (2 : ℝ) ^ (n + k + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, one_div, inv_pow]
      ring
    linarith
  have hcauchy : CauchySeq (fun k => (seq k).1) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (3 * lam / (2 : ℝ) ^ (n + 1)) (by norm_num) hstep_dist
  obtain ⟨q, hq_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨q, ?_, ?_⟩
  · rw [κ, mem_iInter]
    intro m
    have hev : ∀ᶠ k in atTop, (seq k).1 ∈ E m x := by
      rw [eventually_atTop]
      refine ⟨m, fun k hk => ?_⟩
      exact E_antitone x (by omega : m ≤ n + k) (cell_subset_E (n + k) x (seq k).2)
    exact (E_isCompact m x).isClosed.mem_of_tendsto hq_lim hev
  · have hbound : ∀ k, dist z (seq k).1 ≤ 3 * lam / (2 : ℝ) ^ n := by
      intro k
      have h0 := dist_le_range_sum_dist (fun j => (seq j).1) k
      have hsum : ∑ i ∈ Finset.range k, dist (seq i).1 (seq (i + 1)).1
          ≤ ∑ i ∈ Finset.range k, (3 * lam / (2 : ℝ) ^ (n + 1)) * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => hstep_dist i
      rw [← Finset.mul_sum] at hsum
      have hgeom : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        have hrew : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
        linarith
      have hcoeff : 0 ≤ 3 * lam / (2 : ℝ) ^ (n + 1) := by
        have := lam_pos; positivity
      have hmul : (3 * lam / (2 : ℝ) ^ (n + 1)) * (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i)
          ≤ (3 * lam / (2 : ℝ) ^ (n + 1)) * 2 :=
        mul_le_mul_of_nonneg_left hgeom hcoeff
      have heq : (3 * lam / (2 : ℝ) ^ (n + 1)) * 2 = 3 * lam / (2 : ℝ) ^ n := by
        rw [pow_succ]; field_simp
      rw [← hseq0]
      linarith
    have hdist_lim : Tendsto (fun k => dist z (seq k).1) atTop (𝓝 (dist z q)) :=
      tendsto_const_nhds.dist hq_lim
    exact le_of_tendsto hdist_lim (Eventually.of_forall hbound)

lemma κ_approx_cell (n : ℕ) (x : ℂ) {q : ℂ} (hq : q ∈ κ x) :
    ∃ z ∈ cell n x, dist q z < lam / (2 : ℝ) ^ (n + 1) := by
  have hqE : q ∈ E n x := mem_iInter.mp hq n
  rcases hqE with ⟨u, hu, rfl⟩
  rw [mem_block3_iff_exists_R] at hu
  obtain ⟨i', j', hi', hj', hu'⟩ := hu
  have hi_sym : |(idx n x).1 - i'| ≤ 1 := by rw [abs_sub_comm]; exact hi'
  have hj_sym : |(idx n x).2 - j'| ≤ 1 := by rw [abs_sub_comm]; exact hj'
  exact neighbor_approx hi_sym hj_sym ⟨u, hu', rfl⟩

lemma κ_lower_semicont (x : ℂ) (n : ℕ) :
    ∃ δ > 0, ∀ y : ℂ, dist x y < δ → ∀ z ∈ κ x, ∃ z' ∈ κ y, dist z z' ≤ 4 * lam / (2 : ℝ) ^ n := by
  set ε : ℝ := min (wx n) (wy n)
  have hε : 0 < ε := lt_min (wx_pos n) (wy_pos n)
  have hcont := Metric.continuousAt_iff.mp ((V n).continuous.continuousAt (x := x)) ε hε
  obtain ⟨δ, hδ, hV⟩ := hcont
  refine ⟨δ, hδ, fun y hy z hz => ?_⟩
  have hVdist : dist (V n y) (V n x) < ε := hV (by rw [dist_comm]; exact hy)
  have hre : |(V n y).re - (V n x).re| < wx n := by
    have h1 : |(V n y).re - (V n x).re| ≤ dist (V n y) (V n x) := by
      rw [dist_eq_norm]
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (V n y - V n x)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hVdist (min_le_left _ _))
  have him : |(V n y).im - (V n x).im| < wy n := by
    have h1 : |(V n y).im - (V n x).im| ≤ dist (V n y) (V n x) := by
      rw [dist_eq_norm]
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (V n y - V n x)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hVdist (min_le_right _ _))
  have hfloor_diff : ∀ (a b w : ℝ), 0 < w → |a - b| < w → |⌊a / w⌋ - ⌊b / w⌋| ≤ 1 := by
    intro a b w hw hab
    rw [abs_lt] at hab
    have h1 : (⌊a / w⌋ : ℝ) ≤ a / w := Int.floor_le _
    have h2 : a / w < (⌊a / w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : (⌊b / w⌋ : ℝ) ≤ b / w := Int.floor_le _
    have h4 : b / w < (⌊b / w⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv1 : (a - b) / w < 1 := (div_lt_one hw).mpr hab.2
    have hdiv2 : -1 < (a - b) / w := by rw [lt_div_iff₀ hw]; linarith
    have hd : (a - b) / w = a / w - b / w := sub_div a b w
    have hl1 : (⌊a / w⌋ : ℝ) < (⌊b / w⌋ : ℝ) + 2 := by linarith
    have hl2 : (⌊b / w⌋ : ℝ) < (⌊a / w⌋ : ℝ) + 2 := by linarith
    have hi1 : ⌊a / w⌋ < ⌊b / w⌋ + 2 := by exact_mod_cast hl1
    have hi2 : ⌊b / w⌋ < ⌊a / w⌋ + 2 := by exact_mod_cast hl2
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hi_adj : |(idx n y).1 - (idx n x).1| ≤ 1 := hfloor_diff _ _ (wx n) (wx_pos n) hre
  have hj_adj : |(idx n y).2 - (idx n x).2| ≤ 1 := hfloor_diff _ _ (wy n) (wy_pos n) him
  obtain ⟨p₁, hp₁, hd1⟩ := κ_approx_cell n x hz
  obtain ⟨p₂, hp₂, hd2⟩ := neighbor_approx hi_adj hj_adj hp₁
  obtain ⟨z', hz', hd3⟩ := cell_approx_κ n y hp₂
  refine ⟨z', hz', ?_⟩
  have hpow : lam / (2 : ℝ) ^ (n + 1) + lam / (2 : ℝ) ^ (n + 1) = lam / (2 : ℝ) ^ n := by
    rw [pow_succ]; ring
  have h4 : 4 * lam / (2 : ℝ) ^ n = lam / (2 : ℝ) ^ n + 3 * lam / (2 : ℝ) ^ n := by ring
  linarith [dist_triangle z p₁ p₂, dist_triangle z p₂ z']

lemma exists_nonzero_mem_κ_zero : ∃ q ∈ κ 0, q ≠ 0 := by
  have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
  have hidx0 : idx 0 0 = (0, 0) := by
    unfold idx gridIdx
    rw [V_at_zero]
    simp
  have hpt : (⟨α 0 / 4, 0⟩ : ℂ) ∈ R 0 0 0 := by
    unfold R
    have hwx : wx 0 = α 0 := by unfold wx; rw [if_pos hev0]
    have hwy : wy 0 = β 0 := by unfold wy; rw [if_pos hev0]
    rw [hwx, hwy]
    have hα0 := α_pos 0
    have hβ0 := β_pos 0
    exact ⟨by simp; linarith, by simp; linarith, by simp, by simp; linarith⟩
  have hmem : (⟨α 0 / 4, 4⟩ : ℂ) ∈ cell 0 0 := by
    unfold cell
    rw [hidx0]
    refine ⟨⟨α 0 / 4, 0⟩, hpt, ?_⟩
    rw [G_succ_apply, G_zero_apply]
    change shearFun 0 ⟨α 0 / 4, 0⟩ = ⟨α 0 / 4, 4⟩
    unfold shearFun
    rw [if_pos hev0]
    apply Complex.ext <;> simp [φ_quarter, γ_zero]
  obtain ⟨q, hqκ, hdist⟩ := cell_approx_κ 0 0 hmem
  refine ⟨q, hqκ, ?_⟩
  intro hq0
  subst hq0
  have h4 : (4 : ℝ) ≤ dist (⟨α 0 / 4, 4⟩ : ℂ) 0 := by
    rw [dist_zero_right]
    have h := Complex.abs_im_le_norm (⟨α 0 / 4, 4⟩ : ℂ)
    simpa using h
  have hlam : 3 * lam / (2 : ℝ) ^ 0 = 3 / 128 := by unfold lam; norm_num
  linarith

/-! ### Part 2F: Uniform Limit `ψ`, Bounded Displacement, Fibers, and Openness -/

lemma V_cauchy (z : ℂ) : CauchySeq (fun n => V n z) := by
  refine cauchySeq_of_summable_dist ?_
  have hs : Summable (fun n => γ (n + 1)) := (summable_nat_add_iff 1).mpr summable_γ
  exact Summable.of_nonneg_of_le (fun n => dist_nonneg)
    (fun n => by rw [dist_comm]; exact dist_V_succ_le n z) hs

noncomputable def ψ (z : ℂ) : ℂ := limUnder atTop (fun n => V n z)

lemma tendsto_V_ψ (z : ℂ) : Tendsto (fun n => V n z) atTop (𝓝 (ψ z)) :=
  (cauchySeq_tendsto_of_complete (V_cauchy z)).choose_spec |> fun h =>
    tendsto_nhds_limUnder ⟨_, h⟩

lemma dist_V_ψ_le (n : ℕ) (z : ℂ) :
    dist (V n z) (ψ z) ≤ ∑' k : ℕ, γ (n + 1 + k) := by
  have hs : Summable (fun k : ℕ => γ (n + 1 + k)) := by
    have := (summable_nat_add_iff (n + 1)).mpr summable_γ
    simpa [Nat.add_comm] using this
  have hbound : ∀ m : ℕ, dist (V n z) (V (n + m) z) ≤ ∑' k : ℕ, γ (n + 1 + k) := by
    intro m
    have h1 := dist_le_range_sum_dist (fun k => V (n + k) z) m
    have h2 : ∑ i ∈ Finset.range m, dist (V (n + i) z) (V (n + (i + 1)) z)
        ≤ ∑ i ∈ Finset.range m, γ (n + 1 + i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : n + (i + 1) = n + i + 1 := by omega
      have heq2 : n + 1 + i = n + i + 1 := by omega
      rw [heq, heq2, dist_comm]
      exact dist_V_succ_le (n + i) z
    have h3 : ∑ i ∈ Finset.range m, γ (n + 1 + i) ≤ ∑' k : ℕ, γ (n + 1 + k) :=
      hs.sum_le_tsum (Finset.range m) (fun k _ => le_of_lt (γ_pos _))
    simpa [Nat.add_zero] using le_trans h1 (le_trans h2 h3)
  have hlim : Tendsto (fun m => dist (V n z) (V (n + m) z)) atTop (𝓝 (dist (V n z) (ψ z))) :=
    tendsto_const_nhds.dist ((tendsto_V_ψ z).comp ((tendsto_add_atTop_nat n).congr fun m => Nat.add_comm m n))
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

lemma tendstoUniformly_V_ψ : TendstoUniformly (fun n => (V n : ℂ → ℂ)) ψ atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hs : Summable (fun n => γ (n + 1)) := (summable_nat_add_iff 1).mpr summable_γ
  have htail : Tendsto (fun n => ∑' k : ℕ, γ (n + 1 + k)) atTop (𝓝 0) := by
    have hsum := hs.hasSum
    have hsub : Tendsto (fun n => (∑' k, γ (k + 1)) - ∑ i ∈ Finset.range n, γ (i + 1)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := ∑' k, γ (k + 1))).sub hsum.tendsto_sum_nat
      simpa using this
    refine hsub.congr fun n => ?_
    have heq := hs.sum_add_tsum_nat_add n
    have hshift : (∑' k, γ (k + n + 1)) = ∑' k, γ (n + 1 + k) := by
      congr 1; ext k; congr 1; omega
    linarith
  have hev := (Metric.tendsto_nhds.mp htail ε hε)
  filter_upwards [hev] with n hn z
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => le_of_lt (γ_pos _)))] at hn
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_V_ψ_le n z) hn

lemma ψ_continuous : Continuous ψ :=
  tendstoUniformly_V_ψ.continuous (Eventually.of_forall fun n => (V n).continuous).frequently

noncomputable def C_disp : ℝ := γ 0 + ∑' k : ℕ, γ (k + 1)

lemma C_disp_nonneg : 0 ≤ C_disp :=
  add_nonneg (le_of_lt (γ_pos 0)) (tsum_nonneg fun _ => le_of_lt (γ_pos _))

lemma norm_ψ_sub_le (z : ℂ) : ‖ψ z - z‖ ≤ C_disp := by
  have h0 : ‖V 0 z - z‖ ≤ γ 0 := norm_V_zero_sub_le z
  have h1 : ‖ψ z - V 0 z‖ ≤ ∑' k : ℕ, γ (k + 1) := by
    rw [← dist_eq_norm, dist_comm]
    have := dist_V_ψ_le 0 z
    simpa [Nat.add_comm] using this
  have htri : ‖ψ z - z‖ ≤ ‖ψ z - V 0 z‖ + ‖V 0 z - z‖ := by
    have heq : ψ z - z = (ψ z - V 0 z) + (V 0 z - z) := by ring
    rw [heq]; exact norm_add_le _ _
  unfold C_disp
  linarith

lemma norm_V_sub_le (n : ℕ) (z : ℂ) : ‖V n z - z‖ ≤ C_disp := by
  have h0 : ‖V 0 z - z‖ ≤ γ 0 := norm_V_zero_sub_le z
  have hs : Summable (fun k : ℕ => γ (k + 1)) := (summable_nat_add_iff 1).mpr summable_γ
  have h1 : dist (V 0 z) (V n z) ≤ ∑' k : ℕ, γ (k + 1) := by
    have ha := dist_le_range_sum_dist (fun k => V k z) n
    have hb : ∑ i ∈ Finset.range n, dist (V i z) (V (i + 1) z)
        ≤ ∑ i ∈ Finset.range n, γ (i + 1) :=
      Finset.sum_le_sum fun i _ => by rw [dist_comm]; exact dist_V_succ_le i z
    have hc := hs.sum_le_tsum (Finset.range n) (fun k _ => le_of_lt (γ_pos _))
    exact le_trans ha (le_trans hb hc)
  rw [dist_eq_norm, norm_sub_rev] at h1
  have htri : ‖V n z - z‖ ≤ ‖V n z - V 0 z‖ + ‖V 0 z - z‖ := by
    have heq : V n z - z = (V n z - V 0 z) + (V 0 z - z) := by ring
    rw [heq]; exact norm_add_le _ _
  unfold C_disp
  linarith

lemma ψ_zero : ψ 0 = 0 := by
  have hlim : Tendsto (fun n => V n 0) atTop (𝓝 (0 : ℂ)) := by
    simp [V_at_zero]
  exact tendsto_nhds_unique (tendsto_V_ψ 0) hlim

lemma ψ_surjective : Function.Surjective ψ := by
  intro y
  let w : ℕ → ℂ := fun n => G (n + 1) y
  have hw_ball : ∀ n, w n ∈ Metric.closedBall y C_disp := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hV : V n (w n) = y := (G (n + 1)).symm_apply_apply y
    have h := norm_V_sub_le n (w n)
    rw [hV, norm_sub_rev] at h
    exact h
  obtain ⟨x, _, φ_idx, hφ_mono, hφ_lim⟩ := (isCompact_closedBall y C_disp).tendsto_subseq hw_ball
  refine ⟨x, ?_⟩
  have h1 : Tendsto (fun k => ψ (w (φ_idx k))) atTop (𝓝 (ψ x)) :=
    ψ_continuous.continuousAt.tendsto.comp hφ_lim
  have h2 : Tendsto (fun k => V (φ_idx k) (w (φ_idx k))) atTop (𝓝 y) := by
    have heq : (fun k => V (φ_idx k) (w (φ_idx k))) = fun _ => y := by
      ext k; exact (G (φ_idx k + 1)).symm_apply_apply y
    rw [heq]; exact tendsto_const_nhds
  have hdiff : Tendsto (fun k => dist (V (φ_idx k) (w (φ_idx k))) (ψ (w (φ_idx k)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu := Metric.tendstoUniformly_iff.mp tendstoUniformly_V_ψ ε hε
    rw [eventually_atTop] at hu ⊢
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact hN (φ_idx k) (le_trans hk (hφ_mono.id_le k)) (w (φ_idx k))
  have hdist0 : dist y (ψ x) = 0 :=
    tendsto_nhds_unique (h2.dist h1) hdiff
  exact (dist_eq_zero.mp hdist0).symm

lemma ψ_isClosedMap : IsClosedMap ψ := by
  intro F hF
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hy_mem hy_lim
  choose xseq hxF hxψ using hy_mem
  have hbdd : ∃ M : ℝ, ∀ k, ‖yseq k‖ ≤ M := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp
      (Metric.isBounded_range_of_tendsto yseq hy_lim)
    exact ⟨R, fun k => by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨k, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbdd
  have hx_ball : ∀ k, xseq k ∈ Metric.closedBall (0 : ℂ) (M + C_disp) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_ψ_sub_le (xseq k)
    rw [hxψ k] at h1
    have htri : ‖xseq k‖ ≤ ‖yseq k‖ + ‖yseq k - xseq k‖ := by
      have heq : xseq k = yseq k - (yseq k - xseq k) := by ring
      calc ‖xseq k‖ = ‖yseq k - (yseq k - xseq k)‖ := by rw [← heq]
        _ ≤ ‖yseq k‖ + ‖yseq k - xseq k‖ := norm_sub_le _ _
    linarith [hM k]
  obtain ⟨x, _, φ_idx, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) (M + C_disp)).tendsto_subseq hx_ball
  have hxF_mem : x ∈ F := hF.mem_of_tendsto hφ_lim (Eventually.of_forall fun k => hxF (φ_idx k))
  have hψx : ψ x = y := by
    have h1 : Tendsto (fun k => ψ (xseq (φ_idx k))) atTop (𝓝 (ψ x)) :=
      ψ_continuous.continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun k => ψ (xseq (φ_idx k))) atTop (𝓝 y) := by
      have heq : (fun k => ψ (xseq (φ_idx k))) = fun k => yseq (φ_idx k) := by
        ext k; exact hxψ (φ_idx k)
      rw [heq]; exact hy_lim.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  exact ⟨x, hxF_mem, hψx⟩

-- Forward fiber inclusion: y ∈ κ x → ψ y = ψ x
lemma ψ_eq_of_mem_κ {x y : ℂ} (hy : y ∈ κ x) : ψ y = ψ x := by
  have hdist : ∀ n, dist (V n y) (V n x) ≤ 6 * α n := by
    intro n
    have hyE : y ∈ E n x := mem_iInter.mp hy n
    rcases hyE with ⟨u, hu, huy⟩
    have hVu : V n y = u := by rw [← huy]; exact (G (n + 1)).symm_apply_apply u
    have hVx : V n x ∈ block3 n (idx n x).1 (idx n x).2 :=
      R_subset_block3 (by unfold idx; rw [sub_self, abs_zero]; norm_num)
        (by unfold idx; rw [sub_self, abs_zero]; norm_num) (mem_R_gridIdx n (V n x))
    rw [hVu]
    rcases hu with ⟨hu1, hu2, hu3, hu4⟩
    rcases hVx with ⟨hx1, hx2, hx3, hx4⟩
    have hwx_le : wx n ≤ α n := by unfold wx; split_ifs; exact le_refl _; rw [β_eq]; linarith [α_pos n]
    have hwy_le : wy n ≤ α n := by unfold wy; split_ifs; rw [β_eq]; linarith [α_pos n]; exact le_refl _
    have heq_w : ∀ (k : ℤ) (w : ℝ), ((k + 2 : ℤ) : ℝ) * w - ((k - 1 : ℤ) : ℝ) * w = 3 * w := by
      intro k w; push_cast; ring
    have hdx : |u.re - (V n x).re| ≤ 3 * wx n :=
      abs_le.mpr ⟨by linarith [heq_w (idx n x).1 (wx n)], by linarith [heq_w (idx n x).1 (wx n)]⟩
    have hdy : |u.im - (V n x).im| ≤ 3 * wy n :=
      abs_le.mpr ⟨by linarith [heq_w (idx n x).2 (wy n)], by linarith [heq_w (idx n x).2 (wy n)]⟩
    rw [dist_eq_norm]
    have hsplit : u - V n x = ((u.re - (V n x).re : ℝ) : ℂ) + ((u.im - (V n x).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsplit]
    calc ‖((u.re - (V n x).re : ℝ) : ℂ) + ((u.im - (V n x).im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((u.re - (V n x).re : ℝ) : ℂ)‖ + ‖((u.im - (V n x).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |u.re - (V n x).re| + |u.im - (V n x).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 3 * wx n + 3 * wy n := add_le_add hdx hdy
      _ ≤ 6 * α n := by linarith
  have hα_lim : Tendsto (fun n => 6 * α n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => 6 * ((1 / 100 : ℝ) ^ n * α 0)) atTop (𝓝 0) := by
      have hg : Tendsto (fun n : ℕ => (1 / 100 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hg.mul_const (α 0)).const_mul 6
    refine squeeze_zero (fun n => by linarith [α_pos n]) (fun n => ?_) h0
    have h := α_add_le 0 n
    rw [zero_add] at h
    linarith
  have hlim : Tendsto (fun n => dist (V n y) (V n x)) atTop (𝓝 (dist (ψ y) (ψ x))) :=
    (tendsto_V_ψ y).dist (tendsto_V_ψ x)
  have hle0 : dist (ψ y) (ψ x) ≤ 0 := le_of_tendsto_of_tendsto hlim hα_lim (Eventually.of_forall hdist)
  exact dist_eq_zero.mp (le_antisymm hle0 dist_nonneg)

-- One-sided tail bounds for reverse fiber inclusion!
lemma V_coord_step (m : ℕ) (z : ℂ) :
    (Even (m + 1) → (V (m + 1) z).re = (V m z).re ∧
      0 ≤ (V m z).im - (V (m + 1) z).im ∧ (V m z).im - (V (m + 1) z).im ≤ γ (m + 1)) ∧
    (Odd (m + 1) → (V (m + 1) z).im = (V m z).im ∧
      0 ≤ (V m z).re - (V (m + 1) z).re ∧ (V m z).re - (V (m + 1) z).re ≤ γ (m + 1)) := by
  constructor
  · intro hev
    rw [V_succ_apply]
    change (shearInvFun (m + 1) (V m z)).re = (V m z).re ∧
      0 ≤ (V m z).im - (shearInvFun (m + 1) (V m z)).im ∧
      (V m z).im - (shearInvFun (m + 1) (V m z)).im ≤ γ (m + 1)
    unfold shearInvFun
    rw [if_pos hev]
    exact ⟨rfl, by simp [φ_nonneg], by simp [φ_le_γ]⟩
  · intro hodd
    have hnot : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
    rw [V_succ_apply]
    change (shearInvFun (m + 1) (V m z)).im = (V m z).im ∧
      0 ≤ (V m z).re - (shearInvFun (m + 1) (V m z)).re ∧
      (V m z).re - (shearInvFun (m + 1) (V m z)).re ≤ γ (m + 1)
    unfold shearInvFun
    rw [if_neg hnot]
    exact ⟨rfl, by simp [φ_nonneg], by simp [φ_le_γ]⟩

lemma V_tail_bounds_step (n k : ℕ) (z : ℂ) :
    0 ≤ (V n z).re - (V (n + k) z).re ∧
    0 ≤ (V n z).im - (V (n + k) z).im ∧
    (Even n →
      (V n z).re - (V (n + k) z).re ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n ∧
      (V n z).im - (V (n + k) z).im ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1)) ∧
    (Odd n →
      (V n z).re - (V (n + k) z).re ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1) ∧
      (V n z).im - (V (n + k) z).im ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n) := by
  -- Stronger clean bound: sum over m < k of (if Odd (n+m+1) then γ (n+m+1) else 0)
  have hsum_exact : ∀ m : ℕ,
      0 ≤ (V n z).re - (V (n + m) z).re ∧
      0 ≤ (V n z).im - (V (n + m) z).im ∧
      (V n z).re - (V (n + m) z).re ≤
        ∑ i ∈ Finset.range m, (if Odd (n + i + 1) then γ (n + i + 1) else 0) ∧
      (V n z).im - (V (n + m) z).im ≤
        ∑ i ∈ Finset.range m, (if Even (n + i + 1) then γ (n + i + 1) else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨h1, h2, h3, h4⟩
      have heq : n + (m + 1) = n + m + 1 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ]
      rcases Nat.even_or_odd (n + m + 1) with hev | hodd
      · have hnot_odd : ¬ Odd (n + m + 1) := Nat.not_odd_iff_even.mpr hev
        obtain ⟨hre, him0, him1⟩ := (V_coord_step (n + m) z).1 hev
        rw [if_neg hnot_odd, if_pos hev]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have hnot_ev : ¬ Even (n + m + 1) := Nat.not_even_iff_odd.mpr hodd
        obtain ⟨him, hre0, hre1⟩ := (V_coord_step (n + m) z).2 hodd
        rw [if_pos hodd, if_neg hnot_ev]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases hsum_exact k with ⟨hre0, him0, hre_sum, him_sum⟩
  refine ⟨hre0, him0, ?_, ?_⟩
  · intro hev
    constructor
    · have hle_inj : ∑ i ∈ Finset.range k, (if Odd (n + i + 1) then γ (n + i + 1) else 0) ≤
          ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n := by
        have hsub : (Finset.range k).filter (fun i => Odd (n + i + 1)) ⊆
            (Finset.range k).image (fun j => 2 * j) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_image]
          rcases hev with ⟨r, rfl⟩
          rcases hi.2 with ⟨s, hs⟩
          exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ i ∈ Finset.range k, (if Odd (n + i + 1) then γ (n + i + 1) else 0)
            = ∑ i ∈ (Finset.range k).filter (fun i => Odd (n + i + 1)), γ (n + i + 1) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ i ∈ (Finset.range k).image (fun j => 2 * j), γ (n + i + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (γ_pos _)
          _ = ∑ j ∈ Finset.range k, γ (n + 2 * j + 1) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
          _ ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [γ_succ]
                have hα := α_add_le n (2 * j)
                rw [pow_mul] at hα
                have hsq : ((1 / 100 : ℝ) ^ 2) = (1 / 10000 : ℝ) := by norm_num
                rw [hsq] at hα
                linarith
      exact le_trans hre_sum hle_inj
    · -- Even (n + i + 1) iff Odd i! i = 2j + 1 → n + i + 1 = (n + 1) + 2j + 1
      have hle_inj : ∑ i ∈ Finset.range k, (if Even (n + i + 1) then γ (n + i + 1) else 0) ≤
          ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1) := by
        have hsub : (Finset.range k).filter (fun i => Even (n + i + 1)) ⊆
            (Finset.range k).image (fun j => 2 * j + 1) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_image]
          rcases hev with ⟨r, rfl⟩
          rcases hi.2 with ⟨s, hs⟩
          exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ i ∈ Finset.range k, (if Even (n + i + 1) then γ (n + i + 1) else 0)
            = ∑ i ∈ (Finset.range k).filter (fun i => Even (n + i + 1)), γ (n + i + 1) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ i ∈ (Finset.range k).image (fun j => 2 * j + 1), γ (n + i + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (γ_pos _)
          _ = ∑ j ∈ Finset.range k, γ (n + (2 * j + 1) + 1) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
          _ ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have heq : n + (2 * j + 1) + 1 = (n + 1 + 2 * j) + 1 := by omega
                rw [heq, γ_succ]
                have hα := α_add_le (n + 1) (2 * j)
                rw [pow_mul] at hα
                have hsq : ((1 / 100 : ℝ) ^ 2) = (1 / 10000 : ℝ) := by norm_num
                rw [hsq] at hα
                linarith
      exact le_trans him_sum hle_inj
  · intro hodd
    constructor
    · -- Odd n, Odd (n + i + 1) iff Odd i!
      have hle_inj : ∑ i ∈ Finset.range k, (if Odd (n + i + 1) then γ (n + i + 1) else 0) ≤
          ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1) := by
        have hsub : (Finset.range k).filter (fun i => Odd (n + i + 1)) ⊆
            (Finset.range k).image (fun j => 2 * j + 1) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_image]
          rcases hodd with ⟨r, rfl⟩
          rcases hi.2 with ⟨s, hs⟩
          exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ i ∈ Finset.range k, (if Odd (n + i + 1) then γ (n + i + 1) else 0)
            = ∑ i ∈ (Finset.range k).filter (fun i => Odd (n + i + 1)), γ (n + i + 1) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ i ∈ (Finset.range k).image (fun j => 2 * j + 1), γ (n + i + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (γ_pos _)
          _ = ∑ j ∈ Finset.range k, γ (n + (2 * j + 1) + 1) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
          _ ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α (n + 1) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have heq : n + (2 * j + 1) + 1 = (n + 1 + 2 * j) + 1 := by omega
                rw [heq, γ_succ]
                have hα := α_add_le (n + 1) (2 * j)
                rw [pow_mul] at hα
                have hsq : ((1 / 100 : ℝ) ^ 2) = (1 / 10000 : ℝ) := by norm_num
                rw [hsq] at hα
                linarith
      exact le_trans hre_sum hle_inj
    · -- Odd n, Even (n + i + 1) iff Even i!
      have hle_inj : ∑ i ∈ Finset.range k, (if Even (n + i + 1) then γ (n + i + 1) else 0) ≤
          ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n := by
        have hsub : (Finset.range k).filter (fun i => Even (n + i + 1)) ⊆
            (Finset.range k).image (fun j => 2 * j) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_image]
          rcases hodd with ⟨r, rfl⟩
          rcases hi.2 with ⟨s, hs⟩
          exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ i ∈ Finset.range k, (if Even (n + i + 1) then γ (n + i + 1) else 0)
            = ∑ i ∈ (Finset.range k).filter (fun i => Even (n + i + 1)), γ (n + i + 1) := by
                rw [Finset.sum_filter]
          _ ≤ ∑ i ∈ (Finset.range k).image (fun j => 2 * j), γ (n + i + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (γ_pos _)
          _ = ∑ j ∈ Finset.range k, γ (n + 2 * j + 1) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
          _ ≤ ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * α n := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [γ_succ]
                have hα := α_add_le n (2 * j)
                rw [pow_mul] at hα
                have hsq : ((1 / 100 : ℝ) ^ 2) = (1 / 10000 : ℝ) := by norm_num
                rw [hsq] at hα
                linarith
      exact le_trans him_sum hle_inj

lemma V_ψ_tail_bounds (n : ℕ) (z : ℂ) :
    0 ≤ (V n z).re - (ψ z).re ∧ (V n z).re - (ψ z).re ≤ (4 / 5 : ℝ) * wx n ∧
    0 ≤ (V n z).im - (ψ z).im ∧ (V n z).im - (ψ z).im ≤ (4 / 5 : ℝ) * wy n := by
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 10000 : ℝ) ^ j ≤ 16 / 15 := by
    intro k
    rw [geom_sum_eq (by norm_num : (1 / 10000 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 10000 : ℝ) ^ k := by positivity
    have hrew : ((1 / 10000 : ℝ) ^ k - 1) / (1 / 10000 - 1)
        = (10000 / 9999 : ℝ) * (1 - (1 / 10000 : ℝ) ^ k) := by ring
    linarith
  have hlim_re : Tendsto (fun k => (V n z).re - (V (n + k) z).re) atTop (𝓝 ((V n z).re - (ψ z).re)) :=
    tendsto_const_nhds.sub (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_V_ψ z).comp ((tendsto_add_atTop_nat n).congr fun m => Nat.add_comm m n)))
  have hlim_im : Tendsto (fun k => (V n z).im - (V (n + k) z).im) atTop (𝓝 ((V n z).im - (ψ z).im)) :=
    tendsto_const_nhds.sub (Complex.continuous_im.continuousAt.tendsto.comp
      ((tendsto_V_ψ z).comp ((tendsto_add_atTop_nat n).congr fun m => Nat.add_comm m n)))
  have hre0 : 0 ≤ (V n z).re - (ψ z).re :=
    ge_of_tendsto hlim_re (Eventually.of_forall fun k => (V_tail_bounds_step n k z).1)
  have him0 : 0 ≤ (V n z).im - (ψ z).im :=
    ge_of_tendsto hlim_im (Eventually.of_forall fun k => (V_tail_bounds_step n k z).2.1)
  have hα_pos := α_pos n
  have hα1_pos := α_pos (n + 1)
  have hα1_le := α_succ_le n
  have hβ_eq := β_eq n
  have hsum_le : ∀ (k : ℕ) (c : ℝ), 0 < c →
      ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * c ≤ (4 / 5 : ℝ) * c := by
    intro k c hc
    have hrew : ∑ j ∈ Finset.range k, (3 / 4 : ℝ) * (1 / 10000 : ℝ) ^ j * c
        = ((3 / 4 : ℝ) * c) * ∑ j ∈ Finset.range k, (1 / 10000 : ℝ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left (hgeom k) (by linarith : 0 ≤ (3 / 4 : ℝ) * c)
    linarith
  rcases Nat.even_or_odd n with hev | hodd
  · have hwx : wx n = α n := by unfold wx; rw [if_pos hev]
    have hwy : wy n = β n := by unfold wy; rw [if_pos hev]
    rw [hwx, hwy]
    refine ⟨hre0, ?_, him0, ?_⟩
    · exact le_of_tendsto hlim_re (Eventually.of_forall fun k =>
        le_trans ((V_tail_bounds_step n k z).2.2.1 hev).1 (hsum_le k (α n) hα_pos))
    · exact le_of_tendsto hlim_im (Eventually.of_forall fun k =>
        le_trans ((V_tail_bounds_step n k z).2.2.1 hev).2
          (le_trans (hsum_le k (α (n + 1)) hα1_pos) (by linarith)))
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    have hwx : wx n = β n := by unfold wx; rw [if_neg hnot]
    have hwy : wy n = α n := by unfold wy; rw [if_neg hnot]
    rw [hwx, hwy]
    refine ⟨hre0, ?_, him0, ?_⟩
    · exact le_of_tendsto hlim_re (Eventually.of_forall fun k =>
        le_trans ((V_tail_bounds_step n k z).2.2.2 hodd).1
          (le_trans (hsum_le k (α (n + 1)) hα1_pos) (by linarith)))
    · exact le_of_tendsto hlim_im (Eventually.of_forall fun k =>
        le_trans ((V_tail_bounds_step n k z).2.2.2 hodd).2 (hsum_le k (α n) hα_pos))

lemma mem_κ_of_ψ_eq {x y : ℂ} (hψ : ψ y = ψ x) : y ∈ κ x := by
  rw [κ, mem_iInter]
  intro n
  refine ⟨V n y, ?_, (G (n + 1)).apply_symm_apply y⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := V_ψ_tail_bounds n x
  obtain ⟨hy1, hy2, hy3, hy4⟩ := V_ψ_tail_bounds n y
  rw [hψ] at hy1 hy2 hy3 hy4
  have hRx : V n x ∈ R n (idx n x).1 (idx n x).2 := mem_R_gridIdx n (V n x)
  rcases hRx with ⟨hr1, hr2, hr3, hr4⟩
  have hwx := wx_pos n
  have hwy := wy_pos n
  have hre_diff : |(V n y).re - (V n x).re| ≤ (4 / 5 : ℝ) * wx n :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have him_diff : |(V n y).im - (V n x).im| ≤ (4 / 5 : ℝ) * wy n :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_le] at hre_diff him_diff
  have hi_m : (((idx n x).1 - 1 : ℤ) : ℝ) * wx n = ((idx n x).1 : ℝ) * wx n - wx n := by push_cast; ring
  have hi_1 : (((idx n x).1 + 1 : ℤ) : ℝ) * wx n = ((idx n x).1 : ℝ) * wx n + wx n := by push_cast; ring
  have hi_2 : (((idx n x).1 + 2 : ℤ) : ℝ) * wx n = ((idx n x).1 : ℝ) * wx n + 2 * wx n := by push_cast; ring
  have hj_m : (((idx n x).2 - 1 : ℤ) : ℝ) * wy n = ((idx n x).2 : ℝ) * wy n - wy n := by push_cast; ring
  have hj_1 : (((idx n x).2 + 1 : ℤ) : ℝ) * wy n = ((idx n x).2 : ℝ) * wy n + wy n := by push_cast; ring
  have hj_2 : (((idx n x).2 + 2 : ℤ) : ℝ) * wy n = ((idx n x).2 : ℝ) * wy n + 2 * wy n := by push_cast; ring
  unfold block3; simp only [Set.mem_ofPred_eq]
  change _ ∧ _ ∧ _ ∧ _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ψ_fiber_eq_κ (x : ℂ) : ψ ⁻¹' {ψ x} = κ x := by
  ext y
  exact ⟨fun h => mem_κ_of_ψ_eq h, fun h => ψ_eq_of_mem_κ h⟩

lemma ψ_isOpenMap : IsOpenMap ψ := by
  intro U hU
  have hpre_open : IsOpen (ψ ⁻¹' (ψ '' U)) := by
    rw [Metric.isOpen_iff]
    intro x hx
    rcases hx with ⟨z, hzU, hψz⟩
    have hzκ : z ∈ κ x := mem_κ_of_ψ_eq hψz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    -- Choose n so 4 * lam / 2^n < r
    have hlim : Tendsto (fun n : ℕ => 4 * lam / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.const_mul (4 * lam)
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim r hr).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := lam_pos; positivity)] at hn
    obtain ⟨δ, hδ, hsem⟩ := κ_lower_semicont x n
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    obtain ⟨z', hz'κ, hzz'⟩ := hsem y hy z hzκ
    have hz'U : z' ∈ U := hball (by rw [Metric.mem_ball, dist_comm]; exact lt_of_le_of_lt hzz' hn)
    exact ⟨z', hz'U, ψ_eq_of_mem_κ hz'κ⟩
  rw [← isClosed_compl_iff]
  have hcompl : (ψ '' U)ᶜ = ψ '' (ψ ⁻¹' (ψ '' U))ᶜ := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, rfl⟩ := ψ_surjective w
      exact ⟨x, hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [hcompl]
  exact ψ_isClosedMap _ hpre_open.isClosed_compl

lemma ψ_zero_nonisolated : (0 : ℂ) ∈ closure (ψ ⁻¹' {0} \ {0}) := by
  have hfib : ψ ⁻¹' {0} = κ 0 := by
    simpa [ψ_zero] using ψ_fiber_eq_κ 0
  rw [hfib]
  obtain ⟨q, hqκ, hqne⟩ := exists_nonzero_mem_κ_zero
  exact nonisolated_of_connected (κ_isConnected 0) (mem_κ 0) hqκ hqne


/-! ### Part 3: Radial Compactification `q : UnitDisk → UnitDisk` -/

abbrev UnitDisk := {z : ℂ // ‖z‖ ≤ 1}
abbrev OpenDisk := {z : ℂ // ‖z‖ < 1}

noncomputable def radFun (w : ℂ) : ℂ := ((1 / (1 + ‖w‖) : ℝ) : ℂ) * w
noncomputable def radInvFun (z : ℂ) : ℂ := ((1 / (1 - ‖z‖) : ℝ) : ℂ) * z

lemma norm_radFun (w : ℂ) : ‖radFun w‖ = ‖w‖ / (1 + ‖w‖) := by
  unfold radFun
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

lemma norm_radFun_lt_one (w : ℂ) : ‖radFun w‖ < 1 := by
  rw [norm_radFun, div_lt_one (by positivity)]
  linarith

lemma norm_radInvFun {z : ℂ} (hz : ‖z‖ < 1) : ‖radInvFun z‖ = ‖z‖ / (1 - ‖z‖) := by
  unfold radInvFun
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith))]
  ring

noncomputable def rad : ℂ ≃ₜ OpenDisk where
  toFun w := ⟨radFun w, norm_radFun_lt_one w⟩
  invFun z := radInvFun z.1
  left_inv w := by
    change radInvFun (radFun w) = w
    unfold radInvFun radFun
    have h1 : 0 < 1 + ‖w‖ := by positivity
    have hnorm : ‖((1 / (1 + ‖w‖) : ℝ) : ℂ) * w‖ = ‖w‖ / (1 + ‖w‖) := norm_radFun w
    rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul]
    have hcoeff : (1 / (1 - ‖w‖ / (1 + ‖w‖))) * (1 / (1 + ‖w‖)) = 1 := by
      have hne : 1 + ‖w‖ ≠ 0 := ne_of_gt h1
      field_simp
      ring
    rw [hcoeff, Complex.ofReal_one, one_mul]
  right_inv z := by
    apply Subtype.ext
    change radFun (radInvFun z.1) = z.1
    unfold radFun radInvFun
    have h1 : 0 < 1 - ‖z.1‖ := by linarith [z.2]
    have hnorm : ‖((1 / (1 - ‖z.1‖) : ℝ) : ℂ) * z.1‖ = ‖z.1‖ / (1 - ‖z.1‖) := norm_radInvFun z.2
    rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul]
    have hcoeff : (1 / (1 + ‖z.1‖ / (1 - ‖z.1‖))) * (1 / (1 - ‖z.1‖)) = 1 := by
      have hne : 1 - ‖z.1‖ ≠ 0 := ne_of_gt h1
      field_simp
      ring
    rw [hcoeff, Complex.ofReal_one, one_mul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold radFun
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add continuous_norm)
        (fun w => ne_of_gt (by dsimp; positivity)))).mul
      continuous_id
  continuous_invFun := by
    unfold radInvFun
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
        (fun z => ne_of_gt (by dsimp; linarith [z.2])))).mul continuous_subtype_val

lemma rad_zero : rad 0 = ⟨0, by simp⟩ := by
  apply Subtype.ext; change radFun 0 = 0; unfold radFun; simp

lemma rad_symm_zero : rad.symm ⟨0, by simp⟩ = 0 := by
  change radInvFun 0 = 0; unfold radInvFun; simp

lemma radFun_dist_le (u v : ℂ) : ‖radFun u - radFun v‖ ≤ 2 * ‖u - v‖ / (1 + ‖v‖) := by
  unfold radFun
  set a : ℝ := 1 + ‖u‖
  set b : ℝ := 1 + ‖v‖
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hdecomp : ((1 / a : ℝ) : ℂ) * u - ((1 / b : ℝ) : ℂ) * v
      = ((1 / b : ℝ) : ℂ) * (u - v) + (((1 / a : ℝ) : ℂ) * u) * (((b - a) / b : ℝ) : ℂ) := by
    have h1 : (1 / a : ℂ) - (1 / b : ℂ) = (1 / a : ℂ) * ((b - a : ℂ) / (b : ℂ)) := by
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
      have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
      field_simp
    push_cast
    linear_combination u * h1
  rw [hdecomp]
  have hterm1 : ‖((1 / b : ℝ) : ℂ) * (u - v)‖ = ‖u - v‖ / b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hb)]; ring
  have hterm2 : ‖(((1 / a : ℝ) : ℂ) * u) * (((b - a) / b : ℝ) : ℂ)‖ ≤ ‖u - v‖ / b := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos ha), abs_div, abs_of_pos hb]
    have hfrac : 1 / a * ‖u‖ ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ ha]; simp [a]
    have hba : |b - a| ≤ ‖u - v‖ := by
      have heq : b - a = ‖v‖ - ‖u‖ := by simp [a, b]
      rw [heq, abs_sub_comm]
      exact abs_norm_sub_norm_le u v
    have hnonneg : 0 ≤ |b - a| / b := div_nonneg (abs_nonneg _) (le_of_lt hb)
    calc (1 / a * ‖u‖) * (|b - a| / b) ≤ 1 * (|b - a| / b) :=
            mul_le_mul_of_nonneg_right hfrac hnonneg
      _ = |b - a| / b := one_mul _
      _ ≤ ‖u - v‖ / b := div_le_div_of_nonneg_right hba (le_of_lt hb)
  have htri := norm_add_le (((1 / b : ℝ) : ℂ) * (u - v))
    ((((1 / a : ℝ) : ℂ) * u) * (((b - a) / b : ℝ) : ℂ))
  have h2 : 2 * ‖u - v‖ / b = ‖u - v‖ / b + ‖u - v‖ / b := by ring
  linarith

noncomputable def qVal (z : UnitDisk) : ℂ :=
  if h : ‖z.1‖ < 1 then (rad (ψ (rad.symm ⟨z.1, h⟩))).1 else z.1

lemma norm_qVal_le_one (z : UnitDisk) : ‖qVal z‖ ≤ 1 := by
  unfold qVal
  split_ifs with h
  · exact le_of_lt (rad _).2
  · exact z.2

noncomputable def q (z : UnitDisk) : UnitDisk := ⟨qVal z, norm_qVal_le_one z⟩

lemma norm_qVal_sub_le (z : UnitDisk) : ‖qVal z - z.1‖ ≤ 2 * C_disp * (1 - ‖z.1‖) := by
  unfold qVal
  split_ifs with h
  · set w : ℂ := rad.symm ⟨z.1, h⟩
    have hradw : (rad w).1 = z.1 := congrArg Subtype.val (rad.apply_symm_apply ⟨z.1, h⟩)
    have h1w : 1 + ‖w‖ = 1 / (1 - ‖z.1‖) := by
      change 1 + ‖radInvFun z.1‖ = 1 / (1 - ‖z.1‖)
      rw [norm_radInvFun h]
      have hne : 1 - ‖z.1‖ ≠ 0 := by linarith
      field_simp
      ring
    have hne : 1 - ‖z.1‖ ≠ 0 := by linarith
    calc ‖(rad (ψ w)).1 - z.1‖
        = ‖radFun (ψ w) - radFun w‖ := by rw [← hradw]; rfl
      _ ≤ 2 * ‖ψ w - w‖ / (1 + ‖w‖) := radFun_dist_le (ψ w) w
      _ ≤ 2 * C_disp / (1 + ‖w‖) := by
          gcongr
          exact norm_ψ_sub_le w
      _ = 2 * C_disp * (1 - ‖z.1‖) := by rw [h1w]; field_simp
  · have h1 : ‖z.1‖ = 1 := le_antisymm z.2 (not_lt.mp h)
    simp [h1]

lemma q_continuous : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases h0 : ‖z₀.1‖ < 1
  · let U : Set UnitDisk := {z | ‖z.1‖ < 1}
    have hUopen : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hUmem : U ∈ 𝓝 z₀ := hUopen.mem_nhds h0
    let g : UnitDisk → UnitDisk := fun z =>
      ⟨radFun (ψ (radInvFun z.1)), le_of_lt (norm_radFun_lt_one _)⟩
    have hg_cont : ContinuousAt g z₀ := by
      refine (Topology.IsInducing.continuousAt_iff (f := g)
        (g := (Subtype.val : UnitDisk → ℂ)) Topology.IsInducing.subtypeVal).mpr ?_
      have hradInv : ContinuousAt (fun z : UnitDisk => radInvFun z.1) z₀ := by
        unfold radInvFun
        exact (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div
            (continuousAt_const.sub (continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt))
            (ne_of_gt (by dsimp; linarith)))).mul continuous_subtype_val.continuousAt
      have hradFun : Continuous radFun := by
        unfold radFun
        exact (Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.add continuous_norm)
            (fun w => ne_of_gt (by dsimp; positivity)))).mul
          continuous_id
      exact hradFun.continuousAt.comp (ψ_continuous.continuousAt.comp hradInv)
    refine hg_cont.congr ?_
    filter_upwards [hUmem] with z hz
    apply Subtype.ext
    change radFun (ψ (radInvFun z.1)) = qVal z
    unfold qVal
    rw [dif_pos (show ‖z.1‖ < 1 from hz)]
    rfl
  · have hz₀_norm : ‖z₀.1‖ = 1 := le_antisymm z₀.2 (not_lt.mp h0)
    have hqz₀ : (q z₀).1 = z₀.1 := by change qVal z₀ = z₀.1; unfold qVal; rw [dif_neg h0]
    rw [Metric.continuousAt_iff]
    intro ε hε
    set L : ℝ := 2 * C_disp + 1
    have hL : 0 < L := by linarith [C_disp_nonneg]
    refine ⟨ε / L, div_pos hε hL, fun z hz => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hz ⊢
    change ‖qVal z - (q z₀).1‖ < ε
    rw [hqz₀]
    have h1 : 1 - ‖z.1‖ ≤ ‖z.1 - z₀.1‖ := by
      have := abs_norm_sub_norm_le z₀.1 z.1
      rw [hz₀_norm, norm_sub_rev] at this
      exact le_trans (le_abs_self _) this
    have h2 : ‖qVal z - z₀.1‖ ≤ ‖qVal z - z.1‖ + ‖z.1 - z₀.1‖ := by
      have heq : qVal z - z₀.1 = (qVal z - z.1) + (z.1 - z₀.1) := by ring
      rw [heq]; exact norm_add_le _ _
    have h3 := norm_qVal_sub_le z
    have hmul : 2 * C_disp * (1 - ‖z.1‖) ≤ 2 * C_disp * ‖z.1 - z₀.1‖ :=
      mul_le_mul_of_nonneg_left h1 (by linarith [C_disp_nonneg])
    have hlt : L * ‖z.1 - z₀.1‖ < ε := by
      calc L * ‖z.1 - z₀.1‖ < L * (ε / L) := by gcongr
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
    dsimp [L] at hlt
    linarith

lemma q_zero : q ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
  apply Subtype.ext
  change qVal ⟨0, by simp⟩ = 0
  unfold qVal
  rw [dif_pos (by simp)]
  rw [rad_symm_zero, ψ_zero, rad_zero]

lemma q_boundary (z : UnitDisk) (hz : ‖z.1‖ = 1) : q z = z := by
  apply Subtype.ext
  change qVal z = z.1
  unfold qVal
  rw [dif_neg (by linarith)]

lemma q_surjective : Function.Surjective q := by
  intro y
  by_cases hy : ‖y.1‖ < 1
  · obtain ⟨w, hw⟩ := ψ_surjective (rad.symm ⟨y.1, hy⟩)
    refine ⟨⟨(rad w).1, le_of_lt (rad w).2⟩, ?_⟩
    apply Subtype.ext
    change qVal ⟨(rad w).1, _⟩ = y.1
    unfold qVal
    rw [dif_pos (rad w).2]
    have h1 : rad.symm ⟨(rad w).1, (rad w).2⟩ = w := rad.symm_apply_apply w
    rw [h1, hw]
    exact congrArg Subtype.val (rad.apply_symm_apply ⟨y.1, hy⟩)
  · exact ⟨y, q_boundary y (le_antisymm y.2 (not_lt.mp hy))⟩

lemma q_preimage_boundary {z y : UnitDisk} (hy : ‖y.1‖ = 1) (h : q z = y) : z = y := by
  by_cases hz : ‖z.1‖ < 1
  · have hqlt : ‖(q z).1‖ < 1 := by
      change ‖qVal z‖ < 1; unfold qVal; rw [dif_pos hz]; exact (rad _).2
    rw [h, hy] at hqlt
    exact absurd hqlt (lt_irrefl 1)
  · rw [q_boundary z (le_antisymm z.2 (not_lt.mp hz))] at h
    exact h

lemma q_isOpenMap : IsOpenMap q := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxU, rfl⟩
  by_cases hy : ‖(q x).1‖ < 1
  · -- Interior image point: pull back to OpenDisk and push forward by rad ∘ ψ ∘ rad.symm
    let incl : OpenDisk → UnitDisk := fun u => ⟨u.1, le_of_lt u.2⟩
    have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
    have hincl_open : IsOpenMap incl := by
      intro V hV
      -- V is open in OpenDisk => ∃ W open in ℂ, V = Subtype.val ⁻¹' W
      rw [isOpen_induced_iff] at hV
      obtain ⟨W, hWopen, hW⟩ := hV
      have heq : incl '' V = Subtype.val ⁻¹' (W ∩ {w : ℂ | ‖w‖ < 1}) := by
        ext z
        constructor
        · rintro ⟨u, hu, rfl⟩
          have huW : u.1 ∈ W := by
            have : u ∈ Subtype.val ⁻¹' W := hW.symm ▸ hu
            exact this
          exact ⟨huW, u.2⟩
        · rintro ⟨hzW, hzlt⟩
          refine ⟨⟨z.1, hzlt⟩, ?_, rfl⟩
          rw [← hW]
          exact hzW
      rw [heq]
      exact (hWopen.inter (isOpen_lt continuous_norm continuous_const)).preimage continuous_subtype_val
    have hxlt : ‖x.1‖ < 1 := by
      by_contra hnot
      have hx1 : ‖x.1‖ = 1 := le_antisymm x.2 (not_lt.mp hnot)
      rw [q_boundary x hx1, hx1] at hy
      exact lt_irrefl 1 hy
    let V0 : Set OpenDisk := incl ⁻¹' U
    have hV0_open : IsOpen V0 := hU.preimage hincl_cont
    let ψ_disk : OpenDisk → OpenDisk := fun u => rad (ψ (rad.symm u))
    have hψ_disk_open : IsOpenMap ψ_disk :=
      rad.isOpenMap.comp (ψ_isOpenMap.comp rad.symm.isOpenMap)
    have hW_open : IsOpen (incl '' (ψ_disk '' V0)) := hincl_open _ (hψ_disk_open _ hV0_open)
    have hy_mem : q x ∈ incl '' (ψ_disk '' V0) := by
      refine ⟨ψ_disk ⟨x.1, hxlt⟩, ⟨⟨x.1, hxlt⟩, hxU, rfl⟩, ?_⟩
      apply Subtype.ext
      change (rad (ψ (rad.symm ⟨x.1, hxlt⟩))).1 = qVal x
      unfold qVal
      rw [dif_pos hxlt]
    have hW_sub : incl '' (ψ_disk '' V0) ⊆ q '' U := by
      rintro _ ⟨_, ⟨u, huU, rfl⟩, rfl⟩
      refine ⟨incl u, huU, ?_⟩
      apply Subtype.ext
      change qVal (incl u) = (rad (ψ (rad.symm u))).1
      unfold qVal
      rw [dif_pos u.2]
    exact Filter.mem_of_superset (hW_open.mem_nhds hy_mem) hW_sub
  · have hy1 : ‖(q x).1‖ = 1 := le_antisymm (q x).2 (not_lt.mp hy)
    have hUnitDisk_compact : IsCompact (Set.univ : Set UnitDisk) := by
      rw [Topology.IsInducing.isCompact_iff (f := (Subtype.val : UnitDisk → ℂ))
        Topology.IsInducing.subtypeVal]
      have heq : Subtype.val '' (Set.univ : Set UnitDisk) = Metric.closedBall (0 : ℂ) 1 := by
        ext z
        simp only [mem_image, mem_univ, true_and, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      rw [heq]
      exact isCompact_closedBall (0 : ℂ) 1
    have hUc_compact : IsCompact Uᶜ := hUnitDisk_compact.of_isClosed_subset hU.isClosed_compl (subset_univ _)
    have hqUc_closed : IsClosed (q '' Uᶜ) := (hUc_compact.image q_continuous).isClosed
    have hW_open : IsOpen (q '' Uᶜ)ᶜ := hqUc_closed.isOpen_compl
    have hy_mem : q x ∈ (q '' Uᶜ)ᶜ := by
      rintro ⟨z, hzUc, hqz⟩
      have hzx : z = q x := q_preimage_boundary hy1 hqz
      have hxx : x = q x := q_preimage_boundary hy1 rfl
      rw [hzx, ← hxx] at hzUc
      exact hzUc hxU
    have hW_sub : (q '' Uᶜ)ᶜ ⊆ q '' U := by
      intro w hw
      obtain ⟨z, rfl⟩ := q_surjective w
      by_cases hz : z ∈ U
      · exact ⟨z, hz, rfl⟩
      · exact absurd ⟨z, hz, rfl⟩ hw
    exact Filter.mem_of_superset (hW_open.mem_nhds hy_mem) hW_sub

lemma q_zero_nonisolated :
    (⟨0, by simp⟩ : UnitDisk) ∈ closure (q ⁻¹' {⟨0, by simp⟩} \ {⟨0, by simp⟩}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcl := Metric.mem_closure_iff.mp ψ_zero_nonisolated ε hε
  obtain ⟨w, ⟨hwψ, hwne⟩, hwdist⟩ := hcl
  refine ⟨⟨(rad w).1, le_of_lt (rad w).2⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    change qVal ⟨(rad w).1, _⟩ = 0
    unfold qVal
    rw [dif_pos (rad w).2]
    have h1 : rad.symm ⟨(rad w).1, (rad w).2⟩ = w := rad.symm_apply_apply w
    rw [h1]
    have hw0 : ψ w = 0 := hwψ
    rw [hw0, rad_zero]
  · intro heq
    rw [Set.mem_singleton_iff] at heq
    have hr : rad w = rad 0 := by
      apply Subtype.ext
      rw [rad_zero]
      exact congrArg (Subtype.val : UnitDisk → ℂ) heq
    exact hwne (rad.injective hr)
  · rw [Subtype.dist_eq, dist_eq_norm]
    change ‖(0 : ℂ) - radFun w‖ < ε
    rw [zero_sub, norm_neg, norm_radFun]
    rw [dist_zero_left] at hwdist
    have hle : ‖w‖ / (1 + ‖w‖) ≤ ‖w‖ := by
      exact div_le_self (norm_nonneg w) (by linarith [norm_nonneg w])
    exact lt_of_le_of_lt hle hwdist

/-! ### Part 4: Dyadic Rotation Twist, Radial Blowdown, and Annulus Transfer -/

lemma exists_q_zero_pt (r : ℝ) (hr : 0 < r) :
    ∃ p : UnitDisk, q p = ⟨0, by simp⟩ ∧ 0 < ‖p.1‖ ∧ ‖p.1‖ < min r 1 := by
  have hε : 0 < min r 1 := lt_min hr zero_lt_one
  obtain ⟨p, ⟨hpq, hpne⟩, hpdist⟩ := Metric.mem_closure_iff.mp q_zero_nonisolated (min r 1) hε
  have hp0 : p.1 ≠ 0 := fun h => hpne (Subtype.ext h)
  refine ⟨p, hpq, norm_pos_iff.mpr hp0, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hpdist
  simpa using hpdist

noncomputable def pSeqRec : ℕ → {p : UnitDisk // q p = ⟨0, by simp⟩ ∧ 0 < ‖p.1‖ ∧ ‖p.1‖ < 1}
  | 0 =>
    let h := exists_q_zero_pt (1 / 2) (by norm_num)
    let p := Classical.choose h
    let hp := Classical.choose_spec h
    ⟨p, hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (min_le_right _ _)⟩
  | j + 1 =>
    let prev := pSeqRec j
    let bound := min ‖prev.1.1‖ (1 / ((j : ℝ) + 3))
    have hbound : 0 < bound := lt_min prev.2.2.1 (by positivity)
    let h := exists_q_zero_pt bound hbound
    let p := Classical.choose h
    let hp := Classical.choose_spec h
    ⟨p, hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (min_le_right _ _)⟩

noncomputable def pSeq (j : ℕ) : UnitDisk := (pSeqRec j).1
noncomputable def ρSeq (j : ℕ) : ℝ := ‖(pSeq j).1‖

lemma pSeq_q_zero (j : ℕ) : q (pSeq j) = ⟨0, by simp⟩ := (pSeqRec j).2.1
lemma ρSeq_pos (j : ℕ) : 0 < ρSeq j := (pSeqRec j).2.2.1
lemma ρSeq_lt_one (j : ℕ) : ρSeq j < 1 := (pSeqRec j).2.2.2

lemma ρSeq_succ_lt (j : ℕ) : ρSeq (j + 1) < ρSeq j := by
  change ‖(pSeqRec (j + 1)).1.1‖ < ‖(pSeqRec j).1.1‖
  have hp := Classical.choose_spec
    (exists_q_zero_pt (min ‖(pSeqRec j).1.1‖ (1 / ((j : ℝ) + 3)))
      (lt_min (pSeqRec j).2.2.1 (by positivity)))
  exact lt_of_lt_of_le (lt_of_lt_of_le hp.2.2 (min_le_left _ _)) (min_le_left _ _)

lemma ρSeq_lt_inv (j : ℕ) : ρSeq j < 1 / ((j : ℝ) + 2) := by
  cases j with
  | zero =>
    unfold ρSeq pSeq
    simp only [Nat.cast_zero, zero_add]
    have hp := Classical.choose_spec (exists_q_zero_pt (1 / 2) (by norm_num))
    exact lt_of_lt_of_le hp.2.2 (min_le_left _ _)
  | succ j =>
    unfold ρSeq pSeq
    have hp := Classical.choose_spec
      (exists_q_zero_pt (min ‖(pSeqRec j).1.1‖ (1 / ((j : ℝ) + 3)))
        (lt_min (pSeqRec j).2.2.1 (by positivity)))
    have h1 := lt_of_lt_of_le (lt_of_lt_of_le hp.2.2 (min_le_left _ _)) (min_le_right _ _)
    have heq : (((j + 1 : ℕ) : ℝ) + 2) = (j : ℝ) + 3 := by push_cast; ring
    rw [heq]
    exact h1

lemma ρSeq_strictAnti : StrictAnti ρSeq := strictAnti_nat_of_succ_lt ρSeq_succ_lt

lemma ρSeq_tendsto_zero : Tendsto ρSeq atTop (𝓝 0) := by
  refine squeeze_zero (fun j => le_of_lt (ρSeq_pos j)) (fun j => le_of_lt (ρSeq_lt_inv j)) ?_
  have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [one_div] using h1

-- Dyadic tail-dense angles θSeq
noncomputable def θSeq (j : ℕ) : ℝ :=
  let m := Nat.log 2 (j + 1)
  2 * Real.pi * ((j + 1 - 2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m

lemma θSeq_tail_dense (N : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ j ≥ N, ‖Complex.exp ((θSeq j : ℂ) * Complex.I) - u‖ < ε := by
  -- Choose m large so 2^m > N and 4 * π / 2^m < ε
  have hlim : Tendsto (fun m : ℕ => 4 * Real.pi / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := h1.const_mul (4 * Real.pi)
    rw [mul_zero] at h2
    refine h2.congr fun m => by rw [one_div, inv_pow, div_eq_mul_inv]
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists_forall_of_atTop
  set m : ℕ := max M1 (N + 1)
  have hm_ge : M1 ≤ m := le_max_left _ _
  have hpow_gt_N : N + 1 ≤ 2 ^ m := le_trans (le_max_right _ _) (Nat.lt_two_pow_self.le)
  have hmesh : 4 * Real.pi / (2 : ℝ) ^ m < ε := by
    have h := hM1 m hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Represent u = exp (a * I) with a ∈ [0, 2π)
  let a : ℝ := if u.arg < 0 then u.arg + 2 * Real.pi else u.arg
  have ha0 : 0 ≤ a := by
    dsimp [a]
    split_ifs with h
    · linarith [Complex.neg_pi_lt_arg u]
    · exact not_lt.mp h
  have ha2pi : a < 2 * Real.pi := by
    dsimp [a]
    split_ifs with h
    · linarith
    · linarith [Complex.arg_le_pi u, Real.pi_pos]
  have hexp_a : Complex.exp ((a : ℂ) * Complex.I) = u := by
    have hbase := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at hbase
    dsimp [a]
    split_ifs
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hbase]
    · exact hbase
  let r : ℕ := Nat.floor (a * (2 : ℝ) ^ m / (2 * Real.pi))
  have hr_lt : r < 2 ^ m := by
    have hlt : a * (2 : ℝ) ^ m / (2 * Real.pi) < ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      rw [div_lt_iff₀ (by linarith [Real.pi_pos])]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    exact (Nat.floor_lt (by positivity)).mpr hlt
  let j : ℕ := 2 ^ m + r - 1
  have hj_ge : N ≤ j := by omega
  have hj1 : j + 1 = 2 ^ m + r := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hlog : Nat.log 2 (j + 1) = m := by
    rw [hj1]
    exact Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr
      ⟨by omega, by rw [pow_succ]; omega⟩
  have hθj : θSeq j = 2 * Real.pi * (r : ℝ) / (2 : ℝ) ^ m := by
    unfold θSeq
    dsimp only
    rw [hlog, hj1, Nat.add_sub_cancel_left]
  have hdiff_a : |θSeq j - a| ≤ 2 * Real.pi / (2 : ℝ) ^ m := by
    rw [hθj]
    have hfl1 : (r : ℝ) ≤ a * (2 : ℝ) ^ m / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hfl2 : a * (2 : ℝ) ^ m / (2 * Real.pi) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1 : 2 * Real.pi * (r : ℝ) / (2 : ℝ) ^ m ≤ a := by
      rw [div_le_iff₀ h2m_pos]
      have := (le_div_iff₀ h2pi_pos).mp hfl1
      linarith
    have h2 : a < 2 * Real.pi * (r : ℝ) / (2 : ℝ) ^ m + 2 * Real.pi / (2 : ℝ) ^ m := by
      have := (div_lt_iff₀ h2pi_pos).mp hfl2
      have hmul : a * (2 : ℝ) ^ m < 2 * Real.pi * ((r : ℝ) + 1) := by linarith
      have hdiv := (lt_div_iff₀ h2m_pos).mpr hmul
      linarith [show 2 * Real.pi * ((r : ℝ) + 1) / (2 : ℝ) ^ m =
        2 * Real.pi * (r : ℝ) / (2 : ℝ) ^ m + 2 * Real.pi / (2 : ℝ) ^ m by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨j, hj_ge, ?_⟩
  rw [← hexp_a]
  have hnorm_exp : ‖Complex.exp ((θSeq j : ℂ) * Complex.I) - Complex.exp ((a : ℂ) * Complex.I)‖
      ≤ 2 * |θSeq j - a| := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have hsplit : (Complex.cos (θSeq j) + Complex.sin (θSeq j) * Complex.I) -
        (Complex.cos a + Complex.sin a * Complex.I) =
        ((Real.cos (θSeq j) - Real.cos a : ℝ) : ℂ) +
        ((Real.sin (θSeq j) - Real.sin a : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit]
    calc ‖((Real.cos (θSeq j) - Real.cos a : ℝ) : ℂ) +
            ((Real.sin (θSeq j) - Real.sin a : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((Real.cos (θSeq j) - Real.cos a : ℝ) : ℂ)‖ +
            ‖((Real.sin (θSeq j) - Real.sin a : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.cos (θSeq j) - Real.cos a| + |Real.sin (θSeq j) - Real.sin a| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |θSeq j - a| + |θSeq j - a| :=
            add_le_add (Real.abs_cos_sub_cos_le _ _) (Real.abs_sin_sub_sin_le _ _)
      _ = 2 * |θSeq j - a| := by ring
  have h4 : 2 * (2 * Real.pi / (2 : ℝ) ^ m) = 4 * Real.pi / (2 : ℝ) ^ m := by ring
  linarith

-- Piecewise-linear rotation angle τ : ℝ → ℝ on (0, 1]
noncomputable def rKnot : ℕ → ℝ
  | 0 => 1
  | j + 1 => ρSeq j

noncomputable def vKnot : ℕ → ℝ
  | 0 => 0
  | j + 1 => (pSeq j).1.arg - θSeq j

lemma rKnot_strictAnti : StrictAnti rKnot := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  cases k with
  | zero => exact ρSeq_lt_one 0
  | succ j => exact ρSeq_succ_lt j

lemma rKnot_pos (k : ℕ) : 0 < rKnot k := by
  cases k with
  | zero => norm_num [rKnot]
  | succ j => exact ρSeq_pos j

lemma rKnot_tendsto_zero : Tendsto rKnot atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp ρSeq_tendsto_zero

noncomputable def seg (k : ℕ) (t : ℝ) : ℝ :=
  vKnot (k + 1) + (vKnot k - vKnot (k + 1)) * ((t - rKnot (k + 1)) / (rKnot k - rKnot (k + 1)))

lemma seg_continuous (k : ℕ) : Continuous (seg k) := by
  unfold seg
  exact continuous_const.add (continuous_const.mul
    ((continuous_id.sub continuous_const).div_const _))

lemma seg_left (k : ℕ) : seg k (rKnot (k + 1)) = vKnot (k + 1) := by
  unfold seg; simp

lemma seg_right (k : ℕ) : seg k (rKnot k) = vKnot k := by
  unfold seg
  have hne : rKnot k - rKnot (k + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (rKnot_strictAnti (Nat.lt_succ_self k)))
  rw [div_self hne, mul_one]; ring

lemma exists_rKnot_lt {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, rKnot (k + 1) < t := by
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp rKnot_tendsto_zero t ht).exists
  refine ⟨k, ?_⟩
  have h1 := rKnot_strictAnti (Nat.lt_succ_self k)
  rw [Real.dist_eq, sub_zero, abs_of_pos (rKnot_pos k)] at hk
  linarith

noncomputable def τ (t : ℝ) : ℝ :=
  if h : 0 < t then seg (Nat.find (exists_rKnot_lt h)) t else 0

lemma τ_eq_seg_of_Ioc {k : ℕ} {t : ℝ} (h1 : rKnot (k + 1) < t) (h2 : t ≤ rKnot k) :
    τ t = seg k t := by
  have ht : 0 < t := lt_trans (rKnot_pos (k + 1)) h1
  unfold τ
  rw [dif_pos ht]
  have hfind : Nat.find (exists_rKnot_lt ht) = k := by
    apply le_antisymm
    · exact Nat.find_min' (exists_rKnot_lt ht) h1
    · by_contra hlt
      push Not at hlt
      have hm := Nat.find_spec (exists_rKnot_lt ht)
      have hge : Nat.find (exists_rKnot_lt ht) + 1 ≤ k := hlt
      have hr : rKnot k ≤ rKnot (Nat.find (exists_rKnot_lt ht) + 1) :=
        rKnot_strictAnti.antitone hge
      linarith
  rw [hfind]

lemma τ_eq_seg_of_Icc {k : ℕ} {t : ℝ} (h1 : rKnot (k + 1) ≤ t) (h2 : t ≤ rKnot k) :
    τ t = seg k t := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [seg_left]
    have hlt' : rKnot (k + 2) < rKnot (k + 1) := rKnot_strictAnti (Nat.lt_succ_self (k + 1))
    rw [τ_eq_seg_of_Ioc hlt' (le_refl _), seg_right]
  · exact τ_eq_seg_of_Ioc hlt h2

lemma τ_one : τ 1 = 0 := by
  have h := τ_eq_seg_of_Icc (k := 0) (le_of_lt (rKnot_strictAnti (Nat.lt_succ_self 0))) (le_refl _)
  change τ (rKnot 0) = 0
  rw [h, seg_right]; rfl

lemma τ_ρSeq (j : ℕ) : τ (ρSeq j) = (pSeq j).1.arg - θSeq j := by
  have h := τ_eq_seg_of_Icc (k := j + 1) (le_of_lt (rKnot_strictAnti (Nat.lt_succ_self (j + 1)))) (le_refl _)
  change τ (rKnot (j + 1)) = (pSeq j).1.arg - θSeq j
  rw [h, seg_right]; rfl

lemma τ_continuousOn : ContinuousOn τ (Set.Ioc 0 1) := by
  intro t₀ ht₀
  rcases ht₀ with ⟨ht0_pos, ht0_le1⟩
  set k : ℕ := Nat.find (exists_rKnot_lt ht0_pos) with hk_def
  have hk_lt : rKnot (k + 1) < t₀ := Nat.find_spec (exists_rKnot_lt ht0_pos)
  have hk_le : t₀ ≤ rKnot k := by
    by_cases hk0 : k = 0
    · rw [hk0]; exact ht0_le1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hmin := Nat.find_min (exists_rKnot_lt ht0_pos) (show m < k by omega)
      rw [hm]
      exact not_lt.mp hmin
  rcases lt_or_eq_of_le hk_le with hlt | ht0_eq
  · have hnhds : Set.Ioo (rKnot (k + 1)) (rKnot k) ∈ 𝓝[Set.Ioc 0 1] t₀ :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hk_lt hlt)
    refine ((seg_continuous k).continuousWithinAt).congr_of_eventuallyEq ?_ (τ_eq_seg_of_Ioc hk_lt (le_of_lt hlt))
    filter_upwards [hnhds] with t ht
    exact τ_eq_seg_of_Ioc ht.1 (le_of_lt ht.2)
  · rw [ht0_eq]
    by_cases hk0 : k = 0
    · rw [hk0]
      have hnhds : Set.Ioc (rKnot 1) 1 ∈ 𝓝[Set.Ioc 0 1] (rKnot 0) := by
        have hopen : Set.Ioi (rKnot 1) ∈ 𝓝 (rKnot 0) :=
          Ioi_mem_nhds (rKnot_strictAnti (Nat.lt_succ_self 0))
        have h1 : Set.Ioc 0 1 ∩ Set.Ioi (rKnot 1) ∈ 𝓝[Set.Ioc 0 1] (rKnot 0) :=
          inter_mem_nhdsWithin (Set.Ioc 0 1) hopen
        exact Filter.mem_of_superset h1 fun t ht => ⟨ht.2, ht.1.2⟩
      refine ((seg_continuous 0).continuousWithinAt).congr_of_eventuallyEq ?_
        (τ_eq_seg_of_Icc (le_of_lt (rKnot_strictAnti (Nat.lt_succ_self 0))) (le_refl _))
      filter_upwards [hnhds] with t ht
      exact τ_eq_seg_of_Ioc ht.1 ht.2
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [hm]
      have hlt_l : rKnot (m + 2) < rKnot (m + 1) := rKnot_strictAnti (Nat.lt_succ_self (m + 1))
      have hlt_r : rKnot (m + 1) < rKnot m := rKnot_strictAnti (Nat.lt_succ_self m)
      have hcont_at : ContinuousAt τ (rKnot (m + 1)) := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ1, hδ1, hseg1⟩ := Metric.continuousAt_iff.mp (seg_continuous (m + 1)).continuousAt ε hε
        obtain ⟨δ2, hδ2, hseg2⟩ := Metric.continuousAt_iff.mp (seg_continuous m).continuousAt ε hε
        set δ := min (min δ1 δ2) (min (rKnot (m + 1) - rKnot (m + 2)) (rKnot m - rKnot (m + 1)))
        have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min (by linarith) (by linarith))
        refine ⟨δ, hδ, fun t ht => ?_⟩
        rw [Real.dist_eq] at ht
        have ht_lo : rKnot (m + 2) ≤ t := by
          have := (abs_lt.mp ht).1
          have : δ ≤ rKnot (m + 1) - rKnot (m + 2) := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        have ht_hi : t ≤ rKnot m := by
          have := (abs_lt.mp ht).2
          have : δ ≤ rKnot m - rKnot (m + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
        by_cases hle : t ≤ rKnot (m + 1)
        · rw [τ_eq_seg_of_Icc ht_lo hle, τ_eq_seg_of_Icc (le_of_lt hlt_l) (le_refl _)]
          exact hseg1 (lt_of_lt_of_le (by rw [Real.dist_eq]; exact ht)
            (le_trans (min_le_left _ _) (min_le_left _ _)))
        · have hge : rKnot (m + 1) ≤ t := le_of_not_ge hle
          rw [τ_eq_seg_of_Icc hge ht_hi, τ_eq_seg_of_Icc (le_refl _) (le_of_lt hlt_r)]
          exact hseg2 (lt_of_lt_of_le (by rw [Real.dist_eq]; exact ht)
            (le_trans (min_le_left _ _) (min_le_right _ _)))
      exact hcont_at.continuousWithinAt

-- Rotation twist homeomorphism h : UnitDisk ≃ₜ UnitDisk
noncomputable def twistFun (sgn : ℝ) (z : UnitDisk) : ℂ :=
  if z.1 = 0 then 0 else z.1 * Complex.exp (((sgn * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I)

lemma twistFun_of_eq_zero (sgn : ℝ) {z : UnitDisk} (h : z.1 = 0) : twistFun sgn z = 0 :=
  if_pos h

lemma twistFun_of_ne_zero (sgn : ℝ) {z : UnitDisk} (h : z.1 ≠ 0) :
    twistFun sgn z = z.1 * Complex.exp (((sgn * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I) :=
  if_neg h

lemma norm_twistFun (sgn : ℝ) (z : UnitDisk) : ‖twistFun sgn z‖ = ‖z.1‖ := by
  unfold twistFun
  split_ifs with h
  · simp [h]
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma twistFun_continuous (sgn : ℝ) : Continuous (fun z : UnitDisk => (⟨twistFun sgn z, by
    rw [norm_twistFun]; exact z.2⟩ : UnitDisk)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases h0 : z₀.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun z hz => ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm] at hz ⊢
    change ‖twistFun sgn z - twistFun sgn z₀‖ < ε
    rw [twistFun_of_eq_zero sgn h0, sub_zero, norm_twistFun]
    simpa [h0] using hz
  · have hpos : 0 < ‖z₀.1‖ := norm_pos_iff.mpr h0
    let U : Set UnitDisk := {z | z.1 ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hUmem : U ∈ 𝓝 z₀ := hUopen.mem_nhds h0
    let g : UnitDisk → UnitDisk := fun z =>
      ⟨z.1 * Complex.exp (((sgn * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I), by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact z.2⟩
    have hτ_at : ContinuousAt (fun z : UnitDisk => τ ‖z.1‖) z₀ := by
      have hnorm_at : ContinuousWithinAt (fun z : UnitDisk => ‖z.1‖) U z₀ :=
        (continuous_norm.comp continuous_subtype_val).continuousWithinAt
      have hmaps : MapsTo (fun z : UnitDisk => ‖z.1‖) U (Set.Ioc 0 1) :=
        fun z hz => ⟨norm_pos_iff.mpr hz, z.2⟩
      have hcomp : ContinuousWithinAt (τ ∘ fun z : UnitDisk => ‖z.1‖) U z₀ :=
        ContinuousWithinAt.comp (τ_continuousOn ‖z₀.1‖ ⟨hpos, z₀.2⟩) hnorm_at hmaps
      exact hcomp.continuousAt hUmem
    have hg_cont : ContinuousAt g z₀ := by
      refine (Topology.IsInducing.continuousAt_iff (f := g)
        (g := (Subtype.val : UnitDisk → ℂ)) Topology.IsInducing.subtypeVal).mpr ?_
      exact continuous_subtype_val.continuousAt.mul
        (Complex.continuous_exp.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hτ_at)).mul
            continuousAt_const))
    refine hg_cont.congr ?_
    filter_upwards [hUmem] with z hz
    apply Subtype.ext
    change z.1 * _ = twistFun sgn z
    exact (twistFun_of_ne_zero sgn hz).symm

noncomputable def twistHomeo : UnitDisk ≃ₜ UnitDisk where
  toFun z := ⟨twistFun 1 z, by rw [norm_twistFun]; exact z.2⟩
  invFun z := ⟨twistFun (-1) z, by rw [norm_twistFun]; exact z.2⟩
  left_inv z := by
    apply Subtype.ext
    change twistFun (-1) ⟨twistFun 1 z, _⟩ = z.1
    by_cases h0 : z.1 = 0
    · have h1 : twistFun 1 z = 0 := twistFun_of_eq_zero 1 h0
      rw [twistFun_of_eq_zero (-1) h1, h0]
    · have h1 : twistFun 1 z ≠ 0 := by
        intro heq; exact h0 (norm_eq_zero.mp (by rw [← norm_twistFun 1 z, heq, norm_zero]))
      rw [twistFun_of_ne_zero (-1) h1]
      change twistFun 1 z * Complex.exp (((-1 * τ ‖twistFun 1 z‖ : ℝ) : ℂ) * Complex.I) = z.1
      rw [norm_twistFun 1 z, twistFun_of_ne_zero 1 h0, mul_assoc, ← Complex.exp_add]
      have hzero : (((1 * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I) + (((-1 * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [hzero, Complex.exp_zero, mul_one]
  right_inv z := by
    apply Subtype.ext
    change twistFun 1 ⟨twistFun (-1) z, _⟩ = z.1
    by_cases h0 : z.1 = 0
    · have h1 : twistFun (-1) z = 0 := twistFun_of_eq_zero (-1) h0
      rw [twistFun_of_eq_zero 1 h1, h0]
    · have h1 : twistFun (-1) z ≠ 0 := by
        intro heq; exact h0 (norm_eq_zero.mp (by rw [← norm_twistFun (-1) z, heq, norm_zero]))
      rw [twistFun_of_ne_zero 1 h1]
      change twistFun (-1) z * Complex.exp (((1 * τ ‖twistFun (-1) z‖ : ℝ) : ℂ) * Complex.I) = z.1
      rw [norm_twistFun (-1) z, twistFun_of_ne_zero (-1) h0, mul_assoc, ← Complex.exp_add]
      have hzero : (((-1 * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I) + (((1 * τ ‖z.1‖ : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [hzero, Complex.exp_zero, mul_one]
  continuous_toFun := twistFun_continuous 1
  continuous_invFun := twistFun_continuous (-1)

lemma twistHomeo_zero : twistHomeo ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
  apply Subtype.ext; exact twistFun_of_eq_zero 1 rfl

lemma twistHomeo_boundary (z : UnitDisk) (hz : ‖z.1‖ = 1) : twistHomeo z = z := by
  apply Subtype.ext
  have hne : z.1 ≠ 0 := fun h => by simp [h] at hz
  change twistFun 1 z = z.1
  rw [twistFun_of_ne_zero 1 hne, hz, τ_one]
  simp

lemma twistHomeo_steer (j : ℕ) :
    twistHomeo ⟨((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I), by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρSeq_pos j),
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_of_lt (ρSeq_lt_one j)⟩ = pSeq j := by
  apply Subtype.ext
  set z : UnitDisk := ⟨((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I), by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρSeq_pos j),
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_of_lt (ρSeq_lt_one j)⟩
  have hnorm : ‖z.1‖ = ρSeq j := by
    change ‖((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)‖ = ρSeq j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρSeq_pos j),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hne : z.1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; linarith [ρSeq_pos j]
  change twistFun 1 z = (pSeq j).1
  rw [twistFun_of_ne_zero 1 hne, hnorm, one_mul, τ_ρSeq]
  change (((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)) *
    Complex.exp ((((pSeq j).1.arg - θSeq j : ℝ) : ℂ) * Complex.I) = (pSeq j).1
  rw [mul_assoc, ← Complex.exp_add]
  have heq : (θSeq j : ℂ) * Complex.I + (((pSeq j).1.arg - θSeq j : ℝ) : ℂ) * Complex.I
      = ((pSeq j).1.arg : ℂ) * Complex.I := by push_cast; ring
  rw [heq]
  exact Complex.norm_mul_exp_arg_mul_I (pSeq j).1

-- Radial blowdown c : AnnulusC → UnitDisk and transfer F : AnnulusC → DiskC
abbrev AnnulusC := {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
abbrev DiskC := {z : ℂ // ‖z‖ ≤ 2}

noncomputable def blowdown (z : AnnulusC) : UnitDisk :=
  ⟨(((‖z.1‖ - 1) / ‖z.1‖ : ℝ) : ℂ) * z.1, by
    have h1 : 1 ≤ ‖z.1‖ := z.2.1
    have h2 : ‖z.1‖ ≤ 2 := z.2.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    have hne : ‖z.1‖ ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hne]; linarith⟩

lemma blowdown_continuous : Continuous blowdown := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.continuous_ofReal.comp
    (((continuous_norm.comp continuous_subtype_val).sub continuous_const).div
      (continuous_norm.comp continuous_subtype_val) (fun z => by dsimp; linarith [z.2.1]))).mul
    continuous_subtype_val

lemma blowdown_inner (z : AnnulusC) (hz : ‖z.1‖ = 1) : blowdown z = ⟨0, by simp⟩ := by
  apply Subtype.ext; simp [blowdown, hz]

lemma blowdown_outer (z : AnnulusC) (hz : ‖z.1‖ = 2) : (blowdown z).1 = (1 / 2 : ℂ) * z.1 := by
  unfold blowdown
  simp only [hz]
  norm_num

noncomputable def F_complex (z : AnnulusC) : DiskC :=
  ⟨2 * (q (twistHomeo (blowdown z))).1, by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [(q (twistHomeo (blowdown z))).2]⟩

lemma F_complex_continuous : Continuous F_complex := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.mul
    (continuous_subtype_val.comp (q_continuous.comp (twistHomeo.continuous.comp blowdown_continuous)))

lemma F_complex_outer (z : AnnulusC) (hz : ‖z.1‖ = 2) : (F_complex z).1 = z.1 := by
  change 2 * (q (twistHomeo (blowdown z))).1 = z.1
  have hbnorm : ‖(blowdown z).1‖ = 1 := by
    rw [blowdown_outer z hz, norm_mul, one_div, norm_inv, Complex.norm_ofNat, hz]; norm_num
  rw [twistHomeo_boundary _ hbnorm, q_boundary _ hbnorm, blowdown_outer z hz]
  ring

lemma F_complex_inner (z : AnnulusC) (hz : ‖z.1‖ = 1) : (F_complex z).1 = 0 := by
  change 2 * (q (twistHomeo (blowdown z))).1 = 0
  rw [blowdown_inner z hz, twistHomeo_zero, q_zero]
  simp

lemma F_complex_isOpenMap : IsOpenMap F_complex := by
  let C1 : Set AnnulusC := {z | ‖z.1‖ = 1}
  refine openness_restoration (E := C1) ?_ ?_
  · -- Every point of C1 is in closure (F_complex ⁻¹' {0} \ C1)
    intro x hx
    have hx1 : ‖x.1‖ = 1 := hx
    have hFx : F_complex x = ⟨0, by simp⟩ := Subtype.ext (F_complex_inner x hx1)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp ρSeq_tendsto_zero (ε / 2) (by linarith)).exists_forall_of_atTop
    obtain ⟨j, hjN, hθ_close⟩ := θSeq_tail_dense N x.1 hx1 (ε / 2) (by linarith)
    have hρ_small : ρSeq j < ε / 2 := by
      have h := hN j hjN
      rw [Real.dist_eq, sub_zero, abs_of_pos (ρSeq_pos j)] at h
      exact h
    let w : AnnulusC := ⟨((1 + ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I), by
      have hnorm : ‖((1 + ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)‖ = 1 + ρSeq j := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [ρSeq_pos j]), Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm]
      exact ⟨by linarith [ρSeq_pos j], by linarith [ρSeq_lt_one j]⟩⟩
    have hw_norm : ‖w.1‖ = 1 + ρSeq j := by
      change ‖((1 + ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)‖ = 1 + ρSeq j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [ρSeq_pos j]), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw_not_C1 : w ∉ C1 := by
      change ‖w.1‖ ≠ 1; rw [hw_norm]; linarith [ρSeq_pos j]
    have hbw : blowdown w = ⟨((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I), by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρSeq_pos j),
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_of_lt (ρSeq_lt_one j)⟩ := by
      apply Subtype.ext
      change (((‖w.1‖ - 1) / ‖w.1‖ : ℝ) : ℂ) * w.1 = _
      rw [hw_norm]
      change (((1 + ρSeq j - 1) / (1 + ρSeq j) : ℝ) : ℂ) *
        (((1 + ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)) = _
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have hne : (1 + ρSeq j : ℝ) ≠ 0 := by linarith [ρSeq_pos j]
      have hc : (1 + ρSeq j - 1) / (1 + ρSeq j) * (1 + ρSeq j) = ρSeq j := by field_simp; ring
      rw [hc]
    have hFw : F_complex w = F_complex x := by
      rw [hFx]
      apply Subtype.ext
      change 2 * (q (twistHomeo (blowdown w))).1 = 0
      rw [hbw, twistHomeo_steer j, pSeq_q_zero j]
      simp
    refine ⟨w, ⟨hFw, hw_not_C1⟩, ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
    have hdiff : w.1 - x.1 = ((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I) +
        (Complex.exp ((θSeq j : ℂ) * Complex.I) - x.1) := by
      change ((1 + ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I) - x.1 = _
      push_cast; ring
    rw [hdiff]
    have h1 : ‖((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)‖ = ρSeq j := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ρSeq_pos j),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I) +
            (Complex.exp ((θSeq j : ℂ) * Complex.I) - x.1)‖
        ≤ ‖((ρSeq j : ℝ) : ℂ) * Complex.exp ((θSeq j : ℂ) * Complex.I)‖ +
            ‖Complex.exp ((θSeq j : ℂ) * Complex.I) - x.1‖ := norm_add_le _ _
      _ = ρSeq j + ‖Complex.exp ((θSeq j : ℂ) * Complex.I) - x.1‖ := by rw [h1]
      _ < ε / 2 + ε / 2 := add_lt_add hρ_small hθ_close
      _ = ε := by ring
  · -- Off C1, F_complex is open!
    intro U hU
    -- Define homeomorphisms: AnnulusC \ C1 ≃ₜ UnitDisk \ {0} and scale2 : UnitDisk ≃ₜ DiskC
    let AnnOpen := {z : AnnulusC // z ∉ C1}
    let DiskPunc := {w : UnitDisk // w.1 ≠ 0}
    let blowHomeo : AnnOpen ≃ₜ DiskPunc :=
      { toFun := fun z => ⟨blowdown z.1, by
          have hgt : 1 < ‖z.1.1‖ := lt_of_le_of_ne z.1.2.1 (Ne.symm z.2)
          intro heq
          have hnorm : ‖(blowdown z.1).1‖ = ‖z.1.1‖ - 1 := by
            change ‖(((‖z.1.1‖ - 1) / ‖z.1.1‖ : ℝ) : ℂ) * z.1.1‖ = _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          rw [heq, norm_zero] at hnorm
          linarith⟩
        invFun := fun w => ⟨⟨(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1, by
          have hpos : 0 < ‖w.1.1‖ := norm_pos_iff.mpr w.2
          have hnorm : ‖(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ = 1 + ‖w.1.1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ (ne_of_gt hpos)]
          rw [hnorm]; exact ⟨by linarith, by linarith [w.1.2]⟩⟩, by
          have hpos : 0 < ‖w.1.1‖ := norm_pos_iff.mpr w.2
          change ‖(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ ≠ 1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ (ne_of_gt hpos)]
          linarith⟩
        left_inv := fun z => by
          apply Subtype.ext; apply Subtype.ext
          have hgt : 1 < ‖z.1.1‖ := lt_of_le_of_ne z.1.2.1 (Ne.symm z.2)
          have hnorm : ‖(blowdown z.1).1‖ = ‖z.1.1‖ - 1 := by
            change ‖(((‖z.1.1‖ - 1) / ‖z.1.1‖ : ℝ) : ℂ) * z.1.1‖ = _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          change (((1 + ‖(blowdown z.1).1‖) / ‖(blowdown z.1).1‖ : ℝ) : ℂ) *
            ((((‖z.1.1‖ - 1) / ‖z.1.1‖ : ℝ) : ℂ) * z.1.1) = z.1.1
          rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul]
          have hc : (1 + (‖z.1.1‖ - 1)) / (‖z.1.1‖ - 1) * ((‖z.1.1‖ - 1) / ‖z.1.1‖) = 1 := by
            have h1 : ‖z.1.1‖ - 1 ≠ 0 := by linarith
            have h2 : ‖z.1.1‖ ≠ 0 := by linarith
            field_simp
            ring
          rw [hc, Complex.ofReal_one, one_mul]
        right_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext
          have hpos : 0 < ‖w.1.1‖ := norm_pos_iff.mpr w.2
          have hnorm : ‖(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ = 1 + ‖w.1.1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ (ne_of_gt hpos)]
          change (((‖(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ - 1) /
            ‖(((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1‖ : ℝ) : ℂ) *
            ((((1 + ‖w.1.1‖) / ‖w.1.1‖ : ℝ) : ℂ) * w.1.1) = w.1.1
          rw [hnorm, ← mul_assoc, ← Complex.ofReal_mul]
          have hc : (1 + ‖w.1.1‖ - 1) / (1 + ‖w.1.1‖) * ((1 + ‖w.1.1‖) / ‖w.1.1‖) = 1 := by
            have h1 : 1 + ‖w.1.1‖ ≠ 0 := by linarith
            have h2 : ‖w.1.1‖ ≠ 0 := ne_of_gt hpos
            field_simp
            ring
          rw [hc, Complex.ofReal_one, one_mul]
        continuous_toFun :=
          (blowdown_continuous.comp continuous_subtype_val).subtype_mk (fun z => by
            dsimp
            have hgt : 1 < ‖z.1.1‖ := lt_of_le_of_ne z.1.2.1 (Ne.symm z.2)
            intro heq
            have hnorm : ‖(blowdown z.1).1‖ = ‖z.1.1‖ - 1 := by
              change ‖(((‖z.1.1‖ - 1) / ‖z.1.1‖ : ℝ) : ℂ) * z.1.1‖ = _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
                div_mul_cancel₀ _ (by linarith)]
            rw [heq, norm_zero] at hnorm
            linarith)
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          have hnorm : Continuous (fun w : DiskPunc => ‖w.1.1‖) :=
            continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
          exact (Complex.continuous_ofReal.comp
            ((continuous_const.add hnorm).div hnorm (fun w => norm_ne_zero_iff.mpr w.2))).mul
            (continuous_subtype_val.comp continuous_subtype_val) }
    let scale2 : UnitDisk ≃ₜ DiskC :=
      { toFun := fun w => ⟨2 * w.1, by rw [norm_mul, Complex.norm_ofNat]; linarith [w.2]⟩
        invFun := fun y => ⟨(1 / 2 : ℂ) * y.1, by
          rw [norm_mul, one_div, norm_inv, Complex.norm_ofNat]; linarith [y.2]⟩
        left_inv := fun w => by apply Subtype.ext; simp
        right_inv := fun y => by apply Subtype.ext; simp
        continuous_toFun :=
          (continuous_const.mul continuous_subtype_val).subtype_mk (fun w => by
            dsimp; rw [norm_mul, Complex.norm_ofNat]; linarith [w.2])
        continuous_invFun :=
          (continuous_const.mul continuous_subtype_val).subtype_mk (fun y => by
            dsimp; rw [norm_mul, one_div, norm_inv, Complex.norm_ofNat]; linarith [y.2]) }
    have hPunc_open : IsOpen ({w : UnitDisk | w.1 ≠ 0}) :=
      isOpen_ne.preimage continuous_subtype_val
    have hF_open_sub : IsOpenMap (fun z : AnnOpen => F_complex z.1) := by
      have hcomp : (fun z : AnnOpen => F_complex z.1) =
          scale2 ∘ q ∘ twistHomeo ∘ Subtype.val ∘ blowHomeo := rfl
      rw [hcomp]
      exact scale2.isOpenMap.comp
        (q_isOpenMap.comp
          (twistHomeo.isOpenMap.comp
            (hPunc_open.isOpenMap_subtype_val.comp blowHomeo.isOpenMap)))
    have hU_sub : IsOpen (Subtype.val ⁻¹' U : Set AnnOpen) := hU.preimage continuous_subtype_val
    have himg : F_complex '' (U \ C1) = (fun z : AnnOpen => F_complex z.1) '' (Subtype.val ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z, ⟨hzU, hzC⟩, rfl⟩
        exact ⟨⟨z, hzC⟩, hzU, rfl⟩
      · rintro ⟨⟨z, hzC⟩, hzU, rfl⟩
        exact ⟨z, ⟨hzU, hzC⟩, rfl⟩
    rw [himg]
    exact hF_open_sub _ hU_sub

theorem mo_452140_main :
    ∃ f : Annulus → Disk, Continuous f ∧ IsOpenMap f ∧
      (∀ x : Annulus, ‖x.val‖ = 2 → (f x).val = x.val) ∧
      ∀ x : Annulus, ‖x.val‖ = 1 → (f x).val = 0 := by
  let r := Complex.orthonormalBasisOneI.repr
  let e := r.toHomeomorph
  let A : Annulus ≃ₜ AnnulusC := e.symm.subtype fun x => by
    rw [show ‖e.symm x‖ = ‖x‖ from r.symm.norm_map x]
  let B : DiskC ≃ₜ Disk := e.subtype fun x => by rw [show ‖e x‖ = ‖x‖ from r.norm_map x]
  refine ⟨B ∘ F_complex ∘ A, B.continuous.comp (F_complex_continuous.comp A.continuous),
    B.isOpenMap.comp (F_complex_isOpenMap.comp A.isOpenMap), fun x hx => ?_, fun x hx => ?_⟩
  · show r (F_complex (A x)).1 = x.1
    rw [F_complex_outer _ ((r.symm.norm_map x.1).trans hx)]
    exact r.apply_symm_apply x.1
  · show r (F_complex (A x)).1 = 0
    rw [F_complex_inner _ ((r.symm.norm_map x.1).trans hx), map_zero]

end OMA.S_mo_452140.Proof

theorem OMA.solution : type_of% @OMA.S_mo_452140.main :=
  OMA.S_mo_452140.Proof.mo_452140_main
