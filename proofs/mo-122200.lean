import OMAStatements.S_mo_122200
import Mathlib

namespace LabO
open OMA.S_mo_122200
open scoped InnerProductSpace

/-- Reflection of v in the hyperplane orthogonal to u. -/
noncomputable def mirror {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) : E :=
  v - (2 * ⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ) • u

theorem inner_mirror {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v w : E)
    (hu : ⟪u, u⟫_ℝ ≠ 0) : ⟪mirror u v, mirror u w⟫_ℝ = ⟪v, w⟫_ℝ := by
  unfold mirror
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v]
  field_simp
  ring

theorem mirror_fix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (h : ⟪u, v⟫_ℝ = 0) : mirror u v = v := by
  unfold mirror
  rw [h, mul_zero, zero_div, zero_smul, sub_zero]

theorem inner_mirror_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ⟪mirror u v, v⟫_ℝ = ⟪v, v⟫_ℝ - 2 * ⟪u, v⟫_ℝ ^ 2 / ⟪u, u⟫_ℝ := by
  unfold mirror
  rw [inner_sub_left, real_inner_smul_left]
  ring

theorem inner_u {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e w : E)
    (he : ⟪e, e⟫_ℝ = 1) (hew : ⟪e, w⟫_ℝ = 0) (t : ℝ) :
    ⟪t • e + w, t • e + w⟫_ℝ = t ^ 2 + ⟪w, w⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm e w, he, hew]
  ring

theorem key {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e w v : E)
    (he : ⟪e, e⟫_ℝ = 1) (hew : ⟪e, w⟫_ℝ = 0) (hm : 0 < ⟪w, w⟫_ℝ) (t s : ℝ)
    (h : mirror (t • e + w) v = mirror (s • e + w) v) :
    (t * ⟪e, v⟫_ℝ + ⟪w, v⟫_ℝ) ^ 2 * (s ^ 2 + ⟪w, w⟫_ℝ) =
      (s * ⟪e, v⟫_ℝ + ⟪w, v⟫_ℝ) ^ 2 * (t ^ 2 + ⟪w, w⟫_ℝ) := by
  have h1 : ⟪mirror (t • e + w) v, v⟫_ℝ = ⟪mirror (s • e + w) v, v⟫_ℝ := by rw [h]
  rw [inner_mirror_self, inner_mirror_self, inner_u e w he hew t, inner_u e w he hew s,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  have ht : (0 : ℝ) < t ^ 2 + ⟪w, w⟫_ℝ := by positivity
  have hs : (0 : ℝ) < s ^ 2 + ⟪w, w⟫_ℝ := by positivity
  have h2 : (t * ⟪e, v⟫_ℝ + ⟪w, v⟫_ℝ) ^ 2 / (t ^ 2 + ⟪w, w⟫_ℝ) =
      (s * ⟪e, v⟫_ℝ + ⟪w, v⟫_ℝ) ^ 2 / (s ^ 2 + ⟪w, w⟫_ℝ) := by
    linear_combination (-1 / 2 : ℝ) * h1
  rw [div_eq_div_iff ht.ne' hs.ne'] at h2
  exact h2

theorem sq_inj_pos (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (h : t ^ 2 = s ^ 2) : t = s := by
  have h1 : (t - s) * (t + s) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · linarith

theorem basis_data (n : ℕ) (hn : 2 < n) (x : Ambient n) (hx : ‖x‖ = 1) :
    ∃ (y : Fin n → Ambient n) (i0 i1 : Fin n) (w : Ambient n),
      (∀ i j, ⟪y i, y j⟫_ℝ = if i = j then (1 : ℝ) else 0) ∧ y i0 = x ∧ i1 ≠ i0 ∧
      ⟪w, y i0⟫_ℝ = 0 ∧ ⟪w, y i1⟫_ℝ = 0 ∧ (∀ i, i ≠ i0 → i ≠ i1 → ⟪w, y i⟫_ℝ = 1) ∧
      0 < ⟪w, w⟫_ℝ := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun h => absurd (Fin.mk.inj h) (by decide)
  have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
    fun h => absurd (Fin.mk.inj h) (by decide)
  have h21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
    fun h => absurd (Fin.mk.inj h) (by decide)
  generalize (⟨0, by omega⟩ : Fin n) = i0 at h10 h20
  generalize (⟨1, by omega⟩ : Fin n) = i1 at h10 h21
  generalize (⟨2, by omega⟩ : Fin n) = i2 at h20 h21
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := Ambient n) (ι := Fin n) finrank_euclideanSpace (v := fun _ => x) (s := {i0})
    (by
      rw [orthonormal_subsingleton_iff]
      intro i
      exact hx)
  have hb0 : b i0 = x := hb i0 (Set.mem_singleton i0)
  have hon : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hsum : ∀ i, ⟪∑ j, b j, b i⟫_ℝ = 1 := by
    intro i
    rw [sum_inner]
    simp only [hon]
    rw [Finset.sum_ite_eq']
    exact if_pos (Finset.mem_univ i)
  have hw : ∀ i, ⟪(∑ j, b j) - b i0 - b i1, b i⟫_ℝ =
      1 - (if i0 = i then (1 : ℝ) else 0) - (if i1 = i then (1 : ℝ) else 0) := by
    intro i
    rw [inner_sub_left, inner_sub_left, hsum, hon, hon]
  refine ⟨fun i => b i, i0, i1, (∑ j, b j) - b i0 - b i1, hon, hb0, h10, ?_, ?_, ?_, ?_⟩
  · rw [hw, if_pos rfl, if_neg h10]
    ring
  · rw [hw, if_neg (Ne.symm h10), if_pos rfl]
    ring
  · intro i hi0 hi1
    rw [hw, if_neg (Ne.symm hi0), if_neg (Ne.symm hi1)]
    ring
  · have h2 : ⟪(∑ j, b j) - b i0 - b i1, b i2⟫_ℝ = 1 := by
      rw [hw, if_neg (Ne.symm h20), if_neg (Ne.symm h21)]
      ring
    have hne : (∑ j, b j) - b i0 - b i1 ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at h2
      exact zero_ne_one h2
    exact real_inner_self_pos.mpr hne

theorem core (n : ℕ) (hn : 2 < n) (x : UnitSphere n) :
    ∃ (F : ℝ → Fin n → UnitSphere n) (i0 i1 : Fin n), i1 ≠ i0 ∧
      (∀ t i j, i ≠ j → ⟪(F t i : Ambient n), (F t j : Ambient n)⟫_ℝ = 0) ∧
      (∀ t, F t i0 = x) ∧
      (∀ i, i ≠ i0 → ∀ t s, 0 < t → 0 < s → F t i = F s i → t = s) := by
  have hx : ‖(x : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  obtain ⟨y, i0, i1, w, hon, hy0, h10, hw0, hw1, hwi, hm⟩ := basis_data n hn x hx
  have he : ⟪y i1, y i1⟫_ℝ = 1 := by rw [hon, if_pos rfl]
  have hew : ⟪y i1, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw1
  have hu : ∀ t : ℝ, ⟪t • y i1 + w, t • y i1 + w⟫_ℝ ≠ 0 := by
    intro t
    rw [inner_u (y i1) w he hew t]
    positivity
  have hunit : ∀ (t : ℝ) (i : Fin n),
      mirror (t • y i1 + w) (y i) ∈ Metric.sphere (0 : Ambient n) 1 := by
    intro t i
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, inner_mirror _ _ _ (hu t), hon,
      if_pos rfl, Real.sqrt_one]
  refine ⟨fun t i => ⟨mirror (t • y i1 + w) (y i), hunit t i⟩, i0, i1, h10, ?_, ?_, ?_⟩
  · intro t i j hij
    show ⟪mirror (t • y i1 + w) (y i), mirror (t • y i1 + w) (y j)⟫_ℝ = 0
    rw [inner_mirror _ _ _ (hu t), hon, if_neg hij]
  · intro t
    apply Subtype.ext
    show mirror (t • y i1 + w) (y i0) = (x : Ambient n)
    rw [mirror_fix, hy0]
    rw [inner_add_left, real_inner_smul_left, hon, if_neg h10, hw0]
    ring
  · intro i hi t s ht hs hts
    have h1 : mirror (t • y i1 + w) (y i) = mirror (s • y i1 + w) (y i) := congrArg Subtype.val hts
    have h2 := key (y i1) w (y i) he hew hm t s h1
    rw [hon] at h2
    apply sq_inj_pos t s ht hs
    by_cases hi1 : i = i1
    · rw [hi1, if_pos rfl, hw1] at h2
      have h3 : (t ^ 2 - s ^ 2) * ⟪w, w⟫_ℝ = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · exact absurd h4 hm.ne'
    · rw [if_neg (Ne.symm hi1), hwi i hi hi1] at h2
      linear_combination (-1 : ℝ) * h2

theorem count (S : Type) (n : ℕ) (F : ℝ → Fin n → S) (i0 : Fin n) (U : Set S)
    (hU : Cardinal.mk U < Cardinal.continuum)
    (hinj : ∀ i, i ≠ i0 → ∀ t s, 0 < t → 0 < s → F t i = F s i → t = s) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, i ≠ i0 → F t i ∉ U := by
  by_contra hcon
  have hcon2 : ∀ t : ℝ, 0 < t → ∃ i, i ≠ i0 ∧ F t i ∈ U := by
    intro t ht
    by_contra hno
    exact hcon ⟨t, ht, fun i hi hiU => hno ⟨i, hi, hiU⟩⟩
  choose g hg0 hgU using hcon2
  have hφ : Function.Injective
      (fun t : Set.Ioi (0 : ℝ) => ((g t.1 t.2, ⟨F t.1 (g t.1 t.2), hgU t.1 t.2⟩) : Fin n × U)) := by
    intro t s hts
    have h1 : g t.1 t.2 = g s.1 s.2 := congrArg Prod.fst hts
    have h2 : F t.1 (g t.1 t.2) = F s.1 (g s.1 s.2) := congrArg (fun p => (p.2 : S)) hts
    rw [← h1] at h2
    exact Subtype.ext (hinj _ (hg0 t.1 t.2) t.1 s.1 t.2 s.2 h2)
  have h3 : Cardinal.mk (Set.Ioi (0 : ℝ)) ≤ Cardinal.mk (Fin n × U) :=
    Cardinal.mk_le_of_injective hφ
  rw [Cardinal.mk_Ioi_real, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_fin] at h3
  exact absurd h3 (not_le.mpr (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
    (Cardinal.nat_lt_continuum n) hU))

theorem card_le (n : ℕ) : Cardinal.mk (UnitSphere n) ≤ Cardinal.continuum := by
  have h1 : Cardinal.mk (UnitSphere n) ≤ Cardinal.mk (Ambient n) := Cardinal.mk_subtype_le _
  have h2 : Cardinal.mk (Ambient n) = Cardinal.mk (Fin n → ℝ) :=
    Cardinal.mk_congr (EuclideanSpace.equiv (Fin n) ℝ).toEquiv
  have h3 : Cardinal.mk (Fin n → ℝ) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_fin]
    exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum
  rw [h2] at h1
  exact h1.trans h3

theorem avoid :
    ∀ n : ℕ, 2 < n → ∀ (x : UnitSphere n) (U : Set (UnitSphere n)),
      Cardinal.mk U < Cardinal.mk (UnitSphere n) → x ∉ U →
      ∃ b : Fin n → UnitSphere n,
        (∀ i j, i ≠ j → ⟪(b i : Ambient n), (b j : Ambient n)⟫_ℝ = 0) ∧ Function.Injective b ∧
          x ∈ Set.range b ∧ ∀ i, b i = x ∨ b i ∉ U := by
  intro n hn x U hU _
  obtain ⟨F, i0, i1, h10, horth, hfix, hinj⟩ := core n hn x
  obtain ⟨t, ht, htU⟩ := count (UnitSphere n) n F i0 U (lt_of_lt_of_le hU (card_le n)) hinj
  refine ⟨F t, horth t, ?_, ⟨i0, hfix t⟩, ?_⟩
  · intro i j hij
    by_contra hne
    have h0 := horth t i j hne
    rw [hij] at h0
    have h1 : ‖((F t j : UnitSphere n) : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.mp (F t j).2
    rw [real_inner_self_eq_norm_sq, h1] at h0
    norm_num at h0
  · intro i
    by_cases hi : i = i0
    · left
      rw [hi]
      exact hfix t
    · right
      exact htU i hi

theorem infinite :
    ∀ n : ℕ, 2 < n → Infinite (UnitSphere n) := by
  intro n hn
  have hx : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) ∈
      Metric.sphere (0 : Ambient n) 1 := by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
  obtain ⟨F, i0, i1, h10, horth, hfix, hinj⟩ := core n hn ⟨_, hx⟩
  exact Infinite.of_injective (fun t : Set.Ioi (0 : ℝ) => F t.1 i1)
    (fun t s hts => Subtype.ext (hinj i1 h10 t.1 s.1 t.2 s.2 hts))

end LabO

namespace LabP
open OMA.S_mo_122200
open scoped InnerProductSpace

/-- Recursion along a well-founded relation: a choice of frames c x such that at every x
either c x repeats an earlier frame that contains x, or no earlier frame contains x and
c x is a good injective frame through x avoiding all earlier frames, whenever one exists. -/
theorem exists_rec {S : Type} {n : ℕ} (Good : (Fin n → S) → Prop) (r : S → S → Prop)
    (hwf : WellFounded r) :
    ∃ c : S → (Fin n → S), ∀ x,
      (∃ y, r y x ∧ x ∈ Set.range (c y) ∧ c x = c y) ∨
      ((¬ ∃ y, r y x ∧ x ∈ Set.range (c y)) ∧
        ((∃ b : Fin n → S, Good b ∧ Function.Injective b ∧ x ∈ Set.range b ∧
            ∀ i, b i = x ∨ ∀ y, r y x → b i ∉ Set.range (c y)) →
          Good (c x) ∧ Function.Injective (c x) ∧ x ∈ Set.range (c x) ∧
            ∀ i, c x i = x ∨ ∀ y, r y x → c x i ∉ Set.range (c y))) := by
  classical
  let F : (x : S) → ((y : S) → r y x → (Fin n → S)) → (Fin n → S) := fun x f =>
    if h1 : ∃ y, ∃ h : r y x, x ∈ Set.range (f y h) then f h1.choose h1.choose_spec.choose
    else if h2 : ∃ b : Fin n → S, Good b ∧ Function.Injective b ∧ x ∈ Set.range b ∧
        ∀ i, b i = x ∨ ∀ y (h : r y x), b i ∉ Set.range (f y h) then h2.choose
    else fun _ => x
  refine ⟨hwf.fix F, fun x => ?_⟩
  have hx : hwf.fix F x = F x (fun y _ => hwf.fix F y) := hwf.fix_eq F x
  by_cases h1 : ∃ y, ∃ _ : r y x, x ∈ Set.range (hwf.fix F y)
  · left
    refine ⟨h1.choose, h1.choose_spec.choose, h1.choose_spec.choose_spec, ?_⟩
    exact hx.trans (dif_pos h1)
  · right
    refine ⟨fun ⟨y, hy, hxy⟩ => h1 ⟨y, hy, hxy⟩, fun h2 => ?_⟩
    have h2' : ∃ b : Fin n → S, Good b ∧ Function.Injective b ∧ x ∈ Set.range b ∧
        ∀ i, b i = x ∨ ∀ y (_ : r y x), b i ∉ Set.range (hwf.fix F y) := h2
    have hx2 : hwf.fix F x = h2'.choose := hx.trans ((dif_neg h1).trans (dif_pos h2'))
    rw [hx2]
    exact h2'.choose_spec

theorem partition :
    ∀ (S : Type) (n : ℕ) (Good : (Fin n → S) → Prop), Infinite S →
      (∀ (x : S) (U : Set S), Cardinal.mk U < Cardinal.mk S → x ∉ U →
        ∃ b : Fin n → S, Good b ∧ Function.Injective b ∧ x ∈ Set.range b ∧ ∀ i, b i = x ∨ b i ∉ U) →
      ∃ B : Set (Fin n → S), (∀ b ∈ B, Good b ∧ Function.Injective b) ∧
        (∀ x : S, ∃ b ∈ B, x ∈ Set.range b) ∧
        (∀ b ∈ B, ∀ b' ∈ B, ∀ i j, b i = b' j → b = b') := by
  intro S n Good hS H
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq S
  have := hwo
  have hwf : WellFounded r := IsWellFounded.wf
  obtain ⟨c, hc⟩ := exists_rec Good r hwf
  -- the union of the earlier ranges is small
  have hcard : ∀ x, Cardinal.mk {s : S | ∃ y, r y x ∧ s ∈ Set.range (c y)} < Cardinal.mk S := by
    intro x
    have h1 : Cardinal.mk {y // r y x} < Cardinal.mk S := Cardinal.card_typein_lt (r := r) x hr
    have h2 : Cardinal.mk {s : S | ∃ y, r y x ∧ s ∈ Set.range (c y)} ≤
        Cardinal.mk ({y // r y x} × Fin n) := by
      refine Cardinal.mk_le_of_surjective
        (f := fun p : {y // r y x} × Fin n => ⟨c p.1.1 p.2, p.1.1, p.1.2, p.2, rfl⟩) ?_
      rintro ⟨s, y, hy, i, rfl⟩
      exact ⟨(⟨y, hy⟩, i), rfl⟩
    refine lt_of_le_of_lt h2 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_fin]
    exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk S) h1
      (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk S))
  -- the specification of the recursion with the hypothesis applied
  have hspec : ∀ x, (∃ y, r y x ∧ x ∈ Set.range (c y) ∧ c x = c y) ∨
      ((¬ ∃ y, r y x ∧ x ∈ Set.range (c y)) ∧ Good (c x) ∧ Function.Injective (c x) ∧
        x ∈ Set.range (c x) ∧ ∀ i, c x i = x ∨ ∀ y, r y x → c x i ∉ Set.range (c y)) := by
    intro x
    rcases hc x with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2 ?_⟩
      obtain ⟨b, hb1, hb2, hb3, hb4⟩ := H x {s : S | ∃ y, r y x ∧ s ∈ Set.range (c y)}
        (hcard x) (fun ⟨y, hy, hxy⟩ => h1 ⟨y, hy, hxy⟩)
      refine ⟨b, hb1, hb2, hb3, fun i => ?_⟩
      rcases hb4 i with h | h
      · exact Or.inl h
      · exact Or.inr (fun y hy hmem => h ⟨y, hy, hmem⟩)
  -- claim 1: every frame is good and injective
  have hgood : ∀ x, Good (c x) ∧ Function.Injective (c x) := by
    intro x
    refine hwf.induction (C := fun x => Good (c x) ∧ Function.Injective (c x)) x ?_
    intro x ih
    rcases hspec x with ⟨y, hy, _, hxy⟩ | ⟨_, h1, h2, _, _⟩
    · rw [hxy]
      exact ih y hy
    · exact ⟨h1, h2⟩
  -- claim 2: every point lies on its own frame
  have hmem : ∀ x, x ∈ Set.range (c x) := by
    intro x
    rcases hspec x with ⟨y, _, hxm, hxy⟩ | ⟨_, _, _, h3, _⟩
    · rw [hxy]
      exact hxm
    · exact h3
  -- claim 3: a frame that shares a value with an earlier frame is equal to it
  have hdisj : ∀ x, ∀ y, r y x → ∀ i j, c x i = c y j → c x = c y := by
    intro x
    refine hwf.induction (C := fun x => ∀ y, r y x → ∀ i j, c x i = c y j → c x = c y) x ?_
    intro x ih y hy i j hij
    rcases hspec x with ⟨z, hz, _, hxz⟩ | ⟨hnot, _, _, _, h4⟩
    · rw [hxz] at hij ⊢
      rcases trichotomous_of r z y with hzy | hzy | hzy
      · exact (ih y hy z hzy j i hij.symm).symm
      · rw [hzy]
      · exact ih z hz y hzy i j hij
    · exfalso
      rcases h4 i with h | h
      · exact hnot ⟨y, hy, j, hij.symm.trans h⟩
      · exact h y hy ⟨j, hij.symm⟩
  refine ⟨Set.range c, ?_, ?_, ?_⟩
  · rintro b ⟨x, rfl⟩
    exact hgood x
  · intro x
    exact ⟨c x, ⟨x, rfl⟩, hmem x⟩
  · rintro b ⟨x, rfl⟩ b' ⟨y, rfl⟩ i j hij
    rcases trichotomous_of r x y with h | h | h
    · exact (hdisj y x h j i hij.symm).symm
    · rw [h]
    · exact hdisj x y h i j hij

end LabP

namespace LabE
open OMA.S_mo_122200
open scoped InnerProductSpace

/-- The set of all cyclic shifts of the frames of B. -/
def shifts {S : Type} (m : ℕ) (B : Set (Fin (m + 1) → S)) : Set (Fin (m + 1) → S) :=
  {e | ∃ b ∈ B, ∃ k : Fin (m + 1), e = b ∘ (Equiv.addRight k)}

theorem shifts_good {S : Type} (m : ℕ) (Good : (Fin (m + 1) → S) → Prop)
    (hperm : ∀ (b : Fin (m + 1) → S) (σ : Equiv.Perm (Fin (m + 1))), Good b → Good (b ∘ σ))
    (B : Set (Fin (m + 1) → S)) (hB : ∀ b ∈ B, Good b) :
    ∀ e ∈ shifts m B, Good e := by
  rintro e ⟨b, hb, k, rfl⟩
  exact hperm b (Equiv.addRight k) (hB b hb)

theorem shifts_surjOn {S : Type} (m : ℕ) (B : Set (Fin (m + 1) → S))
    (hcov : ∀ x : S, ∃ b ∈ B, x ∈ Set.range b) (i : Fin (m + 1)) :
    Set.SurjOn (fun e : Fin (m + 1) → S => e i) (shifts m B) Set.univ := by
  intro x _
  obtain ⟨b, hb, j, rfl⟩ := hcov x
  refine ⟨b ∘ (Equiv.addRight (j - i)), ⟨b, hb, j - i, rfl⟩, ?_⟩
  show b (i + (j - i)) = b j
  rw [add_sub_cancel]

theorem shifts_injOn {S : Type} (m : ℕ) (B : Set (Fin (m + 1) → S))
    (hinj : ∀ b ∈ B, Function.Injective b)
    (hdisj : ∀ b ∈ B, ∀ b' ∈ B, ∀ i j, b i = b' j → b = b') (i : Fin (m + 1)) :
    Set.InjOn (fun e : Fin (m + 1) → S => e i) (shifts m B) := by
  rintro e ⟨b, hb, k, rfl⟩ e' ⟨b', hb', k', rfl⟩ h
  have h1 : b (i + k) = b' (i + k') := h
  have hbb : b = b' := hdisj b hb b' hb' _ _ h1
  subst hbb
  have h2 : i + k = i + k' := hinj b hb h1
  have h3 : k = k' := add_left_cancel h2
  rw [h3]

theorem frames :
    ∀ (S : Type) (n : ℕ) (Good : (Fin n → S) → Prop), 0 < n →
      (∀ (b : Fin n → S) (σ : Equiv.Perm (Fin n)), Good b → Good (b ∘ σ)) →
      ∀ B : Set (Fin n → S), (∀ b ∈ B, Good b ∧ Function.Injective b) →
        (∀ x : S, ∃ b ∈ B, x ∈ Set.range b) →
        (∀ b ∈ B, ∀ b' ∈ B, ∀ i j, b i = b' j → b = b') →
        ∃ E : Set (Fin n → S), (∀ e ∈ E, Good e) ∧ ∀ i, Set.BijOn (fun e => e i) E Set.univ := by
  intro S n Good hn hperm B hB hcov hdisj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨shifts m B, shifts_good m Good hperm B (fun b hb => (hB b hb).1), ?_⟩
  intro i
  exact ⟨fun _ _ => Set.mem_univ _,
    shifts_injOn m B (fun b hb => (hB b hb).2) hdisj i,
    shifts_surjOn m B hcov i⟩
end LabE

namespace LabC
open OMA.S_mo_122200
open scoped InnerProductSpace

theorem cantor_continuous : Continuous (Cardinal.cantorFunction (1 / 3 : ℝ)) := by
  have h : Continuous fun x : ℕ → Bool => ∑' n, Cardinal.cantorFunctionAux (1 / 3 : ℝ) x n := by
    refine continuous_tsum (u := fun n : ℕ => (1 / 3 : ℝ) ^ n) ?_
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    · intro n
      have hcomp : (fun x : ℕ → Bool => Cardinal.cantorFunctionAux (1 / 3 : ℝ) x n)
          = (fun b : Bool => cond b ((1 / 3 : ℝ) ^ n) 0) ∘ (fun x : ℕ → Bool => x n) := rfl
      rw [hcomp]
      exact continuous_of_discreteTopology.comp (continuous_apply n)
    · intro n x
      cases hx : x n
      · rw [Cardinal.cantorFunctionAux_false hx, norm_zero]
        positivity
      · rw [Cardinal.cantorFunctionAux_true hx, Real.norm_of_nonneg (by positivity)]
  exact h

theorem embed (m : ℕ) (hm : 0 < m) :
    ∃ ι : (ℕ → Bool) → EuclideanSpace ℝ (Fin m), Topology.IsEmbedding ι := by
  have hv : EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) ≠ 0 := by
    intro h
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (⟨0, hm⟩ : Fin m)).mp h)
  refine ⟨fun x => Cardinal.cantorFunction (1 / 3 : ℝ) x •
    EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), ?_⟩
  have hc : Continuous fun x : ℕ → Bool => Cardinal.cantorFunction (1 / 3 : ℝ) x •
      EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) :=
    cantor_continuous.smul continuous_const
  have hi : Function.Injective fun x : ℕ → Bool => Cardinal.cantorFunction (1 / 3 : ℝ) x •
      EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) :=
    (smul_left_injective ℝ hv).comp
      (Cardinal.cantorFunction_injective (by norm_num) (by norm_num))
  exact (hc.isClosedEmbedding hi).isEmbedding

theorem sect :
    ∀ (m : ℕ), 0 < m → ∀ (K : Type) [MetricSpace K] [CompactSpace K] (E : Set K),
      ∃ (D : Set (EuclideanSpace ℝ (Fin m))) (φ : D → K),
        Continuous φ ∧ Function.Injective φ ∧ Set.range φ = E := by
  intro m hm K _ _ E
  rcases isEmpty_or_nonempty K with hK | hK
  · have hD : ∀ d : (∅ : Set (EuclideanSpace ℝ (Fin m))), False :=
      fun d => (Set.mem_empty_iff_false _).mp d.2
    refine ⟨∅, fun d => (hD d).elim, ?_, ?_, ?_⟩
    · exact continuous_iff_continuousAt.mpr fun d => (hD d).elim
    · exact fun d => (hD d).elim
    · exact Set.ext fun x => (hK.false x).elim
  · obtain ⟨h, hc, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact K
    obtain ⟨ι, hι⟩ := embed m hm
    obtain ⟨s, hs⟩ : ∃ s : K → (ℕ → Bool), ∀ x, h (s x) = x :=
      ⟨Function.surjInv hsurj, Function.surjInv_eq hsurj⟩
    have e : ↥(s '' E) ≃ₜ ↥(ι '' (s '' E)) := hι.homeomorphImage (s '' E)
    refine ⟨ι '' (s '' E), fun d => h ((e.symm d : ↥(s '' E)) : ℕ → Bool), ?_, ?_, ?_⟩
    · exact hc.comp (continuous_subtype_val.comp e.symm.continuous)
    · intro d d' hdd
      have h1 : ((e.symm d : ↥(s '' E)) : ℕ → Bool) = (e.symm d' : ↥(s '' E)) := by
        obtain ⟨x, hx, hxe⟩ := (e.symm d).2
        obtain ⟨x', hx', hxe'⟩ := (e.symm d').2
        have hdd' : h ((e.symm d : ↥(s '' E)) : ℕ → Bool)
            = h ((e.symm d' : ↥(s '' E)) : ℕ → Bool) := hdd
        rw [← hxe, ← hxe', hs, hs] at hdd'
        rw [← hxe, ← hxe', hdd']
      exact e.symm.injective (Subtype.ext h1)
    · ext x
      constructor
      · rintro ⟨d, rfl⟩
        obtain ⟨y, hy, hye⟩ := (e.symm d).2
        show h ((e.symm d : ↥(s '' E)) : ℕ → Bool) ∈ E
        rw [← hye, hs]
        exact hy
      · intro hx
        refine ⟨e ⟨s x, Set.mem_image_of_mem s hx⟩, ?_⟩
        show h ((e.symm (e ⟨s x, Set.mem_image_of_mem s hx⟩) : ↥(s '' E)) : ℕ → Bool) = x
        rw [e.symm_apply_apply]
        exact hs x

end LabC

namespace LabA
open OMA.S_mo_122200
open scoped InnerProductSpace
theorem result : type_of% @OMA.S_mo_122200.main := by
  intro n hn
  obtain ⟨B, hB1, hB2, hB3⟩ := LabP.partition (UnitSphere n) n
    (fun b => ∀ i j, i ≠ j → ⟪(b i : Ambient n), (b j : Ambient n)⟫_ℝ = 0)
    (LabO.infinite n hn) (LabO.avoid n hn)
  obtain ⟨E, hE1, hE2⟩ := LabE.frames (UnitSphere n) n
    (fun b => ∀ i j, i ≠ j → ⟪(b i : Ambient n), (b j : Ambient n)⟫_ℝ = 0) (by omega)
    (fun b σ hb i j hij => hb (σ i) (σ j) (fun h => hij (σ.injective h))) B hB1 hB2 hB3
  obtain ⟨D, φ, hφc, hφi, hφr⟩ := LabC.sect (n - 1) (by omega) (Fin n → UnitSphere n) E
  have hmem : ∀ x : D, φ x ∈ E := fun x => hφr ▸ Set.mem_range_self x
  refine ⟨D, fun i x => φ x i, ?_, ?_⟩
  · intro i
    refine ⟨(continuous_apply i).comp hφc, ?_, ?_⟩
    · intro x y hxy
      exact hφi ((hE2 i).injOn (hmem x) (hmem y) hxy)
    · intro s
      obtain ⟨e, he, hes⟩ := (hE2 i).surjOn (Set.mem_univ s)
      rw [← hφr] at he
      obtain ⟨x, rfl⟩ := he
      exact ⟨x, hes⟩
  · intro x i j hij
    exact hE1 (φ x) (hmem x) i j hij
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_122200.main := LabA.result
