import OMAStatements.S_mo_503633

open OMA.S_mo_503633
open Set Filter Topology TopologicalSpace

namespace MO503633

abbrev Cube := ℝ → Bool
abbrev Ambient := Cube × (ℝ × ℝ)

def origin : Cube := fun _ => false

abbrev Space := {p : Ambient // p.1 ≠ origin ∨ Irrational p.2.1}

def axis (s t : ℝ) (hs : Irrational s) : Space :=
  ⟨(origin, s, t), Or.inr hs⟩

def plane (z : Cube) (hz : z ≠ origin) (p : ℝ × ℝ) : Space :=
  ⟨(z, p), Or.inl hz⟩

lemma continuous_axis_height (s : ℝ) (hs : Irrational s) :
    Continuous (fun t => axis s t hs) :=
  (continuous_const.prodMk (continuous_const.prodMk continuous_id)).subtype_mk _

lemma continuous_plane (z : Cube) (hz : z ≠ origin) :
    Continuous (plane z hz) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

lemma finite_coordinates {p : ℝ × ℝ} (hp : Irrational p.1)
    {V : Set Space} (hV : IsOpen V) (h : axis p.1 p.2 hp ∈ V) :
    ∃ I : Set ℝ, I.Finite ∧
      ∀ (z : Cube) (hz : z ≠ origin), (∀ i ∈ I, z i = false) → plane z hz p ∈ V := by
  let g : Cube → Space := fun z => ⟨(z, p), Or.inr hp⟩
  have hg : Continuous g := (continuous_id.prodMk continuous_const).subtype_mk _
  have horigin : origin ∈ g ⁻¹' V := by
    change g origin ∈ V
    have heq : g origin = axis p.1 p.2 hp := Subtype.ext (Prod.ext rfl (Prod.eta p).symm)
    rwa [heq]
  have hN := (hV.preimage hg).mem_nhds horigin
  rw [nhds_pi] at hN
  obtain ⟨I, hI, W, hW, hsub⟩ := Filter.mem_pi.mp hN
  refine ⟨I, hI, ?_⟩
  intro z hz hzero
  have hm : z ∈ I.pi W := by
    intro i hi
    rw [hzero i hi]
    exact mem_of_mem_nhds (hW i)
  exact hsub hm

lemma common_plane {ι : Type} [Countable ι] (p : ι → ℝ × ℝ)
    (hp : ∀ i, Irrational (p i).1) (V : ι → Set Space)
    (hV : ∀ i, IsOpen (V i)) (h : ∀ i, axis (p i).1 (p i).2 (hp i) ∈ V i) :
    ∃ (z : Cube) (hz : z ≠ origin), ∀ i, plane z hz (p i) ∈ V i := by
  classical
  choose I hI hsub using fun i => finite_coordinates (hp i) (hV i) (h i)
  have hc : (⋃ i, I i).Countable := countable_iUnion fun i => (hI i).countable
  have hn : ¬ (univ : Set ℝ) ⊆ ⋃ i, I i :=
    fun ha => not_countable_univ (hc.mono ha)
  obtain ⟨j, -, hj⟩ := Set.not_subset.mp hn
  let z : Cube := fun k => if k = j then true else false
  have hz : z ≠ origin := by
    intro heq
    have hj' := congrFun heq j
    simp [z, origin] at hj'
  refine ⟨z, hz, fun i => hsub i z hz ?_⟩
  intro k hk
  have hne : k ≠ j := by
    rintro rfl
    exact hj (mem_iUnion.mpr ⟨i, hk⟩)
  simp [z, hne]

lemma step_pos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by
  positivity

lemma step_le_one (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

lemma step_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma irrational_sequence {U : Set Space} (hU : IsOpen U)
    (hbase : axis (Real.sqrt 2) 0 irrational_sqrt_two ∈ U) :
    ∃ (q : ℚ) (s : ℕ → ℝ) (hs : ∀ n, Irrational (s n)),
      Tendsto s atTop (𝓝 (q : ℝ)) ∧ ∀ n, axis (s n) 0 (hs n) ∈ U := by
  let g : {s : ℝ // Irrational s} → Space := fun s => axis s.1 0 s.2
  have hg : Continuous g :=
    (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  obtain ⟨W, hW, heq⟩ := isOpen_induced_iff.mp (hU.preimage hg)
  have hroot : Real.sqrt 2 ∈ W := by
    change (⟨Real.sqrt 2, irrational_sqrt_two⟩ : {s : ℝ // Irrational s}) ∈
      Subtype.val ⁻¹' W
    rw [heq]
    exact hbase
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW _ hroot
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show Real.sqrt 2 < Real.sqrt 2 + ε / 2 by linarith)
  have hδ : 0 < ε / 2 := by positivity
  have hex (n : ℕ) : ∃ r : ℝ, Irrational r ∧ (q : ℝ) < r ∧
      r < (q : ℝ) + (ε / 2) * (1 / ((n : ℝ) + 1)) :=
    exists_irrational_btwn (lt_add_of_pos_right _ (mul_pos hδ (step_pos n)))
  choose s hs hqs hsq using hex
  refine ⟨q, s, hs, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => (q : ℝ) + (ε / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (q : ℝ)) := by
      simpa using (step_tendsto.const_mul (ε / 2)).const_add (q : ℝ)
    exact tendsto_const_nhds.squeeze hlim (fun n => (hqs n).le) (fun n => (hsq n).le)
  · intro n
    change (⟨s n, hs n⟩ : {s : ℝ // Irrational s}) ∈ g ⁻¹' U
    rw [← heq]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hbound := mul_le_mul_of_nonneg_left (step_le_one n) hδ.le
    constructor <;> linarith [hqs n, hsq n]

lemma last_height {U : Set Space}
    (hU : U ⊆ {x : Space | x.val.2.2 < 1}) {s : ℝ}
    (hs : Irrational s) (hzero : axis s 0 hs ∈ U) :
    ∃ b ∈ Icc (0 : ℝ) 1, axis s b hs ∈ closure U ∧
      ∀ t > b, axis s t hs ∉ closure U := by
  let A : Set ℝ := (fun t => axis s t hs) ⁻¹' closure U
  have hA : IsClosed A := isClosed_closure.preimage (continuous_axis_height s hs)
  have h0 : 0 ∈ A := subset_closure hzero
  have hne : A.Nonempty := ⟨0, h0⟩
  have hC : IsClosed {x : Space | x.val.2.2 ≤ 1} :=
    isClosed_le (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const
  have hbound : ∀ t ∈ A, t ≤ 1 := by
    have hc : closure U ⊆ {x : Space | x.val.2.2 ≤ 1} :=
      closure_minimal (fun x hx =>
        show x.val.2.2 ≤ 1 from (show x.val.2.2 < 1 from hU hx).le) hC
    exact fun t ht => hc ht
  have hB : BddAbove A := ⟨1, hbound⟩
  exact ⟨sSup A, ⟨le_csSup hB h0, csSup_le hne hbound⟩,
    hA.csSup_mem hne hB, fun t ht hm => (not_le_of_gt ht) (le_csSup hB hm)⟩

lemma closed_range {v : ℕ → Space} {p : Ambient}
    (hp : ¬ (p.1 ≠ origin ∨ Irrational p.2.1))
    (h : Tendsto (fun n => (v n).val) atTop (𝓝 p)) :
    IsClosed (range v) := by
  have hclosed := h.isCompact_insert_range.isClosed.preimage
    (f := (Subtype.val : Space → Ambient)) continuous_subtype_val
  have heq : Subtype.val ⁻¹' insert p (range (fun n => (v n).val)) = range v := by
    ext x
    constructor
    · intro hx
      rcases mem_insert_iff.mp hx with hx | ⟨n, hn⟩
      · exact (hp (hx ▸ x.property)).elim
      · exact ⟨n, Subtype.ext hn⟩
    · rintro ⟨n, rfl⟩
      exact mem_insert_of_mem _ ⟨n, rfl⟩
  rwa [heq] at hclosed

lemma no_separation {U F : Set Space} {s a b : ℕ → ℝ} (hs : ∀ n, Irrational (s n))
    (h₀ : ∀ n, axis (s n) (a n) (hs n) ∈ closure U)
    (h₁ : ∀ n, axis (s n) (b n) (hs n) ∈ F)
    {q l : ℝ} (hslim : Tendsto s atTop (𝓝 q))
    (halim : Tendsto a atTop (𝓝 l)) (hblim : Tendsto b atTop (𝓝 l)) :
    ¬ CompletelySeparated U F := by
  rintro ⟨f, hf, hf₀, hf₁⟩
  have hf₀' : closure U ⊆ f ⁻¹' ({0} : Set unitInterval) :=
    closure_minimal (image_subset_iff.mp hf₀) (isClosed_singleton.preimage hf)
  let g : Space → ℝ := fun x => (f x).val
  have hg : Continuous g := continuous_subtype_val.comp hf
  let p : ℕ × Bool → ℝ × ℝ :=
    fun i => (s i.1, if i.2 then b i.1 else a i.1)
  let V : ℕ × Bool → Set Space :=
    fun i => if i.2 then {x | 2 / 3 < g x} else {x | g x < 1 / 3}
  have hV (i : ℕ × Bool) : IsOpen (V i) := by
    rcases i with ⟨n, _ | _⟩
    · exact isOpen_lt hg continuous_const
    · exact isOpen_lt continuous_const hg
  have hmem (i : ℕ × Bool) : axis (p i).1 (p i).2 (hs i.1) ∈ V i := by
    rcases i with ⟨n, _ | _⟩
    · have heq : f (axis (s n) (a n) (hs n)) = 0 := hf₀' (h₀ n)
      change g (axis (s n) (a n) (hs n)) < 1 / 3
      norm_num [g, heq]
    · have heq : f (axis (s n) (b n) (hs n)) = 1 :=
        image_subset_iff.mp hf₁ (h₁ n)
      change 2 / 3 < g (axis (s n) (b n) (hs n))
      norm_num [g, heq]
  obtain ⟨z, hz, hzV⟩ := common_plane p (fun i => hs i.1) V hV hmem
  let G : ℝ × ℝ → ℝ := fun u => g (plane z hz u)
  have hG : Continuous G := hg.comp (continuous_plane z hz)
  have hlim₀ := (hG.tendsto (q, l)).comp (hslim.prodMk_nhds halim)
  have hlim₁ := (hG.tendsto (q, l)).comp (hslim.prodMk_nhds hblim)
  have hle : G (q, l) ≤ 1 / 3 :=
    isClosed_Iic.mem_of_tendsto hlim₀ (Eventually.of_forall fun n =>
      (show G (s n, a n) < 1 / 3 from hzV (n, false)).le)
  have hge : 2 / 3 ≤ G (q, l) :=
    isClosed_Ici.mem_of_tendsto hlim₁ (Eventually.of_forall fun n =>
      (show 2 / 3 < G (s n, b n) from hzV (n, true)).le)
  linarith

end MO503633

open MO503633

theorem OMA.solution : type_of% @OMA.S_mo_503633.main := by
  classical
  refine ⟨Space, inferInstance, inferInstance, ?_⟩
  intro B hB
  let W : Set Space := {x | x.val.2.2 < 1}
  have hW : IsOpen W :=
    isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const
  have hbase : axis (Real.sqrt 2) 0 irrational_sqrt_two ∈ W := by
    change (0 : ℝ) < 1
    norm_num
  obtain ⟨U, hUB, hbaseU, hUW⟩ := hB.exists_subset_of_mem_open hbase hW
  obtain ⟨q, s, hs, hslim, haxis⟩ := irrational_sequence (hB.isOpen hUB) hbaseU
  choose b hb hbcl habove using fun n => last_height hUW (hs n) (haxis n)
  obtain ⟨l, -, φ, hφ, hblim⟩ := isCompact_Icc.tendsto_subseq hb
  let s' : ℕ → ℝ := s ∘ φ
  let a : ℕ → ℝ := b ∘ φ
  let c : ℕ → ℝ := fun n => a n + 1 / ((φ n : ℝ) + 1)
  have hs' (n : ℕ) : Irrational (s' n) := hs (φ n)
  have hs'lim : Tendsto s' atTop (𝓝 (q : ℝ)) := hslim.comp hφ.tendsto_atTop
  have hclim : Tendsto c atTop (𝓝 l) := by
    simpa [c, a, Function.comp_def] using hblim.add (step_tendsto.comp hφ.tendsto_atTop)
  let v : ℕ → Space := fun n => axis (s' n) (c n) (hs' n)
  have hv : Tendsto (fun n => (v n).val) atTop (𝓝 (origin, (q : ℝ), l)) :=
    tendsto_const_nhds.prodMk_nhds (hs'lim.prodMk_nhds hclim)
  have hmissing : ¬ ((origin, (q : ℝ), l).1 ≠ origin ∨
      Irrational (origin, (q : ℝ), l).2.1) := by
    simp [q.not_irrational]
  refine ⟨U, hUB, range v, closed_range hmissing hv, ?_, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, n, rfl⟩
    exact habove (φ n) (c n) (lt_add_of_pos_right _ (step_pos (φ n))) hx
  · exact no_separation hs' (fun n => hbcl (φ n)) (fun n => ⟨n, rfl⟩)
      hs'lim hblim hclim
