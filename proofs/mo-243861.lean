import OMAStatements.S_mo_243861
import Mathlib

/-!
# A Lindelöf Ḡ_δ-set in a Tychonoff space that is not functionally closed

We refute `OMA.S_mo_243861.main`. Let `D` be an uncountable discrete space and `L` its one-point
compactification. `X` is a subspace of `(ℕ → Bool) × (ℕ → L)`: above each infinite `b ⊆ ℕ` the single
point `(b, ∞)`, and above each finite `s` with `d = |s|` a copy of `L × L` minus its corner `(∞, ∞)`,
placed at the coordinates `d` and `d + 1`. `X` is Tychonoff as a subspace of a compact Hausdorff space.

`F` (the points above infinite sets) is Lindelöf, being a continuous image of a second countable space,
and with `U n` = the points above sets with at least `n` elements, `F = ⋂ U n = ⋂ closure (U n)`.

A continuous `f : X → [0,1]` is constant, off countably many points of `D`, on the two edges of each
punctured square (`matrix_lemma`). Fixing one good `t ∈ D`, the edge values `v s` satisfy
`v (insert m s) → v s` (`child_limit`). If `f` vanishes on `F`, following a branch of finite sets towards
an infinite set forces `v ∅ = 0` (`branch_limit_zero`), so `f` vanishes at a point outside
`closure (U 1)`, hence outside `F`. So `F` is not a zero set.
-/

open Filter Set Topology

namespace OMA.P_mo_243861

open OMA.S_mo_243861

universe u

/-! ### 1. The ambient space `X` and its `T35Space` instance -/

/-- An uncountable discrete space living in `Type u`. -/
structure DiscReal : Type u where
  val : ULift.{u} ℝ

instance : TopologicalSpace DiscReal.{u} := ⊥

instance : DiscreteTopology DiscReal.{u} := ⟨rfl⟩

instance : Uncountable DiscReal.{u} :=
  Function.Injective.uncountable (f := fun r : ℝ => (⟨ULift.up r⟩ : DiscReal.{u}))
    fun _ _ h => ULift.up.inj (congrArg DiscReal.val h)

abbrev L : Type u := OnePoint DiscReal.{u}

abbrev Ambient : Type u := (ℕ → Bool) × (ℕ → L.{u})

def bitSupp (b : ℕ → Bool) : Set ℕ := {k : ℕ | b k = true}

def chi (s : Finset ℕ) : ℕ → Bool := fun k => decide (k ∈ s)

lemma bitSupp_chi (s : Finset ℕ) : bitSupp (chi s) = (s : Set ℕ) := by
  ext k
  simp [bitSupp, chi]

def constInfty : ℕ → L.{u} := fun _ => OnePoint.infty

def fiberZ (d : ℕ) (p q : L.{u}) : ℕ → L.{u} :=
  fun i => if i = d then p else if i = d + 1 then q else OnePoint.infty

def edgeZ (k : ℕ) (t : DiscReal.{u}) : ℕ → L.{u} :=
  fun i => if i = k then (t : L.{u}) else OnePoint.infty

lemma fiberZ_left (d : ℕ) (t : DiscReal.{u}) :
    fiberZ d (t : L.{u}) OnePoint.infty = edgeZ d t := by
  funext i
  simp only [fiberZ, edgeZ]
  split_ifs <;> rfl

lemma fiberZ_right (d : ℕ) (t : DiscReal.{u}) :
    fiberZ d OnePoint.infty (t : L.{u}) = edgeZ (d + 1) t := by
  funext i
  simp only [fiberZ, edgeZ]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · rfl

def inX (p : Ambient.{u}) : Prop :=
  ((bitSupp p.1).Infinite ∧ p.2 = constInfty) ∨
  (∃ s : Finset ℕ, bitSupp p.1 = (s : Set ℕ) ∧
    (∀ i, i ≠ s.card → i ≠ s.card + 1 → p.2 i = OnePoint.infty) ∧
    (p.2 s.card ≠ OnePoint.infty ∨ p.2 (s.card + 1) ≠ OnePoint.infty))

abbrev X : Type u := {p : Ambient.{u} // inX p}

theorem t35Space_X : T35Space X.{u} := inferInstance

def mkInf (b : ℕ → Bool) (hb : (bitSupp b).Infinite) : X.{u} :=
  ⟨(b, constInfty), Or.inl ⟨hb, rfl⟩⟩

def mkFiber (s : Finset ℕ) (p q : L.{u})
    (hpq : p ≠ OnePoint.infty ∨ q ≠ OnePoint.infty) : X.{u} :=
  ⟨(chi s, fiberZ s.card p q), Or.inr ⟨s, bitSupp_chi s,
    fun i hi1 hi2 => by simp [fiberZ, hi1, hi2],
    by
      rcases hpq with hp | hq
      · left; simpa [fiberZ] using hp
      · right
        have hne : s.card + 1 ≠ s.card := by omega
        simpa [fiberZ, hne] using hq⟩⟩

def mkEdge0 (s : Finset ℕ) (t : DiscReal.{u}) : X.{u} :=
  mkFiber s (t : L.{u}) OnePoint.infty (Or.inl (OnePoint.coe_ne_infty t))

def mkEdge1 (s : Finset ℕ) (t : DiscReal.{u}) : X.{u} :=
  mkFiber s OnePoint.infty (t : L.{u}) (Or.inr (OnePoint.coe_ne_infty t))

/-! ### 2. The subset `F` and open neighborhoods `U n` -/

def F : Set X.{u} := {x : X.{u} | (bitSupp x.1.1).Infinite}

def U (n : ℕ) : Set X.{u} :=
  {x : X.{u} | ∃ s : Finset ℕ, s.card = n ∧ ∀ k ∈ s, x.1.1 k = true}

/-! ### 3. Lindelöfness and `IsBarGδ` of `F` -/

theorem isLindelof_F : IsLindelof (F.{u}) := by
  let B : Type := {b : ℕ → Bool // (bitSupp b).Infinite}
  let φ : B → X.{u} := fun b => mkInf b.1 b.2
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hF_eq : F.{u} = φ '' Set.univ := by
    ext x
    constructor
    · intro hx
      rcases x.2 with ⟨hinf, hconst⟩ | ⟨s, hs, _, _⟩
      · refine ⟨⟨x.1.1, hinf⟩, Set.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext rfl hconst.symm
      · exact (hx (by rw [hs]; exact s.finite_toSet)).elim
    · rintro ⟨b, -, rfl⟩
      exact b.2
  rw [hF_eq]
  exact isLindelof_univ.image hφ_cont

theorem isOpen_U (n : ℕ) : IsOpen (U.{u} n) := by
  have hU : U.{u} n = ⋃ (s : Finset ℕ), ⋃ (_ : s.card = n),
      ⋂ k ∈ s, {x : X.{u} | x.1.1 k = true} := by
    ext x
    simp [U]
  rw [hU]
  refine isOpen_iUnion fun s => isOpen_iUnion fun _ => isOpen_biInter_finset fun k _ => ?_
  have hcont : Continuous (fun x : X.{u} => x.1.1 k) :=
    (continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)
  exact hcont.isOpen_preimage {true} (isOpen_discrete _)

theorem F_eq_iInter_U : F.{u} = ⋂ n, U.{u} n := by
  ext x
  simp only [F, Set.mem_ofPred_eq, Set.mem_iInter, U]
  constructor
  · intro hx n
    obtain ⟨s, hs_sub, hs_card⟩ := hx.exists_subset_card_eq n
    exact ⟨s, hs_card, fun k hk => hs_sub hk⟩
  · intro hx hfin
    obtain ⟨s, hs_card, hs_mem⟩ := hx (hfin.toFinset.card + 1)
    have hsub : s ⊆ hfin.toFinset := fun k hk => hfin.mem_toFinset.mpr (hs_mem k hk)
    have hle : s.card ≤ hfin.toFinset.card := Finset.card_le_card hsub
    omega

lemma not_mem_closure_U_of_coord_eq_coe {x : X.{u}} {i : ℕ} {t : DiscReal.{u}}
    (hx : x.1.2 i = (t : L.{u})) : x ∉ closure (U.{u} (i + 1)) := by
  let V : Set X.{u} := {y : X.{u} | y.1.2 i = (t : L.{u})}
  have hV_eq : V = (fun y : X.{u} => y.1.2 i) ⁻¹' ((↑) '' ({t} : Set DiscReal.{u})) := by
    ext y
    simp [V]
  have hV_open : IsOpen V := by
    rw [hV_eq]
    have hcont : Continuous (fun y : X.{u} => y.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    exact hcont.isOpen_preimage _ (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _))
  intro hcl
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hcl V hV_open hx
  obtain ⟨w, hw_card, hw_mem⟩ := hyU
  rcases y.2 with ⟨_, hyz⟩ | ⟨sy, hsy, hyout, _⟩
  · have : (t : L.{u}) = OnePoint.infty := hyV.symm.trans (by rw [hyz]; rfl)
    exact OnePoint.coe_ne_infty t this
  · have hsub : w ⊆ sy := fun k hk => by
      have hk' : k ∈ bitSupp y.1.1 := hw_mem k hk
      rw [hsy] at hk'
      exact hk'
    have hle : i + 1 ≤ sy.card := hw_card ▸ Finset.card_le_card hsub
    have h1 : i ≠ sy.card := by omega
    have h2 : i ≠ sy.card + 1 := by omega
    have hyi : y.1.2 i = OnePoint.infty := hyout i h1 h2
    exact OnePoint.coe_ne_infty t (hyV.symm.trans hyi)

theorem F_eq_iInter_closure_U : F.{u} = ⋂ n, closure (U.{u} n) := by
  apply Set.Subset.antisymm
  · rw [F_eq_iInter_U]
    exact Set.iInter_mono fun _ => subset_closure
  · intro x hx
    rcases x.2 with ⟨hinf, _⟩ | ⟨s, _, _, hne⟩
    · exact hinf
    · rcases hne with h0 | h1
      · obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp h0
        exact (not_mem_closure_U_of_coord_eq_coe ht.symm
          (Set.mem_iInter.mp hx (s.card + 1))).elim
      · obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp h1
        exact (not_mem_closure_U_of_coord_eq_coe ht.symm
          (Set.mem_iInter.mp hx (s.card + 1 + 1))).elim

theorem isBarGδ_F : IsBarGδ (F.{u}) :=
  ⟨U, isOpen_U, F_eq_iInter_U, F_eq_iInter_closure_U⟩

/-! ### 4. Matrix lemma and punctured-square lemma -/

theorem matrix_lemma {D : Type*} [Uncountable D]
    (M : D → D → unitInterval) (a b : D → unitInterval)
    (ha : ∀ i, Filter.Tendsto (M i) Filter.cofinite (nhds (a i)))
    (hb : ∀ j, Filter.Tendsto (fun i => M i j) Filter.cofinite (nhds (b j))) :
    ∃ v : unitInterval, Set.Countable {t : D | a t ≠ v ∨ b t ≠ v} := by
  have hrow : ∀ i : D, Set.Countable {j : D | M i j ≠ a i} := fun i => by
    have h := (ha i).countable_compl_preimage_ker
    rw [ker_nhds] at h
    exact h.mono fun j hj => by simpa using hj
  have hcol : ∀ j : D, Set.Countable {i : D | M i j ≠ b j} := fun j => by
    have h := (hb j).countable_compl_preimage_ker
    rw [ker_nhds] at h
    exact h.mono fun i hi => by simpa using hi
  let i : ℕ → D := Infinite.natEmbedding D
  have hi_inj : Function.Injective i := (Infinite.natEmbedding D).injective
  have hi_tendsto : Tendsto i atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hi_inj.tendsto_cofinite
  let E1 : Set D := ⋃ n : ℕ, {j : D | M (i n) j ≠ a (i n)}
  have hE1 : E1.Countable := Set.countable_iUnion fun n => hrow (i n)
  have hconv : ∀ j, j ∉ E1 → Tendsto (fun n => a (i n)) atTop (nhds (b j)) := fun j hj => by
    have heq : (fun n => M (i n) j) = (fun n => a (i n)) := by
      funext n
      by_contra hne
      exact hj (Set.mem_iUnion.mpr ⟨n, hne⟩)
    rw [← heq]
    exact (hb j).comp hi_tendsto
  have hE1c_uncount : ¬ E1ᶜ.Countable := fun hc =>
    Set.not_countable_univ (α := D) (by
      rw [← Set.union_compl_self E1]
      exact hE1.union hc)
  have hE1c_ne : E1ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hE1c_uncount (by rw [h]; exact Set.countable_empty)
  obtain ⟨j0, hj0⟩ := hE1c_ne
  let v : unitInterval := b j0
  have hbv : ∀ j, j ∉ E1 → b j = v := fun j hj =>
    tendsto_nhds_unique (hconv j hj) (hconv j0 hj0)
  have hE1c_inf : E1ᶜ.Infinite := fun hfin => hE1c_uncount hfin.countable
  have : Infinite ↥(E1ᶜ) := hE1c_inf.to_subtype
  let emb : ℕ ↪ ↥(E1ᶜ) := Infinite.natEmbedding ↥(E1ᶜ)
  let j : ℕ → D := fun n => (emb n).1
  have hj_inj : Function.Injective j :=
    Subtype.val_injective.comp emb.injective
  have hj_mem : ∀ n, j n ∉ E1 := fun n => (emb n).2
  have hbj : ∀ n, b (j n) = v := fun n => hbv (j n) (hj_mem n)
  have hj_tendsto : Tendsto j atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact hj_inj.tendsto_cofinite
  let E2 : Set D := ⋃ n : ℕ, {x : D | M x (j n) ≠ b (j n)}
  have hE2 : E2.Countable := Set.countable_iUnion fun n => hcol (j n)
  have hax : ∀ x, x ∉ E2 → a x = v := fun x hx => by
    have heq : (fun n => M x (j n)) = (fun _ => v) := by
      funext n
      have h1 : M x (j n) = b (j n) := by
        by_contra hne
        exact hx (Set.mem_iUnion.mpr ⟨n, hne⟩)
      rw [h1, hbj n]
    have h1 : Tendsto (fun _ : ℕ => v) atTop (nhds (a x)) := by
      rw [← heq]
      exact (ha x).comp hj_tendsto
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨v, (hE2.union hE1).mono fun t ht => ?_⟩
  rcases ht with hta | htb
  · left
    by_contra ht2
    exact hta (hax t ht2)
  · right
    by_contra ht1
    exact htb (hbv t ht1)

theorem punctured_square_lemma (f : C(X.{u}, unitInterval)) (s : Finset ℕ) :
    ∃ v : unitInterval,
      Set.Countable {t : DiscReal.{u} | f (mkEdge0 s t) ≠ v ∨ f (mkEdge1 s t) ≠ v} := by
  let M : DiscReal.{u} → DiscReal.{u} → unitInterval :=
    fun i j => f (mkFiber s (i : L.{u}) (j : L.{u}) (Or.inl (OnePoint.coe_ne_infty i)))
  let a : DiscReal.{u} → unitInterval := fun i => f (mkEdge0 s i)
  let b : DiscReal.{u} → unitInterval := fun j => f (mkEdge1 s j)
  have ha : ∀ i, Tendsto (M i) cofinite (nhds (a i)) := fun i => by
    let g : L.{u} → X.{u} :=
      fun q => mkFiber s (i : L.{u}) q (Or.inl (OnePoint.coe_ne_infty i))
    have hg : Continuous g := by
      refine (continuous_const.prodMk (continuous_pi fun k => ?_)).subtype_mk _
      by_cases h1 : k = s.card
      · simp only [fiberZ, h1, ↓reduceIte]
        exact continuous_const
      · by_cases h2 : k = s.card + 1
        · have hne : s.card + 1 ≠ s.card := by omega
          simp only [fiberZ, h2, hne, ↓reduceIte]
          exact continuous_id
        · simp only [fiberZ, h1, h2, ↓reduceIte]
          exact continuous_const
    exact (OnePoint.continuous_iff_from_discrete (f ∘ g)).mp (f.continuous.comp hg)
  have hb : ∀ j, Tendsto (fun i => M i j) cofinite (nhds (b j)) := fun j => by
    let g : L.{u} → X.{u} :=
      fun p => mkFiber s p (j : L.{u}) (Or.inr (OnePoint.coe_ne_infty j))
    have hg : Continuous g := by
      refine (continuous_const.prodMk (continuous_pi fun k => ?_)).subtype_mk _
      by_cases h1 : k = s.card
      · simp only [fiberZ, h1, ↓reduceIte]
        exact continuous_id
      · by_cases h2 : k = s.card + 1
        · have hne : s.card + 1 ≠ s.card := by omega
          simp only [fiberZ, h2, hne, ↓reduceIte]
          exact continuous_const
        · simp only [fiberZ, h1, h2, ↓reduceIte]
          exact continuous_const
    exact (OnePoint.continuous_iff_from_discrete (f ∘ g)).mp (f.continuous.comp hg)
  exact matrix_lemma M a b ha hb

theorem exists_uniform_val (f : C(X.{u}, unitInterval)) :
    ∃ (t : DiscReal.{u}) (v : Finset ℕ → unitInterval),
      ∀ s : Finset ℕ, f (mkEdge0 s t) = v s ∧ f (mkEdge1 s t) = v s := by
  choose v hv using punctured_square_lemma f
  let E : Set DiscReal.{u} :=
    ⋃ s : Finset ℕ, {t : DiscReal.{u} | f (mkEdge0 s t) ≠ v s ∨ f (mkEdge1 s t) ≠ v s}
  have hE : E.Countable := Set.countable_iUnion hv
  have hEc_uncount : ¬ Eᶜ.Countable := fun hc =>
    Set.not_countable_univ (α := DiscReal.{u}) (by
      rw [← Set.union_compl_self E]
      exact hE.union hc)
  have hEc_ne : Eᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hEc_uncount (by rw [h]; exact Set.countable_empty)
  obtain ⟨t, ht⟩ := hEc_ne
  refine ⟨t, v, fun s => ⟨?_, ?_⟩⟩
  · by_contra hne
    exact ht (Set.mem_iUnion.mpr ⟨s, Or.inl hne⟩)
  · by_contra hne
    exact ht (Set.mem_iUnion.mpr ⟨s, Or.inr hne⟩)

/-! ### 5. Child limit -/

theorem child_limit (f : C(X.{u}, unitInterval)) (t : DiscReal.{u})
    (v : Finset ℕ → unitInterval)
    (hv : ∀ s : Finset ℕ, f (mkEdge0 s t) = v s ∧ f (mkEdge1 s t) = v s)
    (s : Finset ℕ) :
    Tendsto (fun m => v (insert m s)) atTop (nhds (v s)) := by
  have h1 : Tendsto (fun m => chi (insert m s)) atTop (nhds (chi s)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    have hkm : k ≠ m := Nat.ne_of_lt hm
    simp [chi, Finset.mem_insert, hkm]
  have h2 : Tendsto (fun m => (mkEdge0 (insert m s) t).1.2) atTop
      (nhds (mkEdge1 s t).1.2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (s.sup id)] with m hm
    have hm_not : m ∉ s := fun hmem =>
      not_lt_of_ge (Finset.le_sup (f := id) hmem) hm
    have hcard : (insert m s).card = s.card + 1 := Finset.card_insert_of_notMem hm_not
    change fiberZ s.card OnePoint.infty (t : L.{u}) =
      fiberZ (insert m s).card (t : L.{u}) OnePoint.infty
    rw [fiberZ_right, fiberZ_left, hcard]
  have hpt : Tendsto (fun m => mkEdge0 (insert m s) t) atTop (nhds (mkEdge1 s t)) :=
    tendsto_subtype_rng.mpr (h1.prodMk_nhds h2)
  have hf_lim : Tendsto (fun m => f (mkEdge0 (insert m s) t)) atTop
      (nhds (f (mkEdge1 s t))) :=
    (f.continuous.tendsto _).comp hpt
  have heq : (fun m => f (mkEdge0 (insert m s) t)) = (fun m => v (insert m s)) :=
    funext fun m => (hv (insert m s)).1
  rw [heq, (hv s).2] at hf_lim
  exact hf_lim

/-! ### 6. Branch limit and root zero -/

theorem branch_limit_zero (f : C(X.{u}, unitInterval))
    (hfF : ∀ x ∈ F.{u}, f x = 0)
    (t : DiscReal.{u}) (v : Finset ℕ → unitInterval)
    (hv : ∀ s : Finset ℕ, f (mkEdge0 s t) = v s ∧ f (mkEdge1 s t) = v s)
    (hchild : ∀ s : Finset ℕ, Tendsto (fun m => v (insert m s)) atTop (nhds (v s))) :
    v ∅ = 0 := by
  classical
  by_contra hne
  have hv0_pos : (0 : ℝ) < (v ∅ : ℝ) :=
    lt_of_le_of_ne (v ∅).2.1 fun h => hne (Subtype.ext h.symm)
  let c : ℝ := (v ∅ : ℝ) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < (v ∅ : ℝ) := by dsimp only [c]; linarith
  have hstep : ∀ s : Finset ℕ, c < (v s : ℝ) →
      ∃ m : ℕ, m ∉ s ∧ c < (v (insert m s) : ℝ) := fun s hs => by
    have hlim : Tendsto (fun m => ((v (insert m s) : unitInterval) : ℝ)) atTop
        (nhds ((v s : unitInterval) : ℝ)) :=
      (continuous_subtype_val.tendsto _).comp (hchild s)
    have hev : ∀ᶠ m in atTop, c < (v (insert m s) : ℝ) :=
      hlim.eventually (isOpen_Ioi.mem_nhds hs)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    let m : ℕ := max M (s.sup id + 1)
    refine ⟨m, ?_, hM m (le_max_left _ _)⟩
    intro hmem
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hmem
    have hge : s.sup id + 1 ≤ m := le_max_right _ _
    omega
  let S : ℕ → {s : Finset ℕ // c < (v s : ℝ)} :=
    Nat.rec ⟨∅, hc_lt⟩ fun _ cur =>
      ⟨insert (Classical.choose (hstep cur.1 cur.2)) cur.1,
        (Classical.choose_spec (hstep cur.1 cur.2)).2⟩
  have hS_card : ∀ n, (S n).1.card = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnot : Classical.choose (hstep (S n).1 (S n).2) ∉ (S n).1 :=
        (Classical.choose_spec (hstep (S n).1 (S n).2)).1
      change (insert (Classical.choose (hstep (S n).1 (S n).2)) (S n).1).card = n + 1
      rw [Finset.card_insert_of_notMem hnot, ih]
  have hS_mono : Monotone (fun n => (S n).1) :=
    monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  let b : ℕ → Bool := fun k => decide (∃ n, k ∈ (S n).1)
  have hb_inf : (bitSupp b).Infinite := by
    intro hfin
    let N : ℕ := hfin.toFinset.card + 1
    have hsub : (S N).1 ⊆ hfin.toFinset := fun k hk => by
      refine hfin.mem_toFinset.mpr ?_
      change decide (∃ n, k ∈ (S n).1) = true
      exact decide_eq_true ⟨N, hk⟩
    have hle : (S N).1.card ≤ hfin.toFinset.card := Finset.card_le_card hsub
    rw [hS_card N] at hle
    omega
  have h1 : Tendsto (fun n => chi (S n).1) atTop (nhds b) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : ∃ n, k ∈ (S n).1
    · obtain ⟨n0, hn0⟩ := hk
      have hbk : b k = true := decide_eq_true ⟨n0, hn0⟩
      rw [hbk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n0] with n hn
      have hkn : k ∈ (S n).1 := hS_mono hn hn0
      exact (decide_eq_true hkn).symm
    · have hbk : b k = false := decide_eq_false hk
      rw [hbk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      have hkn : k ∉ (S n).1 := fun hmem => hk ⟨n, hmem⟩
      exact (decide_eq_false hkn).symm
  have h2 : Tendsto (fun n => (mkEdge0 (S n).1 t).1.2) atTop (nhds constInfty) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    change OnePoint.infty = fiberZ (S n).1.card (t : L.{u}) OnePoint.infty k
    rw [fiberZ_left, hS_card n]
    have hkn : k ≠ n := by omega
    simp [edgeZ, hkn]
  have hpt : Tendsto (fun n => mkEdge0 (S n).1 t) atTop (nhds (mkInf b hb_inf)) :=
    tendsto_subtype_rng.mpr (h1.prodMk_nhds h2)
  have hf_zero : f (mkInf b hb_inf) = 0 := hfF (mkInf b hb_inf) hb_inf
  have hf_lim : Tendsto (fun n => ((f (mkEdge0 (S n).1 t) : unitInterval) : ℝ)) atTop
      (nhds (0 : ℝ)) := by
    have hlim0 : Tendsto (fun n => f (mkEdge0 (S n).1 t)) atTop (nhds (0 : unitInterval)) := by
      rw [← hf_zero]
      exact (f.continuous.tendsto _).comp hpt
    exact (continuous_subtype_val.tendsto (0 : unitInterval)).comp hlim0
  have hev : ∀ᶠ n in atTop, ((f (mkEdge0 (S n).1 t) : unitInterval) : ℝ) < c :=
    hf_lim.eventually (isOpen_Iio.mem_nhds hc_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hlt : (v (S N).1 : ℝ) < c := by
    have := hN N (le_refl N)
    rwa [(hv (S N).1).1] at this
  exact lt_asymm hlt (S N).2

theorem mkEdge0_empty_not_mem_closure_U1 (t : DiscReal.{u}) :
    mkEdge0 ∅ t ∉ closure (U.{u} 1) :=
  not_mem_closure_U_of_coord_eq_coe (i := 0) (t := t) (by simp [mkEdge0, mkFiber, fiberZ])

/-! ### 7. Final contradiction -/

theorem not_isFunctionallyClosed_F : ¬ IsFunctionallyClosed (F.{u}) := by
  rintro ⟨f, hf⟩
  have hfF : ∀ x ∈ F.{u}, f x = 0 := fun x hx => by
    have : x ∈ f ⁻¹' {0} := hf ▸ hx
    exact this
  obtain ⟨t, v, hv⟩ := exists_uniform_val f
  have hchild : ∀ s : Finset ℕ, Tendsto (fun m => v (insert m s)) atTop (nhds (v s)) :=
    child_limit f t v hv
  have hv0 : v ∅ = 0 := branch_limit_zero f hfF t v hv hchild
  have hroot_zero : f (mkEdge0 ∅ t) = 0 := (hv ∅).1.trans hv0
  have hroot_mem_F : mkEdge0 ∅ t ∈ F.{u} := by
    rw [hf]
    exact hroot_zero
  have hroot_mem_cl : mkEdge0 ∅ t ∈ closure (U.{u} 1) := by
    rw [F_eq_iInter_closure_U] at hroot_mem_F
    exact Set.mem_iInter.mp hroot_mem_F 1
  exact mkEdge0_empty_not_mem_closure_U1 t hroot_mem_cl

theorem not_main : ¬ (∀ (X : Type u) [TopologicalSpace X] [T35Space X] (F : Set X),
      IsLindelof F → IsBarGδ F → IsFunctionallyClosed F) := fun h =>
  not_isFunctionallyClosed_F (h X.{u} F.{u} isLindelof_F isBarGδ_F)

end OMA.P_mo_243861

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243861.main) := OMA.P_mo_243861.not_main
