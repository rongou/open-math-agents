import OMAStatements.S_mo_218554

/-!
# A counterexample to countable-range approximation

MathOverflow 218554, Taras Banakh. The target was formalized by @jwr404.

Each point carries a partial function of confirmations and a partial function of
references. A confirmation at n has cost 1/(n+1). The total confirmed cost is
at most 5. Equality of two *defined* entries is a separately clopen relation,
even at the pair of undefined entries.

The value on a pair is the supremum of the weights of finite valid sets.
For each argument, all but at most one index of a valid set are confirmed.
This gives a uniform tail estimate along each section.

A coherent pair can be extended in four one-variable moves. First prepare
references to the old confirmations on both sides. Then choose a fresh index
and stamp it on the two sides with independently chosen codes. Every move
can preserve a prescribed separately clopen cut and an open neighborhood.
Monotone limits, closed-set avoidance and a countable fusion argument rule
out such a cut containing the empty pair if its states have weight at most 4.
-/

open Set TopologicalSpace Filter
open scoped Topology

namespace Bad

abbrev Raw := (ℕ → ℕ → Bool) × (ℕ → ℕ → ℕ → Bool)

noncomputable def w (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def Good (x : Raw) : Prop :=
  (∀ n k l, x.1 n k = true → x.1 n l = true → k = l) ∧
  (∀ m n k l, x.2 m n k = true → x.2 m n l = true → k = l) ∧
  ∀ s : Finset ℕ, (∀ n ∈ s, ∃ k, x.1 n k = true) → ∑ n ∈ s, w n ≤ 5

abbrev X := {x : Raw // Good x}

def link (x y : X) (n m : ℕ) : Prop := ∃ k, x.val.1 n k = true ∧ y.val.2 m n k = true

theorem closed_good : IsClosed {x : Raw | Good x} := by
  rw [isClosed_iff_forall_filter]
  intro x F hF hgood hx
  have hg : ∀ᶠ z in F, Good z := le_principal_iff.mp hgood
  have h₁ (n k : ℕ) (h : x.1 n k = true) : ∀ᶠ z in F, z.1 n k = true := by
    have hc : Continuous (fun z : Raw => z.1 n k) := by fun_prop
    exact hx (hc.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({true} : Set Bool)).mem_nhds h))
  have h₂ (m n k : ℕ) (h : x.2 m n k = true) : ∀ᶠ z in F, z.2 m n k = true := by
    have hc : Continuous (fun z : Raw => z.2 m n k) := by fun_prop
    exact hx (hc.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({true} : Set Bool)).mem_nhds h))
  refine ⟨?_, ?_, ?_⟩
  · intro n k l hk hl
    obtain ⟨z,hz,hzk,hzl⟩ := (hg.and ((h₁ n k hk).and (h₁ n l hl))).exists
    exact hz.1 n k l hzk hzl
  · intro m n k l hk hl
    obtain ⟨z,hz,hzk,hzl⟩ := (hg.and ((h₂ m n k hk).and (h₂ m n l hl))).exists
    exact hz.2.1 m n k l hzk hzl
  · intro s hs
    have he : ∀ᶠ z in F, ∀ n ∈ s, ∃ k, z.1 n k = true := by
      rw [eventually_all_finset]
      intro n hn
      obtain ⟨k,hk⟩ := hs n hn
      exact (h₁ n k hk).mono fun z hz => ⟨k,hz⟩
    obtain ⟨z,hz,hzs⟩ := (hg.and he).exists
    exact hz.2.2 s hzs

instance compactX : CompactSpace X :=
  isCompact_iff_compactSpace.mp closed_good.isCompact

theorem clL (y : X) (n m : ℕ) : IsClopen {x | link x y n m} := by
  by_cases h : ∃ k, y.val.2 m n k = true
  · obtain ⟨k,hk⟩ := h
    have e : {x | link x y n m} = (fun x : X => x.val.1 n k) ⁻¹' {true} := by
      ext x
      constructor
      · rintro ⟨l,hl,hyl⟩
        have hkl := y.property.2.1 m n k l hk hyl
        subst l
        exact hl
      · exact fun hx => ⟨k,hx,hk⟩
    rw [e]
    exact (isClopen_discrete ({true} : Set Bool)).preimage (by fun_prop)
  · have e : {x | link x y n m} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x ⟨k,_,hk⟩ => h ⟨k,hk⟩
    rw [e]
    exact isClopen_empty

theorem clR (x : X) (n m : ℕ) : IsClopen {y | link x y n m} := by
  by_cases h : ∃ k, x.val.1 n k = true
  · obtain ⟨k,hk⟩ := h
    have e : {y | link x y n m} = (fun y : X => y.val.2 m n k) ⁻¹' {true} := by
      ext y
      constructor
      · rintro ⟨l,hxl,hl⟩
        have hkl := x.property.1 n k l hk hxl
        subst l
        exact hl
      · exact fun hy => ⟨k,hk,hy⟩
    rw [e]
    exact (isClopen_discrete ({true} : Set Bool)).preimage (by fun_prop)
  · have e : {y | link x y n m} = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun y ⟨k,hk,_⟩ => h ⟨k,hk⟩
    rw [e]
    exact isClopen_empty

instance metrizableX : MetrizableSpace X :=
  MetrizableSpace.subtype (X := Raw) {x | Good x}

local instance orderBool : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩

instance orderX : OrderClosedTopology X := by infer_instance

instance tdX : TotallyDisconnectedSpace X := by
  apply Subtype.totallyDisconnectedSpace
end Bad

namespace Bad

def Valid (x y : X) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, ∀ m ∈ s, n ≠ m →
    (link x y n m ∨ link x y m n) ∧ (link y x n m ∨ link y x m n)

noncomputable def val (x y : X) : ℝ :=
  sSup {t | ∃ s : Finset ℕ, Valid x y s ∧ t = ∑ n ∈ s, w n}

private theorem sub_valid {x y : X} {t s : Finset ℕ} (h : Valid x y s) (ht : t ⊆ s) :
    Valid x y t := fun n hn m hm => h n (ht hn) m (ht hm)

private theorem swap_valid {x y : X} {s : Finset ℕ} (h : Valid x y s) :
    Valid y x s := fun n hn m hm hne => (h n hn m hm hne).symm

theorem val_symm (x y : X) : val x y = val y x := by
  unfold val
  congr 1
  ext t
  exact ⟨fun ⟨s, h, e⟩ => ⟨s, swap_valid h, e⟩, fun ⟨s, h, e⟩ => ⟨s, swap_valid h, e⟩⟩

private def confirmed (x : X) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, ∃ k, x.val.1 n k = true

private theorem trim_valid (x y : X) (s : Finset ℕ) (hs : Valid x y s)
    (a : ℝ) (ha : 0 ≤ a) (hw : ∀ i ∈ s, w i ≤ a) :
    ∃ t ⊆ s, confirmed x t ∧ ∑ i ∈ s, w i ≤ (∑ i ∈ t, w i) + a := by
  by_cases h : confirmed x s
  · exact ⟨s, Finset.Subset.refl s, h, le_add_of_nonneg_right ha⟩
  unfold confirmed at h
  obtain ⟨n,hh⟩ := not_forall.mp h
  obtain ⟨hn,hn'⟩ := Classical.not_imp.mp hh
  refine ⟨s.erase n, Finset.erase_subset n s, ?_, ?_⟩
  · intro m hm
    obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
    rcases (hs m hm' n hn hne).1 with ⟨k,hk,_⟩|⟨k,hk,_⟩
    · exact ⟨k,hk⟩
    · exact (hn' ⟨k,hk⟩).elim
  · rw [← Finset.sum_erase_add s w hn]
    exact add_le_add_right (hw n hn) _

private theorem w_le_one_bad (n : ℕ) : w n ≤ 1 := by
  unfold w
  rw [div_le_iff₀ (by positivity)]
  simp

private theorem sums_le_six (x y : X) (s : Finset ℕ) (hs : Valid x y s) :
    ∑ i ∈ s, w i ≤ 6 := by
  obtain ⟨t,_,ht,hst⟩ := trim_valid x y s hs 1 (by norm_num) (fun n _ => w_le_one_bad n)
  have hu := x.property.2.2 t ht
  linarith

private theorem empty_valid (x y : X) : Valid x y ∅ := by simp [Valid]

private theorem sum_nonempty_bad (x y : X) :
    {t | ∃ s : Finset ℕ, Valid x y s ∧ t = ∑ n ∈ s, w n}.Nonempty :=
  ⟨0, ∅, empty_valid x y, by simp⟩

theorem le_val (x y : X) (s : Finset ℕ) (hs : Valid x y s) :
    ∑ n ∈ s, w n ≤ val x y := by
  refine le_csSup ⟨6, ?_⟩ ⟨s,hs,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  exact sums_le_six x y t ht

theorem val_nonneg (x y : X) : 0 ≤ val x y := by
  simpa using le_val x y ∅ (empty_valid x y)

theorem val_le (x y : X) : val x y ≤ 6 := by
  refine csSup_le (sum_nonempty_bad x y) ?_
  rintro _ ⟨s,hs,rfl⟩
  exact sums_le_six x y s hs

theorem val_zero (x y : X) (hx : ∀ n k, x.val.1 n k = false) : val x y ≤ 1 := by
  refine csSup_le (sum_nonempty_bad x y) ?_
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨t,_,ht,hst⟩ := trim_valid x y s hs 1 (by norm_num) (fun n _ => w_le_one_bad n)
  have he : t = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
    obtain ⟨k,hk⟩ := ht n hn
    simp [hx] at hk
  simpa [he] using hst

private theorem small_tail (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℕ, ∀ y : X, ∀ s : Finset ℕ, Valid x y s →
      ∑ n ∈ s \ F, w n ≤ 2 * δ := by
  let S := {t | ∃ s : Finset ℕ, confirmed x s ∧ t = ∑ n ∈ s, w n}
  have hS : S.Nonempty := ⟨0, ∅, by simp [confirmed], by simp⟩
  have hb : BddAbove S := by
    refine ⟨5, ?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact x.property.2.2 s hs
  obtain ⟨_,⟨E,hE,rfl⟩,he⟩ :=
    exists_lt_of_lt_csSup hS (show sSup S - δ < sSup S by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
  let F := E ∪ Finset.range N
  refine ⟨F, ?_⟩
  intro y s hs
  have hw : ∀ i ∈ s \ F, w i ≤ δ := by
    intro i hi
    have hNi : N ≤ i := by
      by_contra! hi'
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right E (Finset.mem_range.mpr hi'))
    have hNi' : (N : ℝ) ≤ i := by exact_mod_cast hNi
    exact (one_div_le (by positivity : (0:ℝ) < i + 1) hδ).mpr (by linarith)
  obtain ⟨t,hsub,ht,hst⟩ :=
    trim_valid x y (s \ F) (sub_valid hs Finset.sdiff_subset) δ hδ.le hw
  have hd : Disjoint t E := by
    refine Finset.disjoint_left.mpr fun i hi hie => ?_
    exact (Finset.mem_sdiff.mp (hsub hi)).2 (Finset.mem_union_left _ hie)
  have hte : confirmed x (t ∪ E) := by
    intro i hi
    exact (Finset.mem_union.mp hi).elim (ht i) (hE i)
  have hu : ∑ n ∈ t ∪ E, w n ≤ sSup S := le_csSup hb ⟨_,hte,rfl⟩
  rw [Finset.sum_union hd] at hu
  linarith

private theorem stable_bit (y : X) (P : X → Prop) (h : IsClopen {z | P z}) :
    ∀ᶠ z in 𝓝 y, P z ↔ P y := by
  by_cases hy : P y
  · have hh : ∀ᶠ z in 𝓝 y, P z := h.isOpen.mem_nhds hy
    exact hh.mono fun z hz => iff_of_true hz hy
  · have hh : ∀ᶠ z in 𝓝 y, ¬ P z := h.isClosed.isOpen_compl.mem_nhds hy
    exact hh.mono fun z hz => iff_of_false hz hy

private theorem stable_valid (x y : X) (F : Finset ℕ) :
    ∀ᶠ z in 𝓝 y, ∀ s ⊆ F, Valid x z s ↔ Valid x y s := by
  have h : ∀ᶠ z in 𝓝 y, ∀ i ∈ F, ∀ j ∈ F,
      (link x z i j ↔ link x y i j) ∧ (link z x i j ↔ link y x i j) := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    exact (stable_bit y (fun z => link x z i j) (clR x i j)).and
      (stable_bit y (fun z => link z x i j) (clL x i j))
  filter_upwards [h] with z hz s hs
  have hh (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :=
    and_congr (or_congr (hz i (hs hi) j (hs hj)).1 (hz j (hs hj) i (hs hi)).1)
      (or_congr (hz i (hs hi) j (hs hj)).2 (hz j (hs hj) i (hs hi)).2)
  exact ⟨fun ht i hi j hj hn => (hh i hi j hj).mp (ht i hi j hj hn),
    fun ht i hi j hj hn => (hh i hi j hj).mpr (ht i hi j hj hn)⟩

theorem continuous_val (x : X) : Continuous (val x) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨F,hF⟩ := small_tail x (show 0 < ε / 4 by linarith)
  have cmp (u v : X) (he : ∀ s ⊆ F, Valid x u s → Valid x v s) :
      val x u ≤ val x v + 2 * (ε / 4) := by
    refine csSup_le (sum_nonempty_bad x u) ?_
    rintro _ ⟨s,hs,rfl⟩
    rw [← Finset.sum_inter_add_sum_sdiff s F w]
    exact add_le_add (le_val _ _ _ (he _ Finset.inter_subset_right
      (sub_valid hs Finset.inter_subset_left))) (hF u s hs)
  filter_upwards [stable_valid x y F] with z hz
  have h₁ := cmp z y (fun s hs => (hz s hs).mp)
  have h₂ := cmp y z (fun s hs => (hz s hs).mpr)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem continuous_val_left (y : X) : Continuous (fun x => val x y) := by
  simpa only [funext (fun x => val_symm x y)] using continuous_val y

theorem mono_tendsto {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [FirstCountableTopology Z]
    [PartialOrder Z] [OrderClosedTopology Z] {v : ℕ → Z} {φ : ℕ → ℕ} {p : Z}
    (h : Monotone v) (hφ : StrictMono φ) (hp : Tendsto (v ∘ φ) atTop (𝓝 p)) :
    Tendsto v atTop (𝓝 p) := by
  have ub {q : Z} {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (hq : Tendsto (v ∘ ψ) atTop (𝓝 q))
      (i : ℕ) : v i ≤ q := by
    apply ge_of_tendsto hq
    filter_upwards [eventually_ge_atTop i] with j hj
    exact h (hj.trans (hψ.id_le j))
  rw [tendsto_def]
  intro U hU
  obtain ⟨V,hVU,ho,hv⟩ := mem_nhds_iff.mp hU
  by_contra hno
  have hf : ∃ᶠ i in atTop, v i ∈ Vᶜ := by
    intro ht
    exact hno (mem_of_superset ht fun i hi => hVU (not_not.mp hi))
  obtain ⟨q,hqv,ψ,hψ,hq⟩ := ho.isClosed_compl.isCompact.tendsto_subseq' hf
  have eq : p = q := le_antisymm
    (le_of_tendsto hp (Eventually.of_forall fun i => ub hψ hq (φ i)))
    (le_of_tendsto hq (Eventually.of_forall fun i => ub hφ hp (ψ i)))
  exact hqv (eq ▸ hv)

end Bad

open Set TopologicalSpace Filter
open scoped Topology
namespace Bad

def onAt (x : X) (n : ℕ) : Prop := ∃ k, x.val.1 n k = true

def agrees (x y : X) : Prop :=
  ∀ m n k, x.val.2 m n k = true → y.val.1 n k = true

def covers (x y : X) : Prop :=
  ∀ n m, onAt x n → onAt x m → n ≠ m → link x y n m ∨ link x y m n

/-- Both domains coincide, references are truthful and both link tests hold. -/
def Ready (p : X × X) : Prop :=
  (∀ n, onAt p.1 n ↔ onAt p.2 n) ∧
    agrees p.1 p.2 ∧ agrees p.2 p.1 ∧ covers p.1 p.2 ∧ covers p.2 p.1

abbrev State := { p : X × X // Ready p }

def proj (s : State) := s.val

lemma up {x y : X} (h : x ≤ y) {n k : ℕ} (hk : x.val.1 n k = true) :
    y.val.1 n k = true := by
  have h' := (show x.val ≤ y.val from h).1 n k
  rw [hk] at h'
  exact top_unique h'

lemma refup {x y : X} (h : x ≤ y) {m n k : ℕ} (hk : x.val.2 m n k = true) :
    y.val.2 m n k = true := by
  have h' := (show x.val ≤ y.val from h).2 m n k
  rw [hk] at h'
  exact top_unique h'

lemma grow {x y x' y' : X} (h : x ≤ x') (j : y ≤ y') {n m : ℕ} :
    link x y n m → link x' y' n m := by
  rintro ⟨k,hk,hl⟩
  exact ⟨k,up h hk,refup j hl⟩

lemma signal {x : X} {u : ℕ → X} (h : Tendsto u atTop (𝓝 x))
    {n k : ℕ} (e : x.val.1 n k = true) :
    ∀ᶠ i in atTop, (u i).val.1 n k = true := by
  have hc : Continuous (fun z : X => z.val.1 n k) := by fun_prop
  exact h (hc.continuousAt.preimage_mem_nhds
    ((isOpen_discrete ({true} : Set Bool)).mem_nhds e))

lemma atLimit {x : X} {u : ℕ → X} (h : Tendsto u atTop (𝓝 x))
    {n : ℕ} (e : onAt x n) : ∀ᶠ i in atTop, onAt (u i) n := by
  obtain ⟨k,hk⟩ := e
  exact (signal h hk).mono fun i hi => ⟨k,hi⟩

lemma monoLimit {u v : ℕ → X} {x y : X}
    (hu : Tendsto u atTop (𝓝 x)) (hu' : ∀ i, u i ≤ x) (hv' : ∀ i, v i ≤ y)
    (ha : ∀ i, onAt (u i) = onAt (v i)) (hb : ∀ i, agrees (u i) (v i))
    (hc : ∀ i, covers (u i) (v i)) :
    (∀ n, onAt x n → onAt y n) ∧ agrees x y ∧ covers x y := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i,hi⟩ := (atLimit hu hn).exists
    rw [ha i] at hi
    obtain ⟨k,hk⟩ := hi
    exact ⟨k,up (hv' i) hk⟩
  · intro m n k hk
    have ht : Continuous (fun z : X => z.val.2 m n k) := by fun_prop
    have he : ∀ᶠ i in atTop, (u i).val.2 m n k = true :=
      hu (ht.continuousAt.preimage_mem_nhds
        ((isOpen_discrete ({true} : Set Bool)).mem_nhds hk))
    obtain ⟨i,hi⟩ := he.exists
    exact up (hv' i) (hb i m n k hi)
  · intro n m hn hm hnm
    obtain ⟨i,hi,hj⟩ := ((atLimit hu hn).and (atLimit hu hm)).exists
    exact (hc i n m hi hj hnm).imp (grow (hu' i) (hv' i)) (grow (hu' i) (hv' i))

lemma stateLimit (u : ℕ → State) (h : Monotone u) :
    ∃ s, (∀ n, u n ≤ s) ∧ Tendsto (fun n => proj (u n)) atTop (𝓝 (proj s)) := by
  obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq (fun i => proj (u i))
  have hb (i : ℕ) : proj (u i) ≤ p := by
    apply ge_of_tendsto hp
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
    exact h hj
  have ha (i : ℕ) : onAt (proj (u (φ i))).1 = onAt (proj (u (φ i))).2 :=
    funext fun n => propext ((u (φ i)).property.1 n)
  have hl := monoLimit ((continuous_fst.tendsto p).comp hp) (fun i => (hb (φ i)).1) (fun i => (hb (φ i)).2)
    ha (fun i => (u (φ i)).property.2.1) (fun i => (u (φ i)).property.2.2.2.1)
  have hr := monoLimit ((continuous_snd.tendsto p).comp hp) (fun i => (hb (φ i)).2) (fun i => (hb (φ i)).1)
    (fun i => (ha i).symm) (fun i => (u (φ i)).property.2.2.1)
    (fun i => (u (φ i)).property.2.2.2.2)
  have ready : Ready p := ⟨fun n => ⟨hl.1 n, hr.1 n⟩, hl.2.1, hr.2.1, hl.2.2, hr.2.2⟩
  refine ⟨⟨p, ready⟩, hb, ?_⟩
  exact mono_tendsto (v := fun n => proj (u n)) (fun _ _ hle => h hle) hφ hp
end Bad

open Set TopologicalSpace Filter
open scoped Topology
namespace Bad

/-- Fill all sufficiently late rows with the other point’s current confirmations. -/
def prepare (x y : X) (N : ℕ) : X :=
  ⟨(x.val.1, fun m n k => if N ≤ m then y.val.1 n k else x.val.2 m n k), by
    refine ⟨x.property.1, ?_, x.property.2.2⟩
    intro m n k l
    dsimp
    split
    · exact y.property.1 n k l
    · exact x.property.2.1 m n k l⟩

lemma prepare_le (x y : X) (N : ℕ) (h : agrees x y) : x ≤ prepare x y N := by
  refine (show x.val ≤ (prepare x y N).val from ⟨le_rfl, ?_⟩)
  intro m n k
  change x.val.2 m n k ≤ if N ≤ m then y.val.1 n k else x.val.2 m n k
  split
  · cases he : x.val.2 m n k with
    | false => exact bot_le
    | true => rw [h m n k he]
  · exact le_rfl

lemma prepare_agrees (x y : X) (N : ℕ) (h : agrees x y) : agrees (prepare x y N) y := by
  intro m n k hk
  change (if N ≤ m then y.val.1 n k else x.val.2 m n k) = true at hk
  split at hk
  · exact hk
  · exact h _ _ _ hk

lemma prepare_limit (x y : X) : Tendsto (prepare x y) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  rw [nhds_prod_eq]
  refine Tendsto.prodMk (tendsto_const_nhds (x := x.val.1)) ?_
  refine tendsto_pi_nhds.mpr fun m => tendsto_pi_nhds.mpr fun n =>
    tendsto_pi_nhds.mpr fun k => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop m] with N hN
  simp [not_le.mpr hN]

def Small (x : X) : Prop :=
  ∀ s : Finset ℕ, (∀ n ∈ s, onAt x n) → ∑ n ∈ s, w n ≤ 4

def stamp (x : X) (n : ℕ) (hs : Small x) (hn : ¬onAt x n) (k : ℕ) : X :=
  ⟨((fun i j => if i = n ∧ j = k then true else x.val.1 i j), x.val.2), by
    refine ⟨?_, x.property.2.1, ?_⟩
    · intro i j l
      dsimp
      by_cases hi : i = n
      · subst i
        have ee (a : ℕ) : x.val.1 n a ≠ true := fun h => hn ⟨a,h⟩
        simp [ee]
        aesop
      · simpa only [hi, false_and, if_false] using x.property.1 i j l
    · intro s h
      have hh : ∑ i ∈ s.erase n, w i ≤ 4 := by
        apply hs
        intro i hi
        obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
        obtain ⟨j,hj⟩ := h i hi'
        exact ⟨j,by simpa [hne] using hj⟩
      by_cases hmem : n ∈ s
      · have hw : w n ≤ 1 := by
          unfold w
          apply div_le_self (by norm_num)
          simp
        rw [← Finset.sum_erase_add _ _ hmem]
        linarith
      · rw [Finset.erase_eq_of_notMem hmem] at hh
        linarith⟩

lemma stamp_le (x : X) (n : ℕ) (hs : Small x) (hn : ¬onAt x n) (k : ℕ) :
    x ≤ stamp x n hs hn k := by
  refine (show x.val ≤ (stamp x n hs hn k).val from ⟨?_, le_rfl⟩)
  intro i j
  change x.val.1 i j ≤ if i = n ∧ j = k then true else x.val.1 i j
  split
  · exact le_top
  · exact le_rfl

lemma on_stamp (x : X) (n : ℕ) (hs : Small x) (hn : ¬onAt x n) (k i : ℕ) :
    onAt (stamp x n hs hn k) i ↔ i = n ∨ onAt x i := by
  by_cases hi : i = n
  · subst i
    exact iff_of_true ⟨k, by simp [stamp]⟩ (Or.inl rfl)
  · simp [onAt, stamp, hi]

lemma stamp_limit (x : X) (n : ℕ) (hs : Small x) (hn : ¬onAt x n) :
    Tendsto (stamp x n hs hn) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  rw [nhds_prod_eq]
  refine Tendsto.prodMk ?_ (tendsto_const_nhds (x := x.val.2))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with k hk
  simp [hk.ne]

lemma fresh (x : X) (N : ℕ) : ∃ n ≥ N, ¬onAt x n := by
  by_contra! h
  have ht : Summable (fun n : ℕ => w (n + N)) := by
    apply summable_of_sum_le (c := 5) (by intro i; change 0 ≤ w _; unfold w; positivity)
    intro s
    rw [← Finset.sum_image (g := fun i : ℕ => i + N) (f := w)
      (by intro a _ b _ he; exact Nat.add_right_cancel he)]
    exact x.property.2.2 _ (fun i hi => by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact h _ (Nat.le_add_left _ _))
  have hw := (summable_nat_add_iff N).mp ht
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  convert hw using 1
  ext i
  simp [w]

end Bad

open Set TopologicalSpace Filter
open scoped Topology
namespace Bad

lemma new_covers {x y a b : X} (hw : covers x y) (hxa : x ≤ a) (hyb : y ≤ b)
    (n : ℕ) (hax : ∀ i, onAt a i ↔ i = n ∨ onAt x i)
    (hr : ∀ i k, x.val.1 i k = true → b.val.2 n i k = true) : covers a b := by
  have hlink (i : ℕ) (hi : onAt x i) : link a b i n := by
    obtain ⟨k,hk⟩ := hi
    exact ⟨k, up hxa hk, hr i k hk⟩
  intro i j hi hj hne
  rcases (hax i).mp hi with rfl | hi'
  · exact Or.inr (hlink j (((hax j).mp hj).resolve_left (Ne.symm hne)))
  rcases (hax j).mp hj with rfl | hj'
  · exact Or.inl (hlink i hi')
  exact (hw i j hi' hj' hne).imp (grow hxa hyb) (grow hxa hyb)

lemma advance {x y : X} (h : Ready (x,y)) {N M n : ℕ}
    (hn : N ≤ n) (hm : M ≤ n) (hs : Small x) (ht : Small y)
    (hu : ¬ onAt x n) (hv : ¬ onAt y n) (k l : ℕ) :
    let a := stamp (prepare x y N) n hs hu k
    let b := stamp (prepare y x M) n ht hv l
    (x,y) ≤ (a,b) ∧ Ready (a,b) ∧ (a,b) ≠ (x,y) := by
  intro a b
  have hxa : x ≤ a := le_trans (prepare_le _ _ _ h.2.1) (stamp_le _ _ _ _ _)
  have hyb : y ≤ b := le_trans (prepare_le _ _ _ h.2.2.1) (stamp_le _ _ _ _ _)
  have ha (i : ℕ) : onAt a i ↔ i = n ∨ onAt x i :=
    on_stamp (prepare x y N) n hs hu k i
  have hb (i : ℕ) : onAt b i ↔ i = n ∨ onAt y i :=
    on_stamp (prepare y x M) n ht hv l i
  refine ⟨⟨hxa,hyb⟩, ⟨fun i => (ha i).trans ((or_congr Iff.rfl (h.1 i)).trans (hb i).symm),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m i j he
    exact up hyb (prepare_agrees _ _ N h.2.1 m i j he)
  · intro m i j he
    exact up hxa (prepare_agrees _ _ M h.2.2.1 m i j he)
  · apply new_covers h.2.2.2.1 hxa hyb n ha
    intro i j he
    change (if M ≤ n then x.val.1 i j else y.val.2 n i j) = true
    rw [if_pos hm, he]
  · apply new_covers h.2.2.2.2 hyb hxa n hb
    intro i j he
    change (if N ≤ n then y.val.1 i j else x.val.2 n i j) = true
    rw [if_pos hn, he]
  · intro e
    have he : a = x := congrArg Prod.fst e
    exact hu (he ▸ (ha n).mpr (Or.inl rfl) : onAt x n)

theorem escapeStep (C : X → X → Prop) (hx : ∀ x, IsClopen {y | C x y})
    (hy : ∀ y, IsClopen {x | C x y})
    (small : ∀ s : State, C (proj s).1 (proj s).2 → Small (proj s).1 ∧ Small (proj s).2)
    (s : State) (hc : C (proj s).1 (proj s).2) (U : Set (X × X)) (hU : U ∈ 𝓝 (proj s)) :
    ∃ t : State, s ≤ t ∧ proj t ∈ U ∧ C (proj t).1 (proj t).2 ∧ proj t ≠ proj s := by
  obtain ⟨hs,ht⟩ := small s hc
  rcases s with ⟨⟨x,y⟩,h⟩
  change Small x at hs
  change Small y at ht
  change C x y at hc
  change U ∈ 𝓝 (x,y) at hU
  obtain ⟨V,hVU,ho,hm⟩ := mem_nhds_iff.mp hU
  have left (a b : X) (e : C a b) (d : (a,b) ∈ V) (u : ℕ → X)
      (hu : Tendsto u atTop (𝓝 a)) : ∃ i, C (u i) b ∧ (u i,b) ∈ V := by
    have h1 : ∀ᶠ i in atTop, C (u i) b := hu ((hy b).isOpen.mem_nhds e)
    have h2 : ∀ᶠ i in atTop, (u i,b) ∈ V :=
      (hu.prodMk_nhds tendsto_const_nhds) (ho.mem_nhds d)
    exact (h1.and h2).exists
  have right (a b : X) (e : C a b) (d : (a,b) ∈ V) (u : ℕ → X)
      (hu : Tendsto u atTop (𝓝 b)) : ∃ i, C a (u i) ∧ (a,u i) ∈ V := by
    have h1 : ∀ᶠ i in atTop, C a (u i) := hu ((hx a).isOpen.mem_nhds e)
    have h2 : ∀ᶠ i in atTop, (a,u i) ∈ V :=
      (tendsto_const_nhds.prodMk_nhds hu) (ho.mem_nhds d)
    exact (h1.and h2).exists
  obtain ⟨N,e₁,d₁⟩ := left _ _ hc hm _ (prepare_limit x y)
  obtain ⟨M,e₂,d₂⟩ := right _ _ e₁ d₁ _ (prepare_limit y x)
  obtain ⟨n,hn,hu⟩ := fresh x (max N M)
  have hv : ¬ onAt y n := mt (h.1 n).mpr hu
  obtain ⟨k,e₃,d₃⟩ := left _ _ e₂ d₂ _ (stamp_limit (prepare x y N) n hs hu)
  obtain ⟨l,e₄,d₄⟩ := right _ _ e₃ d₃ _ (stamp_limit (prepare y x M) n ht hv)
  obtain ⟨hle,hr,hne⟩ := advance h (le_trans (le_max_left N M) hn)
    (le_trans (le_max_right N M) hn) hs ht hu hv k l
  exact ⟨⟨_,hr⟩, hle, hVU d₄, e₄, hne⟩

/-- A strict local extension property allows escape from each closed piece. -/
theorem avoid {S Z : Type} [Preorder S] [TopologicalSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [TotallyDisconnectedSpace Z] [CompactSpace Z]
    [PartialOrder Z] [OrderClosedTopology Z] (p : S → Z) (C : Z → Prop) (hp : Monotone p)
    (hlim : ∀ u : ℕ → S, Monotone u → ∃ s, (∀ n, u n ≤ s) ∧
      Tendsto (fun n => p (u n)) atTop (𝓝 (p s)))
    (hstep : ∀ s, C (p s) → ∀ U ∈ 𝓝 (p s), ∃ t, s ≤ t ∧ p t ∈ U ∧ C (p t) ∧ p t ≠ p s) :
    ∀ s, C (p s) → ∀ U ∈ 𝓝 (p s), ∀ F : Set Z, IsClosed F → (∀ z ∈ F, C z) →
      ∃ t, s ≤ t ∧ p t ∈ U ∧ C (p t) ∧ p t ∉ F := by
  classical
  intro s hs U hU F hcF hF
  obtain ⟨V,⟨hV,hcl⟩,hVU⟩ := (nhds_basis_clopen (p s)).mem_iff.mp hU
  obtain ⟨B,hBc,_,hB⟩ := exists_countable_basis Z
  obtain ⟨W,hW,_⟩ := hB.mem_nhds_iff.mp (univ_mem (f := 𝓝 (p s)))
  obtain ⟨b,hb⟩ := hBc.exists_eq_range ⟨W,hW⟩
  let T := {t : S // s ≤ t ∧ p t ∈ V ∧ C (p t)}
  have hchoice : ∀ (n : ℕ) (r : T), ∃ t : T, r.val ≤ t.val ∧
      ((∃ a : T, r.val ≤ a.val ∧ p a.val ∈ b n) → p t.val ∈ b n) := by
    intro n r
    by_cases h : ∃ a : T, r.val ≤ a.val ∧ p a.val ∈ b n
    · obtain ⟨a,ha,h'⟩ := h
      exact ⟨a,ha,fun _ => h'⟩
    · exact ⟨r,le_rfl,fun h' => (h h').elim⟩
  choose nextT hnext hforce using hchoice
  let u (n : ℕ) : T := Nat.rec (motive := fun _ => T) ⟨s,le_rfl,hV,hs⟩ nextT n
  have hmono : Monotone (fun n => (u n).val) :=
    monotone_nat_of_le_succ fun n => hnext n (u n)
  obtain ⟨a,ha,ha'⟩ := hlim _ hmono
  have hsa : s ≤ a := ha 0
  have hva := hcl.isClosed.mem_of_tendsto ha'
    (Eventually.of_forall fun n => (u n).property.2.1)
  by_contra no
  have hIn (r : T) : p r.val ∈ F := by
    by_contra hn
    exact no ⟨r.val,r.property.1,hVU r.property.2.1,r.property.2.2,hn⟩
  have hfa := hcF.mem_of_tendsto ha' (Eventually.of_forall fun n => hIn (u n))
  obtain ⟨t,hat,hvt,hct,hne⟩ := hstep a (hF _ hfa) V (hcl.isOpen.mem_nhds hva)
  have hmem : p t ∈ (Iic (p a))ᶜ := fun h => hne (le_antisymm h (hp hat))
  obtain ⟨D,hD,htD,hDs⟩ := hB.exists_subset_of_mem_open hmem isClosed_Iic.isOpen_compl
  rw [hb] at hD
  obtain ⟨n,rfl⟩ := hD
  have hhit : p (u (n+1)).val ∈ b n :=
    hforce n (u n) ⟨⟨t,hsa.trans hat,hvt,hct⟩,(ha n).trans hat,htD⟩
  exact hDs hhit (hp (ha (n+1)))

/-- A separately clopen relation on a compact zero-dimensional metrizable space is
a countable union of closed rectangles. Index them by the second-coordinate sections. -/
private theorem closed_rectangles {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [TotallyDisconnectedSpace X]
    (C : X → X → Prop) (hx : ∀ x, IsClopen {y | C x y}) (hy : ∀ y, IsClopen {x | C x y}) :
    ∃ F : ℕ → Set (X × X), (∀ i, IsClosed (F i)) ∧
      (∀ i, ∀ z ∈ F i, C z.1 z.2) ∧ ∀ x y, C x y → ∃ i, (x,y) ∈ F i := by
  let : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨e, he⟩ := exists_surjective_nat (Clopens X)
  refine ⟨fun i => (⋂ y ∈ (e i : Set X), {x | C x y}) ×ˢ (e i : Set X), ?_, ?_, ?_⟩
  · exact fun i => (isClosed_biInter fun y _ => (hy y).isClosed).prod (e i).isClopen.isClosed
  · intro i z hz
    exact Set.mem_iInter₂.mp hz.1 z.2 hz.2
  · intro x y hxy
    obtain ⟨i, hi⟩ := he ⟨{y | C x y}, hx x⟩
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi]
    exact ⟨Set.mem_iInter₂.mpr (fun _ h => h), hxy⟩

/-- Keep each successive projection inside a closed neighborhood on which its
first coordinate still works with the current second coordinate. At the limit
this gives membership in C while all the closed rectangles have been avoided. -/
theorem fusion {X S : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TotallyDisconnectedSpace X] [Preorder S] (p : S → X × X) (C : X → X → Prop)
    (hx : ∀ x, IsClopen {y | C x y}) (hy : ∀ y, IsClopen {x | C x y})
    (hlim : ∀ u : ℕ → S, Monotone u → ∃ s, (∀ n, u n ≤ s) ∧
      Tendsto (fun n => p (u n)) atTop (𝓝 (p s)))
    (hescape : ∀ (F : Set (X × X)), IsClosed F → (∀ z ∈ F, C z.1 z.2) →
      ∀ s, C (p s).1 (p s).2 → ∀ U ∈ 𝓝 (p s),
      ∃ t, s ≤ t ∧ p t ∈ U ∧ C (p t).1 (p t).2 ∧ p t ∉ F)
    (s₀ : S) (h₀ : C (p s₀).1 (p s₀).2) : False := by
  classical
  obtain ⟨F, hclosed, hsub, hcover⟩ := closed_rectangles C hx hy
  let A := {v : S × Set (X × X) // v.2 ∈ 𝓝 (p v.1) ∧ IsClosed v.2 ∧
    ∀ z ∈ v.2, C z.1 (p v.1).2}
  have init : Nonempty A := by
    let U : Set (X × X) := Prod.fst ⁻¹' {x | C x (p s₀).2}
    have hU : IsClopen U := (hy _).preimage continuous_fst
    exact ⟨⟨(s₀,U), hU.isOpen.mem_nhds h₀, hU.isClosed, fun _ h => h⟩⟩
  have step (n : ℕ) (v : A) : ∃ w : A, v.val.1 ≤ w.val.1 ∧ w.val.2 ⊆ v.val.2 ∧
      w.val.2 ⊆ (F n)ᶜ := by
    have h := v.property.2.2 _ (mem_of_mem_nhds v.property.1)
    obtain ⟨t, ht, hmem, hC, hout⟩ := hescape (F n) (hclosed n) (hsub n) v.val.1 h
      (interior v.val.2) (interior_mem_nhds.mpr v.property.1)
    have h₁ : v.val.2 ∈ 𝓝 (p t) := mem_interior_iff_mem_nhds.mp hmem
    have h₂ : (F n)ᶜ ∈ 𝓝 (p t) := (hclosed n).isOpen_compl.mem_nhds hout
    have h₃ : Prod.fst ⁻¹' {x | C x (p t).2} ∈ 𝓝 (p t) :=
      ((hy _).isOpen.preimage continuous_fst).mem_nhds hC
    obtain ⟨W, hW, hcl, hs⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem h₁ (inter_mem h₂ h₃))
    exact ⟨⟨(t,W),hW,hcl,fun z hz => (hs hz).2.2⟩, ht,
      fun _ hz => (hs hz).1, fun _ hz => (hs hz).2.1⟩
  choose nextA hnext using step
  let v : ℕ → A := Nat.rec init.some nextA
  let u : ℕ → S := fun n => (v n).val.1
  let W : ℕ → Set (X × X) := fun n => (v n).val.2
  have hu : Monotone u := monotone_nat_of_le_succ fun n => (hnext n (v n)).1
  have hw : Antitone W := antitone_nat_of_succ_le fun n => (hnext n (v n)).2.1
  obtain ⟨s, _, hps⟩ := hlim u hu
  have inside (n : ℕ) : p s ∈ W n := by
    apply (v n).property.2.1.mem_of_tendsto hps
    exact (eventually_ge_atTop n).mono fun i hi => hw hi (mem_of_mem_nhds (v i).property.1)
  have hC : C (p s).1 (p s).2 := by
    apply (hx (p s).1).isClosed.mem_of_tendsto ((continuous_snd.tendsto _).comp hps)
    exact Eventually.of_forall fun n => (v n).property.2.2 _ (inside n)
  obtain ⟨n, hn⟩ := hcover _ _ hC
  exact (hnext n (v n)).2.2 (inside (n+1)) hn

private def blank : X :=
  ⟨(fun _ _ => false, fun _ _ _ => false), by
    refine ⟨by simp, by simp, ?_⟩
    intro s hs
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨j,hj⟩ := hs i hi
      exact Bool.false_ne_true hj
    rw [he, Finset.sum_empty]
    norm_num⟩

private def start : State :=
  ⟨(blank, blank), by simp [Ready, agrees, covers, onAt, blank]⟩

/-- The occupied indices of a state form a valid set on every finite subset. -/
private theorem both_small (s : State) (h : val (proj s).1 (proj s).2 ≤ 4) :
    Small (proj s).1 ∧ Small (proj s).2 := by
  have hs : Small (proj s).1 := by
    intro A hA
    refine (le_val _ _ A ?_).trans h
    intro n hn m hm hne
    exact ⟨s.property.2.2.2.1 n m (hA n hn) (hA m hm) hne,
      s.property.2.2.2.2 n m ((s.property.1 n).mp (hA n hn))
        ((s.property.1 m).mp (hA m hm)) hne⟩
  exact ⟨hs, fun A hA => hs A (fun i hi => (s.property.1 i).mpr (hA i hi))⟩

private theorem cut_clopen (v : X → ℝ) (hv : Continuous v) (t : ℝ)
    (ht : ∀ x, v x ≠ t) : IsClopen {x | v x < t} := by
  have h : {x | v x < t} = {x | v x ≤ t} := by
    ext x
    change v x < t ↔ v x ≤ t
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ht x)⟩
  refine ⟨?_, isOpen_lt hv continuous_const⟩
  rw [h]
  exact isClosed_le hv continuous_const

/-- A missing value in (2,3) cuts any putative approximant into two
separately clopen pieces. The lower piece contains the empty state, and
every state in it has enough capacity for the extension argument. -/
theorem interval_in_range (g : X × X → ℝ)
    (hg : (∀ x, Continuous (fun y => g (x,y))) ∧ ∀ y, Continuous (fun x => g (x,y)))
    (c : ℝ) (hc : c ≤ 1)
    (hclose : ∀ p : X × X, |val p.1 p.2 - g p| ≤ c) :
    Set.Ioo (2 : ℝ) 3 ⊆ Set.range g := by
  rintro r ⟨hr,hr'⟩
  by_contra hgap
  let C : X → X → Prop := fun x y => g (x,y) < r
  have hx (x : X) : IsClopen {y | C x y} :=
    cut_clopen _ (hg.1 x) r fun y he => hgap ⟨(x,y),he⟩
  have hy (y : X) : IsClopen {x | C x y} :=
    cut_clopen _ (hg.2 y) r fun x he => hgap ⟨(x,y),he⟩
  have hsmall (s : State) (h : C (proj s).1 (proj s).2) :
      Small (proj s).1 ∧ Small (proj s).2 := by
    apply both_small
    change g (proj s) < r at h
    linarith [(abs_le.mp (hclose (proj s))).2]
  have hstart : C (proj start).1 (proj start).2 := by
    change g (blank,blank) < r
    have hzero := val_zero blank blank (fun _ _ => rfl)
    have he : -c ≤ val blank blank - g (blank,blank) := (abs_le.mp (hclose (blank,blank))).1
    linarith
  apply fusion proj C hx hy stateLimit _ start hstart
  intro F hF hFC s h U hU
  exact avoid proj (fun z => C z.1 z.2) (fun _ _ h => h)
    stateLimit (escapeStep C hx hy hsmall) s h U hU F hF hFC

theorem noApprox (g : X × X → ℝ)
    (hg : (∀ x, Continuous (fun y => g (x,y))) ∧ ∀ y, Continuous (fun x => g (x,y)))
    (hcount : (Set.range g).Countable) (c : ℝ) (hc : c < 1)
    (hclose : ∀ p : X × X, |val p.1 p.2 - g p| ≤ c) : False := by
  have hsubset := interval_in_range g hg c hc.le hclose
  have hle := Cardinal.Real.Ioo_countable_iff.mp (hcount.mono hsubset)
  norm_num at hle

theorem bound_val : Bornology.IsBounded (Set.range (fun p : X × X => val p.1 p.2)) := by
  apply (isCompact_Icc (a := (0 : ℝ)) (b := 6)).isBounded.subset
  rintro _ ⟨p,rfl⟩
  exact ⟨val_nonneg _ _, val_le _ _⟩

end Bad

open Bad in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218554.main) := by
  intro h
  obtain ⟨g, hg, hcount, c, hc, hclose⟩ :=
    h X X (fun p => val p.1 p.2) bound_val ⟨continuous_val, continuous_val_left⟩
  exact noApprox g hg hcount c hc hclose
