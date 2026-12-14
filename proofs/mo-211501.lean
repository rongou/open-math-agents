import OMAStatements.S_mo_211501

-- Crux (delta_surj). For every integer k with k ≠ 0 and every a : ShiftBase,
-- there exists b : ShiftBase such that for every i : ℤ,
-- b (i + k) / b i = a i.
-- On each residue class modulo k, solve the recurrence in both directions.

open OMA.S_mo_211501
open Set Function Topology
open scoped commutatorElement

namespace OMA.ShiftProof

abbrev Lamp := Multiplicative (ZMod 2)

private def forward (a : ℤ → Lamp) : ℕ → Lamp
  | 0 => 1
  | n + 1 => a (Int.ofNat n) * forward a n

private def backward (a : ℤ → Lamp) : ℕ → Lamp
  | 0 => 1
  | n + 1 => (a (Int.negSucc n))⁻¹ * backward a n

private def primitive (a : ℤ → Lamp) : ℤ → Lamp
  | .ofNat n => forward a n
  | .negSucc n => backward a (n + 1)

private lemma primitive_step (a : ℤ → Lamp) (j : ℤ) :
    primitive a (j + 1) = a j * primitive a j := by
  cases j with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => simp [primitive, forward, backward]
    | succ n =>
      change backward a (n + 1) =
        a (Int.negSucc (n + 1)) * ((a (Int.negSucc (n + 1)))⁻¹ * backward a (n + 1))
      group

private def delta (k : ℤ) (a : ShiftBase) : ShiftBase :=
  fun i => a (i + k) / a i

private lemma delta_surj (k : ℤ) (hk : k ≠ 0) : Surjective (delta k) := by
  intro a
  refine ⟨fun i => primitive (fun j => a (i % k + k * j)) (i / k), ?_⟩
  funext i
  have hm : (i + k) % k = i % k := by
    simpa using Int.add_mul_emod_self_right i (1 : ℤ) k
  have hd : (i + k) / k = i / k + 1 := by
    simpa using Int.add_mul_ediv_right i (1 : ℤ) hk
  simp [delta, hm, hd, primitive_step, Int.emod_add_mul_ediv]

private abbrev baseIn : ShiftBase →* ShiftGroup :=
  SemidirectProduct.inl

private abbrev indexIn : ShiftIndex →* ShiftGroup :=
  SemidirectProduct.inr

private abbrev index : ShiftGroup →* ShiftIndex :=
  SemidirectProduct.rightHom

private def coordinates : ShiftGroup ≃ₜ ShiftBase × ShiftIndex where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma continuous_left : Continuous (fun g : ShiftGroup => g.left) :=
  continuous_fst.comp coordinates.continuous

private lemma continuous_index : Continuous index :=
  continuous_snd.comp coordinates.continuous

private lemma continuous_coordinates {X : Type*} [TopologicalSpace X] {f : X → ShiftGroup}
    (hl : Continuous (fun x => (f x).left))
    (hr : Continuous (fun x => (f x).right)) : Continuous f :=
  coordinates.isEmbedding.continuous_iff.mpr (hl.prodMk hr)

private lemma continuous_act :
    Continuous (fun p : ShiftIndex × ShiftBase => shiftAction p.1 p.2) := by
  refine continuous_prod_of_discrete_left.mpr (fun m => continuous_pi (fun i => ?_))
  exact continuous_apply (i + m.toAdd)

private lemma shift_topological : IsTopologicalGroup ShiftGroup where
  continuous_mul := by
    apply continuous_coordinates
    · exact (continuous_left.comp continuous_fst).mul
        (continuous_act.comp
          ((continuous_index.comp continuous_fst).prodMk
            (continuous_left.comp continuous_snd)))
    · exact (continuous_index.comp continuous_fst).mul
        (continuous_index.comp continuous_snd)
  continuous_inv := by
    apply continuous_coordinates
    · exact continuous_act.comp (continuous_index.inv.prodMk continuous_left.inv)
    · exact continuous_index.inv

private lemma continuous_baseIn : Continuous baseIn :=
  continuous_coordinates continuous_id continuous_const

private lemma compact_generation :
    ∃ S : Set ShiftGroup, IsCompact S ∧ Subgroup.closure S = ⊤ := by
  let t := Multiplicative.ofAdd (1 : ℤ)
  let S := Set.range baseIn ∪ {indexIn t}
  refine ⟨S, (isCompact_range continuous_baseIn).union isCompact_singleton, ?_⟩
  apply top_unique
  intro g _
  have ha : baseIn g.left ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inl ⟨g.left, rfl⟩)
  have ht : indexIn t ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Or.inr rfl)
  have hp : t ^ g.right.toAdd = g.right := by
    apply Multiplicative.toAdd.injective
    simp [t]
  have hm := (Subgroup.closure S).zpow_mem ht g.right.toAdd
  rw [← map_zpow, hp] at hm
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact (Subgroup.closure S).mul_mem ha hm

private lemma eq_baseIn {g : ShiftGroup} (hg : index g = 1) : g = baseIn g.left :=
  SemidirectProduct.ext rfl hg

private lemma base_le_iff (N : Subgroup ShiftGroup) :
    index.ker ≤ N ↔ ∀ a : ShiftBase, baseIn a ∈ N := by
  constructor
  · intro h a
    exact h (show baseIn a ∈ index.ker from rfl)
  · intro h g hg
    rw [eq_baseIn (show index g = 1 from hg)]
    exact h g.left

private lemma comm_base (g : ShiftGroup) (a : ShiftBase) :
    ⁅g, baseIn a⁆ = baseIn (delta g.right.toAdd a) := by
  have hmove : g * baseIn a = baseIn (shiftAction g.right a) * g := by
    apply SemidirectProduct.ext
    · simp [SemidirectProduct.mul_left, mul_comm]
    · simp [SemidirectProduct.mul_right]
  calc
    ⁅g, baseIn a⁆ = baseIn (shiftAction g.right a) * (baseIn a)⁻¹ := by
      rw [commutatorElement_def, hmove, mul_assoc _ g, mul_inv_cancel, mul_one]
    _ = baseIn (shiftAction g.right a / a) := (map_div baseIn _ _).symm
    _ = _ := rfl

private lemma base_of_nonzero_index (N : Subgroup ShiftGroup) [N.Normal]
    {g : ShiftGroup} (hg : g ∈ N) (hk : index g ≠ 1) : index.ker ≤ N := by
  apply (base_le_iff N).mpr
  intro a
  have hk' : g.right.toAdd ≠ 0 := by
    intro h
    exact hk (Multiplicative.toAdd.injective h)
  obtain ⟨b, hb⟩ := delta_surj g.right.toAdd hk' a
  rw [← hb, ← comm_base]
  exact Subgroup.commutator_le_left N ⊤
    (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _))

private lemma continuous_delta (k : ℤ) : Continuous (delta k) := by
  refine continuous_pi (fun i => ?_)
  change Continuous (fun a : ShiftBase => a (i + k) / a i)
  have hl : Continuous (fun a : ShiftBase => a (i + k)) := continuous_apply _
  have hr : Continuous (fun a : ShiftBase => a i) := continuous_apply _
  have hdiv : Continuous (fun p : Lamp × Lamp => p.1 / p.2) :=
    continuous_of_discreteTopology
  exact hdiv.comp (hl.prodMk hr)

private def periodEnd (k : ℤ) : ShiftGroup →* ShiftGroup where
  toFun g := ⟨delta k g.left, g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext i
      exact div_self' (1 : Lamp)
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · funext i
      change
        (g.left (i + k) * h.left ((i + k) + g.right.toAdd)) /
          (g.left i * h.left (i + g.right.toAdd)) =
        (g.left (i + k) / g.left i) *
          (h.left ((i + g.right.toAdd) + k) / h.left (i + g.right.toAdd))
      rw [show i + k + g.right.toAdd = i + g.right.toAdd + k by omega, mul_div_mul_comm]
    · rfl

private lemma continuous_periodEnd (k : ℤ) : Continuous (periodEnd k) :=
  continuous_coordinates ((continuous_delta k).comp continuous_left) continuous_index

private lemma periodEnd_base (k : ℤ) (a : ShiftBase) :
    periodEnd k (baseIn a) = baseIn (delta k a) := rfl

private lemma periodic_outside (U : Set ShiftBase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (k : ℤ) (_ : k ≠ 0) (b : ShiftBase), b ∈ U ∧ delta k b = 1 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨I, u, hu, hsubset⟩ := isOpen_pi_iff.mp hU a ha
  obtain ⟨lo, hlo⟩ := I.finite_toSet.bddBelow
  obtain ⟨hi, hhi⟩ := I.finite_toSet.bddAbove
  let k : ℤ := max (hi - lo + 1) 1
  have hk : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let b : ShiftBase := fun i => a (lo + (i - lo) % k)
  refine ⟨k, hk, b, hsubset ?_, ?_⟩
  · intro i hiI
    have hl : lo ≤ i := hlo hiI
    have hh : i ≤ hi := hhi hiI
    have hk' : hi - lo + 1 ≤ k := le_max_left _ _
    have hem := Int.emod_eq_of_lt (show 0 ≤ i - lo by omega) (show i - lo < k by omega)
    have he : lo + (i - lo) % k = i := by omega
    simpa only [b, he] using (hu i hiI).2
  · funext i
    have he : (i + k - lo) % k = (i - lo) % k := by
      rw [show i + k - lo = (i - lo) + 1 * k by omega, Int.add_mul_emod_self_right]
    simp [delta, b, he]

private lemma nonzero_index_over_compact {X : Type*} [Group X] [TopologicalSpace X]
    [CompactSpace X] (f : ShiftGroup →* X) (hf : IsQuotientMap f) :
    ∃ g : ShiftGroup, f g = 1 ∧ index g ≠ 1 := by
  classical
  by_contra! h
  let s : X → ShiftGroup := fun x => (hf.surjective x).choose
  have hs (x : X) : f (s x) = x := (hf.surjective x).choose_spec
  let p : X → ShiftIndex := index ∘ s
  -- The index is constant on the fibers of f and descends continuously.
  have hcomp (g : ShiftGroup) : p (f g) = index g := by
    have hz : f (s (f g) / g) = 1 := by rw [map_div, hs, div_self']
    change index (s (f g)) = index g
    exact div_eq_one.mp (by simpa only [map_div] using h _ hz)
  have hp : Continuous p := by
    apply hf.continuous_iff.mpr
    simpa only [Function.comp_def, hcomp] using continuous_index
  have hsurj : Surjective p := fun m => ⟨f (indexIn m), hcomp _⟩
  have hc := isCompact_univ.image hp
  rw [Set.image_univ, hsurj.range_eq] at hc
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ShiftIndex)) ⟨hc⟩

private lemma base_of_nilpotentByCompact {X : Type*} [Group X] [TopologicalSpace X]
    (q : ShiftGroup →* X) (hq : IsQuotientMap q)
    (h : NilpotentByCompact X) : index.ker ≤ q.ker := by
  obtain ⟨K, hKnormal, _, hnil, hcompact⟩ := h
  letI : K.Normal := hKnormal
  letI : CompactSpace (X ⧸ K) := hcompact
  let f := (QuotientGroup.mk' K).comp q
  have hf : IsQuotientMap f := (QuotientGroup.isQuotientMap_mk K).comp hq
  obtain ⟨g, hfg, hgidx⟩ := nonzero_index_over_compact f hf
  have hg : q g ∈ K := (QuotientGroup.eq_one_iff (q g)).mp hfg
  have hsurj : Surjective (delta g.right.toAdd) :=
    delta_surj _ (fun hh => hgidx (Multiplicative.toAdd.injective hh))
  have haK (a : ShiftBase) : q (baseIn a) ∈ K := by
    obtain ⟨b, rfl⟩ := hsurj a
    rw [← comm_base, map_commutatorElement]
    exact Subgroup.commutator_le_left K ⊤
      (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _))
  let qa (a : ShiftBase) : K := ⟨q (baseIn a), haK a⟩
  let x : K := ⟨q g, hg⟩
  have hc (a : ShiftBase) : ⁅x, qa a⁆ = qa (delta g.right.toAdd a) := by
    apply Subtype.ext
    change ⁅q g, q (baseIn a)⁆ = q (baseIn (delta g.right.toAdd a))
    rw [← map_commutatorElement, comm_base]
  -- Every base element in K is a commutator with x and another base element.
  have hall (m : ℕ) (a : ShiftBase) :
      qa a ∈ (⊤ : Subgroup K).lowerCentralSeries m := by
    induction m generalizing a with
    | zero => exact Subgroup.mem_top _
    | succ m ih =>
      obtain ⟨b, hb⟩ := hsurj a
      rw [← hb, ← hc, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (ih b)
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup K)).mp
    (Group.isNilpotent_top.mpr hnil)
  refine (base_le_iff q.ker).mpr (fun a => ?_)
  have ha := hall n a
  rw [hn, Subgroup.mem_bot] at ha
  exact congrArg Subtype.val ha

private lemma nilpotentByCompact_of_base (N : Subgroup ShiftGroup) [N.Normal]
    (h : index.ker ≤ N) : NilpotentByCompact (ShiftGroup ⧸ N) := by
  let q := QuotientGroup.mk' N
  let f := q.comp indexIn
  have hf : Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine ⟨g.right, ?_⟩
    have hq : q (baseIn g.left) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((base_le_iff N).mp h g.left)
    change q (indexIn g.right) = q g
    calc
      q (indexIn g.right) = q (baseIn g.left) * q (indexIn g.right) := by rw [hq, one_mul]
      _ = q g := by rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]
  letI : Group.IsNilpotent (ShiftGroup ⧸ N) := Group.nilpotent_of_surjective f hf
  exact ⟨⊤, inferInstance, isClosed_univ, inferInstance, inferInstance⟩

private lemma shift_not_nilpotentByCompact : ¬ NilpotentByCompact ShiftGroup := by
  intro h
  have hbase := base_of_nilpotentByCompact (MonoidHom.id ShiftGroup) IsQuotientMap.id h
  let a : ShiftBase := fun _ => Multiplicative.ofAdd (1 : ZMod 2)
  have he : baseIn a = 1 := hbase (show baseIn a ∈ index.ker from rfl)
  have hz : (1 : ZMod 2) = 0 :=
    congrArg (fun g : ShiftGroup => (g.left 0).toAdd) he
  exact one_ne_zero hz

private lemma enlarge (N : Subgroup ShiftGroup) [N.Normal] (hclosed : IsClosed (N : Set ShiftGroup))
    (hbad : ¬ NilpotentByCompact (ShiftGroup ⧸ N)) :
    ∃ (M : Subgroup ShiftGroup) (_ : M.Normal), IsClosed (M : Set ShiftGroup) ∧
      N < M ∧ ¬ NilpotentByCompact (ShiftGroup ⧸ M) := by
  classical
  have hnotBase : ¬ index.ker ≤ N := fun h => hbad (nilpotentByCompact_of_base N h)
  have hNbase : N ≤ index.ker := by
    intro g hg
    by_contra hi
    exact hnotBase (base_of_nonzero_index N hg hi)
  let U := (baseIn ⁻¹' (N : Set ShiftGroup))ᶜ
  have hUne : U.Nonempty := by
    obtain ⟨a, ha⟩ := not_forall.mp (fun h => hnotBase ((base_le_iff N).mpr h))
    exact ⟨a, ha⟩
  obtain ⟨k, hk, b, hb, hdelta⟩ :=
    periodic_outside U (hclosed.preimage continuous_baseIn).isOpen_compl hUne
  -- The preimage contains the periodic element b and stays proper on the base.
  let M := N.comap (periodEnd k)
  haveI : M.Normal := inferInstanceAs (N.comap (periodEnd k)).Normal
  have hNM : N ≤ M := by
    intro g hg
    have hgb := eq_baseIn (hNbase hg)
    change periodEnd k g ∈ N
    have he : periodEnd k g = ⁅indexIn (Multiplicative.ofAdd k), g⁆ := by
      rw [hgb, periodEnd_base, comm_base]
      rfl
    rw [he]
    exact Subgroup.commutator_le_right ⊤ N
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hg)
  have hbM : baseIn b ∈ M := by
    change periodEnd k (baseIn b) ∈ N
    rw [periodEnd_base, hdelta, map_one]
    exact N.one_mem
  refine ⟨M, inferInstance, hclosed.preimage (continuous_periodEnd k),
    lt_of_le_not_ge hNM (fun h => hb (h hbM)), ?_⟩
  intro hnil
  have hbaseM : index.ker ≤ M := by
    have h := base_of_nilpotentByCompact (QuotientGroup.mk' M) (QuotientGroup.isQuotientMap_mk M) hnil
    simpa only [QuotientGroup.ker_mk'] using h
  apply hnotBase
  refine (base_le_iff N).mpr (fun a => ?_)
  obtain ⟨c, rfl⟩ := delta_surj k hk a
  have hc : baseIn c ∈ M := (base_le_iff M).mp hbaseM c
  change periodEnd k (baseIn c) ∈ N at hc
  simpa only [periodEnd_base] using hc

end OMA.ShiftProof

open OMA.ShiftProof in
theorem OMA.solution : type_of% @OMA.S_mo_211501.main := by
  refine ⟨coordinates.isEmbedding.t2Space, coordinates.locallyCompactSpace_iff.mpr inferInstance,
    shift_topological, compact_generation, shift_not_nilpotentByCompact, ?_⟩
  intro N _ hclosed hbad
  exact enlarge N hclosed hbad
