import OMAStatements.S_mo_225732

open OMA.S_mo_225732
open scoped Classical

namespace OMA.S_mo_225732.Aux

variable {P : Type} [PartialOrder P] [Fintype P]

omit [PartialOrder P] [Fintype P] in
lemma sum_single_mem (c : Finset P) (q : P) :
    ∑ p ∈ c, (Pi.single q (1 : ℝ) : P → ℝ) p = if q ∈ c then 1 else 0 := by
  rw [Finset.sum_pi_single']

lemma single_mem (q : P) : (Pi.single q (1 : ℝ) : P → ℝ) ∈ chainPolytope P := by
  refine ⟨fun p => ?_, fun c _ => ?_⟩
  · by_cases h : p = q
    · subst h; simp
    · simp [h]
  · rw [sum_single_mem]
    split_ifs <;> norm_num

lemma zero_mem : (0 : P → ℝ) ∈ chainPolytope P := by
  refine ⟨fun p => le_refl _, fun c _ => ?_⟩
  simp

omit [Fintype P] in
lemma exists_incomp {c : Finset P} (hc : IsMaxChain (· ≤ ·) (c : Set P)) {q : P} (hq : q ∉ c) :
    ∃ w ∈ c, ¬ q ≤ w ∧ ¬ w ≤ q := by
  by_contra hne
  push Not at hne
  apply hq
  have hch : IsChain (· ≤ ·) (insert q (c : Set P)) := by
    apply hc.1.insert
    intro b hb _
    by_cases h : q ≤ b
    · exact Or.inl h
    · exact Or.inr (hne b (by exact_mod_cast hb) h)
  have := hc.2 hch (Set.subset_insert _ _)
  have hmem : q ∈ (c : Set P) := by
    rw [this]; exact Set.mem_insert _ _
  exact_mod_cast hmem

lemma pair_mem {q w : P} (h1 : ¬ q ≤ w) (h2 : ¬ w ≤ q) :
    (Pi.single q (1 : ℝ) + Pi.single w (1 : ℝ) : P → ℝ) ∈ chainPolytope P := by
  have hqw : q ≠ w := by
    rintro rfl
    exact h1 le_rfl
  refine ⟨fun p => ?_, fun c hc => ?_⟩
  · have a := (single_mem (P := P) q).1 p
    have b := (single_mem (P := P) w).1 p
    simpa using add_nonneg a b
  · have hnot : ¬ (q ∈ c ∧ w ∈ c) := by
      rintro ⟨hq, hw⟩
      have := hc (by exact_mod_cast hq : q ∈ (c : Set P)) (by exact_mod_cast hw : w ∈ (c : Set P)) hqw
      rcases this with h | h
      · exact h1 h
      · exact h2 h
    have : ∑ p ∈ c, (Pi.single q (1 : ℝ) + Pi.single w (1 : ℝ) : P → ℝ) p
        = (if q ∈ c then 1 else 0) + (if w ∈ c then 1 else 0) := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [sum_single_mem, sum_single_mem]
    rw [this]
    by_cases hq : q ∈ c
    · have hw : w ∉ c := fun hw => hnot ⟨hq, hw⟩
      simp [hq, hw]
    · by_cases hw : w ∈ c <;> simp [hq, hw]

omit [PartialOrder P] in
lemma finrank_dir (S : Set (P → ℝ)) (f : (P → ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hS : ∀ x ∈ S, f x = a) (x0 : P → ℝ) (hx0 : f x0 = 1)
    (hz : ∀ z, f z = 0 → z ∈ vectorSpan ℝ S) :
    Module.finrank ℝ (affineSpan ℝ S).direction = Fintype.card P - 1 := by
  have hdir : (affineSpan ℝ S).direction = LinearMap.ker f := by
    rw [direction_affineSpan]
    apply le_antisymm
    · rw [vectorSpan_def]
      apply Submodule.span_le.2
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [hS x hx, hS y hy]
    · intro z hz'
      exact hz z hz'
  rw [hdir]
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨y • x0, ?_⟩
    simp [hx0]
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 hsurj
  have h := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  omega


lemma facet_zero (p : P) : Module.finrank ℝ
    (affineSpan ℝ {g | g ∈ chainPolytope P ∧ g p = 0}).direction = Fintype.card P - 1 := by
  apply finrank_dir _ (LinearMap.proj p) 0 (fun x hx => hx.2) (Pi.single p 1) (by simp)
  intro z hz
  have hz' : z p = 0 := hz
  have h0 : (0 : P → ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} := ⟨zero_mem, rfl⟩
  have hsum : z = ∑ q, z q • (Pi.single q (1 : ℝ) : P → ℝ) := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ (fun q _ => ?_)
  by_cases hq : q = p
  · subst hq
    simp [hz']
  · apply Submodule.smul_mem
    have hmem : (Pi.single q 1 : P → ℝ) ∈ {g | g ∈ chainPolytope P ∧ g p = 0} :=
      ⟨single_mem q, by simp [Ne.symm hq]⟩
    have := vsub_mem_vectorSpan ℝ hmem h0
    simpa using this

lemma facet_chain [Nonempty P] (c : Finset P) (hc : IsMaxChain (· ≤ ·) (c : Set P)) :
    Module.finrank ℝ
      (affineSpan ℝ {g | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1}).direction
        = Fintype.card P - 1 := by
  obtain ⟨q0, hq0⟩ : c.Nonempty := by
    have := hc.nonempty_iff.1 inferInstance
    exact_mod_cast this
  have hw : ∀ q, ∃ w, (q ∈ c → w = q) ∧ (q ∉ c → w ∈ c ∧ ¬ q ≤ w ∧ ¬ w ≤ q) := by
    intro q
    by_cases hq : q ∈ c
    · exact ⟨q, fun _ => rfl, fun h => absurd hq h⟩
    · obtain ⟨w, hw, h1, h2⟩ := exists_incomp hc hq
      exact ⟨w, fun h => absurd h hq, fun _ => ⟨hw, h1, h2⟩⟩
  choose w hw1 hw2 using hw
  let S : Set (P → ℝ) := {g | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1}
  let v : P → P → ℝ := fun q => Pi.single q 1 + (if q ∈ c then 0 else Pi.single (w q) 1)
  have hvc : ∀ q ∈ c, v q = Pi.single q 1 := by
    intro q hq
    simp [v, hq]
  have hvn : ∀ q ∉ c, v q = Pi.single q 1 + Pi.single (w q) 1 := by
    intro q hq
    simp [v, hq]
  have hvS : ∀ q, v q ∈ S := by
    intro q
    by_cases hq : q ∈ c
    · rw [hvc q hq]
      refine ⟨single_mem q, ?_⟩
      rw [sum_single_mem]
      simp [hq]
    · obtain ⟨hwc, h1, h2⟩ := hw2 q hq
      rw [hvn q hq]
      refine ⟨pair_mem h1 h2, ?_⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [sum_single_mem, sum_single_mem]
      simp [hq, hwc]
  have hS : ∀ x ∈ S, (∑ p ∈ c, (LinearMap.proj p : (P → ℝ) →ₗ[ℝ] ℝ)) x = 1 := by
    intro x hx
    simpa [LinearMap.sum_apply] using hx.2
  apply finrank_dir S (∑ p ∈ c, (LinearMap.proj p : (P → ℝ) →ₗ[ℝ] ℝ)) 1 hS (Pi.single q0 1)
  · simp [LinearMap.sum_apply, hq0]
  intro z hz
  have hz' : ∑ p ∈ c, z p = 0 := by simpa [LinearMap.sum_apply] using hz
  let u : P → P → ℝ := fun q => Pi.single q 1 - (if q ∈ c then Pi.single q0 1 else 0)
  have hu : ∀ q, u q ∈ vectorSpan ℝ S := by
    intro q
    by_cases hq : q ∈ c
    · have := vsub_mem_vectorSpan ℝ (hvS q) (hvS q0)
      rw [hvc q hq, hvc q0 hq0] at this
      simpa [u, hq] using this
    · obtain ⟨hwc, h1, h2⟩ := hw2 q hq
      have := vsub_mem_vectorSpan ℝ (hvS q) (hvS (w q))
      rw [hvn q hq, hvc (w q) hwc] at this
      simpa [u, hq] using this
  have hsum : z = ∑ q, z q • (Pi.single q (1 : ℝ) : P → ℝ) := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hz2 : z = ∑ q, z q • u q := by
    have h3 : ∑ q, z q • u q = ∑ q, z q • (Pi.single q (1 : ℝ) : P → ℝ)
        - ∑ q, (if q ∈ c then z q • (Pi.single q0 1 : P → ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q ∈ c <;> simp [u, hq, smul_sub]
    rw [h3, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul, hz', zero_smul, sub_zero]
    exact hsum
  rw [hz2]
  exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (hu q))

lemma eq_maxchain : chainPolytope P = {g | (∀ p, 0 ≤ g p) ∧
        ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ p ∈ c, g p ≤ 1} := by
  ext g
  constructor
  · intro h
    exact ⟨h.1, fun c hc => h.2 c hc.1⟩
  · intro h
    refine ⟨h.1, fun c hc => ?_⟩
    obtain ⟨M, hM, hcM⟩ := hc.exists_maxChain
    let c' : Finset P := Finset.univ.filter (· ∈ M)
    have hc' : (c' : Set P) = M := by
      ext x
      simp [c']
    have hsub : c ⊆ c' := by
      intro x hx
      have : x ∈ M := hcM (by exact_mod_cast hx)
      simp [c', this]
    calc ∑ p ∈ c, g p ≤ ∑ p ∈ c', g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h.1 i)
      _ ≤ 1 := h.2 c' (by rw [hc']; exact hM)

omit [Fintype P] in
lemma irred_nonneg (p : P) : ∃ g : P → ℝ, (∀ q, q ≠ p → 0 ≤ g q) ∧
    (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ q ∈ c, g q ≤ 1) ∧ g p < 0 := by
  refine ⟨Pi.single p (-1), fun q hq => by simp [hq], fun c _ => ?_, by simp⟩
  rw [Finset.sum_pi_single']
  split_ifs <;> norm_num

omit [Fintype P] in
lemma irred_chain [Nonempty P] (c : Finset P) (hc : IsMaxChain (· ≤ ·) (c : Set P)) :
    ∃ g : P → ℝ, (∀ q, 0 ≤ g q) ∧
        (∀ c' : Finset P, IsMaxChain (· ≤ ·) (c' : Set P) → c' ≠ c → ∑ q ∈ c', g q ≤ 1) ∧
        1 < ∑ q ∈ c, g q := by
  obtain ⟨q0, hq0⟩ : c.Nonempty := by
    have := hc.nonempty_iff.1 inferInstance
    exact_mod_cast this
  have hk : (1 : ℝ) ≤ c.card := by exact_mod_cast Finset.card_pos.2 ⟨q0, hq0⟩
  set t : ℝ := 2 / (2 * c.card - 1) with ht
  have hpos : 0 < 2 * (c.card : ℝ) - 1 := by linarith
  have htpos : 0 < t := by positivity
  have hsum : ∀ c' : Finset P, ∑ q ∈ c', (fun q => if q ∈ c then t else 0) q
      = (c' ∩ c).card * t := by
    intro c'
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun q => if q ∈ c then t else 0, fun q => by dsimp only; split_ifs <;> positivity, ?_, ?_⟩
  · intro c' hc' hne
    rw [hsum]
    have hss : c' ∩ c ⊂ c := by
      refine ⟨Finset.inter_subset_right, fun hsub => hne ?_⟩
      have hcc' : c ⊆ c' := fun x hx => (hsub hx) |> Finset.mem_of_mem_inter_left
      have := hc.2 hc'.1 (by exact_mod_cast hcc')
      exact (Finset.coe_injective this).symm
    have hlt : (c' ∩ c).card < c.card := Finset.card_lt_card hss
    have hle : ((c' ∩ c).card : ℝ) + 1 ≤ c.card := by exact_mod_cast hlt
    rw [ht, mul_div_assoc', div_le_one hpos]
    linarith
  · rw [hsum, Finset.inter_self, ht, mul_div_assoc', lt_div_iff₀ hpos]
    linarith

lemma inj_facets [Nonempty P] : Function.Injective (Sum.elim
        (fun p : P => {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0})
        (fun c : {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)} =>
          {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1})) := by
  have hz : ∀ c : Finset P, (0 : P → ℝ) ∉ {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1} := by
    intro c h
    simpa using h.2
  have h0 : ∀ p : P, (0 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0} :=
    fun p => ⟨zero_mem, rfl⟩
  rintro (p | c) (q | c') h
  · by_contra hne
    have hpq : p ≠ q := fun e => hne (by rw [e])
    have hmem : (Pi.single q 1 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0} :=
      ⟨single_mem q, by simp [Ne.symm hpq]⟩
    have h' : (Pi.single q 1 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ g q = 0} := by
      have : {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0} = {g : P → ℝ | g ∈ chainPolytope P ∧ g q = 0} := h
      rw [← this]; exact hmem
    simp at h'
  · exfalso
    have h' : (0 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c'.1, g p = 1} := by
      have : {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0} = {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c'.1, g p = 1} := h
      rw [← this]; exact h0 p
    exact hz _ h'
  · exfalso
    have h' : (0 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1} := by
      have : {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1} = {g : P → ℝ | g ∈ chainPolytope P ∧ g q = 0} := h
      rw [this]; exact h0 q
    exact hz _ h'
  · by_contra hne
    have hne' : c.1 ≠ c'.1 := fun e => hne (congrArg Sum.inr (Subtype.ext e))
    have hnsub : ¬ c.1 ⊆ c'.1 := by
      intro hsub
      have := c.2.2 c'.2.1 (by exact_mod_cast hsub)
      exact hne' (Finset.coe_injective this)
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 hnsub
    have hmem : (Pi.single x 1 : P → ℝ) ∈ {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1} := by
      refine ⟨single_mem x, ?_⟩
      rw [sum_single_mem]
      simp [hx]
    have : {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1} = {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c'.1, g p = 1} := h
    rw [this] at hmem
    have h2 := hmem.2
    rw [sum_single_mem] at h2
    simp [hx'] at h2

end OMA.S_mo_225732.Aux

open OMA.S_mo_225732.Aux

theorem OMA.solution : type_of% @OMA.S_mo_225732.main := by
  intro P _ _ _
  exact ⟨eq_maxchain, facet_zero, facet_chain, irred_nonneg, irred_chain, inj_facets⟩
