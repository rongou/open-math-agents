import OMAStatements.S_mo_191347

-- Problem: center of centralizer in finite group
-- Upstream: formal-conjectures statements/mo-191347.lean:0 (declaration OMA.S_mo_191347.main)
-- Credit: @elisemory (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_191347

namespace OMA.P_mo_191347

open Equiv.Perm

/-! ### Part 0: General group-theoretic characterization of `centralizerCenter` -/

private lemma mem_centralizerCenter_iff {G : Type} [Group G] {x g : G} :
    g ∈ centralizerCenter x ↔ g * x = x * g ∧ ∀ h : G, h * x = x * h → h * g = g * h := by
  unfold centralizerCenter
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨c, hc⟩, hcent, rfl⟩
    have hcx : c * x = x * c := (Subgroup.mem_centralizer_iff.mp hc x rfl).symm
    refine ⟨hcx, fun h hh => ?_⟩
    have hh' : h ∈ Subgroup.centralizer ({x} : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun m hm => by rw [Set.mem_singleton_iff.mp hm]; exact hh.symm
    exact congrArg Subtype.val (hcent ⟨h, hh'⟩)
  · rintro ⟨hgx, hcent⟩
    have hg' : g ∈ Subgroup.centralizer ({x} : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun m hm => by rw [Set.mem_singleton_iff.mp hm]; exact hgx.symm
    refine ⟨⟨g, hg'⟩, ?_, rfl⟩
    rintro ⟨h, hh⟩
    exact Subtype.ext (hcent h (Subgroup.mem_centralizer_iff.mp hh x rfl).symm)

private lemma zpowers_le_centralizerCenter {G : Type} [Group G] (x : G) :
    Subgroup.zpowers x ≤ centralizerCenter x := by
  intro g hg
  rw [Subgroup.mem_zpowers_iff] at hg
  obtain ⟨k, rfl⟩ := hg
  rw [mem_centralizerCenter_iff]
  refine ⟨(Commute.refl x).zpow_left k, fun h hh => (Commute.zpow_right hh k).eq⟩

private lemma centralizerCenter_eq_zpowers_iff {G : Type} [Group G] (x : G) :
    centralizerCenter x = Subgroup.zpowers x ↔
      ∀ g : G, g ∈ centralizerCenter x → g ∈ Subgroup.zpowers x := by
  constructor
  · intro h g hg
    exact h ▸ hg
  · intro h
    exact le_antisymm h (zpowers_le_centralizerCenter x)

/-! ### Part 1: Orbit length, fixed points, `cycleOf`, and `swapCycles` -/

private def fixedFinset {n : ℕ} (x : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => x a = a)

private lemma mem_fixedFinset_iff {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n} :
    a ∈ fixedFinset x ↔ x a = a := by
  simp [fixedFinset]

private lemma card_fixedFinset {n : ℕ} (x : Equiv.Perm (Fin n)) :
    (fixedFinset x).card = fixedCount x := by
  have heq : fixedFinset x = x.supportᶜ := by
    ext a
    simp [fixedFinset, Equiv.Perm.mem_support]
  rw [heq, Finset.card_compl, Fintype.card_fin]
  rfl

private noncomputable def orbitLen {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) : ℕ :=
  orderOf (x.cycleOf a)

private lemma orbitLen_pos {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) :
    0 < orbitLen x a :=
  orderOf_pos _

private lemma orbitLen_of_mem_support {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) :
    orbitLen x a = (x.cycleOf a).support.card :=
  (Equiv.Perm.isCycle_cycleOf x (Equiv.Perm.mem_support.mp ha)).orderOf

private lemma orbitLen_eq_one_iff {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n} :
    orbitLen x a = 1 ↔ x a = a := by
  rw [orbitLen, orderOf_eq_one_iff, Equiv.Perm.cycleOf_eq_one_iff]

private lemma two_le_orbitLen_of_mem_support {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) :
    2 ≤ orbitLen x a := by
  rw [orbitLen_of_mem_support ha]
  exact (Equiv.Perm.isCycle_cycleOf x (Equiv.Perm.mem_support.mp ha)).two_le_card_support

private lemma orbitLen_mem_cycleType_of_mem_support {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) :
    orbitLen x a ∈ x.cycleType := by
  rw [orbitLen_of_mem_support ha, Equiv.Perm.cycleType_def]
  exact Multiset.mem_map.mpr
    ⟨x.cycleOf a, Finset.mem_val.mpr ((Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff).mpr ha), rfl⟩

private lemma exists_mem_support_orbitLen_eq {n : ℕ} {x : Equiv.Perm (Fin n)} {L : ℕ}
    (hL : L ∈ x.cycleType) :
    ∃ a ∈ x.support, orbitLen x a = L := by
  rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hL
  obtain ⟨c, hc, hcard⟩ := hL
  have hc' : c ∈ x.cycleFactorsFinset := Finset.mem_val.mp hc
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1
  obtain ⟨a, ha⟩ := hcyc.nonempty_support
  have hax : a ∈ x.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha
  have hceq : x.cycleOf a = c := by
    have hmem : x.cycleOf a ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hax
    by_contra hne
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hmem hc' hne
    have ha1 : a ∈ (x.cycleOf a).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x a, hax⟩
    exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) ha1 ha
  refine ⟨a, hax, ?_⟩
  rw [orbitLen_of_mem_support hax, hceq]
  exact hcard

private lemma commute_cycleOf {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) :
    x.cycleOf a * x = x * x.cycleOf a := by
  ext y
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.cycleOf_apply, Equiv.Perm.sameCycle_apply_right]
  split_ifs <;> rfl

private lemma cycleOf_pow_apply_of_sameCycle {n : ℕ} (x : Equiv.Perm (Fin n)) {a y : Fin n}
    (h : x.SameCycle a y) :
    ∀ k : ℕ, ((x.cycleOf a) ^ k) y = (x ^ k) y
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      cycleOf_pow_apply_of_sameCycle x h k, Equiv.Perm.cycleOf_apply,
      if_pos (h.trans (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x y)).symm)]

private lemma cycleOf_zpow_apply_of_sameCycle {n : ℕ} (x : Equiv.Perm (Fin n)) {a y : Fin n}
    (h : x.SameCycle a y) (k : ℤ) :
    ((x.cycleOf a) ^ k) y = (x ^ k) y := by
  cases k with
  | ofNat m =>
    simpa using cycleOf_pow_apply_of_sameCycle x h m
  | negSucc m =>
    have hpos : ∀ j : ℕ, ((x.cycleOf a) ^ j) ((x ^ (-(j : ℤ))) y) = y := by
      intro j
      have hsame : x.SameCycle a ((x ^ (-(j : ℤ))) y) :=
        h.trans (Equiv.Perm.sameCycle_zpow_left.mpr (Equiv.Perm.SameCycle.refl x y)).symm
      rw [cycleOf_pow_apply_of_sameCycle x hsame j]
      have : (x ^ j) ((x ^ (-(j : ℤ))) y) = (x ^ ((j : ℤ) + -(j : ℤ))) y := by
        rw [zpow_add, zpow_natCast, Equiv.Perm.mul_apply]
      rw [this, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h1 := hpos (m + 1)
    have h2 : ((x.cycleOf a) ^ (-(↑(m + 1) : ℤ))) (((x.cycleOf a) ^ (m + 1)) ((x ^ (-(↑(m + 1) : ℤ))) y)) =
        ((x.cycleOf a) ^ (-(↑(m + 1) : ℤ))) y := congrArg _ h1
    have h3 : ((x.cycleOf a) ^ (-(↑(m + 1) : ℤ))) (((x.cycleOf a) ^ (m + 1)) ((x ^ (-(↑(m + 1) : ℤ))) y)) =
        (x ^ (-(↑(m + 1) : ℤ))) y := by
      rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rw [Int.negSucc_eq]
    simpa [Nat.cast_add, Nat.cast_one] using h2.symm.trans h3

private lemma cycleOf_pow_apply_of_not_sameCycle {n : ℕ} (x : Equiv.Perm (Fin n)) {a y : Fin n}
    (h : ¬ x.SameCycle a y) (k : ℕ) :
    ((x.cycleOf a) ^ k) y = y :=
  Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (Equiv.Perm.cycleOf_apply_of_not_sameCycle h) k

private lemma cycleOf_zpow_apply_of_not_sameCycle {n : ℕ} (x : Equiv.Perm (Fin n)) {a y : Fin n}
    (h : ¬ x.SameCycle a y) (k : ℤ) :
    ((x.cycleOf a) ^ k) y = y :=
  Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (Equiv.Perm.cycleOf_apply_of_not_sameCycle h) k

private lemma zpow_apply_eq_self_iff_orbitLen_dvd {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n)
    (k : ℤ) :
    (x ^ k) a = a ↔ (orbitLen x a : ℤ) ∣ k := by
  rw [orbitLen, orderOf_dvd_iff_zpow_eq_one]
  constructor
  · intro h
    apply Equiv.Perm.ext
    intro y
    rw [Equiv.Perm.one_apply]
    by_cases hy : x.SameCycle a y
    · obtain ⟨j, rfl⟩ := hy
      rw [cycleOf_zpow_apply_of_sameCycle x (Equiv.Perm.sameCycle_zpow_left.mpr (Equiv.Perm.SameCycle.refl x a)).symm k]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply, h]
    · exact cycleOf_zpow_apply_of_not_sameCycle x hy k
  · intro h
    rw [← cycleOf_zpow_apply_of_sameCycle x (Equiv.Perm.SameCycle.refl x a) k, h,
      Equiv.Perm.one_apply]

private lemma pow_apply_eq_self_iff_orbitLen_dvd {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n)
    (k : ℕ) :
    (x ^ k) a = a ↔ orbitLen x a ∣ k := by
  have h := zpow_apply_eq_self_iff_orbitLen_dvd x a (k : ℤ)
  rw [zpow_natCast, Int.ofNat_dvd] at h
  exact h

private lemma pow_apply_eq_pow_apply_of_modEq {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n)
    {k₁ k₂ : ℕ} (h : k₁ ≡ k₂ [MOD orbitLen x a]) :
    (x ^ k₁) a = (x ^ k₂) a := by
  have hdvd : (orbitLen x a : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by
    rw [← Int.modEq_iff_dvd]
    exact Int.natCast_modEq_iff.mpr h.symm
  have hfix := (zpow_apply_eq_self_iff_orbitLen_dvd x a ((k₁ : ℤ) - (k₂ : ℤ))).mpr hdvd
  have hstep : (x ^ k₁) a = (x ^ (k₂ : ℤ)) ((x ^ ((k₁ : ℤ) - (k₂ : ℤ))) a) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel, zpow_natCast]
  rw [hstep, hfix, zpow_natCast]

private lemma zpow_apply_eq_pow_mod {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) (k : ℤ) :
    (x ^ k) a = (x ^ (k % (orbitLen x a : ℤ)).toNat) a := by
  have hpos : (0 : ℤ) < (orbitLen x a : ℤ) := Int.natCast_pos.mpr (orbitLen_pos x a)
  have hnn : 0 ≤ k % (orbitLen x a : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
  have hdvd : (orbitLen x a : ℤ) ∣ (k - (k % (orbitLen x a : ℤ)).toNat) := by
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨k / (orbitLen x a : ℤ), by linarith [Int.mul_ediv_add_emod k (orbitLen x a : ℤ)]⟩
  have hfix := (zpow_apply_eq_self_iff_orbitLen_dvd x a _).mpr hdvd
  have hstep : (x ^ k) a = (x ^ ((k % (orbitLen x a : ℤ)).toNat : ℤ))
      ((x ^ (k - ((k % (orbitLen x a : ℤ)).toNat : ℤ))) a) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
  rw [hstep, hfix, zpow_natCast]

private lemma sameCycle_orbitLen_eq {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : x.SameCycle a b) :
    orbitLen x a = orbitLen x b := by
  simp only [orbitLen, h.cycleOf_eq]

private lemma orbitLen_apply_of_commute {n : ℕ} {x h : Equiv.Perm (Fin n)}
    (hh : h * x = x * h) (a : Fin n) :
    orbitLen x (h a) = orbitLen x a := by
  have hpow : ∀ k : ℕ, (x ^ k) (h a) = h ((x ^ k) a) := by
    intro k
    have hc : (h * x ^ k) a = (x ^ k * h) a := congrArg (· a) (Commute.pow_right hh k).eq
    simpa [Equiv.Perm.mul_apply] using hc.symm
  apply Nat.dvd_antisymm
  · rw [← pow_apply_eq_self_iff_orbitLen_dvd, hpow,
      (pow_apply_eq_self_iff_orbitLen_dvd x a (orbitLen x a)).mpr dvd_rfl]
  · rw [← pow_apply_eq_self_iff_orbitLen_dvd]
    apply h.injective
    rw [← hpow]
    exact (pow_apply_eq_self_iff_orbitLen_dvd x (h a) (orbitLen x (h a))).mpr dvd_rfl

private lemma apply_mem_support_of_commute {n : ℕ} {x h : Equiv.Perm (Fin n)}
    (hh : h * x = x * h) {a : Fin n} :
    h a ∈ x.support ↔ a ∈ x.support := by
  simp only [Equiv.Perm.mem_support, ne_eq]
  have h1 : x (h a) = h (x a) := by
    have := congrArg (· a) hh
    simpa [Equiv.Perm.mul_apply] using this.symm
  rw [h1, h.injective.eq_iff]

private lemma sameCycle_apply_of_commute {n : ℕ} {x h : Equiv.Perm (Fin n)}
    (hh : h * x = x * h) {a b : Fin n} (hab : x.SameCycle a b) :
    x.SameCycle (h a) (h b) := by
  obtain ⟨k, rfl⟩ := hab
  refine ⟨k, ?_⟩
  have := congrArg (· a) (Commute.zpow_right hh k).eq
  simpa [Equiv.Perm.mul_apply] using this.symm

private lemma sameCycle_of_commute_cycleOf {n : ℕ} {x g : Equiv.Perm (Fin n)} {a : Fin n}
    (ha : a ∈ x.support) (hcomm : x.cycleOf a * g = g * x.cycleOf a) :
    x.SameCycle a (g a) := by
  by_contra hnot
  have h1 := congrArg (· a) hcomm
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.cycleOf_apply_self,
    Equiv.Perm.cycleOf_apply_of_not_sameCycle hnot] at h1
  exact Equiv.Perm.mem_support.mp ha (g.injective h1.symm)

private lemma zpow_agree_on_sameCycle {n : ℕ} {x g : Equiv.Perm (Fin n)}
    (hgx : g * x = x * g) {a b : Fin n} {k : ℤ}
    (hga : g a = (x ^ k) a) (hab : x.SameCycle a b) :
    g b = (x ^ k) b := by
  obtain ⟨j, rfl⟩ := hab
  have h1 : g ((x ^ j) a) = (x ^ j) (g a) := by
    have := congrArg (· a) (Commute.zpow_right hgx j).eq
    simpa [Equiv.Perm.mul_apply] using this
  rw [h1, hga, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]

/-! ### Part 2: `swapCycles` — swapping two disjoint orbits of equal length -/

private noncomputable def swapCyclesList {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n)
    (l : List (Fin (orbitLen x a))) : Equiv.Perm (Fin n) :=
  (l.map fun i => Equiv.swap ((x ^ i.val) a) ((x ^ i.val) b)).prod

private noncomputable def swapCycles {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    Equiv.Perm (Fin n) :=
  swapCyclesList x a b (List.finRange (orbitLen x a))

private lemma pow_a_ne_pow_b_of_not_sameCycle {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (i j : ℕ) :
    (x ^ i) a ≠ (x ^ j) b := by
  intro heq
  apply hnot
  have h1 : x.SameCycle a ((x ^ i) a) :=
    (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x a)).symm
  have h2 : x.SameCycle ((x ^ j) b) b :=
    Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x b)
  exact h1.trans (heq ▸ h2)

private lemma pow_inj_fin_orbitLen {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n)
    {i j : Fin (orbitLen x a)} (heq : (x ^ i.val) a = (x ^ j.val) a) :
    i = j := by
  have hdvd : (orbitLen x a : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) := by
    rw [← zpow_apply_eq_self_iff_orbitLen_dvd]
    have h1 : (x ^ (i.val : ℤ)) a = (x ^ (j.val : ℤ)) a := by simpa using heq
    have h2 : (x ^ (-(j.val : ℤ))) ((x ^ (i.val : ℤ)) a) = a := by
      rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub] at h2
  obtain ⟨q, hq⟩ := hdvd
  have hi : (i.val : ℤ) < (orbitLen x a : ℤ) := Int.ofNat_lt.mpr i.isLt
  have hj : (j.val : ℤ) < (orbitLen x a : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  have hij : (i.val : ℤ) = (j.val : ℤ) := sub_eq_zero.mp hq
  exact Fin.ext (Int.ofNat.inj hij)

private lemma swapCyclesList_cons {n : ℕ} (x : Equiv.Perm (Fin n)) (a b : Fin n)
    (i : Fin (orbitLen x a)) (t : List (Fin (orbitLen x a))) :
    swapCyclesList x a b (i :: t) = Equiv.swap ((x ^ i.val) a) ((x ^ i.val) b) * swapCyclesList x a b t :=
  rfl

private lemma swapCyclesList_apply_of_not_mem {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (l : List (Fin (orbitLen x a))) {u : Fin n}
    (hu : ∀ i ∈ l, u ≠ (x ^ i.val) a ∧ u ≠ (x ^ i.val) b) :
    swapCyclesList x a b l u = u := by
  induction l with
  | nil => simp [swapCyclesList]
  | cons i t ih =>
    rw [swapCyclesList_cons, Equiv.Perm.mul_apply]
    have ht := ih (fun j hj => hu j (List.mem_cons_of_mem i hj))
    rw [ht]
    have hi := hu i List.mem_cons_self
    exact Equiv.swap_apply_of_ne_of_ne hi.1 hi.2

private lemma swapCyclesList_apply_a {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b)
    (l : List (Fin (orbitLen x a))) (hnodup : l.Nodup) {k : Fin (orbitLen x a)} (hk : k ∈ l) :
    swapCyclesList x a b l ((x ^ k.val) a) = (x ^ k.val) b := by
  induction l with
  | nil => simp at hk
  | cons i t ih =>
    rw [List.nodup_cons] at hnodup
    rw [swapCyclesList_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hkt
    · have ht : swapCyclesList x a b t ((x ^ k.val) a) = (x ^ k.val) a := by
        apply swapCyclesList_apply_of_not_mem
        intro j hj
        refine ⟨fun h => hnodup.1 (pow_inj_fin_orbitLen x a h ▸ hj),
          pow_a_ne_pow_b_of_not_sameCycle hnot _ _⟩
      rw [ht, Equiv.swap_apply_left]
    · rw [ih hnodup.2 hkt]
      have hne1 : (x ^ k.val) b ≠ (x ^ i.val) a :=
        (pow_a_ne_pow_b_of_not_sameCycle hnot _ _).symm
      have hne2 : (x ^ k.val) b ≠ (x ^ i.val) b := by
        intro h
        have hik : (⟨k.val, hlen ▸ k.isLt⟩ : Fin (orbitLen x b)) =
            ⟨i.val, hlen ▸ i.isLt⟩ := pow_inj_fin_orbitLen x b h
        have : k = i := Fin.ext (congrArg (Fin.val (n := orbitLen x b)) hik)
        exact hnodup.1 (this ▸ hkt)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private lemma swapCyclesList_apply_b {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b)
    (l : List (Fin (orbitLen x a))) (hnodup : l.Nodup) {k : Fin (orbitLen x a)} (hk : k ∈ l) :
    swapCyclesList x a b l ((x ^ k.val) b) = (x ^ k.val) a := by
  induction l with
  | nil => simp at hk
  | cons i t ih =>
    rw [List.nodup_cons] at hnodup
    rw [swapCyclesList_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hkt
    · have ht : swapCyclesList x a b t ((x ^ k.val) b) = (x ^ k.val) b := by
        apply swapCyclesList_apply_of_not_mem
        intro j hj
        refine ⟨(pow_a_ne_pow_b_of_not_sameCycle hnot _ _).symm, fun h => ?_⟩
        have hik : (⟨k.val, hlen ▸ k.isLt⟩ : Fin (orbitLen x b)) =
            ⟨j.val, hlen ▸ j.isLt⟩ := pow_inj_fin_orbitLen x b h
        have hkj : k = j := Fin.ext (congrArg (Fin.val (n := orbitLen x b)) hik)
        exact hnodup.1 (hkj ▸ hj)
      rw [ht, Equiv.swap_apply_right]
    · rw [ih hnodup.2 hkt]
      have hne1 : (x ^ k.val) a ≠ (x ^ i.val) a := by
        intro h
        exact hnodup.1 (pow_inj_fin_orbitLen x a h ▸ hkt)
      have hne2 : (x ^ k.val) a ≠ (x ^ i.val) b :=
        pow_a_ne_pow_b_of_not_sameCycle hnot _ _
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private lemma swapCycles_apply_pow_a {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) (k : ℕ) :
    swapCycles x a b ((x ^ k) a) = (x ^ k) b := by
  have hpos := orbitLen_pos x a
  let r : Fin (orbitLen x a) := ⟨k % orbitLen x a, Nat.mod_lt k hpos⟩
  have ha : (x ^ k) a = (x ^ r.val) a :=
    pow_apply_eq_pow_apply_of_modEq x a (Nat.mod_modEq k (orbitLen x a)).symm
  have hb : (x ^ k) b = (x ^ r.val) b :=
    pow_apply_eq_pow_apply_of_modEq x b (hlen ▸ (Nat.mod_modEq k (orbitLen x a)).symm)
  rw [ha, hb]
  exact swapCyclesList_apply_a hnot hlen _ (List.nodup_finRange _) (List.mem_finRange r)

private lemma swapCycles_apply_pow_b {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) (k : ℕ) :
    swapCycles x a b ((x ^ k) b) = (x ^ k) a := by
  have hpos := orbitLen_pos x a
  let r : Fin (orbitLen x a) := ⟨k % orbitLen x a, Nat.mod_lt k hpos⟩
  have ha : (x ^ k) a = (x ^ r.val) a :=
    pow_apply_eq_pow_apply_of_modEq x a (Nat.mod_modEq k (orbitLen x a)).symm
  have hb : (x ^ k) b = (x ^ r.val) b :=
    pow_apply_eq_pow_apply_of_modEq x b (hlen ▸ (Nat.mod_modEq k (orbitLen x a)).symm)
  rw [ha, hb]
  exact swapCyclesList_apply_b hnot hlen _ (List.nodup_finRange _) (List.mem_finRange r)

private lemma swapCycles_apply_a {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) :
    swapCycles x a b a = b := by
  simpa using swapCycles_apply_pow_a hnot hlen 0

private lemma swapCycles_apply_b {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) :
    swapCycles x a b b = a := by
  simpa using swapCycles_apply_pow_b hnot hlen 0

private lemma swapCycles_apply_of_not_sameCycle {n : ℕ} {x : Equiv.Perm (Fin n)} {a b u : Fin n}
    (hau : ¬ x.SameCycle a u) (hbu : ¬ x.SameCycle b u) :
    swapCycles x a b u = u := by
  apply swapCyclesList_apply_of_not_mem
  intro i _
  refine ⟨fun h => hau ?_, fun h => hbu ?_⟩
  · exact h ▸ (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x a)).symm
  · exact h ▸ (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x b)).symm

private lemma swapCycles_commute {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) :
    swapCycles x a b * x = x * swapCycles x a b := by
  ext u
  simp only [Equiv.Perm.mul_apply]
  by_cases hau : x.SameCycle a u
  · obtain ⟨k, _, _, rfl⟩ := hau.exists_pow_eq
    have h1 : x ((x ^ k) a) = (x ^ (k + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
    have h2 : x ((x ^ k) b) = (x ^ (k + 1)) b := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1, swapCycles_apply_pow_a hnot hlen (k + 1), swapCycles_apply_pow_a hnot hlen k, h2]
  · by_cases hbu : x.SameCycle b u
    · obtain ⟨k, _, _, rfl⟩ := hbu.exists_pow_eq
      have h1 : x ((x ^ k) b) = (x ^ (k + 1)) b := by rw [pow_succ', Equiv.Perm.mul_apply]
      have h2 : x ((x ^ k) a) = (x ^ (k + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, swapCycles_apply_pow_b hnot hlen (k + 1), swapCycles_apply_pow_b hnot hlen k, h2]
    · have hau' : ¬ x.SameCycle a (x u) := by rwa [Equiv.Perm.sameCycle_apply_right]
      have hbu' : ¬ x.SameCycle b (x u) := by rwa [Equiv.Perm.sameCycle_apply_right]
      rw [swapCycles_apply_of_not_sameCycle hau' hbu', swapCycles_apply_of_not_sameCycle hau hbu]

private lemma swapCycles_mul_self {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) (hlen : orbitLen x a = orbitLen x b) :
    swapCycles x a b * swapCycles x a b = 1 := by
  ext u
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hau : x.SameCycle a u
  · obtain ⟨k, _, _, rfl⟩ := hau.exists_pow_eq
    rw [swapCycles_apply_pow_a hnot hlen k, swapCycles_apply_pow_b hnot hlen k]
  · by_cases hbu : x.SameCycle b u
    · obtain ⟨k, _, _, rfl⟩ := hbu.exists_pow_eq
      rw [swapCycles_apply_pow_b hnot hlen k, swapCycles_apply_pow_a hnot hlen k]
    · rw [swapCycles_apply_of_not_sameCycle hau hbu, swapCycles_apply_of_not_sameCycle hau hbu]

private lemma swapCycles_sign {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b) :
    Equiv.Perm.sign (swapCycles x a b) = (-1 : ℤˣ) ^ orbitLen x a := by
  unfold swapCycles swapCyclesList
  rw [map_list_prod, List.map_map]
  have heq : (List.finRange (orbitLen x a)).map
      (Equiv.Perm.sign ∘ fun i : Fin (orbitLen x a) => Equiv.swap ((x ^ i.val) a) ((x ^ i.val) b)) =
      List.replicate (orbitLen x a) (-1 : ℤˣ) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, Function.comp_apply, List.getElem_replicate]
      exact Equiv.Perm.sign_swap (pow_a_ne_pow_b_of_not_sameCycle hnot _ _)
  rw [heq, List.prod_replicate]

/-! ### Part 3: Chinese Remainder Theorem over a `Finset ℕ` -/

private lemma exists_modEq_finset (s : Finset ℕ) (r : ℕ → ℕ)
    (hcop : (s : Set ℕ).Pairwise Nat.Coprime) :
    ∃ K : ℕ, ∀ m ∈ s, K ≡ r m [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨K₀, hK₀⟩ := ih hcop_s
    have hcop_prod : Nat.Coprime a (∏ m ∈ s, m) :=
      Nat.Coprime.prod_right fun m hm =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm) (fun h => ha (h ▸ hm))
    let res := Nat.chineseRemainder hcop_prod (r a) K₀
    refine ⟨res.1, fun m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact res.2.1
    · exact (res.2.2.of_dvd (Finset.dvd_prod_of_mem _ hms)).trans (hK₀ m hms)

/-! ### Part 4: Symmetric Group Theorem (`Equiv.Perm (Fin n)`) -/

private lemma perm_centralizerCenter_fixes_fixedPoints {n : ℕ} {x g : Equiv.Perm (Fin n)}
    (hg : g ∈ centralizerCenter x) (hf : fixedCount x ≠ 2) {a : Fin n} (ha : x a = a) :
    g a = a := by
  rw [mem_centralizerCenter_iff] at hg
  have hga_fix : x (g a) = g a := by
    have := congrArg (· a) hg.1
    simp only [Equiv.Perm.mul_apply, ha] at this
    exact this.symm
  by_contra hne
  have ha_mem : a ∈ fixedFinset x := mem_fixedFinset_iff.mpr ha
  have hga_mem : g a ∈ fixedFinset x := mem_fixedFinset_iff.mpr hga_fix
  have hpair_sub : ({a, g a} : Finset (Fin n)) ⊆ fixedFinset x := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ha_mem
    · rw [Finset.mem_singleton.mp hu']; exact hga_mem
  have hcard2 : 2 ≤ (fixedFinset x).card := by
    calc 2 = ({a, g a} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hne)).symm
      _ ≤ (fixedFinset x).card := Finset.card_le_card hpair_sub
  have hne2 : (fixedFinset x).card ≠ 2 := by rwa [card_fixedFinset]
  have hcard3 : 2 < (fixedFinset x).card := lt_of_le_of_ne hcard2 hne2.symm
  have hlt : ({a, g a} : Finset (Fin n)).card < (fixedFinset x).card := by
    rwa [Finset.card_pair (Ne.symm hne)]
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hca : c ≠ a := fun h => hc_not (by simp [h])
  have hcga : c ≠ g a := fun h => hc_not (by simp [h])
  have hc_fix : x c = c := mem_fixedFinset_iff.mp hc_mem
  let h : Equiv.Perm (Fin n) := Equiv.swap (g a) c
  have hhx : h * x = x * h := by
    ext u
    simp only [Equiv.Perm.mul_apply, h]
    by_cases h1 : u = g a
    · subst h1; rw [hga_fix, Equiv.swap_apply_left, hc_fix]
    · by_cases h2 : u = c
      · subst h2; rw [hc_fix, Equiv.swap_apply_right, hga_fix]
      · have h1' : x u ≠ g a := fun e => h1 (x.injective (e.trans hga_fix.symm))
        have h2' : x u ≠ c := fun e => h2 (x.injective (e.trans hc_fix.symm))
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcomm := congrArg (· a) (hg.2 h hhx)
  simp only [Equiv.Perm.mul_apply, h, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hca)] at hcomm
  exact hcga hcomm

private lemma perm_centralizerCenter_iff {n : ℕ} (x : Equiv.Perm (Fin n)) :
    centralizerCenter x = Subgroup.zpowers x ↔
      fixedCount x ≠ 2 ∧ (x.cycleType.toFinset : Set ℕ).Pairwise Nat.Coprime := by
  classical
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · -- fixedCount x ≠ 2
      intro hf2
      have hcard : (fixedFinset x).card = 2 := by rw [card_fixedFinset, hf2]
      obtain ⟨a, b, hab, hF⟩ := Finset.card_eq_two.mp hcard
      have ha_fix : x a = a := mem_fixedFinset_iff.mp (hF ▸ Finset.mem_insert_self a {b})
      have hb_fix : x b = b := mem_fixedFinset_iff.mp (hF ▸ by simp)
      let g : Equiv.Perm (Fin n) := Equiv.swap a b
      have hg_mem : g ∈ centralizerCenter x := by
        rw [mem_centralizerCenter_iff]
        have hcomm_gen : ∀ h : Equiv.Perm (Fin n), h * x = x * h → h * g = g * h := by
          intro h hhx
          have hmaps : ∀ u ∈ fixedFinset x, h u ∈ fixedFinset x := by
            intro u hu
            rw [mem_fixedFinset_iff] at hu ⊢
            have := congrArg (· u) hhx
            simp only [Equiv.Perm.mul_apply, hu] at this
            exact this.symm
          have hha : h a = a ∨ h a = b := by
            have := hmaps a (hF ▸ by simp); rw [hF] at this; simpa using this
          have hhb : h b = a ∨ h b = b := by
            have := hmaps b (hF ▸ by simp); rw [hF] at this; simpa using this
          have hconj : h * Equiv.swap a b * h⁻¹ = Equiv.swap (h a) (h b) := by
            apply Equiv.Perm.ext
            intro u
            simp only [Equiv.Perm.mul_apply]
            by_cases h1 : u = h a
            · subst h1
              have hia : h⁻¹ (h a) = a := by
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
              rw [hia, Equiv.swap_apply_left, Equiv.swap_apply_left]
            · by_cases h2 : u = h b
              · subst h2
                have hib : h⁻¹ (h b) = b := by
                  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
                rw [hib, Equiv.swap_apply_right, Equiv.swap_apply_right]
              · have h1' : h⁻¹ u ≠ a := fun e => h1 (by
                  rw [← e, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
                have h2' : h⁻¹ u ≠ b := fun e => h2 (by
                  rw [← e, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
                rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2,
                  ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have hsw : Equiv.swap (h a) (h b) = Equiv.swap a b := by
            rcases hha with ha1 | ha2 <;> rcases hhb with hb1 | hb2
            · exact absurd (h.injective (ha1.trans hb1.symm)) hab
            · rw [ha1, hb2]
            · rw [ha2, hb1, Equiv.swap_comm]
            · exact absurd (h.injective (ha2.trans hb2.symm)) hab
          have : h * g * h⁻¹ = g := hconj.trans hsw
          calc h * g = (h * g * h⁻¹) * h := by group
            _ = g * h := by rw [this]
        refine ⟨(hcomm_gen x rfl).symm, hcomm_gen⟩
      rw [heq, Subgroup.mem_zpowers_iff] at hg_mem
      obtain ⟨k, hk⟩ := hg_mem
      have h1 := congrArg (· a) hk
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha_fix k] at h1
      simp only [g, Equiv.swap_apply_left] at h1
      exact hab h1
    · -- Pairwise coprime cycle lengths
      intro L₁ hL₁ L₂ hL₂ hne
      have hL₁' : L₁ ∈ x.cycleType := Multiset.mem_toFinset.mp hL₁
      have hL₂' : L₂ ∈ x.cycleType := Multiset.mem_toFinset.mp hL₂
      obtain ⟨a₁, ha₁, hlen₁⟩ := exists_mem_support_orbitLen_eq hL₁'
      obtain ⟨a₂, ha₂, hlen₂⟩ := exists_mem_support_orbitLen_eq hL₂'
      by_contra hncop
      have hgd : 2 ≤ Nat.gcd L₁ L₂ := by
        have hpos : 0 < Nat.gcd L₁ L₂ :=
          Nat.gcd_pos_of_pos_left L₂ (hlen₁ ▸ orbitLen_pos x a₁)
        have hne1 : Nat.gcd L₁ L₂ ≠ 1 := hncop
        omega
      let g : Equiv.Perm (Fin n) :=
        { toFun := fun u => if orbitLen x u = L₁ then x u else u
          invFun := fun u => if orbitLen x u = L₁ then x⁻¹ u else u
          left_inv := fun u => by
            by_cases hu : orbitLen x u = L₁
            · have hxu : orbitLen x (x u) = L₁ := by
                rw [orbitLen_apply_of_commute rfl u, hu]
              simp [hu, hxu]
            · simp [hu]
          right_inv := fun u => by
            by_cases hu : orbitLen x u = L₁
            · have hxu : orbitLen x (x⁻¹ u) = L₁ := by
                have hinv : x⁻¹ * x = x * x⁻¹ := by simp
                rw [orbitLen_apply_of_commute hinv u, hu]
              simp only [hu, ↓reduceIte]
              change (if orbitLen x (x⁻¹ u) = L₁ then x (x⁻¹ u) else x⁻¹ u) = u
              rw [if_pos hxu, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            · simp [hu] }
      have hg_mem : g ∈ centralizerCenter x := by
        rw [mem_centralizerCenter_iff]
        have hcomm_gen : ∀ h : Equiv.Perm (Fin n), h * x = x * h → h * g = g * h := by
          intro h hhx
          apply Equiv.Perm.ext
          intro u
          simp only [Equiv.Perm.mul_apply, g, Equiv.coe_fn_mk]
          rw [orbitLen_apply_of_commute hhx u]
          split_ifs with hu
          · have := congrArg (· u) hhx
            simpa [Equiv.Perm.mul_apply] using this
          · rfl
        refine ⟨(hcomm_gen x rfl).symm, hcomm_gen⟩
      rw [heq, Subgroup.mem_zpowers_iff] at hg_mem
      obtain ⟨k, hk⟩ := hg_mem
      have hk1 : (x ^ k) a₁ = x a₁ := by
        have := congrArg (· a₁) hk
        simpa [g, hlen₁] using this
      have hk2 : (x ^ k) a₂ = a₂ := by
        have := congrArg (· a₂) hk
        simpa [g, hlen₂, hne.symm] using this
      have hd1 : (L₁ : ℤ) ∣ (k - 1) := by
        rw [← hlen₁, ← zpow_apply_eq_self_iff_orbitLen_dvd]
        have : (x ^ (k - 1)) a₁ = x⁻¹ ((x ^ k) a₁) := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rw [this, hk1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      have hd2 : (L₂ : ℤ) ∣ k := by
        rw [← hlen₂, ← zpow_apply_eq_self_iff_orbitLen_dvd]
        exact hk2
      have hdg1 : (Nat.gcd L₁ L₂ : ℤ) ∣ (k - 1) :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left L₁ L₂)) hd1
      have hdg2 : (Nat.gcd L₁ L₂ : ℤ) ∣ k :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right L₁ L₂)) hd2
      have hdg_one : (Nat.gcd L₁ L₂ : ℤ) ∣ 1 := by
        have := dvd_sub hdg2 hdg1
        simpa using this
      have := Int.le_of_dvd zero_lt_one hdg_one
      omega
  · rintro ⟨hf, hcop⟩
    rw [centralizerCenter_eq_zpowers_iff]
    intro g hg
    have hgx : g * x = x * g := (mem_centralizerCenter_iff.mp hg).1
    have hcent : ∀ h : Equiv.Perm (Fin n), h * x = x * h → h * g = g * h :=
      (mem_centralizerCenter_iff.mp hg).2
    -- Every a ∈ support stays in its cycle
    have hsame : ∀ a ∈ x.support, x.SameCycle a (g a) := fun a ha =>
      sameCycle_of_commute_cycleOf ha (hcent (x.cycleOf a) (commute_cycleOf x a))
    -- For each L ∈ x.cycleType.toFinset, choose an exponent r L : ℕ
    have hexp : ∀ L ∈ x.cycleType.toFinset, ∃ r : ℕ, ∀ a ∈ x.support, orbitLen x a = L →
        g a = (x ^ r) a := by
      intro L hL
      obtain ⟨a₀, ha₀, hlen₀⟩ := exists_mem_support_orbitLen_eq (Multiset.mem_toFinset.mp hL)
      obtain ⟨k₀, hk₀⟩ := hsame a₀ ha₀
      let r : ℕ := (k₀ % (orbitLen x a₀ : ℤ)).toNat
      have hga₀ : g a₀ = (x ^ r) a₀ := by
        rw [← hk₀, zpow_apply_eq_pow_mod]
      refine ⟨r, fun a ha hlen => ?_⟩
      by_cases hs : x.SameCycle a₀ a
      · exact zpow_agree_on_sameCycle hgx (show g a₀ = (x ^ (r : ℤ)) a₀ from by simpa using hga₀) hs
      · have hle : orbitLen x a₀ = orbitLen x a := hlen₀.trans hlen.symm
        let τ := swapCycles x a₀ a
        have hτx : τ * x = x * τ := swapCycles_commute hs hle
        have hτg := congrArg (· a₀) (hcent τ hτx)
        simp only [Equiv.Perm.mul_apply] at hτg
        rw [swapCycles_apply_a hs hle] at hτg
        rw [← hτg, hga₀, swapCycles_apply_pow_a hs hle r]
    choose r hr using fun L : ℕ =>
      show ∃ r : ℕ, L ∈ x.cycleType.toFinset → ∀ a ∈ x.support, orbitLen x a = L →
          g a = (x ^ r) a from
        if hL : L ∈ x.cycleType.toFinset then
          let ⟨r, hr⟩ := hexp L hL
          ⟨r, fun _ => hr⟩
        else ⟨0, fun h => absurd h hL⟩
    obtain ⟨K, hK⟩ := exists_modEq_finset x.cycleType.toFinset r hcop
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(K : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Equiv.Perm.ext
    intro a
    by_cases ha : a ∈ x.support
    · have hL : orbitLen x a ∈ x.cycleType.toFinset :=
        Multiset.mem_toFinset.mpr (orbitLen_mem_cycleType_of_mem_support ha)
      rw [hr (orbitLen x a) hL a ha rfl]
      exact pow_apply_eq_pow_apply_of_modEq x a (hK (orbitLen x a) hL)
    · have hfix : x a = a := not_not.mp (Equiv.Perm.mem_support.not.mp ha)
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix K,
        perm_centralizerCenter_fixes_fixedPoints hg hf hfix]

/-! ### Part 5: Alternating Group Prime-Order Lemmas -/

private lemma alt_orbitLen_eq_p {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hord : orderOf x = p) {a : Fin n} (ha : a ∈ x.support) :
    orbitLen x a = p := by
  have hxp : x ^ p = 1 := hord ▸ pow_orderOf_eq_one x
  have hdvd : orbitLen x a ∣ p := by
    rw [← pow_apply_eq_self_iff_orbitLen_dvd, hxp, Equiv.Perm.one_apply]
  have h2 : 2 ≤ orbitLen x a := two_le_orbitLen_of_mem_support ha
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hEq
  · omega
  · exact hEq

private lemma alt_cycleType_eq_replicate {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hord : orderOf x = p) :
    x.cycleType = Multiset.replicate x.cycleType.card p := by
  rw [Multiset.eq_replicate]
  refine ⟨rfl, fun L hL => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_mem_support_orbitLen_eq hL
  exact alt_orbitLen_eq_p hp hord ha

private lemma alt_card_cycleFactorsFinset {n : ℕ} (x : Equiv.Perm (Fin n)) :
    x.cycleFactorsFinset.card = x.cycleType.card := by
  rw [Equiv.Perm.cycleType_def, Multiset.card_map, Finset.card_def]

private lemma alt_m_pos {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hord : orderOf x = p) :
    0 < x.cycleType.card := by
  by_contra h0
  push Not at h0
  have hc0 : x.cycleType.card = 0 := Nat.eq_zero_of_le_zero h0
  have hct0 : x.cycleType = 0 := Multiset.card_eq_zero.mp hc0
  have hsupp0 : x.support.card = 0 := by rw [← Equiv.Perm.sum_cycleType, hct0]; simp
  have hx1 : x = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hsupp0)
  rw [hx1, orderOf_one] at hord
  exact hp.ne_one hord.symm

private lemma alt_m_even_of_p_eq_two {n : ℕ} {x : alternatingGroup (Fin n)}
    (hord : orderOf x.val = 2) :
    Even x.val.cycleType.card := by
  have hsign : Equiv.Perm.sign x.val = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
  rw [Equiv.Perm.sign_of_cycleType] at hsign
  have hrep := alt_cycleType_eq_replicate Nat.prime_two hord
  have hsum : x.val.cycleType.sum = x.val.cycleType.card * 2 := by
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul]
  rw [hsum] at hsign
  have hpow : (-1 : ℤˣ) ^ (x.val.cycleType.card * 2 + x.val.cycleType.card) =
      (-1 : ℤˣ) ^ x.val.cycleType.card := by
    rw [pow_add, mul_comm, pow_mul]
    simp
  rw [hpow] at hsign
  rcases Nat.even_or_odd x.val.cycleType.card with h | h
  · exact h
  · rw [h.neg_one_pow] at hsign
    exact absurd hsign (by decide)

private lemma alt_cycleOf_sign {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hord : orderOf x = p) {a : Fin n} (ha : a ∈ x.support) :
    Equiv.Perm.sign (x.cycleOf a) = -((-1 : ℤˣ) ^ p) := by
  have hcyc := Equiv.Perm.isCycle_cycleOf x (Equiv.Perm.mem_support.mp ha)
  rw [hcyc.sign, ← orbitLen_of_mem_support ha, alt_orbitLen_eq_p hp hord ha]

private lemma alt_cycleOf_sign_odd {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf x = p) {a : Fin n} (ha : a ∈ x.support) :
    Equiv.Perm.sign (x.cycleOf a) = 1 := by
  rw [alt_cycleOf_sign hp hord ha, (hp.odd_of_ne_two hp2).neg_one_pow]
  rfl

private lemma alt_cycleOf_sign_two {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hord : orderOf x = 2) {a : Fin n} (ha : a ∈ x.support) :
    Equiv.Perm.sign (x.cycleOf a) = -1 := by
  rw [alt_cycleOf_sign Nat.prime_two hord ha]
  rfl

private lemma alt_swapCycles_sign_odd {n p : ℕ} {x : Equiv.Perm (Fin n)}
    (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf x = p) {a b : Fin n}
    (ha : a ∈ x.support) (hnot : ¬ x.SameCycle a b) :
    Equiv.Perm.sign (swapCycles x a b) = -1 := by
  rw [swapCycles_sign hnot, alt_orbitLen_eq_p hp hord ha, (hp.odd_of_ne_two hp2).neg_one_pow]

private lemma alt_swapCycles_sign_two {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hord : orderOf x = 2) {a b : Fin n} (ha : a ∈ x.support) (hnot : ¬ x.SameCycle a b) :
    Equiv.Perm.sign (swapCycles x a b) = 1 := by
  rw [swapCycles_sign hnot, alt_orbitLen_eq_p Nat.prime_two hord ha]
  rfl

private lemma mem_centralizerCenter_alt_iff {n : ℕ} {x g : alternatingGroup (Fin n)} :
    g ∈ centralizerCenter x ↔
      g.val * x.val = x.val * g.val ∧
      ∀ h : Equiv.Perm (Fin n), Equiv.Perm.sign h = 1 → h * x.val = x.val * h →
        h * g.val = g.val * h := by
  rw [mem_centralizerCenter_iff]
  constructor
  · rintro ⟨hgx, hcent⟩
    refine ⟨congrArg Subtype.val hgx, fun h hs hhx => ?_⟩
    have hmem : h ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.mpr hs
    exact congrArg Subtype.val (hcent ⟨h, hmem⟩ (Subtype.ext hhx))
  · rintro ⟨hgx, hcent⟩
    refine ⟨Subtype.ext hgx, fun h hhx => ?_⟩
    exact Subtype.ext (hcent h.val (Equiv.Perm.mem_alternatingGroup.mp h.2) (congrArg Subtype.val hhx))

private lemma mem_zpowers_alt_iff {n : ℕ} {x g : alternatingGroup (Fin n)} :
    g ∈ Subgroup.zpowers x ↔ ∃ k : ℤ, x.val ^ k = g.val := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩

private lemma cycleOf_eq_iff_sameCycle {n : ℕ} {x : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ x.support) (_hb : b ∈ x.support) :
    x.cycleOf a = x.cycleOf b ↔ x.SameCycle a b := by
  constructor
  · intro heq
    have ha' : a ∈ (x.cycleOf a).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x a, ha⟩
    rw [heq, Equiv.Perm.mem_support_cycleOf_iff] at ha'
    exact ha'.1.symm
  · exact Equiv.Perm.SameCycle.cycleOf_eq

private lemma exists_other_cycle_of_two_le_m {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hm : 2 ≤ x.cycleType.card) {a : Fin n} (_ha : a ∈ x.support) :
    ∃ b ∈ x.support, ¬ x.SameCycle a b := by
  have hcard : 2 ≤ x.cycleFactorsFinset.card := by rwa [alt_card_cycleFactorsFinset]
  have hlt : ({x.cycleOf a} : Finset (Equiv.Perm (Fin n))).card < x.cycleFactorsFinset.card := by
    simpa using Nat.lt_of_lt_of_le (by decide : 1 < 2) hcard
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
  obtain ⟨b, hb⟩ := hcyc.nonempty_support
  have hbx : b ∈ x.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc_mem hb
  have hceq : x.cycleOf b = c := by
    have hmem : x.cycleOf b ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hbx
    by_contra hne
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hmem hc_mem hne
    have hb1 : b ∈ (x.cycleOf b).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x b, hbx⟩
    exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) hb1 hb
  refine ⟨b, hbx, fun hs => hc_not ?_⟩
  rw [Finset.mem_singleton, ← hceq, hs.cycleOf_eq]

private lemma exists_third_cycle_of_three_le_m {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hm : 3 ≤ x.cycleType.card) {a b : Fin n} (_ha : a ∈ x.support) (_hb : b ∈ x.support) :
    ∃ d ∈ x.support, ¬ x.SameCycle a d ∧ ¬ x.SameCycle b d := by
  have hcard : 3 ≤ x.cycleFactorsFinset.card := by rwa [alt_card_cycleFactorsFinset]
  have hle : ({x.cycleOf a, x.cycleOf b} : Finset (Equiv.Perm (Fin n))).card ≤ 2 :=
    Finset.card_le_two
  have hlt : ({x.cycleOf a, x.cycleOf b} : Finset (Equiv.Perm (Fin n))).card <
      x.cycleFactorsFinset.card := lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (by decide : 2 < 3) hcard)
  obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
  obtain ⟨d, hd⟩ := hcyc.nonempty_support
  have hdx : d ∈ x.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc_mem hd
  have hceq : x.cycleOf d = c := by
    have hmem : x.cycleOf d ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hdx
    by_contra hne
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hmem hc_mem hne
    have hd1 : d ∈ (x.cycleOf d).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x d, hdx⟩
    exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) hd1 hd
  refine ⟨d, hdx, fun hs => hc_not ?_, fun hs => hc_not ?_⟩
  · simp [← hceq, hs.cycleOf_eq]
  · simp [← hceq, hs.cycleOf_eq]

private lemma sameCycle_all_of_m_eq_one {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hm : x.cycleType.card = 1) {a b : Fin n} (ha : a ∈ x.support) (hb : b ∈ x.support) :
    x.SameCycle a b := by
  have hcard : x.cycleFactorsFinset.card = 1 := by rw [alt_card_cycleFactorsFinset, hm]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have ha' : x.cycleOf a = c := by
    have := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
    rw [hc, Finset.mem_singleton] at this; exact this
  have hb' : x.cycleOf b = c := by
    have := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hb
    rw [hc, Finset.mem_singleton] at this; exact this
  exact (cycleOf_eq_iff_sameCycle ha hb).mp (ha'.trans hb'.symm)

private lemma exists_two_cycles_of_m_eq_two {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hm : x.cycleType.card = 2) :
    ∃ a ∈ x.support, ∃ b ∈ x.support, ¬ x.SameCycle a b ∧
      ∀ u ∈ x.support, x.SameCycle a u ∨ x.SameCycle b u := by
  have hcard : x.cycleFactorsFinset.card = 2 := by rw [alt_card_cycleFactorsFinset, hm]
  obtain ⟨c₁, c₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hc₁ : c₁ ∈ x.cycleFactorsFinset := hset ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂ : c₂ ∈ x.cycleFactorsFinset := hset ▸ by simp
  obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.nonempty_support
  obtain ⟨b, hb⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂).1.nonempty_support
  have hax : a ∈ x.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc₁ ha
  have hbx : b ∈ x.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc₂ hb
  have hc₁_eq : x.cycleOf a = c₁ := by
    have hmem : x.cycleOf a ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hax
    by_contra hneq
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hmem hc₁ hneq
    have ha1 : a ∈ (x.cycleOf a).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x a, hax⟩
    exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) ha1 ha
  have hc₂_eq : x.cycleOf b = c₂ := by
    have hmem : x.cycleOf b ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hbx
    by_contra hneq
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x hmem hc₂ hneq
    have hb1 : b ∈ (x.cycleOf b).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl x b, hbx⟩
    exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj) hb1 hb
  refine ⟨a, hax, b, hbx, ?_, ?_⟩
  · intro hs
    exact hne (hc₁_eq.symm.trans (hs.cycleOf_eq.trans hc₂_eq))
  · intro u hu
    have hmem : x.cycleOf u ∈ x.cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu
    rw [hset] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · left; exact (cycleOf_eq_iff_sameCycle hax hu).mp (hc₁_eq.trans h1.symm)
    · right; exact (cycleOf_eq_iff_sameCycle hbx hu).mp (hc₂_eq.trans (Finset.mem_singleton.mp h2).symm)

private lemma decomp_two_cycles_preserving {n : ℕ} {x h : Equiv.Perm (Fin n)} {a b : Fin n}
    (hnot : ¬ x.SameCycle a b)
    (hcover : ∀ u ∈ x.support, x.SameCycle a u ∨ x.SameCycle b u)
    (hhx : h * x = x * h) (hfix : ∀ u, x u = u → h u = u)
    (hsa : x.SameCycle a (h a)) (hsb : x.SameCycle b (h b)) :
    ∃ r s : ℤ, h = (x.cycleOf a) ^ r * (x.cycleOf b) ^ s := by
  obtain ⟨r, hr⟩ := hsa
  obtain ⟨s, hs⟩ := hsb
  refine ⟨r, s, ?_⟩
  apply Equiv.Perm.ext
  intro u
  rw [Equiv.Perm.mul_apply]
  by_cases hu : u ∈ x.support
  · rcases hcover u hu with hau | hbu
    · have hnbu : ¬ x.SameCycle b u := fun h => hnot (hau.trans h.symm)
      rw [cycleOf_zpow_apply_of_not_sameCycle x hnbu s,
        cycleOf_zpow_apply_of_sameCycle x hau r]
      exact zpow_agree_on_sameCycle hhx hr.symm hau
    · have hnau : ¬ x.SameCycle a u := fun h => hnot (h.trans hbu.symm)
      have hnb_img : ¬ x.SameCycle a (((x.cycleOf b) ^ s) u) := by
        rw [cycleOf_zpow_apply_of_sameCycle x hbu s]
        intro h
        exact hnot (h.trans ((Equiv.Perm.sameCycle_zpow_left.mpr (Equiv.Perm.SameCycle.refl x u)).trans hbu.symm))
      rw [cycleOf_zpow_apply_of_not_sameCycle x hnb_img r,
        cycleOf_zpow_apply_of_sameCycle x hbu s]
      exact zpow_agree_on_sameCycle hhx hs.symm hbu
  · have hxu : x u = u := not_not.mp (Equiv.Perm.mem_support.not.mp hu)
    have hfix_c : ∀ c : Fin n, (x.cycleOf c) u = u := fun c => by
      rw [Equiv.Perm.cycleOf_apply]; split_ifs <;> [exact hxu; rfl]
    rw [hfix u hxu, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hfix_c b) s,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hfix_c a) r]

private lemma swap_commute_of_fixed {n : ℕ} {x : Equiv.Perm (Fin n)} {u v : Fin n}
    (hu : x u = u) (hv : x v = v) :
    Equiv.swap u v * x = x * Equiv.swap u v := by
  ext w
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : w = u
  · subst h1; rw [hu, Equiv.swap_apply_left, hv]
  · by_cases h2 : w = v
    · subst h2; rw [hv, Equiv.swap_apply_right, hu]
    · have h1' : x w ≠ u := fun e => h1 (x.injective (e.trans hu.symm))
      have h2' : x w ≠ v := fun e => h2 (x.injective (e.trans hv.symm))
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma alt_three_element_even_commute {n : ℕ} {u₁ u₂ u₃ : Fin n}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    {h : Equiv.Perm (Fin n)} (hs : Equiv.Perm.sign h = 1)
    (hsupp : ∀ w, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ → h w = w) :
    h * (Equiv.swap u₁ u₂ * Equiv.swap u₂ u₃) = (Equiv.swap u₁ u₂ * Equiv.swap u₂ u₃) * h := by
  let g : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂ * Equiv.swap u₂ u₃
  have hmaps : ∀ w, (w = u₁ ∨ w = u₂ ∨ w = u₃) → (h w = u₁ ∨ h w = u₂ ∨ h w = u₃) := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hfix : h (h w) = h w := hsupp (h w) hnot.1 hnot.2.1 hnot.2.2
    have hww : h w = w := h.injective hfix
    rw [hww] at hnot
    rcases hw with rfl | rfl | rfl
    · exact hnot.1 rfl
    · exact hnot.2.1 rfl
    · exact hnot.2.2 rfl
  have h1 := hmaps u₁ (Or.inl rfl)
  have h2 := hmaps u₂ (Or.inr (Or.inl rfl))
  have h3 := hmaps u₃ (Or.inr (Or.inr rfl))
  -- Case split on the 6 permutations of {u₁, u₂, u₃}
  have heq_swap_contra : ∀ a b : Fin n, a ≠ b → h = Equiv.swap a b → False := by
    intro a b hab heq
    rw [heq, Equiv.Perm.sign_swap hab] at hs
    exact absurd hs (by decide)
  rcases h1 with hu1 | hu1 | hu1
  · rcases h2 with hu2 | hu2 | hu2
    · exact absurd (h.injective (hu1.trans hu2.symm)) h12
    · have hu3 : h u₃ = u₃ := by
        rcases h3 with e | e | e
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
        · exact e
      have h_id : h = 1 := by
        ext w
        by_cases c1 : w = u₁
        · simp [c1, hu1]
        · by_cases c2 : w = u₂
          · simp [c2, hu2]
          · by_cases c3 : w = u₃
            · simp [c3, hu3]
            · simp [hsupp w c1 c2 c3]
      simp [h_id]
    · have hu3 : h u₃ = u₂ := by
        rcases h3 with e | e | e
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
        · exact e
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
      exfalso
      apply heq_swap_contra u₂ u₃ h23
      ext w
      by_cases c1 : w = u₁
      · rw [c1, hu1, Equiv.swap_apply_of_ne_of_ne h12 h13]
      · by_cases c2 : w = u₂
        · rw [c2, hu2, Equiv.swap_apply_left]
        · by_cases c3 : w = u₃
          · rw [c3, hu3, Equiv.swap_apply_right]
          · rw [hsupp w c1 c2 c3, Equiv.swap_apply_of_ne_of_ne c2 c3]
  · rcases h2 with hu2 | hu2 | hu2
    · have hu3 : h u₃ = u₃ := by
        rcases h3 with e | e | e
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
        · exact e
      exfalso
      apply heq_swap_contra u₁ u₂ h12
      ext w
      by_cases c1 : w = u₁
      · rw [c1, hu1, Equiv.swap_apply_left]
      · by_cases c2 : w = u₂
        · rw [c2, hu2, Equiv.swap_apply_right]
        · by_cases c3 : w = u₃
          · rw [c3, hu3, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
          · rw [hsupp w c1 c2 c3, Equiv.swap_apply_of_ne_of_ne c1 c2]
    · exact absurd (h.injective (hu1.trans hu2.symm)) h12
    · have hu3 : h u₃ = u₁ := by
        rcases h3 with e | e | e
        · exact e
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
      have hg_eq : h = g := by
        ext w
        simp only [g, Equiv.Perm.mul_apply]
        by_cases c1 : w = u₁
        · rw [c1, hu1, Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left]
        · by_cases c2 : w = u₂
          · rw [c2, hu2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]
          · by_cases c3 : w = u₃
            · rw [c3, hu3, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [hsupp w c1 c2 c3, Equiv.swap_apply_of_ne_of_ne c2 c3,
                Equiv.swap_apply_of_ne_of_ne c1 c2]
      rw [hg_eq]
  · rcases h2 with hu2 | hu2 | hu2
    · have hu3 : h u₃ = u₂ := by
        rcases h3 with e | e | e
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
        · exact e
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
      have hg_eq : h = g⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        apply Equiv.Perm.ext
        intro w
        simp only [g, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases c1 : w = u₁
        · rw [c1, Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left, hu2]
        · by_cases c2 : w = u₂
          · rw [c2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, hu3]
          · by_cases c3 : w = u₃
            · rw [c3, Equiv.swap_apply_right, Equiv.swap_apply_right, hu1]
            · rw [Equiv.swap_apply_of_ne_of_ne c2 c3, Equiv.swap_apply_of_ne_of_ne c1 c2,
                hsupp w c1 c2 c3]
      rw [hg_eq]
      change g⁻¹ * g = g * g⁻¹
      group
    · have hu3 : h u₃ = u₁ := by
        rcases h3 with e | e | e
        · exact e
        · exact absurd (h.injective (e.trans hu2.symm)) h23.symm
        · exact absurd (h.injective (e.trans hu1.symm)) h13.symm
      exfalso
      apply heq_swap_contra u₁ u₃ h13
      ext w
      by_cases c1 : w = u₁
      · rw [c1, hu1, Equiv.swap_apply_left]
      · by_cases c2 : w = u₂
        · rw [c2, hu2, Equiv.swap_apply_of_ne_of_ne h12.symm h23]
        · by_cases c3 : w = u₃
          · rw [c3, hu3, Equiv.swap_apply_right]
          · rw [hsupp w c1 c2 c3, Equiv.swap_apply_of_ne_of_ne c1 c3]
    · exact absurd (h.injective (hu1.trans hu2.symm)) h12

private lemma alt_centralizerCenter_iff {n p : ℕ} (x : alternatingGroup (Fin n))
    (hp : p.Prime) (hord : orderOf x = p) :
    let m := x.val.cycleType.card
    let f := fixedCount x.val
    centralizerCenter x = Subgroup.zpowers x ↔
      ¬ (m = 2 ∧ f ≤ 1) ∧ ¬ (p ≠ 2 ∧ m = 1 ∧ f = 3) := by
  classical
  have hord' : orderOf x.val = p := by simpa [Subgroup.orderOf_coe] using hord
  have hm_pos : 0 < x.val.cycleType.card := alt_m_pos hp hord'
  have hsupp_ne : x.val.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : x.val.cycleType.sum = 0 := by rw [Equiv.Perm.sum_cycleType, hemp]; rfl
    rw [alt_cycleType_eq_replicate hp hord', Multiset.sum_replicate, smul_eq_mul] at this
    rcases mul_eq_zero.mp this with hm0 | hp0
    · omega
    · exact hp.ne_zero hp0
  dsimp only
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · -- Exception 1: ¬ (m = 2 ∧ f ≤ 1)
      rintro ⟨hm2, hf1⟩
      obtain ⟨a, ha, b, hb, hnot, hcover⟩ := exists_two_cycles_of_m_eq_two hm2
      have hfix_all : ∀ h : Equiv.Perm (Fin n), h * x.val = x.val * h →
          ∀ u, x.val u = u → h u = u := by
        intro h hhx u hu
        have hhu : x.val (h u) = h u := by
          have := congrArg (· u) hhx
          simp only [Equiv.Perm.mul_apply, hu] at this
          exact this.symm
        have hcard : (fixedFinset x.val).card ≤ 1 := by rwa [card_fixedFinset]
        exact Finset.card_le_one.mp hcard (h u) (mem_fixedFinset_iff.mpr hhu) u (mem_fixedFinset_iff.mpr hu)
      have hlen_ab : orbitLen x.val a = orbitLen x.val b := by
        rw [alt_orbitLen_eq_p hp hord' ha, alt_orbitLen_eq_p hp hord' hb]
      by_cases hp2 : p = 2
      · -- Subcase p = 2, m = 2, f ≤ 1: g = swapCycles x.val a b
        subst hp2
        let τ := swapCycles x.val a b
        have hτ_sign : Equiv.Perm.sign τ = 1 := alt_swapCycles_sign_two hord' ha hnot
        have hτx : τ * x.val = x.val * τ := swapCycles_commute hnot hlen_ab
        have hτ2 : τ * τ = 1 := swapCycles_mul_self hnot hlen_ab
        let g : alternatingGroup (Fin n) := ⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hτ_sign⟩
        -- Helper: any even h ∈ C(x) preserving O_a, O_b is 1 or x.val
        have hpres_eq : ∀ h : Equiv.Perm (Fin n), Equiv.Perm.sign h = 1 →
            h * x.val = x.val * h → x.val.SameCycle a (h a) → x.val.SameCycle b (h b) →
            h = 1 ∨ h = x.val := by
          intro h hs hhx hsa hsb
          obtain ⟨r, s, rfl⟩ := decomp_two_cycles_preserving hnot hcover hhx (hfix_all h hhx) hsa hsb
          have hca2 : (x.val.cycleOf a) ^ 2 = 1 := by
            rw [← alt_orbitLen_eq_p Nat.prime_two hord' ha, orbitLen]
            exact pow_orderOf_eq_one _
          have hcb2 : (x.val.cycleOf b) ^ 2 = 1 := by
            rw [← alt_orbitLen_eq_p Nat.prime_two hord' hb, orbitLen]
            exact pow_orderOf_eq_one _
          have hpow_cases : ∀ (c : Equiv.Perm (Fin n)), c ^ 2 = 1 → ∀ k : ℤ,
              c ^ k = 1 ∨ c ^ k = c := by
            intro c hc2 k
            have hmod : c ^ k = c ^ (k % 2) := by
              have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
              conv_lhs => rw [hdiv, zpow_add, zpow_mul, show c ^ (2 : ℤ) = 1 from by simpa using hc2,
                one_zpow, one_mul]
            rw [hmod]
            have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
            have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
            have : k % 2 = 0 ∨ k % 2 = 1 := by omega
            rcases this with e | e <;> simp [e]
          have hca_s : Equiv.Perm.sign (x.val.cycleOf a) = -1 := alt_cycleOf_sign_two hord' ha
          have hcb_s : Equiv.Perm.sign (x.val.cycleOf b) = -1 := alt_cycleOf_sign_two hord' hb
          have hprod_x : x.val.cycleOf a * x.val.cycleOf b = x.val := by
            ext u
            rw [Equiv.Perm.mul_apply]
            by_cases hu : u ∈ x.val.support
            · rcases hcover u hu with hau | hbu
              · have hnbu : ¬ x.val.SameCycle b u := fun e => hnot (hau.trans e.symm)
                rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hnbu, Equiv.Perm.cycleOf_apply, if_pos hau]
              · have hna_img : ¬ x.val.SameCycle a ((x.val.cycleOf b) u) := by
                  rw [Equiv.Perm.cycleOf_apply, if_pos hbu, Equiv.Perm.sameCycle_apply_right]
                  exact fun e => hnot (e.trans hbu.symm)
                rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle hna_img, Equiv.Perm.cycleOf_apply, if_pos hbu]
            · have hxu : x.val u = u := not_not.mp (Equiv.Perm.mem_support.not.mp hu)
              have hfc : ∀ c, (x.val.cycleOf c) u = u := fun c => by
                rw [Equiv.Perm.cycleOf_apply]; split_ifs <;> [exact hxu; rfl]
              rw [hfc b, hfc a, hxu]
          rcases hpow_cases _ hca2 r with hr1 | hr2 <;> rcases hpow_cases _ hcb2 s with hs1 | hs2
          · left; rw [hr1, hs1, mul_one]
          · exfalso; rw [hr1, hs2, one_mul, hcb_s] at hs; exact absurd hs (by decide)
          · exfalso; rw [hr2, hs1, mul_one, hca_s] at hs; exact absurd hs (by decide)
          · right; rw [hr2, hs2, hprod_x]
        have hg_mem : g ∈ centralizerCenter x := by
          rw [mem_centralizerCenter_alt_iff]
          refine ⟨hτx, fun h hs hhx => ?_⟩
          have hha_supp : h a ∈ x.val.support := (apply_mem_support_of_commute hhx).mpr ha
          have hhb_supp : h b ∈ x.val.support := (apply_mem_support_of_commute hhx).mpr hb
          rcases hcover (h a) hha_supp with hsa | hsb
          · have hsb' : x.val.SameCycle b (h b) := by
              rcases hcover (h b) hhb_supp with hba | hbb
              · exfalso
                have := sameCycle_apply_of_commute (show h⁻¹ * x.val = x.val * h⁻¹ by
                  calc h⁻¹ * x.val = h⁻¹ * (x.val * h) * h⁻¹ := by group
                    _ = h⁻¹ * (h * x.val) * h⁻¹ := by rw [← hhx]
                    _ = x.val * h⁻¹ := by group) (hsa.symm.trans hba)
                simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
                exact hnot this
              · exact hbb
            rcases hpres_eq h hs hhx hsa hsb' with rfl | rfl
            · simp
            · exact hτx.symm
          · have hsa' : x.val.SameCycle a (h b) := by
              rcases hcover (h b) hhb_supp with hba | hbb
              · exact hba
              · exfalso
                have := sameCycle_apply_of_commute (show h⁻¹ * x.val = x.val * h⁻¹ by
                  calc h⁻¹ * x.val = h⁻¹ * (x.val * h) * h⁻¹ := by group
                    _ = h⁻¹ * (h * x.val) * h⁻¹ := by rw [← hhx]
                    _ = x.val * h⁻¹ := by group) (hsb.symm.trans hbb)
                simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
                exact hnot this
            have hτh_comm : (τ * h) * x.val = x.val * (τ * h) := by
              rw [mul_assoc, hhx, ← mul_assoc, hτx, mul_assoc]
            have hτh_sign : Equiv.Perm.sign (τ * h) = 1 := by rw [map_mul, hτ_sign, hs, mul_one]
            have hτh_a : x.val.SameCycle a ((τ * h) a) := by
              rw [Equiv.Perm.mul_apply]
              obtain ⟨k, _, _, hk⟩ := hsb.exists_pow_eq
              rw [← hk, swapCycles_apply_pow_b hnot hlen_ab k]
              exact (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x.val a)).symm
            have hτh_b : x.val.SameCycle b ((τ * h) b) := by
              rw [Equiv.Perm.mul_apply]
              obtain ⟨k, _, _, hk⟩ := hsa'.exists_pow_eq
              rw [← hk, swapCycles_apply_pow_a hnot hlen_ab k]
              exact (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x.val b)).symm
            rcases hpres_eq (τ * h) hτh_sign hτh_comm hτh_a hτh_b with h1 | h2
            · have hh_eq : h = τ := by
                calc h = (τ * τ) * h := by rw [hτ2, one_mul]
                  _ = τ * (τ * h) := by rw [mul_assoc]
                  _ = τ := by rw [h1, mul_one]
              rw [hh_eq]
            · have hh_eq : h = τ * x.val := by
                calc h = (τ * τ) * h := by rw [hτ2, one_mul]
                  _ = τ * (τ * h) := by rw [mul_assoc]
                  _ = τ * x.val := by rw [h2]
              rw [hh_eq, mul_assoc, ← hτx, ← mul_assoc]
        rw [heq, mem_zpowers_alt_iff] at hg_mem
        obtain ⟨k, hk⟩ := hg_mem
        have h1 : (x.val ^ k) a = b := by
          have := congrArg (· a) hk
          simpa [g, τ, swapCycles_apply_a hnot hlen_ab] using this
        exact hnot ⟨k, h1⟩
      · -- Subcase p ≠ 2, m = 2, f ≤ 1: g = x.val.cycleOf a
        let c_a := x.val.cycleOf a
        have hca_sign : Equiv.Perm.sign c_a = 1 := alt_cycleOf_sign_odd hp hp2 hord' ha
        have hcb_sign : Equiv.Perm.sign (x.val.cycleOf b) = 1 := alt_cycleOf_sign_odd hp hp2 hord' hb
        have hca_x : c_a * x.val = x.val * c_a := commute_cycleOf x.val a
        let g : alternatingGroup (Fin n) := ⟨c_a, Equiv.Perm.mem_alternatingGroup.mpr hca_sign⟩
        have hg_mem : g ∈ centralizerCenter x := by
          rw [mem_centralizerCenter_alt_iff]
          refine ⟨hca_x, fun h hs hhx => ?_⟩
          have hha_supp : h a ∈ x.val.support := (apply_mem_support_of_commute hhx).mpr ha
          have hhb_supp : h b ∈ x.val.support := (apply_mem_support_of_commute hhx).mpr hb
          rcases hcover (h a) hha_supp with hsa | hsb
          · have hsb' : x.val.SameCycle b (h b) := by
              rcases hcover (h b) hhb_supp with hba | hbb
              · exfalso
                have := sameCycle_apply_of_commute (show h⁻¹ * x.val = x.val * h⁻¹ by
                  calc h⁻¹ * x.val = h⁻¹ * (x.val * h) * h⁻¹ := by group
                    _ = h⁻¹ * (h * x.val) * h⁻¹ := by rw [← hhx]
                    _ = x.val * h⁻¹ := by group) (hsa.symm.trans hba)
                simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
                exact hnot this
              · exact hbb
            obtain ⟨r, s, rfl⟩ := decomp_two_cycles_preserving hnot hcover hhx (hfix_all h hhx) hsa hsb'
            have hdisj : (x.val.cycleOf b).Disjoint c_a := by
              have hm1 := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hb
              have hm2 := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
              exact Equiv.Perm.cycleFactorsFinset_pairwise_disjoint x.val hm1 hm2
                (fun e => hnot ((cycleOf_eq_iff_sameCycle ha hb).mp e.symm))
            have hcomm_b : Commute ((x.val.cycleOf b) ^ s) c_a := hdisj.commute.zpow_left s
            have hcomm_a : Commute (c_a ^ r) c_a := Commute.zpow_left (Commute.refl c_a) r
            exact (hcomm_a.mul_left hcomm_b).eq
          · exfalso
            have hsa' : x.val.SameCycle a (h b) := by
              rcases hcover (h b) hhb_supp with hba | hbb
              · exact hba
              · exfalso
                have := sameCycle_apply_of_commute (show h⁻¹ * x.val = x.val * h⁻¹ by
                  calc h⁻¹ * x.val = h⁻¹ * (x.val * h) * h⁻¹ := by group
                    _ = h⁻¹ * (h * x.val) * h⁻¹ := by rw [← hhx]
                    _ = x.val * h⁻¹ := by group) (hsb.symm.trans hbb)
                simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at this
                exact hnot this
            let τ := swapCycles x.val a b
            have hτ_sign : Equiv.Perm.sign τ = -1 := alt_swapCycles_sign_odd hp hp2 hord' ha hnot
            have hτx : τ * x.val = x.val * τ := swapCycles_commute hnot hlen_ab
            have hτh_comm : (τ * h) * x.val = x.val * (τ * h) := by
              rw [mul_assoc, hhx, ← mul_assoc, hτx, mul_assoc]
            have hτh_a : x.val.SameCycle a ((τ * h) a) := by
              rw [Equiv.Perm.mul_apply]
              obtain ⟨k, _, _, hk⟩ := hsb.exists_pow_eq
              rw [← hk, swapCycles_apply_pow_b hnot hlen_ab k]
              exact (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x.val a)).symm
            have hτh_b : x.val.SameCycle b ((τ * h) b) := by
              rw [Equiv.Perm.mul_apply]
              obtain ⟨k, _, _, hk⟩ := hsa'.exists_pow_eq
              rw [← hk, swapCycles_apply_pow_a hnot hlen_ab k]
              exact (Equiv.Perm.sameCycle_pow_left.mpr (Equiv.Perm.SameCycle.refl x.val b)).symm
            obtain ⟨r, s, hrs⟩ := decomp_two_cycles_preserving hnot hcover hτh_comm
              (hfix_all (τ * h) hτh_comm) hτh_a hτh_b
            have hsign1 : Equiv.Perm.sign (τ * h) = 1 := by
              rw [hrs, map_mul, map_zpow, map_zpow, hca_sign, hcb_sign, one_zpow, one_zpow, mul_one]
            rw [map_mul, hτ_sign, hs, mul_one] at hsign1
            exact absurd hsign1 (by decide)
        rw [heq, mem_zpowers_alt_iff] at hg_mem
        obtain ⟨k, hk⟩ := hg_mem
        have hkb : (x.val ^ k) b = b := by
          have := congrArg (· b) hk
          simpa [g, c_a, Equiv.Perm.cycleOf_apply_of_not_sameCycle hnot] using this
        have hdvd : (p : ℤ) ∣ k := by
          rw [← alt_orbitLen_eq_p hp hord' hb, ← zpow_apply_eq_self_iff_orbitLen_dvd]
          exact hkb
        have hka : (x.val ^ k) a = a := by
          rw [zpow_apply_eq_self_iff_orbitLen_dvd, alt_orbitLen_eq_p hp hord' ha]
          exact hdvd
        have hka2 : (x.val ^ k) a = x.val a := by
          have := congrArg (· a) hk
          simpa [g, c_a, Equiv.Perm.cycleOf_apply_self] using this
        exact Equiv.Perm.mem_support.mp ha (hka2.symm.trans hka)
    · -- Exception 2: ¬ (p ≠ 2 ∧ m = 1 ∧ f = 3)
      rintro ⟨hp2, hm1, hf3⟩
      have hcard : (fixedFinset x.val).card = 3 := by rw [card_fixedFinset, hf3]
      obtain ⟨u₁, u₂, u₃, h12, h13, h23, hF⟩ := Finset.card_eq_three.mp hcard
      have hu₁ : x.val u₁ = u₁ := mem_fixedFinset_iff.mp (hF ▸ by simp)
      have hu₂ : x.val u₂ = u₂ := mem_fixedFinset_iff.mp (hF ▸ by simp)
      have hu₃ : x.val u₃ = u₃ := mem_fixedFinset_iff.mp (hF ▸ by simp)
      let g_val : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂ * Equiv.swap u₂ u₃
      have hg_sign : Equiv.Perm.sign g_val = 1 := by
        rw [map_mul, Equiv.Perm.sign_swap h12, Equiv.Perm.sign_swap h23]; rfl
      have hgx : g_val * x.val = x.val * g_val := by
        rw [mul_assoc, swap_commute_of_fixed hu₂ hu₃, ← mul_assoc,
          swap_commute_of_fixed hu₁ hu₂, mul_assoc]
      let g : alternatingGroup (Fin n) := ⟨g_val, Equiv.Perm.mem_alternatingGroup.mpr hg_sign⟩
      have hg_mem : g ∈ centralizerCenter x := by
        rw [mem_centralizerCenter_alt_iff]
        refine ⟨hgx, fun h hs hhx => ?_⟩
        obtain ⟨a, ha⟩ := hsupp_ne
        have hha_supp : h a ∈ x.val.support := (apply_mem_support_of_commute hhx).mpr ha
        have hsa : x.val.SameCycle a (h a) := sameCycle_all_of_m_eq_one hm1 ha hha_supp
        obtain ⟨k, hk⟩ := hsa
        let h_F : Equiv.Perm (Fin n) := x.val ^ (-k) * h
        have h_F_sign : Equiv.Perm.sign h_F = 1 := by
          rw [map_mul, map_zpow, Equiv.Perm.mem_alternatingGroup.mp x.2, one_zpow, hs, mul_one]
        have h_F_supp : ∀ w, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ → h_F w = w := by
          intro w hw1 hw2 hw3
          have hw_supp : w ∈ x.val.support := by
            by_contra hns
            have hxw : x.val w = w := not_not.mp (Equiv.Perm.mem_support.not.mp hns)
            have hmem : w ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hxw
            rw [hF] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl <;> contradiction
          have hsaw : x.val.SameCycle a w := sameCycle_all_of_m_eq_one hm1 ha hw_supp
          have hhw : h w = (x.val ^ k) w := zpow_agree_on_sameCycle hhx hk.symm hsaw
          rw [show h_F w = (x.val ^ (-k)) (h w) from rfl, hhw, ← Equiv.Perm.mul_apply, ← zpow_add,
            neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
        have h_F_comm : h_F * g_val = g_val * h_F :=
          alt_three_element_even_commute h12 h13 h23 h_F_sign h_F_supp
        have hxk_comm : x.val ^ k * g_val = g_val * x.val ^ k :=
          (Commute.zpow_left hgx.symm k).eq
        have hh_eq : h = x.val ^ k * h_F := by simp [h_F, ← mul_assoc]
        rw [hh_eq, mul_assoc, h_F_comm, ← mul_assoc, hxk_comm, mul_assoc]
      rw [heq, mem_zpowers_alt_iff] at hg_mem
      obtain ⟨k, hk⟩ := hg_mem
      have h1 := congrArg (· u₁) hk
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hu₁ k] at h1
      simp only [g, g_val, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left] at h1
      exact h12 h1
  · -- Reverse direction: assume neither exception holds
    rintro ⟨hnot1, hnot2⟩
    rw [centralizerCenter_eq_zpowers_iff]
    intro g hg
    rw [mem_centralizerCenter_alt_iff] at hg
    obtain ⟨hgx, hcent⟩ := hg
    -- Step 2B: g.val preserves every p-cycle of x.val
    have hsame : ∀ a ∈ x.val.support, x.val.SameCycle a (g.val a) := by
      intro a ha
      by_cases hm1 : x.val.cycleType.card = 1
      · exact sameCycle_all_of_m_eq_one hm1 ha ((apply_mem_support_of_commute hgx).mpr ha)
      · by_cases hp2 : p = 2
        · subst hp2
          by_cases hm2 : x.val.cycleType.card = 2
          · -- f ≥ 2 since ¬(m = 2 ∧ f ≤ 1)
            have hf2 : 2 ≤ (fixedFinset x.val).card := by
              rw [card_fixedFinset]; omega
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hf2)
            have hu_fix : x.val u = u := mem_fixedFinset_iff.mp hu
            have hv_fix : x.val v = v := mem_fixedFinset_iff.mp hv
            let h := x.val.cycleOf a * Equiv.swap u v
            have hsign : Equiv.Perm.sign h = 1 := by
              rw [map_mul, alt_cycleOf_sign_two hord' ha, Equiv.Perm.sign_swap huv]; rfl
            have hhx : h * x.val = x.val * h := by
              rw [mul_assoc, swap_commute_of_fixed hu_fix hv_fix, ← mul_assoc,
                commute_cycleOf x.val a, mul_assoc]
            by_contra hns
            have hcomm := congrArg (· a) (hcent h hsign hhx)
            simp only [Equiv.Perm.mul_apply, h] at hcomm
            have hau : a ≠ u := fun e => Equiv.Perm.mem_support.mp ha (e ▸ hu_fix)
            have hav : a ≠ v := fun e => Equiv.Perm.mem_support.mp ha (e ▸ hv_fix)
            have hga_supp : g.val a ∈ x.val.support := (apply_mem_support_of_commute hgx).mpr ha
            have hgau : g.val a ≠ u := fun e => Equiv.Perm.mem_support.mp hga_supp (e ▸ hu_fix)
            have hgav : g.val a ≠ v := fun e => Equiv.Perm.mem_support.mp hga_supp (e ▸ hv_fix)
            rw [Equiv.swap_apply_of_ne_of_ne hgau hgav,
              Equiv.Perm.cycleOf_apply_of_not_sameCycle hns,
              Equiv.swap_apply_of_ne_of_ne hau hav,
              Equiv.Perm.cycleOf_apply_self] at hcomm
            exact Equiv.Perm.mem_support.mp ha (g.val.injective hcomm.symm)
          · -- m ≥ 3
            have hm3 : 3 ≤ x.val.cycleType.card := by omega
            by_contra hns
            have hga_supp : g.val a ∈ x.val.support := (apply_mem_support_of_commute hgx).mpr ha
            obtain ⟨d, hd, hnad, hngad⟩ := exists_third_cycle_of_three_le_m hm3 ha hga_supp
            let h := x.val.cycleOf a * x.val.cycleOf d
            have hsign : Equiv.Perm.sign h = 1 := by
              rw [map_mul, alt_cycleOf_sign_two hord' ha, alt_cycleOf_sign_two hord' hd]; rfl
            have hhx : h * x.val = x.val * h := by
              rw [mul_assoc, commute_cycleOf x.val d, ← mul_assoc,
                commute_cycleOf x.val a, mul_assoc]
            have hcomm := congrArg (· a) (hcent h hsign hhx)
            simp only [Equiv.Perm.mul_apply, h] at hcomm
            rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle (fun e => hnad e.symm),
              Equiv.Perm.cycleOf_apply_self,
              Equiv.Perm.cycleOf_apply_of_not_sameCycle (fun e => hngad e.symm),
              Equiv.Perm.cycleOf_apply_of_not_sameCycle hns] at hcomm
            exact Equiv.Perm.mem_support.mp ha (g.val.injective hcomm.symm)
        · -- p ≠ 2: cycleOf a is even!
          have hsign : Equiv.Perm.sign (x.val.cycleOf a) = 1 :=
            alt_cycleOf_sign_odd hp hp2 hord' ha
          exact sameCycle_of_commute_cycleOf ha (hcent _ hsign (commute_cycleOf x.val a))
    -- Step 2C: g.val agrees with a single x.val ^ k on all of x.val.support
    obtain ⟨a₀, ha₀⟩ := hsupp_ne
    obtain ⟨k, hk⟩ := hsame a₀ ha₀
    have hga₀ : g.val a₀ = (x.val ^ k) a₀ := hk.symm
    have hsupp_eq : ∀ b ∈ x.val.support, g.val b = (x.val ^ k) b := by
      intro b hb
      by_cases hs : x.val.SameCycle a₀ b
      · exact zpow_agree_on_sameCycle hgx hga₀ hs
      · have hlen_ab : orbitLen x.val a₀ = orbitLen x.val b := by
          rw [alt_orbitLen_eq_p hp hord' ha₀, alt_orbitLen_eq_p hp hord' hb]
        -- Construct an even h ∈ C(x) with h a₀ = b
        have hex_h : ∃ h : Equiv.Perm (Fin n), Equiv.Perm.sign h = 1 ∧
            h * x.val = x.val * h ∧ h a₀ = b := by
          by_cases hp2 : p = 2
          · subst hp2
            exact ⟨swapCycles x.val a₀ b, alt_swapCycles_sign_two hord' ha₀ hs,
              swapCycles_commute hs hlen_ab, swapCycles_apply_a hs hlen_ab⟩
          · by_cases hm2 : x.val.cycleType.card = 2
            · have hf2 : 2 ≤ (fixedFinset x.val).card := by
                rw [card_fixedFinset]; omega
              obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hf2)
              have hu_fix : x.val u = u := mem_fixedFinset_iff.mp hu
              have hv_fix : x.val v = v := mem_fixedFinset_iff.mp hv
              refine ⟨swapCycles x.val a₀ b * Equiv.swap u v, ?_, ?_, ?_⟩
              · rw [map_mul, alt_swapCycles_sign_odd hp hp2 hord' ha₀ hs,
                  Equiv.Perm.sign_swap huv]; rfl
              · rw [mul_assoc, swap_commute_of_fixed hu_fix hv_fix, ← mul_assoc,
                  swapCycles_commute hs hlen_ab, mul_assoc]
              · have hau : a₀ ≠ u := fun e => Equiv.Perm.mem_support.mp ha₀ (e ▸ hu_fix)
                have hav : a₀ ≠ v := fun e => Equiv.Perm.mem_support.mp ha₀ (e ▸ hv_fix)
                rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hau hav,
                  swapCycles_apply_a hs hlen_ab]
            · have hm2_le : 2 ≤ x.val.cycleType.card := by
                by_contra hlt
                have hm1 : x.val.cycleType.card = 1 := by omega
                exact hs (sameCycle_all_of_m_eq_one hm1 ha₀ hb)
              have hm3 : 3 ≤ x.val.cycleType.card := by omega
              obtain ⟨d, hd, hnad, hnbd⟩ := exists_third_cycle_of_three_le_m hm3 ha₀ hb
              have hlen_bd : orbitLen x.val b = orbitLen x.val d := by
                rw [alt_orbitLen_eq_p hp hord' hb, alt_orbitLen_eq_p hp hord' hd]
              refine ⟨swapCycles x.val a₀ b * swapCycles x.val b d, ?_, ?_, ?_⟩
              · rw [map_mul, alt_swapCycles_sign_odd hp hp2 hord' ha₀ hs,
                  alt_swapCycles_sign_odd hp hp2 hord' hb hnbd]; rfl
              · rw [mul_assoc, swapCycles_commute hnbd hlen_bd, ← mul_assoc,
                  swapCycles_commute hs hlen_ab, mul_assoc]
              · rw [Equiv.Perm.mul_apply,
                  swapCycles_apply_of_not_sameCycle (fun e => hs e.symm) (fun e => hnad e.symm),
                  swapCycles_apply_a hs hlen_ab]
        obtain ⟨h, hsign, hhx, hha₀⟩ := hex_h
        have hcomm := congrArg (· a₀) (hcent h hsign hhx)
        simp only [Equiv.Perm.mul_apply, hha₀, hga₀] at hcomm
        have hpow : h ((x.val ^ k) a₀) = (x.val ^ k) (h a₀) := by
          have := congrArg (· a₀) (Commute.zpow_right hhx k).eq
          simpa [Equiv.Perm.mul_apply] using this
        rw [hpow, hha₀] at hcomm
        exact hcomm.symm
    -- Step 2D: r := x^(-k) * g is supported on F, even, and in centralizerCenter x, hence r = 1!
    let r : Equiv.Perm (Fin n) := x.val ^ (-k) * g.val
    have hr_sign : Equiv.Perm.sign r = 1 := by
      rw [map_mul, map_zpow, Equiv.Perm.mem_alternatingGroup.mp x.2, one_zpow,
        Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one]
    have hr_supp : ∀ b ∈ x.val.support, r b = b := by
      intro b hb
      rw [show r b = (x.val ^ (-k)) (g.val b) from rfl, hsupp_eq b hb, ← Equiv.Perm.mul_apply,
        ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    have hr_cent : ∀ h : Equiv.Perm (Fin n), Equiv.Perm.sign h = 1 → h * x.val = x.val * h →
        h * r = r * h := by
      intro h hs hhx
      have h1 : h * x.val ^ (-k) = x.val ^ (-k) * h := (Commute.zpow_right hhx (-k)).eq
      calc h * (x.val ^ (-k) * g.val) = (h * x.val ^ (-k)) * g.val := by rw [mul_assoc]
        _ = (x.val ^ (-k) * h) * g.val := by rw [h1]
        _ = x.val ^ (-k) * (h * g.val) := by rw [mul_assoc]
        _ = x.val ^ (-k) * (g.val * h) := by rw [hcent h hs hhx]
        _ = (x.val ^ (-k) * g.val) * h := by rw [mul_assoc]
    have hr_comm_x : r * x.val = x.val * r :=
      (hr_cent x.val (Equiv.Perm.mem_alternatingGroup.mp x.2) rfl).symm
    have hr_eq_one : r = 1 := by
      by_cases hf1 : (fixedFinset x.val).card ≤ 1
      · apply Equiv.Perm.ext
        intro u
        rw [Equiv.Perm.one_apply]
        by_cases hu : u ∈ x.val.support
        · exact hr_supp u hu
        · have hxu : x.val u = u := not_not.mp (Equiv.Perm.mem_support.not.mp hu)
          have hru_fix : x.val (r u) = r u := by
            have := congrArg (· u) hr_comm_x
            simp only [Equiv.Perm.mul_apply, hxu] at this
            exact this.symm
          exact Finset.card_le_one.mp hf1 (r u) (mem_fixedFinset_iff.mpr hru_fix) u
            (mem_fixedFinset_iff.mpr hxu)
      · by_cases hf2 : (fixedFinset x.val).card = 2
        · obtain ⟨u, v, huv, hF⟩ := Finset.card_eq_two.mp hf2
          have hu_fix : x.val u = u := mem_fixedFinset_iff.mp (hF ▸ by simp)
          have hv_fix : x.val v = v := mem_fixedFinset_iff.mp (hF ▸ by simp)
          have hr_maps : r u = u ∨ r u = v := by
            have hru : x.val (r u) = r u := by
              have := congrArg (· u) hr_comm_x
              simp only [Equiv.Perm.mul_apply, hu_fix] at this
              exact this.symm
            have hmem : r u ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hru
            rw [hF] at hmem; simpa using hmem
          rcases hr_maps with hru | hru
          · apply Equiv.Perm.ext
            intro w
            rw [Equiv.Perm.one_apply]
            by_cases hw : w ∈ x.val.support
            · exact hr_supp w hw
            · have hxw : x.val w = w := not_not.mp (Equiv.Perm.mem_support.not.mp hw)
              have hmem : w ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hxw
              rw [hF] at hmem
              rcases Finset.mem_insert.mp hmem with rfl | hwv
              · exact hru
              · rw [Finset.mem_singleton.mp hwv]
                have hrv : r v = u ∨ r v = v := by
                  have hrv_fix : x.val (r v) = r v := by
                    have := congrArg (· v) hr_comm_x
                    simp only [Equiv.Perm.mul_apply, hv_fix] at this
                    exact this.symm
                  have hm' : r v ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hrv_fix
                  rw [hF] at hm'; simpa using hm'
                rcases hrv with e | e
                · exact absurd (r.injective (e.trans hru.symm)) huv.symm
                · exact e
          · exfalso
            have hrv : r v = u := by
              have hrv_fix : x.val (r v) = r v := by
                have := congrArg (· v) hr_comm_x
                simp only [Equiv.Perm.mul_apply, hv_fix] at this
                exact this.symm
              have hm' : r v ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hrv_fix
              rw [hF] at hm'
              rcases Finset.mem_insert.mp hm' with e | e
              · exact e
              · exact absurd (r.injective ((Finset.mem_singleton.mp e).trans hru.symm)) huv.symm
            have hr_sw : r = Equiv.swap u v := by
              apply Equiv.Perm.ext
              intro w
              by_cases hw : w ∈ x.val.support
              · have hwu : w ≠ u := fun e => Equiv.Perm.mem_support.mp hw (e ▸ hu_fix)
                have hwv : w ≠ v := fun e => Equiv.Perm.mem_support.mp hw (e ▸ hv_fix)
                rw [hr_supp w hw, Equiv.swap_apply_of_ne_of_ne hwu hwv]
              · have hxw : x.val w = w := not_not.mp (Equiv.Perm.mem_support.not.mp hw)
                have hmem : w ∈ fixedFinset x.val := mem_fixedFinset_iff.mpr hxw
                rw [hF] at hmem
                rcases Finset.mem_insert.mp hmem with rfl | hwv
                · rw [hru, Equiv.swap_apply_left]
                · rw [Finset.mem_singleton.mp hwv, hrv, Equiv.swap_apply_right]
            rw [hr_sw, Equiv.Perm.sign_swap huv] at hr_sign
            exact absurd hr_sign (by decide)
        · by_cases hf3 : (fixedFinset x.val).card = 3
          · -- Exist an odd σ commuting with x.val and fixing every fixed point of x.val
            have hex_odd : ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧
                σ * x.val = x.val * σ ∧ ∀ w, x.val w = w → σ w = w := by
              by_cases hp2 : p = 2
              · subst hp2
                refine ⟨x.val.cycleOf a₀, alt_cycleOf_sign_two hord' ha₀,
                  commute_cycleOf x.val a₀, fun w hw => ?_⟩
                rw [Equiv.Perm.cycleOf_apply]; split_ifs <;> [exact hw; rfl]
              · have hm2_le : 2 ≤ x.val.cycleType.card := by
                  have : x.val.cycleType.card ≠ 1 := fun hm1 =>
                    hnot2 ⟨hp2, hm1, by rw [← card_fixedFinset, hf3]⟩
                  omega
                obtain ⟨b₀, hb₀, hnot_ab⟩ := exists_other_cycle_of_two_le_m hm2_le ha₀
                have hlen_ab : orbitLen x.val a₀ = orbitLen x.val b₀ := by
                  rw [alt_orbitLen_eq_p hp hord' ha₀, alt_orbitLen_eq_p hp hord' hb₀]
                refine ⟨swapCycles x.val a₀ b₀, alt_swapCycles_sign_odd hp hp2 hord' ha₀ hnot_ab,
                  swapCycles_commute hnot_ab hlen_ab, fun w hw => ?_⟩
                apply swapCycles_apply_of_not_sameCycle
                · intro hs; obtain ⟨j, hj⟩ := hs.symm
                  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hw j] at hj
                  exact Equiv.Perm.mem_support.mp ha₀ (hj ▸ hw)
                · intro hs; obtain ⟨j, hj⟩ := hs.symm
                  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hw j] at hj
                  exact Equiv.Perm.mem_support.mp hb₀ (hj ▸ hw)
            obtain ⟨σ, hσ_sign, hσx, hσ_fix⟩ := hex_odd
            apply Equiv.Perm.ext
            intro u
            rw [Equiv.Perm.one_apply]
            by_cases hu : u ∈ x.val.support
            · exact hr_supp u hu
            · have hxu : x.val u = u := not_not.mp (Equiv.Perm.mem_support.not.mp hu)
              have hru_fix : x.val (r u) = r u := by
                have := congrArg (· u) hr_comm_x
                simp only [Equiv.Perm.mul_apply, hxu] at this
                exact this.symm
              by_contra hne
              have hlt : ({u, r u} : Finset (Fin n)).card < (fixedFinset x.val).card := by
                rw [Finset.card_pair (Ne.symm hne), hf3]; decide
              obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              have hcu : c ≠ u := fun e => hc_not (by simp [e])
              have hcru : c ≠ r u := fun e => hc_not (by simp [e])
              have hxc : x.val c = c := mem_fixedFinset_iff.mp hc_mem
              let h := σ * Equiv.swap (r u) c
              have hsign : Equiv.Perm.sign h = 1 := by
                rw [map_mul, hσ_sign, Equiv.Perm.sign_swap hcru.symm]; rfl
              have hhx : h * x.val = x.val * h := by
                rw [mul_assoc, swap_commute_of_fixed hru_fix hxc, ← mul_assoc, hσx, mul_assoc]
              have hcomm := congrArg (· u) (hr_cent h hsign hhx)
              simp only [Equiv.Perm.mul_apply, h, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hcu.symm, hσ_fix c hxc,
                hσ_fix u hxu] at hcomm
              exact hcru hcomm
          · -- f ≥ 4
            have hf4 : 4 ≤ (fixedFinset x.val).card := by omega
            apply Equiv.Perm.ext
            intro u
            rw [Equiv.Perm.one_apply]
            by_cases hu : u ∈ x.val.support
            · exact hr_supp u hu
            · have hxu : x.val u = u := not_not.mp (Equiv.Perm.mem_support.not.mp hu)
              have hru_fix : x.val (r u) = r u := by
                have := congrArg (· u) hr_comm_x
                simp only [Equiv.Perm.mul_apply, hxu] at this
                exact this.symm
              by_contra hne
              have hlt1 : ({u, r u} : Finset (Fin n)).card < (fixedFinset x.val).card := by
                rw [Finset.card_pair (Ne.symm hne)]; omega
              obtain ⟨v, hv_mem, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
              have hvu : v ≠ u := fun e => hv_not (by simp [e])
              have hvru : v ≠ r u := fun e => hv_not (by simp [e])
              have hxv : x.val v = v := mem_fixedFinset_iff.mp hv_mem
              have hlt2 : ({u, r u, v} : Finset (Fin n)).card < (fixedFinset x.val).card := by
                have : ({u, r u, v} : Finset (Fin n)).card ≤ 3 :=
                  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
                omega
              obtain ⟨w, hw_mem, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
              have hwu : w ≠ u := fun e => hw_not (by simp [e])
              have hwru : w ≠ r u := fun e => hw_not (by simp [e])
              have hwv : w ≠ v := fun e => hw_not (by simp [e])
              have hxw : x.val w = w := mem_fixedFinset_iff.mp hw_mem
              let h := Equiv.swap (r u) v * Equiv.swap v w
              have hsign : Equiv.Perm.sign h = 1 := by
                rw [map_mul, Equiv.Perm.sign_swap hvru.symm, Equiv.Perm.sign_swap hwv.symm]; rfl
              have hhx : h * x.val = x.val * h := by
                rw [mul_assoc, swap_commute_of_fixed hxv hxw, ← mul_assoc,
                  swap_commute_of_fixed hru_fix hxv, mul_assoc]
              have hcomm := congrArg (· u) (hr_cent h hsign hhx)
              simp only [Equiv.Perm.mul_apply, h,
                Equiv.swap_apply_of_ne_of_ne hvru.symm hwru.symm,
                Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hvu.symm hwu.symm,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hvu.symm] at hcomm
              exact hvru hcomm
    rw [mem_zpowers_alt_iff]
    refine ⟨k, ?_⟩
    calc x.val ^ k = x.val ^ k * 1 := (mul_one _).symm
      _ = x.val ^ k * r := by rw [hr_eq_one]
      _ = g.val := by simp [r, ← mul_assoc]

end OMA.P_mo_191347

theorem OMA.solution : type_of% @OMA.S_mo_191347.main :=
  ⟨fun _ x => OMA.P_mo_191347.perm_centralizerCenter_iff x,
   fun _ _ x hp hord => OMA.P_mo_191347.alt_centralizerCenter_iff x hp hord⟩
