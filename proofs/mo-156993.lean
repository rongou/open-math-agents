import OMAStatements.S_mo_156993

open Cardinal OMA.S_mo_156993

namespace OMA.Mo156993

def singletonCondition {μ : Cardinal.{0}} [DecidableEq (ℵ₀ : Cardinal.{0}).out]
    (x : (ℵ₀ : Cardinal.{0}).out) (v : μ.out) : Coll ℵ₀ μ := by
  refine ⟨fun y => if y = x then some v else none, ?_⟩
  have hs : supp (fun y => if y = x then some v else none) = {x} := by
    ext y
    by_cases hy : y = x <;> simp [supp, hy]
  rw [hs, mk_singleton]
  exact one_lt_aleph0

lemma collapseSplits {μ : Cardinal.{0}} [Nontrivial μ.out] (p : Coll ℵ₀ μ) :
    ∃ q₁ q₂, CollLE q₁ p ∧ CollLE q₂ p ∧ ¬ Compat (@CollLE ℵ₀ μ) q₁ q₂ := by
  classical
  let _ : Infinite (ℵ₀ : Cardinal.{0}).out := aleph0_le_mk_iff.mp (by rw [mk_out])
  have hp : (supp p.1).Finite := lt_aleph0_iff_set_finite.mp p.2
  obtain ⟨x, hx⟩ := hp.exists_notMem
  have hx' : p.1 x = none := not_not.mp hx
  let q (v : μ.out) : Coll ℵ₀ μ := by
    refine ⟨Function.update p.1 x (some v), ?_⟩
    apply lt_aleph0_iff_set_finite.mpr
    apply (hp.insert x).subset
    intro y hy
    by_cases heq : y = x
    · exact Set.mem_insert_iff.mpr (Or.inl heq)
    · apply Set.mem_insert_iff.mpr
      right
      simpa only [supp, Set.mem_ofPred_eq, Function.update_of_ne heq] using hy
  have hq (v : μ.out) : CollLE (q v) p := by
    intro y hy
    have hne : y ≠ x := by
      rintro rfl
      exact hy hx'
    exact Function.update_of_ne hne _ _
  have hvalue (v : μ.out) : (q v).1 x = some v := Function.update_self x (some v) p.1
  obtain ⟨v, w, hvw⟩ := exists_pair_ne μ.out
  refine ⟨q v, q w, hq v, hq w, ?_⟩
  rintro ⟨r, hrv, hrw⟩
  have hr (u : μ.out) (h : CollLE r (q u)) : r.1 x = some u := by
    exact (h x (by simp [hvalue])).trans (hvalue u)
  exact hvw (Option.some.inj ((hr v hrv).symm.trans (hr w hrw)))

end OMA.Mo156993

open OMA.Mo156993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  classical
  intro h
  let _ : Infinite (ℵ₀ : Cardinal.{0}).out := aleph0_le_mk_iff.mp (by rw [mk_out])
  let _ : Infinite (ℵ₁ : Cardinal.{0}).out :=
    aleph0_le_mk_iff.mp (by simpa only [mk_out] using aleph0_lt_aleph_one.le)
  let x : (ℵ₀ : Cardinal.{0}).out := Classical.choice inferInstance
  let c : (ℵ₁ : Cardinal.{0}).out → Coll ℵ₀ ℵ₁ := singletonCondition x
  let P : Set (Coll ℵ₀ ℵ₁) := Set.range c
  let a₀ : P := ⟨c (Classical.choice inferInstance), Set.mem_range_self _⟩
  have hc (v : (ℵ₁ : Cardinal.{0}).out) : (c v).1 x = some v := by
    simp [c, singletonCondition]
  have hinj : Function.Injective c := by
    intro v w heq
    apply Option.some.inj
    rw [← hc v, ← hc w, heq]
  have hcard : #P = ℵ₁ := (mk_range_eq c hinj).trans (mk_out _)
  have hEq {a b : P} (hab : SubLE P a b) : a = b := by
    obtain ⟨v, hv⟩ := a.property
    obtain ⟨w, hw⟩ := b.property
    have hab' : CollLE (c v) (c w) := by
      rw [hv, hw]
      exact hab
    have hvw : v = w := by
      apply Option.some.inj
      simpa only [hc] using hab' x (by simp [hc])
    exact Subtype.ext (hv.symm.trans ((congrArg c hvw).trans hw))
  have hclosed : LtClosed ℵ₀ (SubLE P) := by
    intro C hC _
    by_cases hne : C.Nonempty
    · obtain ⟨a, ha⟩ := hne
      refine ⟨a, ?_⟩
      intro b hb
      have hba : b = a := by
        by_contra hne'
        rcases hC hb ha hne' with hba | hab
        · exact hne' (hEq hba)
        · exact hne' (hEq hab).symm
      subst b
      exact fun _ _ => rfl
    · exact ⟨a₀, fun b hb => (hne ⟨b, hb⟩).elim⟩
  obtain ⟨R, r, hrefl, htrans, e, f, he, hf⟩ :=
    h ℵ₀ ℵ₁ le_rfl isRegular_aleph0 aleph0_lt_aleph_one P hclosed hcard
  obtain ⟨p, hp⟩ := hf.2.2 (e a₀)
  obtain ⟨q₁, q₂, hq₁, hq₂, hsplit⟩ := collapseSplits p
  have hlower (q : Coll ℵ₀ ℵ₁) (hq : CollLE q p) : r (e a₀) (f q) := by
    obtain ⟨b, hb⟩ := he.2.2 (f q)
    have hba : b = a₀ := by
      by_contra hne
      refine he.2.1 b a₀ ?_ ⟨e b, hrefl _, htrans hb (htrans (hf.1 q p hq) hp)⟩
      rintro ⟨a, hab, ha₀⟩
      exact hne ((hEq hab).symm.trans (hEq ha₀))
    simpa only [hba] using hb
  exact hf.2.1 q₁ q₂ hsplit ⟨e a₀, hlower q₁ hq₁, hlower q₂ hq₂⟩
