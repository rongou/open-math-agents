import OMAReductions.R_arxiv_2507_01332_R1_H2_R1

/-!
# Rank-four inverse Z-polynomial inequalities

This file proves `OMA.R_arxiv_2507_01332_R1_H2_R1.H1`: for every loopless matroid `M` of rank 4
and every inverse Kazhdan–Lusztig family `Q`, the inverse Z-polynomial `Y = inverseZ Q M` satisfies
`0 < Y.coeff 0`, `Y.coeff 1 ≤ Y.coeff 2`, and `Y.coeff 2 - Y.coeff 1 ≤ Y.coeff 1 - Y.coeff 0`.
-/

namespace OMA.P_arxiv_2507_01332_R1_H2_R1_H1

open Finset IncidenceAlgebra Polynomial
open OMA.S_arxiv_2507_01332 OMA.R_arxiv_2507_01332_R1 OMA.R_arxiv_2507_01332_R1_H2_R1
open scoped Classical

variable {n : ℕ}

/-! ## Flat lattice and incidence helpers -/

abbrev FlatP (M : FiniteMatroid n) := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}

noncomputable abbrev flatRk (M : FiniteMatroid n) (c : FlatP M) : ℕ :=
  (M.eRk (c.val : Set (Fin n))).toNat

noncomputable def closeFlat (M : FiniteMatroid n) (U : Finset (Fin n)) : FlatP M :=
  ⟨(M.closure (U : Set (Fin n))).toFinite.toFinset, by
    rw [Set.Finite.coe_toFinset]
    exact M.isFlat_closure _⟩

noncomputable def flatsRk (M : FiniteMatroid n) (k : ℕ) : Finset (FlatP M) :=
  Finset.univ.filter fun c => flatRk M c = k

lemma eRk_ne_top (M : FiniteMatroid n) (S : Set (Fin n)) : M.eRk S ≠ ⊤ :=
  Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _))

lemma eRk_natCast_toNat (M : FiniteMatroid n) (S : Set (Fin n)) :
    ((M.eRk S).toNat : ℕ∞) = M.eRk S :=
  ENat.natCast_toNat (eRk_ne_top M S)

lemma eRk_insert_toNat_le (M : FiniteMatroid n) {x : Fin n} (hx : x ∈ M.E)
    {S : Set (Fin n)} (hS : S ⊆ M.E) :
    (M.eRk (insert x S)).toNat ≤ (M.eRk S).toNat + 1 := by
  by_cases h : x ∈ M.closure S
  · have hsub : insert x S ⊆ M.closure S := Set.insert_subset h (M.subset_closure S hS)
    have hle : M.eRk (insert x S) ≤ M.eRk S := by
      calc M.eRk (insert x S) ≤ M.eRk (M.closure S) := M.eRk_mono hsub
        _ = M.eRk S := M.eRk_closure_eq S
    exact (ENat.toNat_le_toNat hle (eRk_ne_top M S)).trans (Nat.le_succ _)
  · rw [Matroid.eRk_insert_eq_add_one ⟨hx, h⟩,
      ENat.toNat_add (eRk_ne_top M S) (by simp), ENat.toNat_one]

lemma closeFlat_coe (M : FiniteMatroid n) (U : Finset (Fin n)) :
    ((closeFlat M U).val : Set (Fin n)) = M.closure (U : Set (Fin n)) :=
  (M.closure (U : Set (Fin n))).toFinite.coe_toFinset

lemma flatRk_closeFlat (M : FiniteMatroid n) (U : Finset (Fin n)) :
    flatRk M (closeFlat M U) = (M.eRk (U : Set (Fin n))).toNat := by
  simp only [flatRk, closeFlat_coe, Matroid.eRk_closure_eq]

lemma closeFlat_le_of_subset (M : FiniteMatroid n) {U : Finset (Fin n)} {F : FlatP M}
    (hU : (U : Set (Fin n)) ⊆ (F.val : Set (Fin n))) : closeFlat M U ≤ F := by
  intro x hx
  have hx' : x ∈ M.closure (U : Set (Fin n)) := by
    rw [← closeFlat_coe M U]
    exact hx
  have inc := M.closure_subset_closure hU
  rw [F.property.closure] at inc
  exact inc hx'

lemma subset_closeFlat (M : FiniteMatroid n) {U : Finset (Fin n)} (hU : (U : Set (Fin n)) ⊆ M.E) :
    U ⊆ (closeFlat M U).val := by
  intro x hx
  change x ∈ ((closeFlat M U).val : Set (Fin n))
  rw [closeFlat_coe]
  exact M.subset_closure _ hU hx

lemma flatRk_strictMono (M : FiniteMatroid n) : StrictMono (flatRk M) := by
  intro a b hab
  by_contra! bad
  have leq : M.eRk (b.val : Set (Fin n)) ≤ M.eRk (a.val : Set (Fin n)) := by
    rw [← eRk_natCast_toNat M (b.val : Set (Fin n)), ← eRk_natCast_toNat M (a.val : Set (Fin n))]
    exact_mod_cast bad
  have eq := (M.isRkFinite_of_finite (a.val : Set (Fin n)).toFinite).closure_eq_closure_of_subset_of_eRk_ge_eRk
    (Finset.coe_subset.mpr hab.le) leq
  rw [a.property.closure, b.property.closure] at eq
  exact hab.ne (Subtype.ext (Finset.coe_injective eq))

lemma eq_of_le_of_flatRk_eq (M : FiniteMatroid n) {a b : FlatP M}
    (hab : a ≤ b) (hr : flatRk M a = flatRk M b) : a = b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · exact absurd hr (ne_of_lt (flatRk_strictMono M hlt))

lemma flat_inter (M : FiniteMatroid n) (a b : FlatP M) :
    M.IsFlat (((a.val ∩ b.val : Finset (Fin n)) : Set (Fin n))) := by
  rw [Matroid.isFlat_iff_closure_eq]
  apply Set.Subset.antisymm
  · rw [Finset.coe_inter]
    refine Set.subset_inter ?_ ?_
    · calc M.closure ((a.val : Set (Fin n)) ∩ (b.val : Set (Fin n)))
          ⊆ M.closure (a.val : Set (Fin n)) := M.closure_subset_closure Set.inter_subset_left
        _ = (a.val : Set (Fin n)) := a.property.closure
    · calc M.closure ((a.val : Set (Fin n)) ∩ (b.val : Set (Fin n)))
          ⊆ M.closure (b.val : Set (Fin n)) := M.closure_subset_closure Set.inter_subset_right
        _ = (b.val : Set (Fin n)) := b.property.closure
  · refine M.subset_closure _ ?_
    rw [Finset.coe_inter]
    exact Set.inter_subset_left.trans a.property.subset_ground

lemma sum_Icc_mu_left {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (a b : P) : (∑ c ∈ Icc a b, mu ℤ c b) = if a = b then 1 else 0 := by
  have h := congrArg (fun f : IncidenceAlgebra ℤ P => f a b) (zeta_mul_mu (𝕜 := ℤ) (α := P))
  rw [mul_apply, one_apply] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun c hc => ?_
  rw [zeta_of_le (mem_Icc.mp hc).1, one_mul]

lemma Icc_eq_univ_of_bounds {P : Type*} [PartialOrder P] [Fintype P] [LocallyFiniteOrder P]
    {o b : P} (lo : ∀ c, o ≤ c) (hi : ∀ c, c ≤ b) : Icc o b = Finset.univ := by
  ext c
  simp [mem_Icc, lo c, hi c]

lemma rank_one_closure_singleton {M : FiniteMatroid n} (hm : M.Loopless)
    {p : FlatP M} (hp : flatRk M p = 1) {x : Fin n} (hx : x ∈ p.val) :
    M.closure {x} = (p.val : Set (Fin n)) := by
  have := hm
  have hxE : x ∈ M.E := p.property.subset_ground hx
  have h1 : M.eRk {x} = 1 := (Matroid.isNonloop_of_loopless hxE).eRk_eq
  have hle : M.eRk (p.val : Set (Fin n)) ≤ M.eRk {x} := by
    rw [← eRk_natCast_toNat M _, h1]
    exact_mod_cast hp.le
  have eq := (M.isRkFinite_of_finite (Set.toFinite {x})).closure_eq_closure_of_subset_of_eRk_ge_eRk
    (Set.singleton_subset_iff.mpr hx) hle
  rwa [p.property.closure] at eq

lemma rank_one_nonempty {M : FiniteMatroid n} {p : FlatP M} (hp : flatRk M p = 1) :
    p.val.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  simp only [flatRk, h, Finset.coe_empty, Matroid.eRk_empty, ENat.toNat_zero] at hp
  omega

lemma rank_one_le_of_mem {M : FiniteMatroid n} (hm : M.Loopless)
    {p : FlatP M} (hp : flatRk M p = 1) {F : FlatP M} {x : Fin n}
    (hxp : x ∈ p.val) (hxF : x ∈ F.val) : p ≤ F := by
  intro y hy
  have hy' : y ∈ M.closure {x} := by
    rw [rank_one_closure_singleton hm hp hxp]
    exact hy
  have inc : M.closure {x} ⊆ M.closure (F.val : Set (Fin n)) :=
    M.closure_subset_closure (Set.singleton_subset_iff.mpr hxF)
  rw [F.property.closure] at inc
  exact inc hy'

lemma rank_one_disjoint_of_not_le {M : FiniteMatroid n} (hm : M.Loopless)
    {p : FlatP M} (hp : flatRk M p = 1) {F : FlatP M} (h : ¬ p ≤ F) :
    Disjoint p.val F.val :=
  Finset.disjoint_left.mpr fun _ hxp hxF => h (rank_one_le_of_mem hm hp hxp hxF)

lemma rank_one_closeFlat_singleton {M : FiniteMatroid n} (hm : M.Loopless)
    {x : Fin n} (hx : x ∈ M.E) : flatRk M (closeFlat M {x}) = 1 := by
  have := hm
  rw [flatRk_closeFlat, Finset.coe_singleton, (Matroid.isNonloop_of_loopless hx).eRk_eq,
    ENat.toNat_one]

lemma closeFlat_insert_rank (M : FiniteMatroid n) {F : FlatP M} {x : Fin n}
    (hxE : x ∈ M.E) (hxF : x ∉ F.val) :
    flatRk M (closeFlat M (insert x F.val)) = flatRk M F + 1 := by
  rw [flatRk_closeFlat, Finset.coe_insert, Matroid.eRk_insert_eq_add_one
    (by rw [F.property.closure]; exact ⟨hxE, hxF⟩),
    ENat.toNat_add (eRk_ne_top M _) (by simp), ENat.toNat_one]

lemma eRk_union_rank_one_le {M : FiniteMatroid n} (hm : M.Loopless)
    {p : FlatP M} (hp : flatRk M p = 1) (S : Set (Fin n)) (hS : S ⊆ M.E) :
    (M.eRk (S ∪ (p.val : Set (Fin n)))).toNat ≤ (M.eRk S).toNat + 1 := by
  obtain ⟨x, hx⟩ := rank_one_nonempty hp
  have hxE : x ∈ M.E := p.property.subset_ground hx
  have hsub : S ∪ (p.val : Set (Fin n)) ⊆ M.closure (insert x S) := by
    refine Set.union_subset ?_ ?_
    · exact (Set.subset_insert x S).trans (M.subset_closure _ (Set.insert_subset hxE hS))
    · rw [← rank_one_closure_singleton hm hp hx]
      exact M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert x S))
  have hle : M.eRk (S ∪ (p.val : Set (Fin n))) ≤ M.eRk (insert x S) := by
    calc M.eRk (S ∪ (p.val : Set (Fin n))) ≤ M.eRk (M.closure (insert x S)) := M.eRk_mono hsub
      _ = M.eRk (insert x S) := M.eRk_closure_eq _
  exact (ENat.toNat_le_toNat hle (eRk_ne_top M _)).trans (eRk_insert_toNat_le M hxE hS)

lemma restrict_isFlat_of_flat (M : FiniteMatroid n) (b : FlatP M) (S : Set (Fin n)) :
    (M.restrict (b.val : Set (Fin n))).IsFlat S ↔ M.IsFlat S ∧ S ⊆ (b.val : Set (Fin n)) := by
  have cl (hs : S ⊆ (b.val : Set (Fin n))) :
      (M.restrict (b.val : Set (Fin n))).closure S = M.closure S := by
    rw [M.restrict_closure_eq hs b.property.subset_ground, Set.inter_eq_self_of_subset_left]
    simpa only [b.property.closure] using M.closure_subset_closure hs
  constructor
  · intro h
    have hs := h.subset_ground
    exact ⟨Matroid.isFlat_iff_closure_eq.mpr ((cl hs).symm.trans h.closure), hs⟩
  · rintro ⟨h, hs⟩
    exact Matroid.isFlat_iff_closure_eq.mpr ((cl hs).trans h.closure)

lemma restrict_flatsRk_card (M : FiniteMatroid n) (b : FlatP M) (k : ℕ) :
    (flatsRk (M.restrict (b.val : Set (Fin n))) k).card =
      ((flatsRk M k).filter fun c => c ≤ b).card := by
  refine Finset.card_bij (fun c _ => (⟨c.val, ((restrict_isFlat_of_flat M b _).mp c.property).1⟩ : FlatP M))
    ?_ ?_ ?_
  · intro c hc
    have h1 := (restrict_isFlat_of_flat M b _).mp c.property
    have hrk : flatRk M ⟨c.val, h1.1⟩ = k := by
      have hck : flatRk (M.restrict (b.val : Set (Fin n))) c = k := (mem_filter.mp hc).2
      simpa only [flatRk, M.restrict_eRk_eq h1.2] using hck
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hrk⟩, Finset.coe_subset.mp h1.2⟩
  · intro c₁ _ c₂ _ h
    exact Subtype.ext (congrArg (fun x : FlatP M => x.val) h)
  · intro c hc
    obtain ⟨hc1, hcb⟩ := mem_filter.mp hc
    have hsub : (c.val : Set (Fin n)) ⊆ (b.val : Set (Fin n)) := Finset.coe_subset.mpr hcb
    let c' : FlatP (M.restrict (b.val : Set (Fin n))) :=
      ⟨c.val, (restrict_isFlat_of_flat M b _).mpr ⟨c.property, hsub⟩⟩
    refine ⟨c', mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have hrk : flatRk M c = k := (mem_filter.mp hc1).2
    simpa only [flatRk, c', M.restrict_eRk_eq hsub] using hrk

/-! ## Step 1: Low-rank inverse Kazhdan–Lusztig formulas -/

lemma inverseKL_rank_two {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hm : M.Loopless) (hr : rankNat M = 2) :
    Q M = C ((characteristic M).coeff 0) := by
  let r := flatRk M
  let p (c : FlatP M) := (-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o, b, ho, hb, lo, hi, strict, _, _, form⟩ := family_flat_formula Q hQ M hm
  change StrictMono r at strict
  obtain ⟨o', b', ho', hb', _, _, _, _, chi0, _, _⟩ := flat_calculus M hm
  have ho_eq : o' = o := Subtype.ext (ho'.trans ho.symm)
  have hb_eq : b' = b := Subtype.ext (hb'.trans hb.symm)
  have ro : r o = 0 := by simp [r, flatRk, ho]
  have rb : r b = 2 := by simpa [r, flatRk, hb, rankNat] using hr
  have qc : Q M = C ((Q M).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    have bd := (hQ M hm).2.1 (by omega)
    omega
  have lp (c : FlatP M) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have := hm
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  let f (c : FlatP M) := p c * (C (mu ℤ c b) * X ^ (r b - r c))
  have shape : inverseZ Q M = ∑ c ∈ Icc o b, f c := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M * ∑ c ∈ Icc o b, f c at form
    rw [form, hr]
    ring
  have c0 : (inverseZ Q M).coeff 0 = (Q M).coeff 0 := by
    rw [shape, finsetSum_coeff, sum_eq_single b]
    · simp only [f, p, rb, hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self,
        Nat.sub_self, mu_self, pow_zero, map_one, mul_one]
      norm_num
    · intro c _ hne
      have hlt : r c < r b := strict (lt_of_le_of_ne (hi c) hne)
      rw [show f c = (p c * C (mu ℤ c b)) * X ^ (r b - r c) by dsimp only [f]; ring,
        coeff_mul_X_pow', if_neg (by omega)]
    · intro h
      exact False.elim (h (mem_Icc.mpr ⟨lo b, le_rfl⟩))
  have c2 : (inverseZ Q M).coeff 2 = mu ℤ o b := by
    rw [shape, finsetSum_coeff, sum_eq_single o]
    · simp only [f, p, ro, rb, pow_zero, one_mul, Nat.sub_zero, ho, Finset.coe_empty,
        Matroid.restrict_empty, (hQ _ emptyOn_loopless).1 rankNat_emptyOn, coeff_C_mul,
        coeff_X_pow_self, mul_one]
    · intro c _ hne
      have hgt : 0 < r c := by
        have := strict (lt_of_le_of_ne (lo c) (Ne.symm hne))
        omega
      have hle : r c ≤ 2 := by
        have := strict.monotone (hi c)
        omega
      have hdeg : (f c).natDegree < 2 := by
        let R := M.restrict (c.val : Set (Fin n))
        have qp : 2 * (Q R).natDegree < r c := (hQ R (lp c)).2.1 hgt
        have m := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
        simp only [map_pow, map_neg, map_one] at m
        change (p c).natDegree ≤ (Q R).natDegree at m
        have mon := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
        have mult : (f c).natDegree ≤ (p c).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
          natDegree_mul_le
        omega
      exact coeff_eq_zero_of_natDegree_lt hdeg
    · intro h
      exact False.elim (h (mem_Icc.mpr ⟨le_rfl, hi o⟩))
  have pal := congrArg (fun g : Polynomial ℤ => g.coeff 0) (inverseZ_palindromic Q hQ M hm)
  rw [hr, coeff_reverseAt, if_pos (by decide), Nat.sub_zero, c0, c2] at pal
  have hchi : (characteristic M).coeff 0 = mu ℤ o b := by
    have h := chi0 o' b' (by rw [ho_eq, hb_eq]; exact lo b)
    dsimp only at h
    rw [ho_eq, hb_eq, ho, hb, Finset.coe_empty, Set.Finite.coe_toFinset,
      Matroid.restrict_ground_eq_self, Matroid.contract_empty] at h
    exact h
  rw [qc, ← pal, hchi]

lemma inverseKL_rank_three_coeff_one {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hm : M.Loopless) (hr : rankNat M = 3) :
    (Q M).coeff 1 = ((flatsRk M 2).card : ℤ) - ((flatsRk M 1).card : ℤ) := by
  let r := flatRk M
  let p (c : FlatP M) := (-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o, b, ho, hb, lo, hi, strict, _, _, form⟩ := family_flat_formula Q hQ M hm
  change StrictMono r at strict
  obtain ⟨o', b', ho', hb', _, _, _, _, chi0, _, _⟩ := flat_calculus M hm
  have ho_eq : o' = o := Subtype.ext (ho'.trans ho.symm)
  have ro : r o = 0 := by simp [r, flatRk, ho]
  have rb : r b = 3 := by simpa [r, flatRk, hb, rankNat] using hr
  have univ_eq : Icc o b = Finset.univ := Icc_eq_univ_of_bounds lo hi
  have lp (c : FlatP M) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have := hm
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  let f (c : FlatP M) := p c * (C (mu ℤ c b) * X ^ (r b - r c))
  have shape : inverseZ Q M = -(∑ c ∈ Finset.univ, f c) := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M * ∑ c ∈ Icc o b, f c at form
    rw [form, hr, univ_eq]
    ring
  have f_rk1 (c : FlatP M) (hc : r c = 1) : f c = -(C (mu ℤ c b) * X ^ 2) := by
    have q1 : Q (M.restrict (c.val : Set (Fin n))) = 1 := inverseKL_of_rank_one hQ (lp c) hc
    simp only [f, p, hc, rb, q1, pow_one, mul_one, neg_one_mul, Nat.reduceSub]
  have f_rk2 (c : FlatP M) (hc : r c = 2) : f c = -(C (mu ℤ o c) * X) := by
    have q2 : Q (M.restrict (c.val : Set (Fin n))) = C ((characteristic (M.restrict (c.val : Set (Fin n)))).coeff 0) :=
      inverseKL_rank_two hQ (lp c) hc
    have hchi : (characteristic (M.restrict (c.val : Set (Fin n)))).coeff 0 = mu ℤ o c := by
      have h := chi0 o' c (by rw [ho_eq]; exact lo c)
      dsimp only at h
      rw [ho_eq, ho, Finset.coe_empty, Matroid.contract_empty] at h
      exact h
    have mcb : mu ℤ c b = -1 := cover_mu r strict (hi c) (by omega)
    dsimp only [f, p]
    rw [hc, rb, q2, hchi, mcb]
    simp only [Nat.reduceSub, pow_one, map_neg, map_one]
    ring
  have f_b : f b = -Q M := by
    dsimp only [f, p]
    rw [rb, hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self, Nat.sub_self,
      mu_self, pow_zero, map_one, mul_one]
    ring
  have c2 : (inverseZ Q M).coeff 2 = ∑ c ∈ flatsRk M 1, mu ℤ c b := by
    rw [shape, coeff_neg, finsetSum_coeff]
    have subs : (∑ c ∈ flatsRk M 1, (f c).coeff 2) = ∑ c ∈ Finset.univ, (f c).coeff 2 := by
      refine sum_subset (subset_univ _) fun c _ hc1 => ?_
      have hne1 : r c ≠ 1 := fun h => hc1 (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hle : r c ≤ 3 := by have := strict.monotone (hi c); omega
      by_cases h0 : r c = 0
      · have hco : c = o := (eq_of_le_of_flatRk_eq M (lo c) (by change r o = r c; omega)).symm
        subst hco
        simp only [f, p, ro, rb, pow_zero, one_mul, Nat.sub_zero, ho, Finset.coe_empty,
          Matroid.restrict_empty, (hQ _ emptyOn_loopless).1 rankNat_emptyOn, coeff_C_mul,
          coeff_X_pow]
        norm_num
      · have hdeg : (f c).natDegree < 2 := by
          let R := M.restrict (c.val : Set (Fin n))
          have qp : 2 * (Q R).natDegree < r c := (hQ R (lp c)).2.1 (by change 0 < r c; omega)
          have m := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
          simp only [map_pow, map_neg, map_one] at m
          change (p c).natDegree ≤ (Q R).natDegree at m
          have mon := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
          have mult : (f c).natDegree ≤ (p c).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
            natDegree_mul_le
          omega
        exact coeff_eq_zero_of_natDegree_lt hdeg
    rw [← subs, ← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [f_rk1 c (mem_filter.mp hc).2, coeff_neg, coeff_C_mul, coeff_X_pow_self, mul_one, neg_neg]
  have c1 : (inverseZ Q M).coeff 1 = (Q M).coeff 1 + ∑ c ∈ flatsRk M 2, mu ℤ o c := by
    rw [shape, coeff_neg, finsetSum_coeff]
    have hb_not : b ∉ flatsRk M 2 := by
      intro h
      have h2 : r b = 2 := (mem_filter.mp h).2
      omega
    have subs : (∑ c ∈ insert b (flatsRk M 2), (f c).coeff 1) = ∑ c ∈ Finset.univ, (f c).coeff 1 := by
      refine sum_subset (subset_univ _) fun c _ hnot => ?_
      have hneb : c ≠ b := fun h => hnot (mem_insert.mpr (Or.inl h))
      have hne2 : r c ≠ 2 := fun h => hnot (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hlt : r c < 3 := by
        have := strict (lt_of_le_of_ne (hi c) hneb)
        omega
      rw [show f c = (p c * C (mu ℤ c b)) * X ^ (r b - r c) by dsimp only [f]; ring,
        coeff_mul_X_pow', if_neg (by omega)]
    rw [← subs, sum_insert hb_not, f_b, coeff_neg, neg_add, neg_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun c hc => ?_
    rw [f_rk2 c (mem_filter.mp hc).2, coeff_neg, coeff_C_mul, coeff_X_one, mul_one, neg_neg]
  have pal := congrArg (fun g : Polynomial ℤ => g.coeff 1) (inverseZ_palindromic Q hQ M hm)
  rw [hr, coeff_reverseAt, if_pos (by decide), show 3 - 1 = 2 by decide, c1, c2] at pal
  have sum_p : (∑ c ∈ flatsRk M 1, mu ℤ c b) =
      (∑ c ∈ flatsRk M 1, ∑ d ∈ flatsRk M 2, if c ≤ d then (1 : ℤ) else 0) - ((flatsRk M 1).card : ℤ) := by
    have h1 : ∀ c ∈ flatsRk M 1, mu ℤ c b =
        (∑ d ∈ flatsRk M 2, if c ≤ d then (1 : ℤ) else 0) - 1 := by
      intro c hc
      have rc : r c = 1 := (mem_filter.mp hc).2
      have hmu := (rank_two_intervals r strict c b (hi c) rc (by omega)).2.2.2.1
      rw [hmu]
      congr 1
      have hfilt : (Icc c b).filter (fun d => r d = 2) = (flatsRk M 2).filter (fun d => c ≤ d) := by
        ext d
        simp [flatsRk, r, mem_filter, mem_Icc, hi d]
        tauto
      rw [hfilt, sum_boole]
    rw [sum_congr rfl h1, sum_sub_distrib]
    simp
  have sum_l : (∑ d ∈ flatsRk M 2, mu ℤ o d) =
      (∑ d ∈ flatsRk M 2, ∑ c ∈ flatsRk M 1, if c ≤ d then (1 : ℤ) else 0) - ((flatsRk M 2).card : ℤ) := by
    have h1 : ∀ d ∈ flatsRk M 2, mu ℤ o d =
        (∑ c ∈ flatsRk M 1, if c ≤ d then (1 : ℤ) else 0) - 1 := by
      intro d hd
      have rd : r d = 2 := (mem_filter.mp hd).2
      have hmu := (rank_two_intervals r strict o d (lo d) ro (by omega)).2.2.2.1
      rw [hmu]
      congr 1
      have hfilt : (Icc o d).filter (fun c => r c = 1) = (flatsRk M 1).filter (fun c => c ≤ d) := by
        ext c
        simp [flatsRk, r, mem_filter, mem_Icc, lo c]
        tauto
      rw [hfilt, sum_boole]
    rw [sum_congr rfl h1, sum_sub_distrib]
    simp
  rw [sum_p, sum_l, sum_comm] at pal
  linarith

/-! ## Step 2: Exact rank-four coefficient identities -/

lemma rank_four_identities {Q : FiniteMatroid n → Polynomial ℤ} (hQ : IsInverseKLFamily Q)
    {M : FiniteMatroid n} (hm : M.Loopless) (hr : rankNat M = 4) :
    let Y := inverseZ Q M
    let P := flatsRk M 1
    let L := flatsRk M 2
    let H := flatsRk M 3
    let k (ℓ : FlatP M) := (H.filter (ℓ ≤ ·)).card
    Y.coeff 0 = (characteristic M).coeff 0 ∧
    Y.coeff 2 - Y.coeff 1 = (L.card : ℤ) - (P.card : ℤ) ∧
    (Y.coeff 1 - Y.coeff 0) - (Y.coeff 2 - Y.coeff 1) =
      (∑ ℓ ∈ L, ((k ℓ : ℤ) - 2)) + (P.card : ℤ) - (H.card : ℤ) + 1 := by
  let r := flatRk M
  let P := flatsRk M 1
  let L := flatsRk M 2
  let H := flatsRk M 3
  let m (ℓ : FlatP M) := (P.filter (· ≤ ℓ)).card
  let k (ℓ : FlatP M) := (H.filter (ℓ ≤ ·)).card
  let s (h : FlatP M) := (P.filter (· ≤ h)).card
  let l (h : FlatP M) := (L.filter (· ≤ h)).card
  let p (c : FlatP M) := (-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o, b, ho, hb, lo, hi, strict, _, _, form⟩ := family_flat_formula Q hQ M hm
  change StrictMono r at strict
  obtain ⟨o', b', ho', hb', _, _, _, _, chi0, _, _⟩ := flat_calculus M hm
  have ho_eq : o' = o := Subtype.ext (ho'.trans ho.symm)
  have hb_eq : b' = b := Subtype.ext (hb'.trans hb.symm)
  have ro : r o = 0 := by simp [r, flatRk, ho]
  have rb : r b = 4 := by simpa [r, flatRk, hb, rankNat] using hr
  have univ_eq : Icc o b = Finset.univ := Icc_eq_univ_of_bounds lo hi
  have lp (c : FlatP M) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have := hm
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  let f (c : FlatP M) := p c * (C (mu ℤ c b) * X ^ (r b - r c))
  have shape : inverseZ Q M = ∑ c ∈ Finset.univ, f c := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M * ∑ c ∈ Icc o b, f c at form
    rw [form, hr, univ_eq]
    ring
  have hmu_ol (ℓ : FlatP M) (hℓ : ℓ ∈ L) : mu ℤ o ℓ = (m ℓ : ℤ) - 1 := by
    have rℓ : r ℓ = 2 := (mem_filter.mp hℓ).2
    have hmu := (rank_two_intervals r strict o ℓ (lo ℓ) ro (by omega)).2.2.2.1
    rw [hmu]
    congr 1
    exact_mod_cast congrArg Finset.card (by
      ext c
      simp [P, flatsRk, r, mem_filter, mem_Icc, lo c]
      tauto : (Icc o ℓ).filter (fun c => r c = 1) = P.filter (· ≤ ℓ))
  have hmu_lb (ℓ : FlatP M) (hℓ : ℓ ∈ L) : mu ℤ ℓ b = (k ℓ : ℤ) - 1 := by
    have rℓ : r ℓ = 2 := (mem_filter.mp hℓ).2
    have hmu := (rank_two_intervals r strict ℓ b (hi ℓ) rℓ (by omega)).2.2.2.1
    rw [hmu]
    congr 1
    exact_mod_cast congrArg Finset.card (by
      ext c
      simp [H, flatsRk, r, mem_filter, mem_Icc, hi c]
      tauto : (Icc ℓ b).filter (fun c => r c = 3) = H.filter (ℓ ≤ ·))
  have hmu_hb (h : FlatP M) (hh : h ∈ H) : mu ℤ h b = -1 :=
    cover_mu r strict (hi h) (by have : r h = 3 := (mem_filter.mp hh).2; omega)
  have deg_lt_of_rk (c : FlatP M) (hge : 2 ≤ r c) :
      (f c).natDegree ≤ 4 - r c + (r c - 1) / 2 := by
    let R := M.restrict (c.val : Set (Fin n))
    have qp : 2 * (Q R).natDegree < r c := (hQ R (lp c)).2.1 (by change 0 < r c; omega)
    have hm1 := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
    simp only [map_pow, map_neg, map_one] at hm1
    change (p c).natDegree ≤ (Q R).natDegree at hm1
    have mon := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
    have mult : (f c).natDegree ≤ (p c).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
      natDegree_mul_le
    omega
  have f_o : f o = C (mu ℤ o b) * X ^ 4 := by
    simp only [f, p, ro, rb, pow_zero, one_mul, Nat.sub_zero, ho, Finset.coe_empty,
      Matroid.restrict_empty, (hQ _ emptyOn_loopless).1 rankNat_emptyOn]
  have f_rk1 (c : FlatP M) (hc : r c = 1) : f c = -(C (mu ℤ c b) * X ^ 3) := by
    have q1 : Q (M.restrict (c.val : Set (Fin n))) = 1 := inverseKL_of_rank_one hQ (lp c) hc
    simp only [f, p, hc, rb, q1, pow_one, mul_one, neg_one_mul, Nat.reduceSub]
  have f_rk2 (ℓ : FlatP M) (hℓ : ℓ ∈ L) : f ℓ = C (mu ℤ o ℓ * mu ℤ ℓ b) * X ^ 2 := by
    have rℓ : r ℓ = 2 := (mem_filter.mp hℓ).2
    have q2 : Q (M.restrict (ℓ.val : Set (Fin n))) = C ((characteristic (M.restrict (ℓ.val : Set (Fin n)))).coeff 0) :=
      inverseKL_rank_two hQ (lp ℓ) rℓ
    have hchi : (characteristic (M.restrict (ℓ.val : Set (Fin n)))).coeff 0 = mu ℤ o ℓ := by
      have h := chi0 o' ℓ (by rw [ho_eq]; exact lo ℓ)
      dsimp only at h
      rw [ho_eq, ho, Finset.coe_empty, Matroid.contract_empty] at h
      exact h
    dsimp only [f, p]
    rw [rℓ, rb, q2, hchi, map_mul]
    simp only [Nat.reduceSub]
    ring
  have f_rk3 (h : FlatP M) (hh : h ∈ H) : f h = Q (M.restrict (h.val : Set (Fin n))) * X := by
    have rh : r h = 3 := (mem_filter.mp hh).2
    dsimp only [f, p]
    rw [rh, rb, hmu_hb h hh]
    simp only [Nat.reduceSub, pow_one, map_neg, map_one]
    ring
  have pal := inverseZ_palindromic Q hQ M hm
  have symm (j : ℕ) (hj : j ≤ 4) : (inverseZ Q M).coeff (4 - j) = (inverseZ Q M).coeff j := by
    have e := congrArg (fun g : Polynomial ℤ => g.coeff j) pal
    rw [hr, coeff_reverseAt, if_pos hj] at e
    exact e
  have c4 : (inverseZ Q M).coeff 4 = mu ℤ o b := by
    rw [shape, finsetSum_coeff, sum_eq_single o]
    · rw [f_o, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro c _ hne
      have hgt : 0 < r c := by have := strict (lt_of_le_of_ne (lo c) (Ne.symm hne)); omega
      by_cases h1 : r c = 1
      · rw [f_rk1 c h1, coeff_neg, coeff_C_mul, coeff_X_pow]
        norm_num
      · exact coeff_eq_zero_of_natDegree_lt (by
          have hle : r c ≤ 4 := by have := strict.monotone (hi c); omega
          have := deg_lt_of_rk c (by omega)
          omega)
    · intro h
      exact False.elim (h (mem_univ o))
  have c0 : (inverseZ Q M).coeff 0 = mu ℤ o b := (symm 0 (by decide)).symm.trans c4
  have hchiM : (characteristic M).coeff 0 = mu ℤ o b := by
    have h := chi0 o' b' (by rw [ho_eq, hb_eq]; exact lo b)
    dsimp only at h
    rw [ho_eq, hb_eq, ho, hb, Finset.coe_empty, Set.Finite.coe_toFinset,
      Matroid.restrict_ground_eq_self, Matroid.contract_empty] at h
    exact h
  have c3 : (inverseZ Q M).coeff 3 = ∑ c ∈ P, (-mu ℤ c b) := by
    rw [shape, finsetSum_coeff]
    have subs : (∑ c ∈ P, (f c).coeff 3) = ∑ c ∈ Finset.univ, (f c).coeff 3 := by
      refine sum_subset (subset_univ _) fun c _ hcP => ?_
      have hne1 : r c ≠ 1 := fun h => hcP (mem_filter.mpr ⟨mem_univ _, h⟩)
      by_cases h0 : r c = 0
      · have hco : c = o := (eq_of_le_of_flatRk_eq M (lo c) (by change r o = r c; omega)).symm
        subst hco
        rw [f_o, coeff_C_mul, coeff_X_pow]
        norm_num
      · exact coeff_eq_zero_of_natDegree_lt (by
          have hle : r c ≤ 4 := by have := strict.monotone (hi c); omega
          have := deg_lt_of_rk c (by omega)
          omega)
    rw [← subs]
    refine sum_congr rfl fun c hc => ?_
    rw [f_rk1 c (mem_filter.mp hc).2, coeff_neg, coeff_C_mul, coeff_X_pow_self, mul_one]
  have c1 : (inverseZ Q M).coeff 1 = ∑ c ∈ P, (-mu ℤ c b) := (symm 1 (by decide)).symm.trans c3
  have disLH : Disjoint L H := disjoint_left.mpr fun c hc1 hc2 => by
    have h1 : r c = 2 := (mem_filter.mp hc1).2
    have h2 : r c = 3 := (mem_filter.mp hc2).2
    omega
  have c2 : (inverseZ Q M).coeff 2 =
      (∑ ℓ ∈ L, ((m ℓ : ℤ) - 1) * ((k ℓ : ℤ) - 1)) + ∑ h ∈ H, ((l h : ℤ) - (s h : ℤ)) := by
    rw [shape, finsetSum_coeff]
    have subs : (∑ c ∈ L ∪ H, (f c).coeff 2) = ∑ c ∈ Finset.univ, (f c).coeff 2 := by
      refine sum_subset (subset_univ _) fun c _ hnot => ?_
      have hne2 : r c ≠ 2 := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hne3 : r c ≠ 3 := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hle : r c ≤ 4 := by have := strict.monotone (hi c); omega
      by_cases h0 : r c = 0
      · have hco : c = o := (eq_of_le_of_flatRk_eq M (lo c) (by change r o = r c; omega)).symm
        subst hco
        rw [f_o, coeff_C_mul, coeff_X_pow]
        norm_num
      · by_cases h1 : r c = 1
        · rw [f_rk1 c h1, coeff_neg, coeff_C_mul, coeff_X_pow]
          norm_num
        · exact coeff_eq_zero_of_natDegree_lt (by have := deg_lt_of_rk c (by omega); omega)
    rw [← subs, sum_union disLH]
    congr 1
    · refine sum_congr rfl fun ℓ hℓ => ?_
      rw [f_rk2 ℓ hℓ, coeff_C_mul, coeff_X_pow_self, mul_one, hmu_ol ℓ hℓ, hmu_lb ℓ hℓ]
    · refine sum_congr rfl fun h hh => ?_
      have rh : r h = 3 := (mem_filter.mp hh).2
      rw [f_rk3 h hh, coeff_mul_X, inverseKL_rank_three_coeff_one hQ (lp h) rh,
        restrict_flatsRk_card M h 2, restrict_flatsRk_card M h 1]
  -- Möbius inversion at each point p ∈ P
  have neg_mu_p (q : FlatP M) (hq : q ∈ P) :
      -mu ℤ q b = (∑ ℓ ∈ L.filter (q ≤ ·), ((k ℓ : ℤ) - 1)) - ((H.filter (q ≤ ·)).card : ℤ) + 1 := by
    have rq : r q = 1 := (mem_filter.mp hq).2
    have hne : q ≠ b := fun h => by rw [h, rb] at rq; omega
    have hsum := sum_Icc_mu_left q b
    rw [if_neg hne] at hsum
    have hpart : Icc q b = insert q (insert b (L.filter (q ≤ ·) ∪ H.filter (q ≤ ·))) := by
      ext c
      simp only [L, H, flatsRk, mem_Icc, mem_insert, mem_union, mem_filter, mem_univ, true_and,
        hi c, and_true]
      constructor
      · intro hqc
        by_cases h1 : c = q
        · exact Or.inl h1
        by_cases h2 : c = b
        · exact Or.inr (Or.inl h2)
        have hgt : 1 < r c := by have := strict (lt_of_le_of_ne hqc (Ne.symm h1)); omega
        have hlt : r c < 4 := by have := strict (lt_of_le_of_ne (hi c) h2); omega
        have hor : r c = 2 ∨ r c = 3 := by omega
        rcases hor with h23 | h23
        · exact Or.inr (Or.inr (Or.inl ⟨h23, hqc⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h23, hqc⟩))
      · rintro (rfl | rfl | ⟨_, h⟩ | ⟨_, h⟩)
        · exact le_rfl
        · exact hi q
        · exact h
        · exact h
    have hq_not : q ∉ insert b (L.filter (q ≤ ·) ∪ H.filter (q ≤ ·)) := by
      simp only [mem_insert, mem_union, mem_filter, L, H, flatsRk, mem_univ, true_and]
      rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact hne h
      · change r q = 2 at h; omega
      · change r q = 3 at h; omega
    have hb_not : b ∉ L.filter (q ≤ ·) ∪ H.filter (q ≤ ·) := by
      simp only [mem_union, mem_filter, L, H, flatsRk, mem_univ, true_and]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · change r b = 2 at h; omega
      · change r b = 3 at h; omega
    have hdis : Disjoint (L.filter (q ≤ ·)) (H.filter (q ≤ ·)) :=
      disLH.mono (filter_subset _ _) (filter_subset _ _)
    rw [hpart, sum_insert hq_not, sum_insert hb_not, sum_union hdis, mu_self] at hsum
    have hL : (∑ ℓ ∈ L.filter (q ≤ ·), mu ℤ ℓ b) = ∑ ℓ ∈ L.filter (q ≤ ·), ((k ℓ : ℤ) - 1) :=
      sum_congr rfl fun ℓ hℓ => hmu_lb ℓ (mem_filter.mp hℓ).1
    have hH : (∑ h ∈ H.filter (q ≤ ·), mu ℤ h b) = -((H.filter (q ≤ ·)).card : ℤ) := by
      calc (∑ h ∈ H.filter (q ≤ ·), mu ℤ h b) = ∑ _h ∈ H.filter (q ≤ ·), (-1 : ℤ) :=
            sum_congr rfl fun h hh => hmu_hb h (mem_filter.mp hh).1
        _ = -((H.filter (q ≤ ·)).card : ℤ) := by simp
    rw [hL, hH] at hsum
    linarith
  have c1_expand : (inverseZ Q M).coeff 1 =
      (∑ ℓ ∈ L, (m ℓ : ℤ) * ((k ℓ : ℤ) - 1)) - (∑ h ∈ H, (s h : ℤ)) + (P.card : ℤ) := by
    rw [c1, sum_congr rfl neg_mu_p, sum_add_distrib, sum_sub_distrib]
    have h1 : (∑ q ∈ P, ∑ ℓ ∈ L.filter (q ≤ ·), ((k ℓ : ℤ) - 1)) =
        ∑ ℓ ∈ L, (m ℓ : ℤ) * ((k ℓ : ℤ) - 1) := by
      calc (∑ q ∈ P, ∑ ℓ ∈ L.filter (q ≤ ·), ((k ℓ : ℤ) - 1))
          = ∑ q ∈ P, ∑ ℓ ∈ L, if q ≤ ℓ then ((k ℓ : ℤ) - 1) else 0 :=
            sum_congr rfl fun q _ => by rw [sum_filter]
        _ = ∑ ℓ ∈ L, ∑ q ∈ P, if q ≤ ℓ then ((k ℓ : ℤ) - 1) else 0 := sum_comm
        _ = ∑ ℓ ∈ L, (m ℓ : ℤ) * ((k ℓ : ℤ) - 1) := by
            refine sum_congr rfl fun ℓ _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (∑ q ∈ P, ((H.filter (q ≤ ·)).card : ℤ)) = ∑ h ∈ H, (s h : ℤ) := by
      calc (∑ q ∈ P, ((H.filter (q ≤ ·)).card : ℤ))
          = ∑ q ∈ P, ∑ h ∈ H, if q ≤ h then (1 : ℤ) else 0 :=
            sum_congr rfl fun q _ => by simp [sum_boole]
        _ = ∑ h ∈ H, ∑ q ∈ P, if q ≤ h then (1 : ℤ) else 0 := sum_comm
        _ = ∑ h ∈ H, (s h : ℤ) := sum_congr rfl fun h _ => by simp [s, sum_boole]
    rw [h1, h2]
    simp
  have sum_lh_eq : (∑ h ∈ H, (l h : ℤ)) = ∑ ℓ ∈ L, (k ℓ : ℤ) := by
    calc (∑ h ∈ H, (l h : ℤ))
        = ∑ h ∈ H, ∑ ℓ ∈ L, if ℓ ≤ h then (1 : ℤ) else 0 :=
          sum_congr rfl fun h _ => by simp [l, sum_boole]
      _ = ∑ ℓ ∈ L, ∑ h ∈ H, if ℓ ≤ h then (1 : ℤ) else 0 := sum_comm
      _ = ∑ ℓ ∈ L, (k ℓ : ℤ) := sum_congr rfl fun ℓ _ => by simp [k, sum_boole]
  have diff21 : (inverseZ Q M).coeff 2 - (inverseZ Q M).coeff 1 = (L.card : ℤ) - (P.card : ℤ) := by
    rw [c2, c1_expand, sum_sub_distrib, sum_lh_eq]
    have hsub : (∑ ℓ ∈ L, ((m ℓ : ℤ) - 1) * ((k ℓ : ℤ) - 1)) -
        (∑ ℓ ∈ L, (m ℓ : ℤ) * ((k ℓ : ℤ) - 1)) + ∑ ℓ ∈ L, (k ℓ : ℤ) = (L.card : ℤ) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      calc (∑ ℓ ∈ L, ((((m ℓ : ℤ) - 1) * ((k ℓ : ℤ) - 1) - (m ℓ : ℤ) * ((k ℓ : ℤ) - 1)) + (k ℓ : ℤ)))
          = ∑ _ℓ ∈ L, (1 : ℤ) := sum_congr rfl fun _ _ => by ring
        _ = (L.card : ℤ) := by simp
    linarith
  -- Möbius inversion at bottom o
  have diff10 : (inverseZ Q M).coeff 1 - (inverseZ Q M).coeff 0 =
      (∑ ℓ ∈ L, ((k ℓ : ℤ) - 1)) - (H.card : ℤ) + 1 := by
    have hne : o ≠ b := fun h => by rw [h, rb] at ro; omega
    have hsum := sum_Icc_mu_left o b
    rw [if_neg hne, univ_eq] at hsum
    have hpart : (Finset.univ : Finset (FlatP M)) = insert o (insert b (P ∪ (L ∪ H))) := by
      ext c
      simp only [P, L, H, flatsRk, mem_univ, mem_insert, mem_union, mem_filter, true_and,
        true_iff]
      by_cases h1 : c = o
      · exact Or.inl h1
      by_cases h2 : c = b
      · exact Or.inr (Or.inl h2)
      have hgt : 0 < r c := by have := strict (lt_of_le_of_ne (lo c) (Ne.symm h1)); omega
      have hlt : r c < 4 := by have := strict (lt_of_le_of_ne (hi c) h2); omega
      change c = o ∨ c = b ∨ r c = 1 ∨ r c = 2 ∨ r c = 3
      omega
    have ho_not : o ∉ insert b (P ∪ (L ∪ H)) := by
      simp only [mem_insert, mem_union, P, L, H, flatsRk, mem_filter, mem_univ, true_and]
      rintro (h | h | h | h)
      · exact hne h
      · change r o = 1 at h; omega
      · change r o = 2 at h; omega
      · change r o = 3 at h; omega
    have hb_not : b ∉ P ∪ (L ∪ H) := by
      simp only [mem_union, P, L, H, flatsRk, mem_filter, mem_univ, true_and]
      rintro (h | h | h)
      · change r b = 1 at h; omega
      · change r b = 2 at h; omega
      · change r b = 3 at h; omega
    have disP : Disjoint P (L ∪ H) := disjoint_left.mpr fun c hc1 hc2 => by
      have h1 : r c = 1 := (mem_filter.mp hc1).2
      rcases mem_union.mp hc2 with h2 | h3
      · have : r c = 2 := (mem_filter.mp h2).2; omega
      · have : r c = 3 := (mem_filter.mp h3).2; omega
    rw [hpart, sum_insert ho_not, sum_insert hb_not, sum_union disP, sum_union disLH, mu_self] at hsum
    have hP : (∑ q ∈ P, mu ℤ q b) = -(inverseZ Q M).coeff 1 := by
      rw [c1, ← sum_neg_distrib]
      simp
    have hL : (∑ ℓ ∈ L, mu ℤ ℓ b) = ∑ ℓ ∈ L, ((k ℓ : ℤ) - 1) := sum_congr rfl hmu_lb
    have hH : (∑ h ∈ H, mu ℤ h b) = -(H.card : ℤ) := by
      calc (∑ h ∈ H, mu ℤ h b) = ∑ _h ∈ H, (-1 : ℤ) := sum_congr rfl hmu_hb
        _ = -(H.card : ℤ) := by simp
    rw [← c0, hP, hL, hH] at hsum
    linarith
  have hLsub : (∑ ℓ ∈ L, ((k ℓ : ℤ) - 1)) - (L.card : ℤ) = ∑ ℓ ∈ L, ((k ℓ : ℤ) - 2) := by
    rw [show (L.card : ℤ) = ∑ _ℓ ∈ L, (1 : ℤ) by simp, ← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => by ring
  refine ⟨c0.trans hchiM.symm, diff21, ?_⟩
  linarith

/-! ## Step 3: Sign of the constant term of the characteristic polynomial -/

lemma sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) {e : α} (he : e ∉ s) (f : Finset α → β) :
    (∑ A ∈ (insert e s).powerset, f A) = ∑ B ∈ s.powerset, (f B + f (insert e B)) := by
  rw [Finset.powerset_insert, sum_union]
  · rw [sum_image, ← sum_add_distrib]
    intro B₁ hB₁ B₂ hB₂ hEq
    have he1 : e ∉ B₁ := fun h => he (mem_powerset.mp hB₁ h)
    have he2 : e ∉ B₂ := fun h => he (mem_powerset.mp hB₂ h)
    have h := congrArg (fun t => t.erase e) hEq
    simpa [Finset.erase_insert he1, Finset.erase_insert he2] using h
  · rw [Finset.disjoint_left]
    intro A hA hImg
    obtain ⟨B, _, rfl⟩ := mem_image.mp hImg
    exact he (mem_powerset.mp hA (mem_insert_self e B))

lemma characteristic_coeff_zero_eq (M : FiniteMatroid n) :
    (characteristic M).coeff 0 =
      ∑ A ∈ M.E.toFinite.toFinset.powerset,
        if (M.eRk (A : Set (Fin n))).toNat = rankNat M then (-1 : ℤ) ^ A.card else 0 := by
  rw [characteristic_eq, finsetSum_coeff]
  refine sum_congr rfl fun A hA => ?_
  have hle : (M.eRk (A : Set (Fin n))).toNat ≤ rankNat M :=
    ENat.toNat_le_toNat (M.eRk_le_eRank _) (M.eRank_ne_top_iff.mpr inferInstance)
  have hcast : (-1 : Polynomial ℤ) ^ A.card = C ((-1 : ℤ) ^ A.card) := by simp
  rw [hcast, coeff_C_mul, coeff_X_pow]
  by_cases h : (M.eRk (A : Set (Fin n))).toNat = rankNat M
  · rw [if_pos h, if_pos (by omega), mul_one]
  · rw [if_neg h, if_neg (by omega), mul_zero]

lemma characteristic_coeff_zero_of_not_loopless (M : FiniteMatroid n) (h : ¬ M.Loopless) :
    (characteristic M).coeff 0 = 0 := by
  have hne : M.closure ∅ ≠ ∅ := by
    intro h0
    apply h
    rw [Matroid.loopless_iff, Matroid.loops, h0]
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hfE : f ∈ M.E.toFinite.toFinset :=
    M.E.toFinite.mem_toFinset.mpr (M.closure_subset_ground ∅ hf)
  let s := M.E.toFinite.toFinset.erase f
  have hE : M.E.toFinite.toFinset = insert f s := (Finset.insert_erase hfE).symm
  rw [characteristic_coeff_zero_eq, hE, sum_powerset_insert s (Finset.notMem_erase f _)]
  refine sum_eq_zero fun B hB => ?_
  have hfB : f ∉ B := fun hb => Finset.notMem_erase f _ (mem_powerset.mp hB hb)
  have hcl : M.closure ((insert f B : Finset (Fin n)) : Set (Fin n)) = M.closure (B : Set (Fin n)) := by
    apply Set.Subset.antisymm
    · rw [Finset.coe_insert]
      have hBE : (B : Set (Fin n)) ⊆ M.E := fun x hx =>
        M.E.toFinite.mem_toFinset.mp (Finset.mem_of_mem_erase (mem_powerset.mp hB hx))
      have h1 : f ∈ M.closure (B : Set (Fin n)) := M.closure_subset_closure (Set.empty_subset _) hf
      have hsub : insert f (B : Set (Fin n)) ⊆ M.closure (B : Set (Fin n)) :=
        Set.insert_subset h1 (M.subset_closure _ hBE)
      simpa only [Matroid.closure_closure] using M.closure_subset_closure hsub
    · exact M.closure_subset_closure (Finset.coe_subset.mpr (Finset.subset_insert f B))
  have hrk : M.eRk ((insert f B : Finset (Fin n)) : Set (Fin n)) = M.eRk (B : Set (Fin n)) := by
    rw [← Matroid.eRk_closure_eq, hcl, Matroid.eRk_closure_eq]
  rw [hrk, Finset.card_insert_of_notMem hfB]
  split_ifs <;> ring

lemma characteristic_coeff_zero_sign (N : FiniteMatroid n) (hN : N.Loopless) :
    0 < (-1 : ℤ) ^ rankNat N * (characteristic N).coeff 0 := by
  have aux : ∀ k : ℕ, ∀ M : FiniteMatroid n, M.E.toFinite.toFinset.card = k →
      M.Loopless → 0 < (-1 : ℤ) ^ rankNat M * (characteristic M).coeff 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro M hk hM
      let E := M.E.toFinite.toFinset
      by_cases hE0 : E = ∅
      · have hME : M.E = ∅ := by
          dsimp only [E] at hE0
          rw [← Set.Finite.coe_toFinset M.E.toFinite, hE0, Finset.coe_empty]
        have hMeq : M = Matroid.emptyOn (Fin n) := Matroid.ground_eq_empty_iff.mp hME
        subst hMeq
        rw [rankNat_emptyOn, characteristic_emptyOn]
        norm_num
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have heE : e ∈ M.E := M.E.toFinite.mem_toFinset.mp he
        let s := E.erase e
        have hs_not : e ∉ s := Finset.notMem_erase e E
        have hEs : E = insert e s := (Finset.insert_erase he).symm
        have hs_card : s.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem he
        have hs_coe : (s : Set (Fin n)) = M.E \ {e} := by
          ext x
          simp only [s, E, Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset,
            Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        let Md := M.delete {e}
        let Mc := M.contract {e}
        have hMd_eq : Md = M.restrict (M.E \ {e}) := Matroid.delete_eq_restrict M {e}
        have hMd_E : Md.E.toFinite.toFinset = s := by
          apply Finset.coe_injective
          rw [Set.Finite.coe_toFinset, hs_coe, hMd_eq, Matroid.restrict_ground_eq]
        have hMc_E : Mc.E.toFinite.toFinset = s := by
          apply Finset.coe_injective
          rw [Set.Finite.coe_toFinset, hs_coe, Matroid.contract_ground]
        have he_rk : (M.eRk {e}).toNat = 1 := by
          have := hM
          rw [(Matroid.isNonloop_of_loopless heE).eRk_eq, ENat.toNat_one]
        have hMc_rk (B : Finset (Fin n)) (hB : B ⊆ s) :
            (Mc.eRk (B : Set (Fin n))).toNat + 1 = (M.eRk ((insert e B : Finset (Fin n)) : Set (Fin n))).toNat := by
          have hBs : (B : Set (Fin n)) ⊆ M.E \ {e} := by rw [← hs_coe]; exact Finset.coe_subset.mpr hB
          have hsub : insert e (B : Set (Fin n)) ⊆ M.E :=
            Set.insert_subset heE (hBs.trans Set.sdiff_subset)
          have hdif : insert e (B : Set (Fin n)) \ {e} = (B : Set (Fin n)) := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | hx, hne⟩
              · exact absurd rfl hne
              · exact hx
            · intro hx
              exact ⟨Or.inr hx, (hBs hx).2⟩
          have h := contract_rank_add M (F := {e}) (S := insert e (B : Set (Fin n)))
            (Set.singleton_subset_iff.mpr (Set.mem_insert e _)) hsub
          rw [hdif, he_rk] at h
          simpa only [Finset.coe_insert] using h
        have hrk_Mc : rankNat Mc + 1 = rankNat M := by
          have h := hMc_rk s (Finset.Subset.refl s)
          rw [← hEs, Set.Finite.coe_toFinset M.E.toFinite, hs_coe] at h
          rw [rankNat, rankNat, Matroid.eRank_def, Matroid.eRank_def, Matroid.contract_ground]
          exact h
        have hMd_rk (B : Finset (Fin n)) (hB : B ⊆ s) :
            (Md.eRk (B : Set (Fin n))).toNat = (M.eRk (B : Set (Fin n))).toNat := by
          have hBs : (B : Set (Fin n)) ⊆ M.E \ {e} := by rw [← hs_coe]; exact Finset.coe_subset.mpr hB
          rw [hMd_eq, M.restrict_eRk_eq hBs]
        have hMd_le : rankNat Md ≤ rankNat M := by
          have h := hMd_rk s (Finset.Subset.refl s)
          rw [hs_coe] at h
          have h1 : rankNat Md = (M.eRk (M.E \ {e})).toNat := by
            simpa only [rankNat, Matroid.eRank_def, hMd_eq, Matroid.restrict_ground_eq] using h
          rw [h1, rankNat, Matroid.eRank_def]
          exact ENat.toNat_le_toNat (M.eRk_mono Set.sdiff_subset) (eRk_ne_top M _)
        have hsplit : (characteristic M).coeff 0 =
            (∑ B ∈ s.powerset, if (M.eRk (B : Set (Fin n))).toNat = rankNat M then (-1 : ℤ) ^ B.card else 0) -
            (characteristic Mc).coeff 0 := by
          rw [characteristic_coeff_zero_eq M, characteristic_coeff_zero_eq Mc, hMc_E]
          change (∑ A ∈ E.powerset, _) = _
          rw [hEs, sum_powerset_insert s hs_not, sum_add_distrib, sub_eq_add_neg, ← sum_neg_distrib]
          congr 1
          refine sum_congr rfl fun B hB => ?_
          have hBs := mem_powerset.mp hB
          have heB : e ∉ B := fun h => hs_not (hBs h)
          rw [Finset.card_insert_of_notMem heB, ← hMc_rk B hBs, ← hrk_Mc]
          simp only [Nat.add_right_cancel_iff]
          split_ifs <;> ring
        rcases lt_or_eq_of_le hMd_le with hcoloop | hnoncoloop
        · -- Coloop case: sum over B ⊆ s is 0, and Mc is loopless
          have hsum0 : (∑ B ∈ s.powerset,
              if (M.eRk (B : Set (Fin n))).toNat = rankNat M then (-1 : ℤ) ^ B.card else 0) = 0 := by
            refine sum_eq_zero fun B hB => ?_
            have hBs := mem_powerset.mp hB
            have hle1 : (Md.eRk (B : Set (Fin n))).toNat ≤ rankNat Md :=
              ENat.toNat_le_toNat (Md.eRk_le_eRank _) (Md.eRank_ne_top_iff.mpr inferInstance)
            rw [hMd_rk B hBs] at hle1
            rw [if_neg (by omega)]
          have hMc_loopless : Mc.Loopless := by
            rw [Matroid.loopless_iff, Matroid.loops]
            by_contra hne
            obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
            have hfMc : f ∈ Mc.E := Mc.closure_subset_ground ∅ hf
            have hfe : f ∈ M.E ∧ f ≠ e := by
              simpa [Mc, Matroid.contract_ground] using hfMc
            have hMc_f0 : (Mc.eRk {f}).toNat = 0 := by
              have hsub : ({f} : Set (Fin n)) ⊆ Mc.closure ∅ := Set.singleton_subset_iff.mpr hf
              have hle : Mc.eRk {f} ≤ 0 := by
                calc Mc.eRk {f} ≤ Mc.eRk (Mc.closure ∅) := Mc.eRk_mono hsub
                  _ = Mc.eRk ∅ := Mc.eRk_closure_eq ∅
                  _ = 0 := Mc.eRk_empty
              rw [le_zero_iff.mp hle, ENat.toNat_zero]
            have hfs : ({f} : Finset (Fin n)) ⊆ s := by
              intro x hx
              rw [mem_singleton.mp hx]
              exact Finset.mem_erase.mpr ⟨hfe.2, M.E.toFinite.mem_toFinset.mpr hfe.1⟩
            have hMef := hMc_rk {f} hfs
            rw [Finset.coe_singleton, hMc_f0, zero_add] at hMef
            have hf_rk : M.eRk {f} = 1 := by
              have := hM
              exact (Matroid.isNonloop_of_loopless hfe.1).eRk_eq
            have hle_ef : M.eRk ((insert e ({f} : Finset (Fin n)) : Finset (Fin n)) : Set (Fin n)) ≤ M.eRk {f} := by
              rw [← eRk_natCast_toNat M _, hf_rk, ← hMef]
              norm_num
            have hcl_eq := (M.isRkFinite_of_finite (Set.toFinite {f})).closure_eq_closure_of_subset_of_eRk_ge_eRk
              (by rw [Finset.coe_insert, Finset.coe_singleton]; exact Set.subset_insert e {f}) hle_ef
            have he_in : e ∈ M.closure (M.E \ {e}) := by
              have h1 : e ∈ M.closure ((insert e ({f} : Finset (Fin n)) : Finset (Fin n)) : Set (Fin n)) :=
                M.subset_closure _ (by
                  rw [Finset.coe_insert, Finset.coe_singleton]
                  exact Set.insert_subset heE (Set.singleton_subset_iff.mpr hfe.1))
                  (by simp)
              rw [← hcl_eq] at h1
              exact M.closure_subset_closure (Set.singleton_subset_iff.mpr hfe) h1
            have hEsub : M.E ⊆ M.closure (M.E \ {e}) := by
              intro x hx
              by_cases hxe : x = e
              · exact hxe ▸ he_in
              · exact M.subset_closure _ Set.sdiff_subset ⟨hx, hxe⟩
            have hrk_eq : M.eRk M.E ≤ M.eRk (M.E \ {e}) := by
              calc M.eRk M.E ≤ M.eRk (M.closure (M.E \ {e})) := M.eRk_mono hEsub
                _ = M.eRk (M.E \ {e}) := M.eRk_closure_eq _
            have hge : rankNat M ≤ rankNat Md := by
              have h := hMd_rk s (Finset.Subset.refl s)
              rw [hs_coe] at h
              have h1 : rankNat Md = (M.eRk (M.E \ {e})).toNat := by
                simpa only [rankNat, Matroid.eRank_def, hMd_eq, Matroid.restrict_ground_eq] using h
              rw [h1, rankNat, Matroid.eRank_def]
              exact ENat.toNat_le_toNat hrk_eq (eRk_ne_top M _)
            omega
          have ihMc := ih s.card hs_card Mc (congrArg Finset.card hMc_E) hMc_loopless
          rw [hsplit, hsum0, zero_sub, ← hrk_Mc, pow_succ]
          linarith
        · -- Non-coloop case: rankNat Md = rankNat M
          have hsumMd : (∑ B ∈ s.powerset,
              if (M.eRk (B : Set (Fin n))).toNat = rankNat M then (-1 : ℤ) ^ B.card else 0) =
              (characteristic Md).coeff 0 := by
            rw [characteristic_coeff_zero_eq Md, hMd_E]
            refine sum_congr rfl fun B hB => ?_
            rw [hMd_rk B (mem_powerset.mp hB), hnoncoloop]
          have hMd_loopless : Md.Loopless := by
            have := hM
            rw [hMd_eq]
            exact (M.restrict_isRestriction _ Set.sdiff_subset).loopless
          have ihMd := ih s.card hs_card Md (congrArg Finset.card hMd_E) hMd_loopless
          have hMc_nonneg : 0 ≤ (-1 : ℤ) ^ rankNat Mc * (characteristic Mc).coeff 0 := by
            by_cases hMcL : Mc.Loopless
            · exact (ih s.card hs_card Mc (congrArg Finset.card hMc_E) hMcL).le
            · rw [characteristic_coeff_zero_of_not_loopless Mc hMcL, mul_zero]
          rw [hsplit, hsumMd]
          have hsign : (-1 : ℤ) ^ rankNat M * ((characteristic Md).coeff 0 - (characteristic Mc).coeff 0) =
              (-1 : ℤ) ^ rankNat Md * (characteristic Md).coeff 0 +
              (-1 : ℤ) ^ rankNat Mc * (characteristic Mc).coeff 0 := by
            rw [hnoncoloop, ← hrk_Mc, pow_succ]
            ring
          linarith
  exact aux _ N rfl hN

/-! ## Step 4: de Bruijn–Erdős / Motzkin inequality `|P| ≤ |L|` in rank four -/

lemma points_le_lines_rank_four (M : FiniteMatroid n) (hm : M.Loopless) (hr : rankNat M = 4) :
    (flatsRk M 1).card ≤ (flatsRk M 2).card := by
  let P := flatsRk M 1
  let L := flatsRk M 2
  let ptsL (ℓ : FlatP M) := (P.filter (· ≤ ℓ)).card
  let degP (p : FlatP M) := (L.filter (p ≤ ·)).card
  obtain ⟨o, b, ho, hb, lo, hi, strict, _, _, _, _⟩ := flat_calculus M hm
  change StrictMono (flatRk M) at strict
  have ro : flatRk M o = 0 := by simp [flatRk, ho]
  have rb : flatRk M b = 4 := by simpa [flatRk, hb, rankNat] using hr
  have univ_eq : Icc o b = Finset.univ := Icc_eq_univ_of_bounds lo hi
  have close_pair_rk (p q : FlatP M) (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
      closeFlat M (p.val ∪ q.val) ∈ L := by
    have rp : flatRk M p = 1 := (mem_filter.mp hp).2
    have rq : flatRk M q = 1 := (mem_filter.mp hq).2
    obtain ⟨x, hx⟩ := rank_one_nonempty rq
    have hxE : x ∈ M.E := q.property.subset_ground hx
    have hxp : x ∉ p.val := fun h => hne (eq_of_le_of_flatRk_eq M (rank_one_le_of_mem hm rq hx h) (by omega)).symm
    have hcl_eq : M.closure ((p.val ∪ q.val : Finset (Fin n)) : Set (Fin n)) =
        M.closure ((insert x p.val : Finset (Fin n)) : Set (Fin n)) := by
      apply Set.Subset.antisymm
      · rw [Finset.coe_union]
        have hsub : (p.val : Set (Fin n)) ∪ (q.val : Set (Fin n)) ⊆ M.closure ((insert x p.val : Finset (Fin n)) : Set (Fin n)) := by
          refine Set.union_subset ?_ ?_
          · exact M.subset_closure_of_subset' (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
          · rw [← rank_one_closure_singleton hm rq hx]
            exact M.closure_subset_closure (by rw [Finset.coe_insert]; exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        simpa only [Matroid.closure_closure] using M.closure_subset_closure hsub
      · exact M.closure_subset_closure (Finset.coe_subset.mpr (Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left))
    have hrk : flatRk M (closeFlat M (p.val ∪ q.val)) = 2 := by
      have h1 : closeFlat M (p.val ∪ q.val) = closeFlat M (insert x p.val) := by
        apply Subtype.ext
        apply Finset.coe_injective
        rw [closeFlat_coe, closeFlat_coe, hcl_eq]
      rw [h1, closeFlat_insert_rank M hxE hxp, rp]
    exact mem_filter.mpr ⟨mem_univ _, hrk⟩
  have hle_inc (p ℓ : FlatP M) (hp : p ∈ P) (hℓ : ℓ ∈ L) (hnot : ¬ p ≤ ℓ) :
      ptsL ℓ ≤ degP p := by
    have rp : flatRk M p = 1 := (mem_filter.mp hp).2
    have rℓ : flatRk M ℓ = 2 := (mem_filter.mp hℓ).2
    refine Finset.card_le_card_of_injOn (fun q => closeFlat M (p.val ∪ q.val)) ?_ ?_
    · intro q hq
      obtain ⟨hqP, hqℓ⟩ := mem_filter.mp hq
      have hne : p ≠ q := fun h => hnot (h ▸ hqℓ)
      have hL := close_pair_rk p q hp hqP hne
      have hp_le : p ≤ closeFlat M (p.val ∪ q.val) :=
        Finset.subset_union_left.trans (subset_closeFlat M (by
          rw [Finset.coe_union]
          exact Set.union_subset p.property.subset_ground q.property.subset_ground))
      exact mem_filter.mpr ⟨hL, hp_le⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hq₁P, hq₁ℓ⟩ := mem_filter.mp hq₁
      obtain ⟨hq₂P, hq₂ℓ⟩ := mem_filter.mp hq₂
      have rq₁ : flatRk M q₁ = 1 := (mem_filter.mp hq₁P).2
      have rq₂ : flatRk M q₂ = 1 := (mem_filter.mp hq₂P).2
      let ℓ' := closeFlat M (p.val ∪ q₁.val)
      have hne_l : ℓ' ≠ ℓ := by
        intro h
        have hp_le : p ≤ ℓ' :=
          Finset.subset_union_left.trans (subset_closeFlat M (by
            rw [Finset.coe_union]
            exact Set.union_subset p.property.subset_ground q₁.property.subset_ground))
        exact hnot (h ▸ hp_le)
      let F : FlatP M := ⟨ℓ.val ∩ ℓ'.val, flat_inter M ℓ ℓ'⟩
      have hF_lt : F < ℓ := lt_of_le_of_ne Finset.inter_subset_left fun h => by
        have hsub : ℓ ≤ ℓ' := by
          intro x hx
          have : x ∈ F.val := h ▸ hx
          exact (Finset.mem_inter.mp this).2
        have hℓ'L : ℓ' ∈ L := close_pair_rk p q₁ hp hq₁P (fun h => hnot (h ▸ hq₁ℓ))
        have rℓ' : flatRk M ℓ' = 2 := (mem_filter.mp hℓ'L).2
        exact hne_l (eq_of_le_of_flatRk_eq M hsub (by omega)).symm
      have hrF : flatRk M F < 2 := by have := strict hF_lt; omega
      have hq₁F : q₁ ≤ F := Finset.subset_inter hq₁ℓ
        (Finset.subset_union_right.trans (subset_closeFlat M (by
          rw [Finset.coe_union]
          exact Set.union_subset p.property.subset_ground q₁.property.subset_ground)))
      have hq₂F : q₂ ≤ F := Finset.subset_inter hq₂ℓ
        (by
          show q₂.val ⊆ ℓ'.val
          rw [show ℓ' = closeFlat M (p.val ∪ q₂.val) from heq]
          exact Finset.subset_union_right.trans (subset_closeFlat M (by
            rw [Finset.coe_union]
            exact Set.union_subset p.property.subset_ground q₂.property.subset_ground)))
      have hrF1 : flatRk M F = 1 := by
        have := strict.monotone hq₁F
        omega
      exact (eq_of_le_of_flatRk_eq M hq₁F (by omega)).trans
        (eq_of_le_of_flatRk_eq M hq₂F (by omega)).symm
  have hpts_pos (ℓ : FlatP M) (hℓ : ℓ ∈ L) : 0 < ptsL ℓ := by
    have rℓ : flatRk M ℓ = 2 := (mem_filter.mp hℓ).2
    have h2 := two_flat_successors M o ℓ (lo ℓ) (by change flatRk M o + 2 ≤ flatRk M ℓ; omega)
    have hfilt : (Icc o ℓ).filter (fun c => flatRk M c = 1) = P.filter (· ≤ ℓ) := by
      ext c
      simp [P, flatsRk, flatRk, mem_filter, mem_Icc, lo c]
      tauto
    change 2 ≤ ((Icc o ℓ).filter (fun c => flatRk M c = flatRk M o + 1)).card at h2
    rw [ro, Nat.zero_add, hfilt] at h2
    dsimp only [ptsL]
    omega
  have hpts_lt (ℓ : FlatP M) (hℓ : ℓ ∈ L) : ptsL ℓ < P.card := by
    have rℓ : flatRk M ℓ = 2 := (mem_filter.mp hℓ).2
    have hex : ∃ x ∈ b.val, x ∉ ℓ.val := by
      by_contra! h
      have hle : b ≤ ℓ := h
      have := strict.monotone hle
      omega
    obtain ⟨x, hxb, hxℓ⟩ := hex
    let q := closeFlat M {x}
    have hqP : q ∈ P := mem_filter.mpr ⟨mem_univ _, rank_one_closeFlat_singleton hm (b.property.subset_ground hxb)⟩
    have hqnot : ¬ q ≤ ℓ := fun h => hxℓ (h (subset_closeFlat M
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (b.property.subset_ground hxb))
      (mem_singleton_self x)))
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (filter_subset _ _) |>.mpr
      ⟨q, hqP, by simp [hqnot]⟩)
  have hdeg_pos (p : FlatP M) (hp : p ∈ P) : 0 < degP p := by
    have rp : flatRk M p = 1 := (mem_filter.mp hp).2
    have h2 := two_flat_successors M p b (hi p) (by change flatRk M p + 2 ≤ flatRk M b; omega)
    have hfilt : (Icc p b).filter (fun c => flatRk M c = 2) = L.filter (p ≤ ·) := by
      ext c
      simp [L, flatsRk, flatRk, mem_filter, mem_Icc, hi c]
      tauto
    change 2 ≤ ((Icc p b).filter (fun c => flatRk M c = flatRk M p + 1)).card at h2
    rw [show flatRk M p + 1 = 2 by omega, hfilt] at h2
    dsimp only [degP]
    omega
  have hex_noninc (p : FlatP M) (hp : p ∈ P) : ∃ ℓ ∈ L, ¬ p ≤ ℓ := by
    have rp : flatRk M p = 1 := (mem_filter.mp hp).2
    have hex1 : ∃ x ∈ b.val, x ∉ p.val := by
      by_contra! h
      have := strict.monotone (show b ≤ p from h)
      omega
    obtain ⟨x, hxb, hxp⟩ := hex1
    let q₁ := closeFlat M {x}
    have hq₁P : q₁ ∈ P := mem_filter.mpr ⟨mem_univ _, rank_one_closeFlat_singleton hm (b.property.subset_ground hxb)⟩
    have hne1 : p ≠ q₁ := fun h => hxp (h ▸ subset_closeFlat M
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (b.property.subset_ground hxb))
      (mem_singleton_self x))
    let ℓ₁ := closeFlat M (p.val ∪ q₁.val)
    have hℓ₁L : ℓ₁ ∈ L := close_pair_rk p q₁ hp hq₁P hne1
    have rℓ₁ : flatRk M ℓ₁ = 2 := (mem_filter.mp hℓ₁L).2
    have hex2 : ∃ y ∈ b.val, y ∉ ℓ₁.val := by
      by_contra! h
      have := strict.monotone (show b ≤ ℓ₁ from h)
      omega
    obtain ⟨y, hyb, hyℓ₁⟩ := hex2
    let q₂ := closeFlat M {y}
    have hq₂P : q₂ ∈ P := mem_filter.mpr ⟨mem_univ _, rank_one_closeFlat_singleton hm (b.property.subset_ground hyb)⟩
    have hq₁_le : q₁ ≤ ℓ₁ :=
      Finset.subset_union_right.trans (subset_closeFlat M (by
        rw [Finset.coe_union]
        exact Set.union_subset p.property.subset_ground q₁.property.subset_ground))
    have hyq₂ : y ∈ q₂.val :=
      subset_closeFlat M
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (b.property.subset_ground hyb))
        (mem_singleton_self y)
    have hne2 : q₁ ≠ q₂ := fun h => hyℓ₁ (hq₁_le (h ▸ hyq₂))
    let ℓ₀ := closeFlat M (q₁.val ∪ q₂.val)
    have hℓ₀L : ℓ₀ ∈ L := close_pair_rk q₁ q₂ hq₁P hq₂P hne2
    refine ⟨ℓ₀, hℓ₀L, fun hpℓ₀ => ?_⟩
    have hq₁ℓ₀ : q₁ ≤ ℓ₀ :=
      Finset.subset_union_left.trans (subset_closeFlat M (by
        rw [Finset.coe_union]
        exact Set.union_subset q₁.property.subset_ground q₂.property.subset_ground))
    have hq₂ℓ₀ : q₂ ≤ ℓ₀ :=
      Finset.subset_union_right.trans (subset_closeFlat M (by
        rw [Finset.coe_union]
        exact Set.union_subset q₁.property.subset_ground q₂.property.subset_ground))
    have hℓ₁ℓ₀ : ℓ₁ ≤ ℓ₀ := closeFlat_le_of_subset M (by
      rw [Finset.coe_union]
      exact Set.union_subset (Finset.coe_subset.mpr hpℓ₀) (Finset.coe_subset.mpr hq₁ℓ₀))
    have rℓ₀ : flatRk M ℓ₀ = 2 := (mem_filter.mp hℓ₀L).2
    have heq : ℓ₁ = ℓ₀ := eq_of_le_of_flatRk_eq M hℓ₁ℓ₀ (by omega)
    exact hyℓ₁ (heq ▸ hq₂ℓ₀ hyq₂)
  have hdeg_lt (p : FlatP M) (hp : p ∈ P) : degP p < L.card := by
    obtain ⟨ℓ₀, hℓ₀L, hnot⟩ := hex_noninc p hp
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (filter_subset _ _) |>.mpr
      ⟨ℓ₀, hℓ₀L, by simp [hnot]⟩)
  have hP_nonempty : P.Nonempty := by
    have h2 := two_flat_successors M o b (lo b) (by change flatRk M o + 2 ≤ flatRk M b; omega)
    change 2 ≤ ((Icc o b).filter (fun c => flatRk M c = flatRk M o + 1)).card at h2
    rw [univ_eq, ro, Nat.zero_add] at h2
    exact Finset.card_pos.mp (by change 0 < (Finset.univ.filter (fun c => flatRk M c = 1)).card; omega)
  by_contra! hlt
  let N := (P ×ˢ L).filter (fun x => ¬ x.1 ≤ x.2)
  have hN_nonempty : N.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hP_nonempty
    obtain ⟨ℓ₀, hℓ₀, hnot⟩ := hex_noninc p₀ hp₀
    exact ⟨(p₀, ℓ₀), mem_filter.mpr ⟨mem_product.mpr ⟨hp₀, hℓ₀⟩, hnot⟩⟩
  have hterm : ∀ x ∈ N,
      (ptsL x.2 : ℚ) / ((P.card : ℚ) - (ptsL x.2 : ℚ)) <
      (degP x.1 : ℚ) / ((L.card : ℚ) - (degP x.1 : ℚ)) := by
    intro x hx
    obtain ⟨hmem, hnot⟩ := mem_filter.mp hx
    obtain ⟨hp, hℓ⟩ := mem_product.mp hmem
    have h1 : (0 : ℚ) < ptsL x.2 := by exact_mod_cast hpts_pos x.2 hℓ
    have h2 : (ptsL x.2 : ℚ) ≤ degP x.1 := by exact_mod_cast hle_inc x.1 x.2 hp hℓ hnot
    have h3 : (ptsL x.2 : ℚ) < P.card := by exact_mod_cast hpts_lt x.2 hℓ
    have h4 : (degP x.1 : ℚ) < L.card := by exact_mod_cast hdeg_lt x.1 hp
    have h5 : (L.card : ℚ) < P.card := by exact_mod_cast hlt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hstrict := Finset.sum_lt_sum_of_nonempty hN_nonempty hterm
  have hLHS : (∑ x ∈ N, (ptsL x.2 : ℚ) / ((P.card : ℚ) - (ptsL x.2 : ℚ))) =
      ∑ ℓ ∈ L, (ptsL ℓ : ℚ) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine sum_congr rfl fun ℓ hℓ => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    have hcard : (P.filter (fun p => ¬ p ≤ ℓ)).card + ptsL ℓ = P.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1
      ext p
      simp only [mem_union, mem_filter]
      tauto
    have hcard' : ((P.filter (fun p => ¬ p ≤ ℓ)).card : ℚ) = (P.card : ℚ) - (ptsL ℓ : ℚ) := by
      have : ((P.filter (fun p => ¬ p ≤ ℓ)).card : ℚ) + (ptsL ℓ : ℚ) = (P.card : ℚ) := by
        exact_mod_cast hcard
      linarith
    have hpos : (P.card : ℚ) - (ptsL ℓ : ℚ) ≠ 0 := by
      have : (ptsL ℓ : ℚ) < P.card := by exact_mod_cast hpts_lt ℓ hℓ
      linarith
    rw [hcard', mul_div_cancel₀ _ hpos]
  have hRHS : (∑ x ∈ N, (degP x.1 : ℚ) / ((L.card : ℚ) - (degP x.1 : ℚ))) =
      ∑ p ∈ P, (degP p : ℚ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    have hcard : (L.filter (fun ℓ => ¬ p ≤ ℓ)).card + degP p = L.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1
      ext ℓ
      simp only [mem_union, mem_filter]
      tauto
    have hcard' : ((L.filter (fun ℓ => ¬ p ≤ ℓ)).card : ℚ) = (L.card : ℚ) - (degP p : ℚ) := by
      have : ((L.filter (fun ℓ => ¬ p ≤ ℓ)).card : ℚ) + (degP p : ℚ) = (L.card : ℚ) := by
        exact_mod_cast hcard
      linarith
    have hpos : (L.card : ℚ) - (degP p : ℚ) ≠ 0 := by
      have : (degP p : ℚ) < L.card := by exact_mod_cast hdeg_lt p hp
      linarith
    rw [hcard', mul_div_cancel₀ _ hpos]
  have hdouble : (∑ ℓ ∈ L, (ptsL ℓ : ℚ)) = ∑ p ∈ P, (degP p : ℚ) := by
    calc (∑ ℓ ∈ L, (ptsL ℓ : ℚ))
        = ∑ ℓ ∈ L, ∑ p ∈ P, if p ≤ ℓ then (1 : ℚ) else 0 :=
          sum_congr rfl fun ℓ _ => by simp [ptsL, sum_boole]
      _ = ∑ p ∈ P, ∑ ℓ ∈ L, if p ≤ ℓ then (1 : ℚ) else 0 := sum_comm
      _ = ∑ p ∈ P, (degP p : ℚ) := sum_congr rfl fun p _ => by simp [degP, sum_boole]
  rw [hLHS, hRHS, hdouble] at hstrict
  exact lt_irrefl _ hstrict

/-! ## Step 5: Inductive lower bound `F(M) ≥ 1` in rank four -/

noncomputable def Fval (M : FiniteMatroid n) : ℤ :=
  (∑ ℓ ∈ flatsRk M 2, ((((flatsRk M 3).filter (ℓ ≤ ·)).card : ℤ) - 2)) +
    ((flatsRk M 1).card : ℤ) - ((flatsRk M 3).card : ℤ) + 1

lemma rank_four_Fval_pos (M₀ : FiniteMatroid n) (hM₀ : M₀.Loopless) (hr₀ : rankNat M₀ = 4) :
    1 ≤ Fval M₀ := by
  have aux : ∀ k : ℕ, ∀ M : FiniteMatroid n, (flatsRk M 1).card = k →
      M.Loopless → rankNat M = 4 → 1 ≤ Fval M := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro M hk hm hr
      obtain ⟨o, b, ho, hb, lo, hi, strict, _, _, _, _⟩ := flat_calculus M hm
      change StrictMono (flatRk M) at strict
      have ro : flatRk M o = 0 := by simp [flatRk, ho]
      have rb : flatRk M b = 4 := by simpa [flatRk, hb, rankNat] using hr
      have univ_eq : Icc o b = Finset.univ := Icc_eq_univ_of_bounds lo hi
      have hP_nonempty : (flatsRk M 1).Nonempty := by
        have h2 := two_flat_successors M o b (lo b) (by change flatRk M o + 2 ≤ flatRk M b; omega)
        change 2 ≤ ((Icc o b).filter (fun c => flatRk M c = flatRk M o + 1)).card at h2
        rw [univ_eq, ro, Nat.zero_add] at h2
        exact Finset.card_pos.mp (by change 0 < (Finset.univ.filter (fun c => flatRk M c = 1)).card; omega)
      obtain ⟨p, hp⟩ := hP_nonempty
      have rp : flatRk M p = 1 := (mem_filter.mp hp).2
      let E' : Set (Fin n) := M.E \ (p.val : Set (Fin n))
      let M' : FiniteMatroid n := M.restrict E'
      have hE'sub : E' ⊆ M.E := Set.sdiff_subset
      have hm' : M'.Loopless := by
        have := hm
        exact (M.restrict_isRestriction E' hE'sub).loopless
      have hE_union : E' ∪ (p.val : Set (Fin n)) = M.E :=
        Set.sdiff_union_of_subset p.property.subset_ground
      have hr'_le : rankNat M' ≤ 4 := by
        have h1 : rankNat M' = (M.eRk E').toNat := by
          simp [rankNat, M', Matroid.eRank_def, M.restrict_eRk_eq (Set.Subset.refl E')]
        rw [h1, ← hr, rankNat, Matroid.eRank_def]
        exact ENat.toNat_le_toNat (M.eRk_mono hE'sub) (eRk_ne_top M _)
      have hr'_ge : 3 ≤ rankNat M' := by
        have h1 : rankNat M' = (M.eRk E').toNat := by
          simp [rankNat, M', Matroid.eRank_def, M.restrict_eRk_eq (Set.Subset.refl E')]
        have h2 := eRk_union_rank_one_le hm rp E' hE'sub
        rw [hE_union] at h2
        have h3 : (M.eRk M.E).toNat = 4 := by simpa only [rankNat, Matroid.eRank_def] using hr
        omega
      -- Bijection between points of M' and P(M).erase p
      have hP_card : (flatsRk M' 1).card + 1 = (flatsRk M 1).card := by
        have hbij : (flatsRk M' 1).card = ((flatsRk M 1).erase p).card := by
          refine Finset.card_bij (fun q' _ => closeFlat M q'.val) ?_ ?_ ?_
          · intro q' hq'
            have rq' : flatRk M' q' = 1 := (mem_filter.mp hq').2
            have hq'E' : (q'.val : Set (Fin n)) ⊆ E' := q'.property.subset_ground
            have hrk : flatRk M (closeFlat M q'.val) = 1 := by
              rw [flatRk_closeFlat, ← M.restrict_eRk_eq hq'E']
              exact rq'
            obtain ⟨x, hx⟩ := rank_one_nonempty rq'
            have hxq : x ∈ (closeFlat M q'.val).val :=
              subset_closeFlat M (hq'E'.trans hE'sub) hx
            have hxp : x ∉ p.val := (hq'E' hx).2
            have hne : closeFlat M q'.val ≠ p := fun h => hxp (h ▸ hxq)
            exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hrk⟩⟩
          · intro q₁' hq₁' q₂' hq₂' heq
            have hq1E' : (q₁'.val : Set (Fin n)) ⊆ E' := q₁'.property.subset_ground
            have hq2E' : (q₂'.val : Set (Fin n)) ⊆ E' := q₂'.property.subset_ground
            have h1 : (q₁'.val : Set (Fin n)) = ((closeFlat M q₁'.val).val : Set (Fin n)) ∩ E' := by
              rw [closeFlat_coe, ← M.restrict_closure_eq hq1E' hE'sub,
                q₁'.property.closure]
            have h2 : (q₂'.val : Set (Fin n)) = ((closeFlat M q₂'.val).val : Set (Fin n)) ∩ E' := by
              rw [closeFlat_coe, ← M.restrict_closure_eq hq2E' hE'sub,
                q₂'.property.closure]
            apply Subtype.ext
            apply Finset.coe_injective
            rw [h1, h2, heq]
          · intro q hq
            obtain ⟨hne, hqP⟩ := mem_erase.mp hq
            have rq : flatRk M q = 1 := (mem_filter.mp hqP).2
            have hnot : ¬ p ≤ q := fun h => hne (eq_of_le_of_flatRk_eq M h (by omega)).symm
            have hdis : Disjoint p.val q.val := rank_one_disjoint_of_not_le hm rp hnot
            have hqE' : (q.val : Set (Fin n)) ⊆ E' := fun x hx =>
              ⟨q.property.subset_ground hx, Finset.disjoint_right.mp hdis hx⟩
            have hflat' : M'.IsFlat (q.val : Set (Fin n)) := by
              rw [Matroid.isFlat_iff_closure_eq, M.restrict_closure_eq hqE' hE'sub,
                q.property.closure, Set.inter_eq_self_of_subset_left hqE']
            let q' : FlatP M' := ⟨q.val, hflat'⟩
            have hq'mem : q' ∈ flatsRk M' 1 := by
              refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              simpa only [flatRk, q', M', M.restrict_eRk_eq hqE'] using rq
            refine ⟨q', hq'mem, ?_⟩
            apply Subtype.ext
            apply Finset.coe_injective
            rw [closeFlat_coe, q.property.closure]
        rw [hbij, Finset.card_erase_add_one hp]
      -- Split on rankNat M' = 3 vs rankNat M' = 4
      rcases (show rankNat M' = 3 ∨ rankNat M' = 4 by omega) with hr'3 | hr'4
      · -- Base case: rankNat M' = 3 (coloop class p)
        have hE'flat : M.IsFlat E' := by
          rw [Matroid.isFlat_iff_closure_eq]
          apply Set.Subset.antisymm
          · intro x hx
            have hxE : x ∈ M.E := M.closure_subset_ground E' hx
            by_contra hxnot
            have hxp : x ∈ p.val := by
              by_contra h1
              exact hxnot ⟨hxE, h1⟩
            have hp_sub : (p.val : Set (Fin n)) ⊆ M.closure E' := by
              rw [← rank_one_closure_singleton hm rp hxp]
              simpa only [Matroid.closure_closure] using
                M.closure_subset_closure (Set.singleton_subset_iff.mpr hx)
            have hME_sub : M.E ⊆ M.closure E' := by
              rw [← hE_union]
              exact Set.union_subset (M.subset_closure E' hE'sub) hp_sub
            have hle : M.eRk M.E ≤ M.eRk E' := by
              calc M.eRk M.E ≤ M.eRk (M.closure E') := M.eRk_mono hME_sub
                _ = M.eRk E' := M.eRk_closure_eq E'
            have hge : 4 ≤ rankNat M' := by
              have h1 : rankNat M' = (M.eRk E').toNat := by
                simp [rankNat, M', Matroid.eRank_def, M.restrict_eRk_eq (Set.Subset.refl E')]
              rw [h1, ← hr, rankNat, Matroid.eRank_def]
              exact ENat.toNat_le_toNat hle (eRk_ne_top M _)
            omega
          · exact M.subset_closure E' hE'sub
        let eFlat : FlatP M := ⟨E'.toFinite.toFinset, by rw [Set.Finite.coe_toFinset]; exact hE'flat⟩
        have heFlat_coe : (eFlat.val : Set (Fin n)) = E' := E'.toFinite.coe_toFinset
        have hM'_eq : M' = M.restrict (eFlat.val : Set (Fin n)) := by rw [heFlat_coe]
        have hflat'_iff (S : Set (Fin n)) : M'.IsFlat S ↔ M.IsFlat S ∧ S ⊆ E' := by
          rw [hM'_eq, restrict_isFlat_of_flat M eFlat S, heFlat_coe]
        have hdis_E' (F' : FlatP M') : Disjoint F'.val p.val :=
          Finset.disjoint_left.mpr fun _ hx => (F'.property.subset_ground hx).2
        have hrk_union (F' : FlatP M') :
            (M.eRk ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n))).toNat = flatRk M' F' + 1 := by
          obtain ⟨x, hx⟩ := rank_one_nonempty rp
          have hF'flat : M.IsFlat (F'.val : Set (Fin n)) := ((hflat'_iff _).mp F'.property).1
          have hF'E' : (F'.val : Set (Fin n)) ⊆ E' := F'.property.subset_ground
          have hxE : x ∈ M.E := p.property.subset_ground hx
          have hxnot : x ∉ (F'.val : Set (Fin n)) := fun h => (hF'E' h).2 hx
          have hcl : M.closure ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n)) =
              M.closure (insert x (F'.val : Set (Fin n))) := by
            apply Set.Subset.antisymm
            · rw [Finset.coe_union]
              have hsub : (F'.val : Set (Fin n)) ∪ (p.val : Set (Fin n)) ⊆ M.closure (insert x (F'.val : Set (Fin n))) := by
                refine Set.union_subset ?_ ?_
                · exact (Set.subset_insert _ _).trans (M.subset_closure _ (Set.insert_subset hxE (hF'E'.trans hE'sub)))
                · rw [← rank_one_closure_singleton hm rp hx]
                  exact M.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
              simpa only [Matroid.closure_closure] using M.closure_subset_closure hsub
            · exact M.closure_subset_closure (by
                rw [Finset.coe_union]
                exact Set.insert_subset (Set.mem_union_right _ hx) Set.subset_union_left)
          rw [← Matroid.eRk_closure_eq, hcl, Matroid.eRk_closure_eq,
            Matroid.eRk_insert_eq_add_one (by rw [hF'flat.closure]; exact ⟨hxE, hxnot⟩),
            ENat.toNat_add (eRk_ne_top M _) (by simp), ENat.toNat_one]
          simp only [flatRk, M', M.restrict_eRk_eq hF'E']
        have hisFlat_union (F' : FlatP M') : M.IsFlat ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n)) := by
          have hF'flat : M.IsFlat (F'.val : Set (Fin n)) := ((hflat'_iff _).mp F'.property).1
          have hF'E' : (F'.val : Set (Fin n)) ⊆ E' := F'.property.subset_ground
          rw [Matroid.isFlat_iff_closure_eq]
          apply Set.Subset.antisymm
          · intro y hy
            have hyE : y ∈ M.E := M.closure_subset_ground _ hy
            by_contra hynot
            have hynotF' : y ∉ (F'.val : Set (Fin n)) := fun h => hynot (by rw [Finset.coe_union]; exact Or.inl h)
            have hynotp : y ∉ (p.val : Set (Fin n)) := fun h => hynot (by rw [Finset.coe_union]; exact Or.inr h)
            have hyE' : y ∈ E' := ⟨hyE, hynotp⟩
            obtain ⟨x, hx⟩ := rank_one_nonempty rp
            have hxE : x ∈ M.E := p.property.subset_ground hx
            have h1 : M.eRk (insert y (F'.val : Set (Fin n))) = M.eRk (F'.val : Set (Fin n)) + 1 :=
              Matroid.eRk_insert_eq_add_one (by rw [hF'flat.closure]; exact ⟨hyE, hynotF'⟩)
            have hsub_E' : insert y (F'.val : Set (Fin n)) ⊆ E' := Set.insert_subset hyE' hF'E'
            have hxnot_cl : x ∉ M.closure (insert y (F'.val : Set (Fin n))) := fun h => by
              have := M.closure_subset_closure hsub_E' h
              rw [hE'flat.closure] at this
              exact this.2 hx
            have h2 : M.eRk (insert x (insert y (F'.val : Set (Fin n)))) =
                M.eRk (insert y (F'.val : Set (Fin n))) + 1 :=
              Matroid.eRk_insert_eq_add_one ⟨hxE, hxnot_cl⟩
            have hsub2 : insert x (insert y (F'.val : Set (Fin n))) ⊆
                M.closure ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n)) := by
              refine Set.insert_subset ?_ (Set.insert_subset hy ?_)
              · exact M.subset_closure _ (by rw [Finset.coe_union]; exact Set.union_subset (hF'E'.trans hE'sub) p.property.subset_ground)
                  (by rw [Finset.coe_union]; exact Or.inr hx)
              · exact M.subset_closure_of_subset' (by rw [Finset.coe_union]; exact Set.subset_union_left)
            have hle : M.eRk (insert x (insert y (F'.val : Set (Fin n)))) ≤
                M.eRk ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n)) := by
              calc _ ≤ M.eRk (M.closure ((F'.val ∪ p.val : Finset (Fin n)) : Set (Fin n))) := M.eRk_mono hsub2
                _ = _ := M.eRk_closure_eq _
            have hle_nat := ENat.toNat_le_toNat hle (eRk_ne_top M _)
            rw [h2, h1, ENat.toNat_add (by simp) (by simp),
              ENat.toNat_add (eRk_ne_top M _) (by simp), ENat.toNat_one, hrk_union F'] at hle_nat
            have hF'rk : flatRk M' F' = (M.eRk (F'.val : Set (Fin n))).toNat := by
              simp only [flatRk, M', M.restrict_eRk_eq hF'E']
            omega
          · exact M.subset_closure _ (by rw [Finset.coe_union]; exact Set.union_subset (hF'E'.trans hE'sub) p.property.subset_ground)
        let emb0 (F' : FlatP M') : FlatP M := ⟨F'.val, ((hflat'_iff _).mp F'.property).1⟩
        let emb1 (F' : FlatP M') : FlatP M := ⟨F'.val ∪ p.val, hisFlat_union F'⟩
        have hemb0_rk (F' : FlatP M') : flatRk M (emb0 F') = flatRk M' F' := by
          have hsub : (F'.val : Set (Fin n)) ⊆ E' := F'.property.subset_ground
          simp only [flatRk, emb0, M', M.restrict_eRk_eq hsub]
        have hemb1_rk (F' : FlatP M') : flatRk M (emb1 F') = flatRk M' F' + 1 := hrk_union F'
        have hemb0_inj : Function.Injective emb0 := fun a b h =>
          Subtype.ext (congrArg (fun x : FlatP M => x.val) h)
        have hemb1_inj : Function.Injective emb1 := fun a b h => by
          have hv : a.val ∪ p.val = b.val ∪ p.val := congrArg Subtype.val h
          apply Subtype.ext
          have ha : (a.val ∪ p.val) \ p.val = a.val := Finset.union_sdiff_cancel_right (hdis_E' a)
          have hb' : (b.val ∪ p.val) \ p.val = b.val := Finset.union_sdiff_cancel_right (hdis_E' b)
          rw [← ha, ← hb', hv]
        have hdecomp (F : FlatP M) :
            (∃ F' : FlatP M', F = emb0 F') ∨ (∃ F' : FlatP M', F = emb1 F') := by
          by_cases hpF : p ≤ F
          · right
            let S : Finset (Fin n) := F.val \ p.val
            have hSE' : (S : Set (Fin n)) = (F.val : Set (Fin n)) ∩ E' := by
              ext x
              simp only [S, E', Finset.mem_coe, Finset.mem_sdiff, Set.mem_inter_iff, Set.mem_sdiff]
              exact ⟨fun ⟨hxF, hxp⟩ => ⟨hxF, F.property.subset_ground hxF, hxp⟩,
                fun ⟨hxF, _, hxp⟩ => ⟨hxF, hxp⟩⟩
            have hSflat : M'.IsFlat (S : Set (Fin n)) := by
              rw [hflat'_iff, hSE']
              refine ⟨?_, Set.inter_subset_right⟩
              have := flat_inter M F eFlat
              rwa [Finset.coe_inter, heFlat_coe] at this
            refine ⟨⟨S, hSflat⟩, Subtype.ext ?_⟩
            exact (Finset.sdiff_union_of_subset hpF).symm
          · left
            have hdis : Disjoint p.val F.val := rank_one_disjoint_of_not_le hm rp hpF
            have hFE' : (F.val : Set (Fin n)) ⊆ E' := fun x hx =>
              ⟨F.property.subset_ground hx, Finset.disjoint_right.mp hdis hx⟩
            exact ⟨⟨F.val, (hflat'_iff _).mpr ⟨F.property, hFE'⟩⟩, rfl⟩
        have hemb_disj (a b : FlatP M') : emb0 a ≠ emb1 b := by
          intro h
          obtain ⟨x, hx⟩ := rank_one_nonempty rp
          have h1 : x ∈ (emb1 b).val := Finset.mem_union_right _ hx
          rw [← h] at h1
          exact (a.property.subset_ground h1).2 hx
        obtain ⟨o', b', ho', hb', lo', hi', strict', _, _, _, _⟩ := flat_calculus M' hm'
        have ro' : flatRk M' o' = 0 := by simp [flatRk, ho']
        have rb' : flatRk M' b' = 3 := by simpa [flatRk, hb', rankNat] using hr'3
        have univ'_eq : Icc o' b' = Finset.univ := Icc_eq_univ_of_bounds lo' hi'
        have hL_part : flatsRk M 2 = (flatsRk M' 2).image emb0 ∪ (flatsRk M' 1).image emb1 := by
          ext F
          simp only [flatsRk, mem_filter, mem_univ, true_and, mem_union, mem_image]
          constructor
          · intro hF
            rcases hdecomp F with ⟨F', rfl⟩ | ⟨F', rfl⟩
            · left; exact ⟨F', by rw [← hemb0_rk F', hF], rfl⟩
            · right; exact ⟨F', by have := hemb1_rk F'; omega, rfl⟩
          · rintro (⟨F', hF', rfl⟩ | ⟨F', hF', rfl⟩)
            · rw [hemb0_rk, hF']
            · rw [hemb1_rk, hF']
        have hH_part : flatsRk M 3 = insert (emb0 b') ((flatsRk M' 2).image emb1) := by
          ext F
          simp only [flatsRk, mem_filter, mem_univ, true_and, mem_insert, mem_image]
          constructor
          · intro hF
            rcases hdecomp F with ⟨F', rfl⟩ | ⟨F', rfl⟩
            · left
              have h3 : flatRk M' F' = 3 := by rw [← hemb0_rk F', hF]
              rw [eq_of_le_of_flatRk_eq M' (hi' F') (by omega)]
            · right
              exact ⟨F', by have := hemb1_rk F'; omega, rfl⟩
          · rintro (rfl | ⟨F', hF', rfl⟩)
            · rw [hemb0_rk, rb']
            · rw [hemb1_rk, hF']
        have hH_card : (flatsRk M 3).card = (flatsRk M' 2).card + 1 := by
          rw [hH_part, card_insert_of_notMem, card_image_of_injective _ hemb1_inj]
          simp only [mem_image, not_exists, not_and]
          intro F' _ h
          exact hemb_disj b' F' h.symm
        have hk_emb0 (ℓ' : FlatP M') (hℓ' : ℓ' ∈ flatsRk M' 2) :
            ((flatsRk M 3).filter (emb0 ℓ' ≤ ·)).card = 2 := by
          have hset : (flatsRk M 3).filter (emb0 ℓ' ≤ ·) = {emb0 b', emb1 ℓ'} := by
            ext F
            rw [mem_filter, hH_part, mem_insert, mem_image, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | ⟨ℓ'', hℓ'', rfl⟩, hle⟩
              · exact Or.inl rfl
              · right
                have hle' : ℓ' ≤ ℓ'' := fun x hx => by
                  have hx1 : x ∈ ℓ''.val ∪ p.val := hle hx
                  rcases mem_union.mp hx1 with h1 | h2
                  · exact h1
                  · exact False.elim ((ℓ'.property.subset_ground hx).2 h2)
                have r1 : flatRk M' ℓ' = 2 := (mem_filter.mp hℓ').2
                have r2 : flatRk M' ℓ'' = 2 := (mem_filter.mp hℓ'').2
                rw [eq_of_le_of_flatRk_eq M' hle' (by omega)]
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hi' ℓ'⟩
              · exact ⟨Or.inr ⟨ℓ', hℓ', rfl⟩, Finset.subset_union_left⟩
          rw [hset, Finset.card_pair (hemb_disj b' ℓ')]
        have hk_emb1 (q' : FlatP M') (hq' : q' ∈ flatsRk M' 1) :
            ((flatsRk M 3).filter (emb1 q' ≤ ·)).card =
              ((flatsRk M' 2).filter (q' ≤ ·)).card := by
          have hset : (flatsRk M 3).filter (emb1 q' ≤ ·) =
              ((flatsRk M' 2).filter (q' ≤ ·)).image emb1 := by
            ext F
            rw [mem_filter, hH_part, mem_insert, mem_image, mem_image]
            constructor
            · rintro ⟨rfl | ⟨ℓ', hℓ', rfl⟩, hle⟩
              · obtain ⟨x, hx⟩ := rank_one_nonempty rp
                exact False.elim ((b'.property.subset_ground (hle (mem_union_right _ hx))).2 hx)
              · refine ⟨ℓ', mem_filter.mpr ⟨hℓ', fun x hx => ?_⟩, rfl⟩
                rcases mem_union.mp (hle (mem_union_left _ hx)) with h1 | h2
                · exact h1
                · exact False.elim ((q'.property.subset_ground hx).2 h2)
            · rintro ⟨ℓ', hℓ', rfl⟩
              obtain ⟨hℓ'2, hqℓ⟩ := mem_filter.mp hℓ'
              exact ⟨Or.inr ⟨ℓ', hℓ'2, rfl⟩, Finset.union_subset_union_left hqℓ⟩
          rw [hset, card_image_of_injective _ hemb1_inj]
        have hdisL : Disjoint ((flatsRk M' 2).image emb0) ((flatsRk M' 1).image emb1) := by
          rw [Finset.disjoint_left]
          intro F h1 h2
          obtain ⟨a, _, rfl⟩ := mem_image.mp h1
          obtain ⟨c, _, hEq⟩ := mem_image.mp h2
          exact hemb_disj a c hEq.symm
        have hsumL : (∑ ℓ ∈ flatsRk M 2, ((((flatsRk M 3).filter (ℓ ≤ ·)).card : ℤ) - 2)) =
            ∑ q' ∈ flatsRk M' 1, ((((flatsRk M' 2).filter (q' ≤ ·)).card : ℤ) - 2) := by
          rw [hL_part, sum_union hdisL, sum_image (fun _ _ _ _ h => hemb0_inj h),
            sum_image (fun _ _ _ _ h => hemb1_inj h)]
          have hzero : (∑ ℓ' ∈ flatsRk M' 2, ((((flatsRk M 3).filter (emb0 ℓ' ≤ ·)).card : ℤ) - 2)) = 0 :=
            sum_eq_zero fun ℓ' hℓ' => by rw [hk_emb0 ℓ' hℓ']; norm_num
          rw [hzero, zero_add]
          exact sum_congr rfl fun q' hq' => by rw [hk_emb1 q' hq']
        -- Connect to rank_three_counts on M'
        obtain ⟨hpos', _, hdiff'⟩ :=
          rank_three_counts (flatRk M') strict' o' b' lo' hi' ro' rb' (two_flat_successors M')
        have hA_eq : (Icc o' b').filter (fun c => flatRk M' c = 1) = flatsRk M' 1 := by
          rw [univ'_eq]; rfl
        have hL'_eq : (Icc o' b').filter (fun c => flatRk M' c = 2) = flatsRk M' 2 := by
          rw [univ'_eq]; rfl
        rw [hA_eq, hL'_eq] at hdiff'
        have hB : (∑ q' ∈ flatsRk M' 1, mu ℤ q' b') =
            ∑ q' ∈ flatsRk M' 1, ((((flatsRk M' 2).filter (q' ≤ ·)).card : ℤ) - 1) := by
          refine sum_congr rfl fun q' hq' => ?_
          have rq' : flatRk M' q' = 1 := (mem_filter.mp hq').2
          have hmu := (rank_two_intervals (flatRk M') strict' q' b' (hi' q') rq' (by omega)).2.2.2.1
          rw [hmu]
          congr 1
          exact_mod_cast congrArg Finset.card (by
            ext ℓ'
            simp [flatsRk, mem_filter, mem_Icc, hi' ℓ']
            tauto : (Icc q' b').filter (fun c => flatRk M' c = 2) = (flatsRk M' 2).filter (q' ≤ ·))
        have hF_eq : Fval M = -(mu ℤ o' b') := by
          unfold Fval
          rw [hsumL, ← hP_card, hH_card]
          have hadd : (∑ q' ∈ flatsRk M' 1, ((((flatsRk M' 2).filter (q' ≤ ·)).card : ℤ) - 2)) +
              ((flatsRk M' 1).card : ℤ) =
              ∑ q' ∈ flatsRk M' 1, ((((flatsRk M' 2).filter (q' ≤ ·)).card : ℤ) - 1) := by
            rw [show ((flatsRk M' 1).card : ℤ) = ∑ _q' ∈ flatsRk M' 1, (1 : ℤ) by simp,
              ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by ring
          push_cast
          linarith
        omega
      · -- Inductive case: rankNat M' = 4
        have hIH : 1 ≤ Fval M' := ih (flatsRk M' 1).card (by omega) M' rfl hm' hr'4
        let cl (F' : FlatP M') : FlatP M := closeFlat M F'.val
        have hcl_inter (F' : FlatP M') : ((cl F').val : Set (Fin n)) ∩ E' = (F'.val : Set (Fin n)) := by
          have hsub : (F'.val : Set (Fin n)) ⊆ E' := F'.property.subset_ground
          rw [closeFlat_coe, ← M.restrict_closure_eq hsub hE'sub,
            F'.property.closure]
        have hcl_inj : Function.Injective cl := fun a b h => by
          apply Subtype.ext
          apply Finset.coe_injective
          rw [← hcl_inter a, ← hcl_inter b, h]
        have hcl_mono {a b : FlatP M'} (hab : a ≤ b) : cl a ≤ cl b :=
          closeFlat_le_of_subset M ((Finset.coe_subset.mpr hab).trans
            (Finset.coe_subset.mpr (subset_closeFlat M (b.property.subset_ground.trans hE'sub))))
        have hcl_rk (F' : FlatP M') : flatRk M (cl F') = flatRk M' F' := by
          rw [flatRk_closeFlat, ← M.restrict_eRk_eq F'.property.subset_ground]
          rfl
        let L_old := (flatsRk M' 2).image cl
        let L_new := flatsRk M 2 \ L_old
        let H_old := (flatsRk M' 3).image cl
        let H_new := flatsRk M 3 \ H_old
        have hL_old_sub : L_old ⊆ flatsRk M 2 := by
          intro ℓ hℓ
          obtain ⟨ℓ', hℓ', rfl⟩ := mem_image.mp hℓ
          exact mem_filter.mpr ⟨mem_univ _, by rw [hcl_rk]; exact (mem_filter.mp hℓ').2⟩
        have hH_old_sub : H_old ⊆ flatsRk M 3 := by
          intro h hh
          obtain ⟨h', hh', rfl⟩ := mem_image.mp hh
          exact mem_filter.mpr ⟨mem_univ _, by rw [hcl_rk]; exact (mem_filter.mp hh').2⟩
        have hH_card : (H_new.card : ℤ) = ((flatsRk M 3).card : ℤ) - ((flatsRk M' 3).card : ℤ) := by
          have h1 : H_new.card + H_old.card = (flatsRk M 3).card :=
            Finset.card_sdiff_add_card_eq_card hH_old_sub
          have h2 : H_old.card = (flatsRk M' 3).card := card_image_of_injective _ hcl_inj
          omega
        -- Map φ : H(M) → FlatP M' sending h ↦ h \ p
        have hphi_flat (h : FlatP M) : M'.IsFlat ((h.val \ p.val : Finset (Fin n)) : Set (Fin n)) := by
          have hsub : ((h.val \ p.val : Finset (Fin n)) : Set (Fin n)) = (h.val : Set (Fin n)) ∩ E' := by
            ext x
            simp only [E', Finset.mem_coe, Finset.mem_sdiff, Set.mem_inter_iff, Set.mem_sdiff]
            exact ⟨fun ⟨hxh, hxp⟩ => ⟨hxh, h.property.subset_ground hxh, hxp⟩,
              fun ⟨hxh, _, hxp⟩ => ⟨hxh, hxp⟩⟩
          rw [hsub, Matroid.isFlat_iff_closure_eq, M.restrict_closure_eq Set.inter_subset_right hE'sub]
          apply Set.Subset.antisymm
          · refine Set.inter_subset_inter_left E' ?_
            calc M.closure ((h.val : Set (Fin n)) ∩ E') ⊆ M.closure (h.val : Set (Fin n)) :=
                  M.closure_subset_closure Set.inter_subset_left
              _ = (h.val : Set (Fin n)) := h.property.closure
          · exact Set.subset_inter (M.subset_closure _ (Set.inter_subset_right.trans hE'sub)) Set.inter_subset_right
        let φ (h : FlatP M) : FlatP M' := ⟨h.val \ p.val, hphi_flat h⟩
        have hphi_props (h : FlatP M) (hh : h ∈ H_new) :
            φ h ∈ flatsRk M' 2 ∧ p ≤ h ∧ cl (φ h) ≤ h := by
          obtain ⟨hhH, hhnot⟩ := mem_sdiff.mp hh
          have rh : flatRk M h = 3 := (mem_filter.mp hhH).2
          have hsub_union : (h.val : Set (Fin n)) ⊆ ((φ h).val : Set (Fin n)) ∪ (p.val : Set (Fin n)) := by
            intro x hx
            by_cases hxp : x ∈ p.val
            · exact Or.inr hxp
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
          have hr_ge : 2 ≤ flatRk M' (φ h) := by
            have h1 : (M.eRk (h.val : Set (Fin n))).toNat ≤
                (M.eRk (((φ h).val : Set (Fin n)) ∪ (p.val : Set (Fin n)))).toNat :=
              ENat.toNat_le_toNat (M.eRk_mono hsub_union) (eRk_ne_top M _)
            have h2 := eRk_union_rank_one_le hm rp ((φ h).val : Set (Fin n))
              ((φ h).property.subset_ground.trans hE'sub)
            have h3 : flatRk M' (φ h) = (M.eRk ((φ h).val : Set (Fin n))).toNat := by
              have hsub : ((φ h).val : Set (Fin n)) ⊆ E' := (φ h).property.subset_ground
              simp only [flatRk, M', M.restrict_eRk_eq hsub]
            change (M.eRk (h.val : Set (Fin n))).toNat = 3 at rh
            omega
          have hcl_le : cl (φ h) ≤ h :=
            closeFlat_le_of_subset M (Finset.coe_subset.mpr Finset.sdiff_subset)
          have hr_le : flatRk M' (φ h) ≤ 3 := by
            rw [← hcl_rk]
            have := strict.monotone hcl_le
            omega
          have hr_ne3 : flatRk M' (φ h) ≠ 3 := by
            intro h3
            have heq : cl (φ h) = h := eq_of_le_of_flatRk_eq M hcl_le (by rw [hcl_rk, h3, rh])
            exact hhnot (mem_image.mpr ⟨φ h, mem_filter.mpr ⟨mem_univ _, h3⟩, heq⟩)
          have hp_le : p ≤ h := by
            by_contra hnot
            have hdis := rank_one_disjoint_of_not_le hm rp hnot
            have hval : (φ h).val = h.val := Finset.sdiff_eq_self_of_disjoint hdis.symm
            have h3 : flatRk M' (φ h) = 3 := by
              rw [← hcl_rk, flatRk_closeFlat, hval]
              exact rh
            exact hr_ne3 h3
          exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hp_le, hcl_le⟩
        have hphi_inj : Set.InjOn φ (H_new : Set (FlatP M)) := by
          intro h₁ hh₁ h₂ hh₂ heq
          have hp1 := (hphi_props h₁ hh₁).2.1
          have hp2 := (hphi_props h₂ hh₂).2.1
          have hv : h₁.val \ p.val = h₂.val \ p.val := congrArg Subtype.val heq
          apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset hp1, ← Finset.sdiff_union_of_subset hp2, hv]
        have hphi_sub : H_new.image φ ⊆ flatsRk M' 2 := by
          intro ℓ' hℓ'
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hℓ'
          exact (hphi_props h hh).1
        -- Compare k_M(cl ℓ') vs k_{M'}(ℓ') for each ℓ' ∈ flatsRk M' 2
        have hk_bound (ℓ' : FlatP M') (hℓ' : ℓ' ∈ flatsRk M' 2) :
            (((flatsRk M' 3).filter (ℓ' ≤ ·)).card : ℤ) +
              (if ℓ' ∈ H_new.image φ then (1 : ℤ) else 0) ≤
            (((flatsRk M 3).filter (cl ℓ' ≤ ·)).card : ℤ) := by
          let S_old := ((flatsRk M' 3).filter (ℓ' ≤ ·)).image cl
          have hS_sub : S_old ⊆ (flatsRk M 3).filter (cl ℓ' ≤ ·) := by
            intro h hh
            obtain ⟨h', hh', rfl⟩ := mem_image.mp hh
            obtain ⟨hh'3, hle⟩ := mem_filter.mp hh'
            exact mem_filter.mpr ⟨hH_old_sub (mem_image_of_mem cl hh'3), hcl_mono hle⟩
          have hS_card : S_old.card = ((flatsRk M' 3).filter (ℓ' ≤ ·)).card :=
            card_image_of_injective _ hcl_inj
          split_ifs with hmem
          · obtain ⟨h, hh, rfl⟩ := mem_image.mp hmem
            have hh_in : h ∈ (flatsRk M 3).filter (cl (φ h) ≤ ·) :=
              mem_filter.mpr ⟨(mem_sdiff.mp hh).1, (hphi_props h hh).2.2⟩
            have hh_not : h ∉ S_old := fun h1 => by
              obtain ⟨h', hh', rfl⟩ := mem_image.mp h1
              exact (mem_sdiff.mp hh).2 (mem_image_of_mem cl (mem_filter.mp hh').1)
            have hsub : insert h S_old ⊆ (flatsRk M 3).filter (cl (φ h) ≤ ·) :=
              Finset.insert_subset hh_in hS_sub
            have hle := Finset.card_le_card hsub
            rw [card_insert_of_notMem hh_not, hS_card] at hle
            omega
          · have hle := Finset.card_le_card hS_sub
            rw [hS_card] at hle
            omega
        have hk_new_ge2 (ℓ : FlatP M) (hℓ : ℓ ∈ L_new) :
            (0 : ℤ) ≤ (((flatsRk M 3).filter (ℓ ≤ ·)).card : ℤ) - 2 := by
          have rℓ : flatRk M ℓ = 2 := (mem_filter.mp (mem_sdiff.mp hℓ).1).2
          have h2 := two_flat_successors M ℓ b (hi ℓ) (by change flatRk M ℓ + 2 ≤ flatRk M b; omega)
          have hfilt : (Icc ℓ b).filter (fun c => flatRk M c = 3) = (flatsRk M 3).filter (ℓ ≤ ·) := by
            ext c
            simp [flatsRk, flatRk, mem_filter, mem_Icc, hi c]
            tauto
          change 2 ≤ ((Icc ℓ b).filter (fun c => flatRk M c = flatRk M ℓ + 1)).card at h2
          rw [show flatRk M ℓ + 1 = 3 by omega, hfilt] at h2
          omega
        have hsum_diff :
            (∑ ℓ' ∈ flatsRk M' 2, ((((flatsRk M' 3).filter (ℓ' ≤ ·)).card : ℤ) - 2)) + (H_new.card : ℤ) ≤
            ∑ ℓ ∈ flatsRk M 2, ((((flatsRk M 3).filter (ℓ ≤ ·)).card : ℤ) - 2) := by
          have hpart : flatsRk M 2 = L_old ∪ L_new := (Finset.union_sdiff_of_subset hL_old_sub).symm
          have hdis : Disjoint L_old L_new := Finset.disjoint_sdiff
          rw [hpart, sum_union hdis, sum_image (fun _ _ _ _ h => hcl_inj h)]
          have hnew_nn : (0 : ℤ) ≤ ∑ ℓ ∈ L_new, ((((flatsRk M 3).filter (ℓ ≤ ·)).card : ℤ) - 2) :=
            Finset.sum_nonneg hk_new_ge2
          have hcard_img : (H_new.card : ℤ) =
              ∑ ℓ' ∈ flatsRk M' 2, if ℓ' ∈ H_new.image φ then (1 : ℤ) else 0 := by
            rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hphi_sub,
              Finset.card_image_of_injOn hphi_inj]
          rw [hcard_img, ← sum_add_distrib]
          have hle_old :
              (∑ ℓ' ∈ flatsRk M' 2,
                ((((flatsRk M' 3).filter (ℓ' ≤ ·)).card : ℤ) - 2 +
                  if ℓ' ∈ H_new.image φ then (1 : ℤ) else 0)) ≤
              ∑ ℓ' ∈ flatsRk M' 2, ((((flatsRk M 3).filter (cl ℓ' ≤ ·)).card : ℤ) - 2) :=
            Finset.sum_le_sum fun ℓ' hℓ' => by have := hk_bound ℓ' hℓ'; linarith
          linarith
        have hF_step : Fval M' + 1 ≤ Fval M := by
          unfold Fval
          omega
        omega
  exact aux _ M₀ rfl hM₀ hr₀

end OMA.P_arxiv_2507_01332_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_01332_R1_H2_R1.H1 := by
  intro n Q hQ M hm hr
  obtain ⟨h0, h21, hdiff⟩ := OMA.P_arxiv_2507_01332_R1_H2_R1_H1.rank_four_identities hQ hm hr
  have hsign := OMA.P_arxiv_2507_01332_R1_H2_R1_H1.characteristic_coeff_zero_sign M hm
  rw [hr] at hsign
  have hpl := OMA.P_arxiv_2507_01332_R1_H2_R1_H1.points_le_lines_rank_four M hm hr
  have hF := OMA.P_arxiv_2507_01332_R1_H2_R1_H1.rank_four_Fval_pos M hm hr
  unfold OMA.P_arxiv_2507_01332_R1_H2_R1_H1.Fval at hF
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    norm_num at hsign
    exact hsign
  · omega
  · dsimp only at hdiff
    omega
