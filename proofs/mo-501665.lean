import OMAStatements.S_mo_501665

/-!
The single-subgroup series comes from projecting a lattice onto one coordinate.
Following user45564's answer to MathOverflow question 501665, grouping pairs by
their sum expresses both pair series in terms of pairs that span their ambient
lattice. The intersection index includes one factor of the sum's index, and the
product of the two individual indices includes two.
-/

namespace OMA.MO501665

open Finset
open Finset.HasAntidiagonal (mem_antidiagonal)

private abbrev Lattice (n : ℕ) := Fin n → ℤ

private abbrev Grade {A : Type*} (p : ℕ) (f : A → ℕ) (k : ℕ) :=
  {a : A // f a = p ^ k}

private noncomputable def series {A : Type*} (p : ℕ) (f : A → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Nat.card (Grade p f k) : ℚ)

private abbrev antidiag (k : ℕ) := ↥(Finset.HasAntidiagonal.antidiagonal k)

private lemma pow_mul_iff {p a b k : ℕ} (hp : p.Prime) :
    a * b = p ^ k ↔ ∃ i j : ℕ, i + j = k ∧ a = p ^ i ∧ b = p ^ j := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p ^ k from ⟨b, h.symm⟩)
    have h' : p ^ i * b = p ^ i * p ^ (k - i) := by
      rw [h, ← pow_add, Nat.add_sub_of_le hi]
    exact ⟨i, k - i, Nat.add_sub_of_le hi,
      rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h'⟩
  · rintro ⟨i, j, rfl, rfl, rfl⟩
    exact (pow_add p i j).symm

private noncomputable def sigmaGrade {B : Type*} {C : B → Type*} {p : ℕ} (hp : p.Prime)
    (f : B → ℕ) (g : ∀ b, C b → ℕ) (k : ℕ) :
    Grade p (fun x : Σ b, C b => f x.1 * g x.1 x.2) k ≃
      Σ d : antidiag k, Σ b : Grade p f d.1.1, Grade p (g b.1) d.1.2 := by
  refine (Equiv.ofBijective
    (fun x : Σ d : antidiag k, Σ b : Grade p f d.1.1, Grade p (g b.1) d.1.2 =>
      (⟨⟨x.2.1.1, x.2.2.1⟩, by
        change f x.2.1.1 * g x.2.1.1 x.2.2.1 = p ^ k
        rw [x.2.1.2, x.2.2.2, ← pow_add, mem_antidiagonal.mp x.1.2]⟩ :
        Grade p (fun y : Σ b, C b => f y.1 * g y.1 y.2) k)) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      ⟨⟨⟨i', j'⟩, hij'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ h
    have hh : (⟨b, c⟩ : Σ b, C b) = ⟨b', c'⟩ := congrArg Subtype.val h
    have hbb : b = b' := congrArg Sigma.fst hh
    subst b'
    have hcc : c = c' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    subst c'
    have hi : i = i' := pow_right_injective₀ hp.pos hp.ne_one (hb.symm.trans hb')
    have hj : j = j' := pow_right_injective₀ hp.pos hp.ne_one (hc.symm.trans hc')
    subst i'
    subst j'
    rfl
  · rintro ⟨⟨b, c⟩, h⟩
    obtain ⟨i, j, hij, hb, hc⟩ := (pow_mul_iff hp).mp h
    exact ⟨⟨⟨(i, j), mem_antidiagonal.mpr hij⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩

private noncomputable def gradeMul {A B : Type*} {p : ℕ} (hp : p.Prime)
    (f : A → ℕ) (g : B → ℕ) (k : ℕ) :
    Grade p (fun x : A × B => f x.1 * g x.2) k ≃
      Σ d : antidiag k, Grade p f d.1.1 × Grade p g d.1.2 :=
  ((Equiv.sigmaEquivProd A B).symm.subtypeEquiv (fun _ => Iff.rfl)).trans
    ((sigmaGrade hp f (fun _ => g) k).trans
      (Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _))

private lemma coeff_mul_card {A B : ℕ → Type*} [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (k : ℕ) :
    PowerSeries.coeff k
      ((PowerSeries.mk fun i => (Nat.card (A i) : ℚ)) *
        (PowerSeries.mk fun i => (Nat.card (B i) : ℚ))) =
      (Nat.card (Σ d : antidiag k, A d.1.1 × B d.1.2) : ℚ) := by
  classical
  rw [PowerSeries.coeff_mul, Nat.card_sigma, Nat.cast_sum]
  simp only [PowerSeries.coeff_mk, Nat.card_prod, Nat.cast_mul]
  exact (Finset.sum_coe_sort _ _).symm

private noncomputable def indexEquiv {M N : Type*} [AddGroup M] [AddGroup N]
    (e : M ≃+ N) (p k : ℕ) :
    Grade p (AddSubgroup.index (G := M)) k ≃ Grade p (AddSubgroup.index (G := N)) k :=
  e.mapAddSubgroup.toEquiv.subtypeEquiv fun H => by
    change H.index = p ^ k ↔ (H.map (e : M →+ N)).index = p ^ k
    rw [AddSubgroup.index_map_equiv H e]

/-- All subgroups of index `p ^ k` contain the image of multiplication by `p ^ k`.
Their images in the resulting finite quotient determine them. -/
private lemma finiteIndexGrade {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Finite (Grade p (AddSubgroup.index (G := M)) k) := by
  let R := (nsmulAddMonoidHom (α := M) (p ^ k)).range
  have hR : R.index ≠ 0 := by
    dsimp [R]
    rw [AddSubgroup.index_range_nsmul]
    exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)
  let _ : Finite (M ⧸ R) := AddSubgroup.index_ne_zero_iff_finite.mp hR
  let f := QuotientAddGroup.mk' R
  have hle (H : Grade p (AddSubgroup.index (G := M)) k) : R ≤ H.1 := by
    obtain ⟨H, hH⟩ := H
    rintro _ ⟨x, rfl⟩
    change p ^ k • x ∈ H
    change H.index = p ^ k at hH
    rw [← hH]
    exact H.nsmul_index_mem x
  refine Finite.of_injective
    (fun H : Grade p (AddSubgroup.index (G := M)) k => (H.1.map f : Set (M ⧸ R))) ?_
  intro H J h
  have hm : H.1.map f = J.1.map f := SetLike.coe_injective h
  apply Subtype.ext
  have hh (S : Grade p (AddSubgroup.index (G := M)) k) : (S.1.map f).comap f = S.1 := by
    rw [AddSubgroup.comap_map_eq, show f.ker = R from QuotientAddGroup.ker_mk' R,
      sup_eq_left.mpr (hle S)]
  rw [← hh H, hm, hh J]

private lemma intSubgroup (S : AddSubgroup ℤ) :
    S = AddSubgroup.zmultiples (S.index : ℤ) := by
  obtain ⟨a, ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic S)
  have he : S = AddSubgroup.zmultiples (a : ℤ) := by
    ext x
    constructor
    · intro hx
      have h : (⟨x, hx⟩ : S) ∈ AddSubgroup.zmultiples a := by rw [ha]; trivial
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, congrArg Subtype.val hz⟩
    · intro hx
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact S.zsmul_mem a.2 z
  have hindex : S.index = (a : ℤ).natAbs :=
    (congrArg AddSubgroup.index he).trans (Int.index_zmultiples _)
  rw [hindex, Int.zmultiples_natAbs]
  exact he

section Projection

variable {M : Type*} [AddCommGroup M]

private abbrev head (H : AddSubgroup (ℤ × M)) := H.map (AddMonoidHom.fst ℤ M)
private abbrev tail (H : AddSubgroup (ℤ × M)) := H.comap (AddMonoidHom.inr ℤ M)

private lemma index_prod_split (H : AddSubgroup (ℤ × M)) :
    H.index = (tail H).index * (head H).index := by
  let f := AddMonoidHom.fst ℤ M
  let g := AddMonoidHom.inr ℤ M
  have hf : Function.Surjective f := fun z => ⟨(z, 0), rfl⟩
  have hg : (⊤ : AddSubgroup M).map g = f.ker := by
    ext ⟨z, x⟩
    change (∃ y, y ∈ (⊤ : AddSubgroup M) ∧ (0, y) = (z, x)) ↔ z = 0
    simp [Prod.mk.injEq, eq_comm]
  change H.index = (H.comap g).index * (H.map f).index
  rw [← AddSubgroup.relIndex_top_right (H := H.comap g), AddSubgroup.relIndex_comap, hg,
    AddSubgroup.index_map, f.range_eq_top_of_surjective hf, AddSubgroup.index_top, mul_one,
    ← AddSubgroup.relIndex_sup_left, ← AddSubgroup.relIndex_mul_index le_sup_left]

/-- In a subgroup with first projection `bℤ`, the lift of `b` in the
second coordinate is determined modulo the subgroup over zero. -/
private def triangular (b : ℕ) (S : AddSubgroup M) (q : M ⧸ S) :
    AddSubgroup (ℤ × M) where
  carrier := {x | ∃ t : ℤ, x.1 = t * (b : ℤ) ∧ QuotientAddGroup.mk' S x.2 = t • q}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a c ⟨t, ht, ht'⟩ ⟨s, hs, hs'⟩
    refine ⟨t + s, ?_, ?_⟩
    · change a.1 + c.1 = (t + s) * _
      rw [ht, hs, add_mul]
    · change QuotientAddGroup.mk' S (a.2 + c.2) = (t + s) • q
      rw [map_add, ht', hs', add_zsmul]
  neg_mem' := by
    rintro a ⟨t, ht, ht'⟩
    refine ⟨-t, ?_, ?_⟩
    · change -a.1 = -t * _
      rw [ht, neg_mul]
    · change QuotientAddGroup.mk' S (-a.2) = -t • q
      rw [map_neg, ht', neg_zsmul]

private lemma tail_triangular (b : ℕ) (hb : b ≠ 0) (S : AddSubgroup M) (q : M ⧸ S) :
    tail (triangular b S q) = S := by
  ext x
  have hz : QuotientAddGroup.mk' S x = 0 ↔ x ∈ S := by
    change x ∈ (QuotientAddGroup.mk' S).ker ↔ _
    rw [QuotientAddGroup.ker_mk']
  change (∃ t : ℤ, 0 = t * (b : ℤ) ∧ QuotientAddGroup.mk' S x = t • q) ↔ x ∈ S
  constructor
  · rintro ⟨t, ht, hx⟩
    have : t = 0 := (mul_eq_zero.mp ht.symm).resolve_right (by exact_mod_cast hb)
    subst t
    exact hz.mp (by simpa using hx)
  · intro hx
    exact ⟨0, by simp, by simpa using hz.mpr hx⟩

private lemma head_triangular (b : ℕ) (S : AddSubgroup M) (q : M ⧸ S) :
    head (triangular b S q) = AddSubgroup.zmultiples (b : ℤ) := by
  ext z
  change (∃ x : ℤ × M, x ∈ triangular b S q ∧ x.1 = z) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨⟨z', x⟩, ⟨t, ht, _⟩, rfl⟩
    exact ⟨t, by simpa [zsmul_eq_mul] using ht.symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective S (t • q)
    exact ⟨(t • (b : ℤ), x), ⟨t, by simp, hx⟩, rfl⟩

private lemma triangular_index (b : ℕ) (hb : b ≠ 0) (S : AddSubgroup M) (q : M ⧸ S) :
    (triangular b S q).index = S.index * b := by
  rw [index_prod_split, tail_triangular b hb, head_triangular, Int.index_zmultiples,
    Int.natAbs_natCast]

private lemma exists_triangular (H : AddSubgroup (ℤ × M)) :
    ∃ q : M ⧸ tail H, triangular (head H).index (tail H) q = H := by
  let b := (head H).index
  have hhead : head H = AddSubgroup.zmultiples (b : ℤ) := intSubgroup _
  have hb : (b : ℤ) ∈ head H := by
    rw [hhead]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨⟨z, x⟩, hx, hz⟩ := hb
  change z = (b : ℤ) at hz
  subst z
  refine ⟨QuotientAddGroup.mk' (tail H) x, ?_⟩
  ext ⟨z, y⟩
  change (∃ t : ℤ, z = t * (b : ℤ) ∧ QuotientAddGroup.mk' (tail H) y =
    t • QuotientAddGroup.mk' (tail H) x) ↔ (z, y) ∈ H
  have htail (y' : M) : QuotientAddGroup.mk' (tail H) y' = 0 ↔ (0, y') ∈ H := by
    change y' ∈ (QuotientAddGroup.mk' (tail H)).ker ↔ _
    rw [QuotientAddGroup.ker_mk']
    rfl
  have hq (t : ℤ) : QuotientAddGroup.mk' (tail H) y =
      t • QuotientAddGroup.mk' (tail H) x ↔ (0, y - t • x) ∈ H := by
    rw [← htail, map_sub, map_zsmul, sub_eq_zero]
  have hmul (t : ℤ) : (t * (b : ℤ), t • x) ∈ H := by
    simpa [Prod.smul_mk, zsmul_eq_mul] using H.zsmul_mem hx t
  constructor
  · rintro ⟨t, rfl, h⟩
    simpa using H.add_mem ((hq t).mp h) (hmul t)
  · intro hy
    have hz : z ∈ head H := ⟨(z, y), hy, rfl⟩
    rw [hhead, AddSubgroup.mem_zmultiples_iff] at hz
    obtain ⟨t, ht⟩ := hz
    have ht' : z = t * (b : ℤ) := by simpa [zsmul_eq_mul] using ht.symm
    exact ⟨t, ht', (hq t).mpr (by simpa [Prod.sub_def, ht'] using H.sub_mem hy (hmul t))⟩

private lemma triangular_injective (b : ℕ) (hb : b ≠ 0) (S : AddSubgroup M) :
    Function.Injective (triangular b S) := by
  intro q r h
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective S q
  have hmem : ((b : ℤ), x) ∈ triangular b S q := ⟨1, by simp, by simpa using hx⟩
  rw [h] at hmem
  obtain ⟨t, ht, hr⟩ := hmem
  have ht' : t = 1 := mul_right_cancel₀ (by exact_mod_cast hb : (b : ℤ) ≠ 0)
    (ht.symm.trans (one_mul _).symm)
  simpa [ht', hx] using hr

end Projection

private def splitLattice (n : ℕ) : Lattice (n + 1) ≃+ ℤ × Lattice n where
  toEquiv := (Fin.succFunEquiv ℤ n).trans (Equiv.prodComm _ _)
  map_add' _ _ := rfl

private abbrev IndexType (M : Type*) [AddGroup M] (p k : ℕ) :=
  Grade p (AddSubgroup.index (G := M)) k

private noncomputable def splitGrade {M : Type*} [AddCommGroup M] {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    IndexType (ℤ × M) p k ≃
      Σ d : antidiag k, Σ S : IndexType M p d.1.1, M ⧸ S.1 := by
  classical
  refine (Equiv.ofBijective
    (fun x : Σ d : antidiag k, Σ S : IndexType M p d.1.1, M ⧸ S.1 =>
      (⟨triangular (p ^ x.1.1.2) x.2.1.1 x.2.2, by
        rw [triangular_index _ (pow_ne_zero _ hp.ne_zero), x.2.1.2, ← pow_add,
          mem_antidiagonal.mp x.1.2]⟩ : IndexType (ℤ × M) p k))
    ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨S, hS⟩, q⟩ ⟨⟨⟨i', j'⟩, hij'⟩, ⟨S', hS'⟩, q'⟩ h
    have hH : triangular (p ^ j) S q = triangular (p ^ j') S' q' :=
      congrArg Subtype.val h
    have hj : p ^ j = p ^ j' := by
      simpa only [head_triangular, Int.index_zmultiples, Int.natAbs_natCast] using
        congrArg (fun H => (head H).index) hH
    have hs : S = S' := by
      simpa only [tail_triangular _ (pow_ne_zero _ hp.ne_zero)] using congrArg tail hH
    subst S'
    have hi : i = i' := pow_right_injective₀ hp.pos hp.ne_one (hS.symm.trans hS')
    have hj' : j = j' := pow_right_injective₀ hp.pos hp.ne_one hj
    subst i'
    subst j'
    have hq : q = q' := triangular_injective _ (pow_ne_zero _ hp.ne_zero) S hH
    subst q'
    rfl
  · rintro ⟨H, hH⟩
    change H.index = p ^ k at hH
    rw [index_prod_split] at hH
    obtain ⟨i, j, hij, hi, hj⟩ := (pow_mul_iff hp).mp hH
    obtain ⟨q, hq⟩ := exists_triangular H
    refine ⟨⟨⟨(i, j), mem_antidiagonal.mpr hij⟩, ⟨tail H, hi⟩, q⟩,
      Subtype.ext ?_⟩
    change triangular (p ^ j) (tail H) q = H
    rwa [← hj]

private noncomputable def subgroupSeries (p n : ℕ) : PowerSeries ℚ :=
  series p (AddSubgroup.index (G := Lattice n))

/-- If the subgroup over zero has index `p ^ i`, there are `p ^ i` choices
of the second coordinate of a lift of the positive generator of the projection. -/
private lemma coeff_subgroupSeries_succ {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    PowerSeries.coeff k (subgroupSeries p (n + 1)) =
      PowerSeries.coeff k
        (PowerSeries.rescale (p : ℚ) (subgroupSeries p n) * PowerSeries.mk 1) := by
  classical
  let (i : ℕ) : Fintype (IndexType (Lattice n) p i) := @Fintype.ofFinite _ (finiteIndexGrade hp i)
  have {i : ℕ} (S : IndexType (Lattice n) p i) : Finite (Lattice n ⧸ S.1) :=
    AddSubgroup.index_ne_zero_iff_finite.mp (S.2.trans_ne (pow_ne_zero _ hp.ne_zero))
  rw [subgroupSeries, series, PowerSeries.coeff_mk,
    Nat.card_congr ((indexEquiv (splitLattice n) p k).trans (splitGrade hp k)),
    Nat.card_sigma, Nat.cast_sum]
  conv_rhs => rw [PowerSeries.coeff_mul, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.card_sigma, Nat.cast_sum, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  have h (S : IndexType (Lattice n) p d.1.1) :
      Nat.card (Lattice n ⧸ S.1) = p ^ d.1.1 := S.2
  simp [h, subgroupSeries, series, mul_comm]

private lemma subgroupSeries_zero {p : ℕ} (hp : p.Prime) : subgroupSeries p 0 = 1 := by
  ext k
  rw [subgroupSeries, series, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have htop (H : AddSubgroup (Lattice 0)) : H = ⊤ := by
    ext x
    have : x = 0 := Subsingleton.elim _ _
    subst x
    exact iff_of_true (H.zero_mem) (AddSubgroup.mem_top 0)
  by_cases hk : k = 0
  · subst k
    have : Nonempty (IndexType (Lattice 0) p 0) := ⟨⟨⊤, by simp⟩⟩
    have : Subsingleton (IndexType (Lattice 0) p 0) :=
      ⟨fun H J => Subtype.ext ((htop H.1).trans (htop J.1).symm)⟩
    rw [Nat.card_unique, Nat.cast_one, if_pos rfl]
  · let _ : IsEmpty (IndexType (Lattice 0) p k) := ⟨fun H => by
      have hh := H.2
      change H.1.index = p ^ k at hh
      rw [htop H.1, AddSubgroup.index_top] at hh
      exact hk (pow_right_injective₀ hp.pos hp.ne_one (hh.symm.trans (pow_zero p).symm))⟩
    simp [hk]

private noncomputable abbrev poly (p n : ℕ) : PowerSeries ℚ :=
  (OMA.S_mo_501665.F p n : PowerSeries ℚ)

private lemma poly_prod (p n : ℕ) : poly p n =
    ∏ i ∈ Finset.range n, (1 - PowerSeries.C ((p ^ i : ℕ) : ℚ) * PowerSeries.X) := by
  change Polynomial.coeToPowerSeries.ringHom
    (∏ i ∈ Finset.range n, (1 - Polynomial.C ((p ^ i : ℕ) : ℚ) * Polynomial.X)) = _
  rw [map_prod]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

private lemma rescale_const (r a : ℚ) :
    PowerSeries.rescale r (PowerSeries.C a) = PowerSeries.C a := by
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split <;> simp_all

private lemma poly_succ (p n : ℕ) :
    poly p (n + 1) =
      PowerSeries.rescale (p : ℚ) (poly p n) * (1 - PowerSeries.X) := by
  rw [poly_prod, poly_prod, Finset.prod_range_succ', map_prod]
  simp only [map_sub, map_one, map_mul, rescale_const, PowerSeries.rescale_X, pow_zero,
    Nat.cast_one, map_one, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_succ, Nat.cast_mul, map_mul, mul_assoc]

private lemma subgroupSeries_mul_poly {p : ℕ} (hp : p.Prime) (n : ℕ) :
    subgroupSeries p n * poly p n = 1 := by
  induction n with
  | zero => simp [subgroupSeries_zero hp, poly_prod]
  | succ n ih =>
    have hA : subgroupSeries p (n + 1) =
        PowerSeries.rescale (p : ℚ) (subgroupSeries p n) * PowerSeries.mk 1 :=
      PowerSeries.ext (coeff_subgroupSeries_succ hp n)
    rw [hA, poly_succ, mul_mul_mul_comm, ← map_mul, ih, map_one,
      PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]

private abbrev SubgroupPair (M : Type*) [AddGroup M] := AddSubgroup M × AddSubgroup M

private abbrev Spanning (M : Type*) [AddGroup M] :=
  {ab : SubgroupPair M // ab.1 ⊔ ab.2 = ⊤}

private noncomputable abbrev indexProduct {M : Type*} [AddGroup M] (ab : SubgroupPair M) :=
  ab.1.index * ab.2.index

private noncomputable abbrev spanningIndex {M : Type*} [AddGroup M] (ab : Spanning M) :=
  indexProduct ab.1

private noncomputable abbrev intersectionIndex {M : Type*} [AddGroup M] (ab : SubgroupPair M) :=
  (ab.1 ⊓ ab.2).index

section Sum

variable {M : Type*} [AddCommGroup M]

private def joinPair (x : Σ K : AddSubgroup M, Spanning K) : SubgroupPair M :=
  (x.2.1.1.map x.1.subtype, x.2.1.2.map x.1.subtype)

private lemma sup_joinPair (x : Σ K : AddSubgroup M, Spanning K) :
    (joinPair x).1 ⊔ (joinPair x).2 = x.1 := by
  change x.2.1.1.map x.1.subtype ⊔ x.2.1.2.map x.1.subtype = x.1
  rw [← AddSubgroup.map_sup, x.2.2, ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]

/-- A pair of subgroups is determined by its sum and the pair it induces in that sum. -/
private noncomputable def joinEquiv : (Σ K : AddSubgroup M, Spanning K) ≃ SubgroupPair M :=
  Equiv.ofBijective joinPair (by
    constructor
    · rintro ⟨K, ab⟩ ⟨K', ab'⟩ h
      have hK : K = K' := by
        simpa only [sup_joinPair] using
          congrArg (fun x : SubgroupPair M => x.1 ⊔ x.2) h
      subst K'
      apply congrArg (Sigma.mk K)
      apply Subtype.ext
      apply Prod.ext
      · exact (AddSubgroup.MapSubtype.orderIso K).injective
          (Subtype.ext (congrArg Prod.fst h))
      · exact (AddSubgroup.MapSubtype.orderIso K).injective
          (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨G, H⟩
      refine ⟨⟨G ⊔ H, ⟨(G.addSubgroupOf (G ⊔ H), H.addSubgroupOf (G ⊔ H)),
        codisjoint_iff.mp (AddSubgroup.codisjoint_addSubgroupOf_sup G H)⟩⟩, ?_⟩
      exact Prod.ext (AddSubgroup.map_addSubgroupOf_eq_of_le le_sup_left)
        (AddSubgroup.map_addSubgroupOf_eq_of_le le_sup_right))

private lemma spanning_inf (x : Spanning M) :
    intersectionIndex x.1 = spanningIndex x := by
  obtain ⟨⟨G, H⟩, h⟩ := x
  change (G ⊓ H).index = G.index * H.index
  rw [← AddSubgroup.relIndex_mul_index (show G ⊓ H ≤ H from inf_le_right),
    AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_left H G,
    show G ⊔ H = ⊤ from h, AddSubgroup.relIndex_top_right]

private lemma intersection_joinPair (x : Σ K : AddSubgroup M, Spanning K) :
    intersectionIndex (joinPair x) = x.1.index * spanningIndex x.2 := by
  change (x.2.1.1.map x.1.subtype ⊓ x.2.1.2.map x.1.subtype).index = _
  rw [← AddSubgroup.map_inf _ _ _ x.1.subtype_injective, AddSubgroup.index_map_subtype, mul_comm]
  exact congrArg (fun m => x.1.index * m) (spanning_inf x.2)

private lemma product_joinPair (x : Σ K : AddSubgroup M, Spanning K) :
    indexProduct (joinPair x) = x.1.index ^ 2 * spanningIndex x.2 := by
  change (x.2.1.1.map x.1.subtype).index * (x.2.1.2.map x.1.subtype).index = _
  rw [AddSubgroup.index_map_subtype, AddSubgroup.index_map_subtype, pow_two]
  change _ = _ * (x.2.1.1.index * x.2.1.2.index)
  ac_rfl

end Sum

private noncomputable def spanningEquiv {M N : Type*} [AddGroup M] [AddGroup N]
    (e : M ≃+ N) (p k : ℕ) :
    Grade p (spanningIndex (M := M)) k ≃ Grade p (spanningIndex (M := N)) k := by
  let es := e.mapAddSubgroup
  let ep : Spanning M ≃ Spanning N :=
    (es.toEquiv.prodCongr es.toEquiv).subtypeEquiv (fun ab => by
      change ab.1 ⊔ ab.2 = ⊤ ↔ es ab.1 ⊔ es ab.2 = ⊤
      rw [← es.map_sup, ← es.map_top, es.injective.eq_iff])
  refine ep.subtypeEquiv fun ab => ?_
  change ab.1.1.index * ab.1.2.index = p ^ k ↔
    (ab.1.1.map (e : M →+ N)).index * (ab.1.2.map (e : M →+ N)).index = p ^ k
  rw [AddSubgroup.index_map_equiv, AddSubgroup.index_map_equiv]

private lemma finiteSpanning {p n : ℕ} (hp : p.Prime) (k : ℕ) :
    Finite (Grade p (spanningIndex (M := Lattice n)) k) := by
  have (i : ℕ) : Finite (IndexType (Lattice n) p i) := finiteIndexGrade hp i
  let e := gradeMul hp (AddSubgroup.index (G := Lattice n)) (AddSubgroup.index (G := Lattice n)) k
  have : Finite (Grade p (indexProduct (M := Lattice n)) k) := Finite.of_equiv _ e.symm
  apply Finite.of_injective
    (fun x : Grade p (spanningIndex (M := Lattice n)) k =>
      (⟨x.1.1, x.2⟩ : Grade p (indexProduct (M := Lattice n)) k))
  intro x y h
  have hxy : x.1.1 = y.1.1 := congrArg
    (fun z : Grade p (indexProduct (M := Lattice n)) k => z.1) h
  exact Subtype.ext (Subtype.ext hxy)

private lemma pairSeriesFactor {p n : ℕ} (hp : p.Prime)
    (f : SubgroupPair (Lattice n) → ℕ) (g : AddSubgroup (Lattice n) → ℕ)
    (hw : ∀ x : Σ K : AddSubgroup (Lattice n), Spanning K,
      f (joinPair x) = g x.1 * spanningIndex x.2)
    (hg : ∀ K i, g K = p ^ i → K.index ≠ 0)
    (hf : ∀ i, Finite (Grade p g i)) :
    series p f = series p g * series p (spanningIndex (M := Lattice n)) := by
  have (i : ℕ) : Finite (Grade p (spanningIndex (M := Lattice n)) i) := finiteSpanning hp i
  ext k
  let e₁ : Grade p f k ≃ Grade p
      (fun x : Σ K : AddSubgroup (Lattice n), Spanning K => g x.1 * spanningIndex x.2) k :=
    (joinEquiv.subtypeEquiv fun x => by
      change g x.1 * spanningIndex x.2 = p ^ k ↔ f (joinPair x) = p ^ k
      rw [hw]).symm
  let e₂ := sigmaGrade hp g (fun K : AddSubgroup (Lattice n) => spanningIndex (M := K)) k
  let e₃ : (Σ d : antidiag k, Σ K : Grade p g d.1.1, Grade p (spanningIndex (M := K.1)) d.1.2) ≃
      Σ d : antidiag k, Grade p g d.1.1 × Grade p (spanningIndex (M := Lattice n)) d.1.2 :=
    Equiv.sigmaCongrRight fun d =>
      (Equiv.sigmaCongrRight fun K : Grade p g d.1.1 =>
        spanningEquiv (Int.addSubgroup_index_ne_zero_iff.mp (hg K.1 d.1.1 K.2)).some p d.1.2).trans
          (Equiv.sigmaEquivProd _ _)
  change PowerSeries.coeff k (series p f) =
    PowerSeries.coeff k (series p g * series p (spanningIndex (M := Lattice n)))
  rw [series, PowerSeries.coeff_mk, Nat.card_congr (e₁.trans (e₂.trans e₃))]
  exact (coeff_mul_card k).symm

private lemma square_iff {p a k : ℕ} (hp : p.Prime) :
    a ^ 2 = p ^ k ↔ ∃ j, k = 2 * j ∧ a = p ^ j := by
  rw [pow_two]
  constructor
  · intro h
    obtain ⟨i, j, hij, hi, hj⟩ := (pow_mul_iff hp).mp h
    have hij' : i = j := pow_right_injective₀ hp.pos hp.ne_one (hi.symm.trans hj)
    exact ⟨i, by omega, hi⟩
  · rintro ⟨j, rfl, rfl⟩
    rw [← pow_add, two_mul]

private noncomputable abbrev doubleX := PowerSeries.expand (R := ℚ) 2 (by decide)

private noncomputable abbrev indexSquare {M : Type*} [AddGroup M] (K : AddSubgroup M) :=
  K.index ^ 2

private def squareGradeEquiv {M : Type*} [AddGroup M] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Grade p (indexSquare (M := M)) (2 * k) ≃ IndexType M p k :=
  Equiv.subtypeEquivRight fun K => by
    change K.index ^ 2 = p ^ (2 * k) ↔ K.index = p ^ k
    rw [square_iff hp]
    exact ⟨fun ⟨j, hj, hK⟩ => by rwa [show j = k by omega] at hK,
      fun hK => ⟨k, rfl, hK⟩⟩

private lemma isEmpty_squareGrade {M : Type*} [AddGroup M] {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : ¬ 2 ∣ k) : IsEmpty (Grade p (indexSquare (M := M)) k) :=
  ⟨fun H => by
    obtain ⟨j, hj, _⟩ := (square_iff hp).mp H.2
    exact hk ⟨j, hj⟩⟩

private lemma finiteSquareGrade {p n : ℕ} (hp : p.Prime) (k : ℕ) :
    Finite (Grade p (indexSquare (M := Lattice n)) k) := by
  by_cases hk : 2 ∣ k
  · obtain ⟨j, rfl⟩ := hk
    have : Finite (IndexType (Lattice n) p j) := finiteIndexGrade hp j
    exact Finite.of_equiv _ (squareGradeEquiv hp j).symm
  · have := isEmpty_squareGrade (M := Lattice n) hp hk
    infer_instance

private lemma squareSeries_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    series p (indexSquare (M := Lattice n)) = doubleX (subgroupSeries p n) := by
  ext k
  rw [series, PowerSeries.coeff_mk]
  by_cases hk : 2 ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [Nat.card_congr (squareGradeEquiv hp j), PowerSeries.coeff_expand_mul,
      subgroupSeries, series, PowerSeries.coeff_mk]
  · have := isEmpty_squareGrade (M := Lattice n) hp hk
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hk]
    simp

private lemma productSeries_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    series p (indexProduct (M := Lattice n)) = subgroupSeries p n * subgroupSeries p n := by
  have (i : ℕ) : Finite (IndexType (Lattice n) p i) := finiteIndexGrade hp i
  ext k
  rw [series, PowerSeries.coeff_mk,
    Nat.card_congr (gradeMul hp (AddSubgroup.index (G := Lattice n))
      (AddSubgroup.index (G := Lattice n)) k)]
  exact (coeff_mul_card k).symm

private lemma intersectionSeries_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    series p (intersectionIndex (M := Lattice n)) = doubleX (poly p n) * subgroupSeries p n ^ 3 := by
  let B := series p (spanningIndex (M := Lattice n))
  have hmeet : series p (intersectionIndex (M := Lattice n)) = subgroupSeries p n * B :=
    pairSeriesFactor hp intersectionIndex AddSubgroup.index intersection_joinPair
      (fun _ _ h => h.trans_ne (pow_ne_zero _ hp.ne_zero)) (finiteIndexGrade hp)
  have hprod : series p (indexProduct (M := Lattice n)) = doubleX (subgroupSeries p n) * B := by
    rw [← squareSeries_eq hp]
    exact pairSeriesFactor hp indexProduct indexSquare product_joinPair (by
      intro K i h hK
      change K.index ^ 2 = p ^ i at h
      rw [hK, zero_pow (by decide : 2 ≠ 0)] at h
      exact (pow_ne_zero _ hp.ne_zero) h.symm) (finiteSquareGrade hp)
  have hdouble : doubleX (subgroupSeries p n) * doubleX (poly p n) = 1 := by
    rw [← map_mul, subgroupSeries_mul_poly hp, map_one]
  calc
    _ = subgroupSeries p n * B := hmeet
    _ = (doubleX (subgroupSeries p n) * doubleX (poly p n)) * (subgroupSeries p n * B) := by
      rw [hdouble, one_mul]
    _ = doubleX (poly p n) * (subgroupSeries p n * (doubleX (subgroupSeries p n) * B)) := by
      ac_rfl
    _ = _ := by rw [← hprod, productSeries_eq hp]; ring

private lemma subgroupSeries_eq_inv {p : ℕ} (hp : p.Prime) (n : ℕ) :
    subgroupSeries p n = PowerSeries.invOfUnit (poly p n) (Units.mk0 1 one_ne_zero) := by
  let u : ℚˣ := Units.mk0 1 one_ne_zero
  have hc : PowerSeries.constantCoeff (poly p n) = u := by
    rw [poly_prod, map_prod]
    simp [u]
  have hi := PowerSeries.mul_invOfUnit (poly p n) u hc
  change subgroupSeries p n = PowerSeries.invOfUnit (poly p n) u
  calc
    _ = subgroupSeries p n * (poly p n * PowerSeries.invOfUnit (poly p n) u) := by rw [hi, mul_one]
    _ = _ := by rw [← mul_assoc, subgroupSeries_mul_poly hp, one_mul]

private lemma expand_poly (p n : ℕ) :
    doubleX (poly p n) =
      (↑((OMA.S_mo_501665.F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) := by
  ext k
  rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_coe,
    Polynomial.coeff_expand (by decide : 0 < 2), PowerSeries.coeff_expand]
  simp only [poly, Polynomial.coeff_coe]

end OMA.MO501665

open OMA.MO501665 in
theorem OMA.solution : type_of% @OMA.S_mo_501665.main := by
  intro p hp n k _ _
  rw [← expand_poly, ← subgroupSeries_eq_inv hp, ← intersectionSeries_eq hp]
  simp only [series, PowerSeries.coeff_mk, AddSubgroup.relIndex_top_right]

