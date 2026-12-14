import OMAStatements.S_mo_492446

open scoped BigOperators
open OMA.S_mo_492446

private abbrev Face {n m : ℕ} (T : Triangulation n m) := ↥T.faces

private theorem combination_apply {n : ℕ} (s : Finset (Lattice n)) (w : s → ℝ)
    (i : Fin (n + 1)) :
    combination s w i = ∑ v : s, w v * (v.val i : ℝ) := by
  simp [combination, realVector, Finset.sum_apply]

private theorem combination_scale {n : ℕ} (s : Finset (Lattice n)) (w : s → ℝ) (a : ℝ) :
    combination s (fun v => a * w v) = fun i => a * combination s w i := by
  ext i
  simp [combination_apply, Finset.mul_sum, mul_assoc]

private theorem combination_bounds {n m : ℕ} {T : Triangulation n m} (s : Face T)
    (w : s.val → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∀ i, 0 ≤ combination s.val w i) ∧
      ∑ i, combination s.val w i = (∑ v, w v) * m := by
  constructor
  · intro i
    rw [combination_apply]
    apply Finset.sum_nonneg
    intro v _
    exact mul_nonneg (hw v) (by exact_mod_cast (T.lattice_vertices _ s.2 _ v.2).1 i)
  · simp only [combination_apply]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast (T.lattice_vertices _ s.2 _ v.2).2

private theorem combination_inj {n m : ℕ} {T : Triangulation n m} (s : Face T) :
    Function.Injective (combination s.val) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp (T.independent _ s.2)

private theorem realVector_inj {n : ℕ} : Function.Injective (@realVector n) := by
  intro x y h
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast hi

private def intCombination {n : ℕ} (s : Finset (Lattice n)) (q : s → ℕ) :
    Lattice n := fun i => ∑ v : s, (q v : ℤ) * v.val i

private theorem combination_add_nat {n : ℕ} (s : Finset (Lattice n))
    (w : s → ℝ) (q : s → ℕ) (x : Lattice n)
    (hw : combination s w = realVector x) :
    combination s (fun v => w v + (q v : ℝ)) =
      realVector (x + intCombination s q) := by
  funext i
  have h := congrFun hw i
  simp only [combination_apply, add_mul, Finset.sum_add_distrib]
  rw [← combination_apply, h]
  simp [realVector, intCombination]

private theorem combination_sub_nat {n : ℕ} (s : Finset (Lattice n))
    (w : s → ℝ) (q : s → ℕ) (x : Lattice n)
    (hw : combination s w = realVector x) :
    combination s (fun v => w v - (q v : ℝ)) =
      realVector (x - intCombination s q) := by
  funext i
  have h := congrFun hw i
  simp only [combination_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← combination_apply, h]
  simp [realVector, intCombination]

private abbrev Points (n m t : ℕ) :=
  {x : Lattice n // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (t : ℤ) * m}

-- The total weight is the dilation factor, so each positive-weight face is a relative interior.
private structure WeightedFace {n m : ℕ} (T : Triangulation n m) (t : ℕ) where
  face : Face T
  weight : face.val → ℝ
  point : Lattice n
  pos : ∀ v, 0 < weight v
  total : ∑ v, weight v = t
  integral : combination face.val weight = realVector point

private theorem same_face {n m t : ℕ} {T : Triangulation n m} (ht : 0 < t)
    {s r : Face T} (w : s.val → ℝ) (u : r.val → ℝ)
    (hw : ∀ v, 0 < w v) (hu : ∀ v, 0 < u v)
    (sw : ∑ v, w v = t) (su : ∑ v, u v = t)
    (h : combination s.val w = combination r.val u) : s = r := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let z (i : Fin (n + 1)) := (t : ℝ)⁻¹ * combination s.val w i
  have normTotal {a : Face T} (b : a.val → ℝ) (hb : ∑ v, b v = t) :
      ∑ v, (t : ℝ)⁻¹ * b v = 1 := by
    rw [← Finset.mul_sum, hb, inv_mul_cancel₀ htR.ne']
  have hb := combination_bounds s w (fun v => (hw v).le)
  have hz : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = m := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr htR.le) (hb.1 i), ?_⟩
    dsimp only [z]
    rw [← Finset.mul_sum, hb.2, sw, ← mul_assoc, inv_mul_cancel₀ htR.ne', one_mul]
  obtain ⟨a, _, ha⟩ := (T.partition z).mp hz
  have hs := ha s ⟨fun v => (t : ℝ)⁻¹ * w v, fun v => mul_pos (inv_pos.mpr htR) (hw v),
    normTotal w sw, combination_scale _ _ _⟩
  have hr := ha r ⟨fun v => (t : ℝ)⁻¹ * u v, fun v => mul_pos (inv_pos.mpr htR) (hu v),
    normTotal u su, (combination_scale _ _ _).trans (by simp [z, h])⟩
  exact hs.trans hr.symm

private def weightedPoint {n m t : ℕ} {T : Triangulation n m} (p : WeightedFace T t) :
    Points n m t := by
  have h := combination_bounds p.face p.weight (fun v => (p.pos v).le)
  rw [p.integral, p.total] at h
  refine ⟨p.point, fun i => ?_, ?_⟩
  · have hi : 0 ≤ (p.point i : ℝ) := h.1 i
    exact_mod_cast hi
  · dsimp only [realVector] at h
    exact_mod_cast h.2

private theorem weightedPoint_inj {n m t : ℕ} {T : Triangulation n m} (ht : 0 < t) :
    Function.Injective (@weightedPoint n m t T) := by
  rintro ⟨s, w, x, hp, hs, hx⟩ ⟨s', w', x', hp', hs', hx'⟩ h
  have xx : x = x' := congrArg Subtype.val h
  subst x'
  have hh := hx.trans hx'.symm
  have ss := same_face ht w w' hp hp' hs hs' hh
  subst s'
  have ww := combination_inj s hh
  subst w'
  rfl

private theorem weightedPoint_surj {n m t : ℕ} {T : Triangulation n m} (ht : 0 < t) :
    Function.Surjective (@weightedPoint n m t T) := by
  intro x
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let z (i : Fin (n + 1)) := (t : ℝ)⁻¹ * realVector x.val i
  have hs : ∑ i, realVector x.val i = (t : ℝ) * m := by
    unfold realVector
    exact_mod_cast x.property.2
  have hz : (∀ i, 0 ≤ z i) ∧ ∑ i, z i = m := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr htR.le) ?_, ?_⟩
    · change 0 ≤ (x.val i : ℝ)
      exact_mod_cast x.property.1 i
    · dsimp only [z]
      rw [← Finset.mul_sum, hs, ← mul_assoc, inv_mul_cancel₀ htR.ne', one_mul]
  obtain ⟨s, ⟨w, hpos, hsum, hcomb⟩, _⟩ := (T.partition z).mp hz
  let scaled (v : s.val) := (t : ℝ) * w v
  have hscaled : ∑ v, scaled v = t := by
    dsimp only [scaled]
    rw [← Finset.mul_sum, hsum, mul_one]
  have hreal : combination s.val scaled = realVector x.val := by
    rw [combination_scale, hcomb]
    funext i
    simp [z, ← mul_assoc, mul_inv_cancel₀ htR.ne']
  exact ⟨⟨s, scaled, x.val, fun v => mul_pos htR (hpos v), hscaled, hreal⟩, rfl⟩

private noncomputable def weightedEquiv {n m t : ℕ} (T : Triangulation n m) (ht : 0 < t) :
    WeightedFace T t ≃ Points n m t :=
  Equiv.ofBijective weightedPoint ⟨weightedPoint_inj ht, weightedPoint_surj ht⟩

-- Split each weight into a nonnegative integer and a fractional part in (0, 1].
private structure Residue {n m : ℕ} {T : Triangulation n m} (s : Face T) where
  weight : s.val → ℝ
  point : Lattice n
  height : ℕ
  pos : ∀ v, 0 < weight v
  atMostOne : ∀ v, weight v ≤ 1
  total : ∑ v, weight v = height
  integral : combination s.val weight = realVector point

private theorem residue_ext {n m : ℕ} {T : Triangulation n m} (s : Face T)
    (r r' : Residue s) (h : r.weight = r'.weight) : r = r' := by
  cases r with
  | mk w x j hp hu hsum hc =>
    cases r' with
    | mk w' x' j' hp' hu' hsum' hc' =>
      change w = w' at h
      subst w'
      have hh : (j : ℝ) = j' := hsum.symm.trans hsum'
      have hj : j = j' := by exact_mod_cast hh
      have hx := realVector_inj (hc.symm.trans hc')
      subst j'
      subst x'
      rfl

private theorem residue_height_le {n m : ℕ} {T : Triangulation n m} {s : Face T}
    (r : Residue s) : r.height ≤ s.val.card := by
  have h : ∑ v, r.weight v ≤ ∑ _v : s.val, (1 : ℝ) :=
    Finset.sum_le_sum (fun v _ => r.atMostOne v)
  rw [r.total] at h
  simpa using h

private theorem residue_height_pos {n m : ℕ} {T : Triangulation n m} {s : Face T}
    (r : Residue s) : 0 < r.height := by
  have : Nonempty s.val := by
    obtain ⟨v, hv⟩ := T.nonempty_face _ s.2
    exact ⟨⟨v, hv⟩⟩
  have h : 0 < ∑ v, r.weight v := Finset.sum_pos (fun v _ => r.pos v) Finset.univ_nonempty
  rw [r.total] at h
  exact_mod_cast h

private def allOnes {n m : ℕ} {T : Triangulation n m} (s : Face T) : Residue s where
  weight := fun _ => 1
  point := intCombination s.val (fun _ => 1)
  height := s.val.card
  pos := by simp
  atMostOne := by simp
  total := by simp
  integral := by ext i; simp [combination_apply, intCombination, realVector]

private theorem residue_unimodular {n m : ℕ} {T : Triangulation n m} (hT : Unimodular T)
    {s : Face T} (r : Residue s) : r = allOnes s := by
  apply residue_ext s
  funext v
  obtain ⟨z, hz⟩ := hT s.val s.2 r.weight (r.height : ℤ) r.point
    (by simpa using r.total) r.integral v
  have h₁ : 0 < (z : ℝ) := hz ▸ r.pos v
  have h₂ : (z : ℝ) ≤ 1 := hz ▸ r.atMostOne v
  have hj : z = 1 := by exact_mod_cast (show z = (1 : ℤ) by
    have a : 0 < z := by exact_mod_cast h₁
    have b : z ≤ 1 := by exact_mod_cast h₂
    omega)
  simpa [allOnes, hj] using hz

private noncomputable def whole (w : ℝ) : ℕ := ⌈w⌉₊ - 1

private theorem fraction_bounds {w : ℝ} (hw : 0 < w) :
    0 < w - (whole w : ℝ) ∧ w - (whole w : ℝ) ≤ 1 := by
  have hceil := Nat.ceil_pos.mpr hw
  obtain ⟨h₁, h₂⟩ := (Nat.ceil_eq_iff hceil.ne').mp (rfl : ⌈w⌉₊ = ⌈w⌉₊)
  change (whole w : ℝ) < w at h₁
  have he : (whole w : ℝ) + 1 = ⌈w⌉₊ := by
    exact_mod_cast (show whole w + 1 = ⌈w⌉₊ by unfold whole; omega)
  exact ⟨by linarith, by linarith⟩

private theorem whole_add (r : ℝ) (q : ℕ) (hr : 0 < r) (hr' : r ≤ 1) :
    whole (r + q) = q := by
  have eq : ⌈r + (q : ℝ)⌉₊ = q + 1 := by
    apply (Nat.ceil_eq_iff (by omega : q + 1 ≠ 0)).mpr
    push_cast
    exact ⟨by linarith, by linarith⟩
  simp [whole, eq]

private abbrev Offset {n m : ℕ} {T : Triangulation n m} {s : Face T}
    (r : Residue s) (t : ℕ) :=
  {q : s.val → ℕ // (∑ v, q v) + r.height = t}

private abbrev Breakup {n m : ℕ} (T : Triangulation n m) (t : ℕ) :=
  Σ s : Face T, Σ r : Residue s, Offset r t

private def rejoin {n m t : ℕ} {T : Triangulation n m} (x : Breakup T t) :
    WeightedFace T t := by
  obtain ⟨s, r, q, hq⟩ := x
  refine ⟨s, fun v => r.weight v + q v, r.point + intCombination s.val q,
    fun v => add_pos_of_pos_of_nonneg (r.pos v) (Nat.cast_nonneg _), ?_,
    combination_add_nat _ _ _ _ r.integral⟩
  rw [Finset.sum_add_distrib, r.total, ← Nat.cast_sum]
  exact_mod_cast (Nat.add_comm _ _).trans hq

private theorem rejoin_inj {n m t : ℕ} {T : Triangulation n m} :
    Function.Injective (@rejoin n m t T) := by
  rintro ⟨s, r, q, hq⟩ ⟨s', r', q', hq'⟩ h
  have hs : s = s' := congrArg WeightedFace.face h
  subst s'
  have hdep (a b : WeightedFace T t) (e : a = b) : HEq a.weight b.weight := by
    subst b
    rfl
  have hw (v : s.val) : r.weight v + (q v : ℝ) = r'.weight v + (q' v : ℝ) := by
    have hw' := hdep (rejoin ⟨s, r, q, hq⟩) (rejoin ⟨s, r', q', hq'⟩) h
    change HEq (fun v => r.weight v + (q v : ℝ)) (fun v => r'.weight v + (q' v : ℝ)) at hw'
    exact congrFun (eq_of_heq hw') v
  have eq (v : s.val) : q v = q' v := by
    have he := congrArg whole (hw v)
    simpa only [whole_add _ _ (r.pos v) (r.atMostOne v),
      whole_add _ _ (r'.pos v) (r'.atMostOne v)] using he
  have hqv : q = q' := funext eq
  subst q'
  have hr : r = r' := residue_ext _ _ _ (funext (fun v => add_right_cancel (hw v)))
  subst r'
  rfl

private theorem rejoin_surj {n m t : ℕ} {T : Triangulation n m} :
    Function.Surjective (@rejoin n m t T) := by
  rintro ⟨s, w, x, hw, htotal, hintegral⟩
  let q (v : s.val) := whole (w v)
  let frac (v : s.val) := w v - (q v : ℝ)
  let J := ∑ v, q v
  have sumfrac : ∑ v, frac v = (t : ℝ) - J := by
    dsimp only [frac]
    rw [Finset.sum_sub_distrib, htotal, ← Nat.cast_sum]
  have hJ : J ≤ t := by
    have hle : 0 ≤ ∑ v, frac v := Finset.sum_nonneg (fun v _ => (fraction_bounds (hw v)).1.le)
    rw [sumfrac, sub_nonneg] at hle
    exact_mod_cast hle
  let r : Residue s := ⟨frac, x - intCombination s.val q, t - J,
    fun v => (fraction_bounds (hw v)).1, fun v => (fraction_bounds (hw v)).2,
    sumfrac.trans (Nat.cast_sub hJ).symm, combination_sub_nat _ _ _ _ hintegral⟩
  have hq : (∑ v, q v) + r.height = t := Nat.add_sub_of_le hJ
  refine ⟨⟨s, r, q, hq⟩, ?_⟩
  have hweight : (fun v => frac v + (q v : ℝ)) = w := by
    funext v
    simp [frac]
  have hpoint : x - intCombination s.val q + intCombination s.val q = x := sub_add_cancel _ _
  have ext (a b : WeightedFace T t) (hf : a.face = b.face)
      (hw : HEq a.weight b.weight) (hx : a.point = b.point) : a = b := by
    cases a
    cases b
    cases hf
    cases hw
    cases hx
    rfl
  exact ext _ _ rfl (heq_of_eq hweight) hpoint

private noncomputable def breakupEquiv {n m t : ℕ} (T : Triangulation n m) :
    Breakup T t ≃ WeightedFace T t :=
  Equiv.ofBijective rejoin ⟨rejoin_inj, rejoin_surj⟩

private theorem point_bound {n m t : ℕ} (x : Points n m t) (i : Fin (n + 1)) :
    x.val i ≤ (t : ℤ) * m := by
  calc
    x.val i ≤ ∑ j, x.val j :=
      Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)
    _ = (t : ℤ) * m := x.property.2

private def indexPoint {n m t : ℕ} (x : Points n m t) (i : Fin (n + 1)) :
    Fin (t * m + 1) := by
  have hcast := Int.toNat_of_nonneg (x.property.1 i)
  have h : ((x.val i).toNat : ℤ) ≤ (t : ℤ) * m := by
    rw [hcast]
    exact point_bound x i
  exact ⟨(x.val i).toNat, Nat.lt_succ_of_le (by exact_mod_cast h)⟩

private theorem indexPoint_inj {n m t : ℕ} : Function.Injective (@indexPoint n m t) := by
  intro x y h
  apply Subtype.ext
  funext i
  have e : (x.val i).toNat = (y.val i).toNat := congrArg Fin.val (congrFun h i)
  have he := congrArg (fun z : ℕ => (z : ℤ)) e
  simpa only [Int.toNat_of_nonneg (x.property.1 i), Int.toNat_of_nonneg (y.property.1 i)] using he

private instance finitePoints (n m t : ℕ) : Finite (Points n m t) :=
  Finite.of_injective indexPoint indexPoint_inj

-- Finiteness follows from bounding every residue coordinate by the vertex count times m.
private instance finiteResidue {n m : ℕ} {T : Triangulation n m} (s : Face T) :
    Finite (Residue s) := by
  let cap := s.val.card * m
  let f (r : Residue s) (i : Fin (n + 1)) : Fin (cap + 1) := by
    let p := weightedPoint (T := T)
      (⟨s, r.weight, r.point, r.pos, r.total, r.integral⟩ : WeightedFace T r.height)
    have hi : 0 ≤ r.point i := p.property.1 i
    have hb : r.point i ≤ (cap : ℤ) := by
      apply (point_bound p i).trans
      dsimp only [cap]
      exact_mod_cast Nat.mul_le_mul_right m (residue_height_le r)
    refine ⟨(r.point i).toNat, Nat.lt_succ_of_le ?_⟩
    exact_mod_cast (show ((r.point i).toNat : ℤ) ≤ cap by rwa [Int.toNat_of_nonneg hi])
  apply Finite.of_injective f
  intro r r' h
  have hp (r : Residue s) (i : Fin (n + 1)) : 0 ≤ r.point i :=
    (weightedPoint (⟨s, r.weight, r.point, r.pos, r.total, r.integral⟩ :
      WeightedFace T r.height)).property.1 i
  have e : r.point = r'.point := by
    funext i
    have vv : (r.point i).toNat = (r'.point i).toNat := congrArg Fin.val (congrFun h i)
    have vi := congrArg (fun z : ℕ => (z : ℤ)) vv
    simpa only [Int.toNat_of_nonneg (hp r i), Int.toNat_of_nonneg (hp r' i)] using vi
  exact residue_ext s r r' (combination_inj s (by rw [r.integral, r'.integral, e]))

private noncomputable def anchor {n m : ℕ} {T : Triangulation n m} {s : Face T}
    (r : Residue s) : Finset s.val :=
  (Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using residue_height_le r)).choose

private theorem anchor_card {n m : ℕ} {T : Triangulation n m} {s : Face T} (r : Residue s) :
    (anchor r).card = r.height :=
  (Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using residue_height_le r)).choose_spec.2

private abbrev PosComp (α : Type) [Fintype α] (t : ℕ) :=
  {p : α → ℕ // (∀ v, 0 < p v) ∧ ∑ v, p v = t}

private abbrev PositiveOn {α : Type} [Fintype α] (B : Finset α) (t : ℕ) :=
  {p : α → ℕ // (∀ v ∈ B, 0 < p v) ∧ ∑ v, p v = t}

private noncomputable def marked {α : Type} (B : Finset α) (v : α) : ℕ := by
  classical
  exact if v ∈ B then 1 else 0

private theorem sum_marked {α : Type} [Fintype α] (B : Finset α) :
    ∑ v, marked B v = B.card := by
  classical
  simp [marked]

-- Adding one on the anchor converts the offset to a composition with a required positive support.
private noncomputable def chooseAnchor {n m : ℕ} {T : Triangulation n m} {s : Face T}
    (r : Residue s) (t : ℕ) : Offset r t ≃ PositiveOn (anchor r) t := by
  classical
  let b := marked (anchor r)
  have hB : ∑ v, b v = r.height := (sum_marked (anchor r)).trans (anchor_card r)
  have hle (p : PositiveOn (anchor r) t) (v : s.val) : b v ≤ p.val v := by
    by_cases hv : v ∈ anchor r
    · simpa [b, marked, hv] using Nat.succ_le_of_lt (p.property.1 v hv)
    · simp [b, marked, hv]
  refine
    { toFun := fun q => ⟨fun v => q.val v + b v, ?_, ?_⟩
      invFun := fun p => ⟨fun v => p.val v - b v, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro v hv
    simp [b, marked, hv]
  · rw [Finset.sum_add_distrib, hB]
    exact ‹Offset r t›.property
  · have hp : ∑ v, p.val v = t := p.property.2
    have hb : r.height ≤ ∑ v, p.val v := by
      rw [← hB]
      exact Finset.sum_le_sum (fun v _ => hle p v)
    rw [Finset.sum_tsub_distrib _ (fun v _ => hle p v), hB, Nat.sub_add_cancel hb, hp]
  · intro q
    apply Subtype.ext
    funext v
    simp
  · intro p
    apply Subtype.ext
    funext v
    exact Nat.sub_add_cancel (hle p v)

private noncomputable def extendZero {α : Type} (B : Finset α) (p : B → ℕ) (v : α) : ℕ := by
  classical
  exact if h : v ∈ B then p ⟨v, h⟩ else 0

private theorem sum_extendZero {α : Type} [Fintype α] (B : Finset α) (p : B → ℕ) :
    ∑ v, extendZero B p v = ∑ v, p v := by
  classical
  calc
    ∑ v, extendZero B p v = ∑ v ∈ B, extendZero B p v :=
      (Finset.sum_subset (Finset.subset_univ _) (by intro v _ hv; simp [extendZero, hv])).symm
    _ = ∑ v : B, p v := by
      rw [← Finset.sum_attach B (extendZero B p)]
      simp [extendZero]

private noncomputable def supportEquiv {α : Type} [Fintype α] (A : Finset α) (t : ℕ) :
    (Σ B : {B : Finset α // A ⊆ B}, PosComp B.val t) ≃ PositiveOn A t := by
  classical
  let f (c : Σ B : {B : Finset α // A ⊆ B}, PosComp B.val t) : PositiveOn A t := by
    rcases c with ⟨B, p⟩
    refine ⟨extendZero B.val p.val, ?_, (sum_extendZero _ _).trans p.property.2⟩
    intro v hv
    have hm := B.property hv
    simpa [extendZero, hm] using p.property.1 ⟨v, hm⟩
  have memSupport (B : Finset α) (p : PosComp B t) (v : α) :
      v ∈ B ↔ 0 < extendZero B p.val v := by
    by_cases hv : v ∈ B
    · simp [extendZero, hv, p.property.1]
    · simp [extendZero, hv]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨B, p⟩ ⟨C, q⟩ h
    have hfun : extendZero B.val p.val = extendZero C.val q.val := congrArg Subtype.val h
    have hBC : B = C := by
      apply Subtype.ext
      ext v
      rw [memSupport B.val p v, memSupport C.val q v, hfun]
    subst C
    have hpq : p = q := by
      apply Subtype.ext
      funext v
      simpa [extendZero, v.2] using congrFun hfun v.val
    subst q
    rfl
  · intro q
    let B := Finset.univ.filter (fun v => 0 < q.val v)
    have pos (v : α) : v ∈ B ↔ 0 < q.val v := by simp [B]
    have sub : A ⊆ B := fun v hv => (pos v).mpr (q.property.1 v hv)
    let p (v : B) := q.val v.val
    have eq : extendZero B p = q.val := by
      funext v
      by_cases hv : v ∈ B
      · simp [extendZero, hv, p]
      · have zero : q.val v = 0 := Nat.eq_zero_of_not_pos (fun h => hv ((pos v).mpr h))
        simp [extendZero, hv, zero]
    refine ⟨⟨⟨B, sub⟩, p, fun v => (pos _).mp v.2, ?_⟩, Subtype.ext eq⟩
    rw [← sum_extendZero, eq, q.property.2]

private abbrev Cell {n m : ℕ} (T : Triangulation n m) :=
  Σ s : Face T, Σ r : Residue s, {B : Finset s.val // anchor r ⊆ B}

private abbrev CellSupport {n m : ℕ} {T : Triangulation n m} (c : Cell T) :=
  c.2.2.val

private abbrev FilledCells {n m : ℕ} (T : Triangulation n m) (t : ℕ) :=
  Σ c : Cell T, PosComp (CellSupport c) t

private noncomputable def cellsEquiv {n m : ℕ} (T : Triangulation n m) (t : ℕ) :
    Breakup T t ≃ FilledCells T t := by
  let e : Breakup T t ≃
      (Σ s : Face T, Σ r : Residue s, Σ B : {B : Finset s.val // anchor r ⊆ B},
        PosComp B.val t) :=
    Equiv.sigmaCongrRight (fun s => Equiv.sigmaCongrRight (fun r : Residue s =>
      (chooseAnchor r t).trans (supportEquiv (anchor r) t).symm))
  refine e.trans ?_
  exact
    { toFun := fun ⟨s, r, B, p⟩ => ⟨⟨s, r, B⟩, p⟩
      invFun := fun ⟨⟨s, r, B⟩, p⟩ => ⟨s, r, B, p⟩
      left_inv := by rintro ⟨s, r, B, p⟩; rfl
      right_inv := by rintro ⟨⟨s, r, B⟩, p⟩; rfl }

private instance finitePosComp (α : Type) [Fintype α] (t : ℕ) : Finite (PosComp α t) := by
  let f (p : PosComp α t) (v : α) : Fin (t + 1) := by
    have h : p.val v ≤ t := calc
      p.val v ≤ ∑ u, p.val u :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      _ = t := p.property.2
    exact ⟨p.val v, Nat.lt_succ_of_le h⟩
  exact Finite.of_injective f fun p q h =>
    Subtype.ext (funext fun v => congrArg Fin.val (congrFun h v))

private noncomputable def transportComp {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (t : ℕ) : PosComp α t ≃ PosComp β t where
  toFun p := ⟨fun v => p.val (e.symm v), fun v => p.property.1 _, (e.symm.sum_comp p.val).trans p.property.2⟩
  invFun q := ⟨fun v => q.val (e v), fun v => q.property.1 _, (e.sum_comp q.val).trans q.property.2⟩
  left_inv := by intro p; apply Subtype.ext; funext v; simp
  right_inv := by intro q; apply Subtype.ext; funext v; simp

private noncomputable def compCount (d t : ℕ) := Nat.card (PosComp (Fin d) t)

private theorem compCount_card (α : Type) [Fintype α] (t : ℕ) :
    Nat.card (PosComp α t) = compCount (Fintype.card α) t :=
  Nat.card_congr (transportComp (Fintype.equivFin α) t)

private theorem compCount_zero {d t : ℕ} (h : t < d) : compCount d t = 0 := by
  have he : IsEmpty (PosComp (Fin d) t) := ⟨fun p => by
    have h' : ∑ _v : Fin d, (1 : ℕ) ≤ ∑ v, p.val v :=
      Finset.sum_le_sum (fun v _ => p.property.1 v)
    have hd : d ≤ t := calc
      d = ∑ _v : Fin d, (1 : ℕ) := by simp
      _ ≤ ∑ v, p.val v := h'
      _ = t := p.property.2
    exact (not_le_of_gt h) hd⟩
  exact Nat.card_eq_zero.mpr (Or.inl he)

private theorem compCount_diag (d : ℕ) : compCount d d = 1 := by
  let ones : PosComp (Fin d) d := ⟨fun _ => 1, by simp, by simp⟩
  have h (p : PosComp (Fin d) d) : p = ones := by
    apply Subtype.ext
    funext v
    change p.val v = 1
    have hp : ∑ v, p.val v = ∑ _v : Fin d, (1 : ℕ) := by simp [p.property.2]
    have hh := (Finset.sum_eq_sum_iff_of_le (fun v (_ : v ∈ Finset.univ) =>
      p.property.1 v)).mp hp.symm v (Finset.mem_univ v)
    exact hh.symm
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q => (h p).trans (h q).symm⟩, ⟨ones⟩⟩

private noncomputable def cellCount {n m : ℕ} (T : Triangulation n m) (d : ℕ) :=
  Nat.card {c : Cell T // (CellSupport c).card = d}

private theorem cellCount_zero {n m : ℕ} (T : Triangulation n m) : cellCount T 0 = 0 := by
  have he : IsEmpty {c : Cell T // (CellSupport c).card = 0} :=
    ⟨fun ⟨⟨s, r, B⟩, h⟩ => by
      have hle := Finset.card_le_card B.property
      rw [anchor_card] at hle
      exact (Nat.not_le_of_lt (residue_height_pos r)) (h ▸ hle)⟩
  exact Nat.card_eq_zero.mpr (Or.inl he)

private theorem filledCells_card {n m : ℕ} (T : Triangulation n m) (t : ℕ) :
    Nat.card (FilledCells T t) =
      ∑ d ∈ Finset.range (t + 1), cellCount T d * compCount d t := by
  classical
  let _ := Fintype.ofFinite (Cell T)
  let _ (c : Cell T) := Fintype.ofFinite (PosComp (CellSupport c) t)
  have hcard (c : Cell T) :
      Fintype.card (PosComp (CellSupport c) t) = compCount (CellSupport c).card t := by
    rw [← Nat.card_eq_fintype_card, compCount_card, Fintype.card_coe]
  have hsum (i : ℕ) : compCount i t =
      ∑ d ∈ Finset.range (t + 1), if i = d then compCount d t else 0 := by
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ Finset.range (t + 1)
    · simp [hi]
    · rw [if_neg hi, compCount_zero (by simpa [Finset.mem_range] using hi)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc
    ∑ c : Cell T, Fintype.card (PosComp (CellSupport c) t) =
        ∑ c : Cell T, ∑ d ∈ Finset.range (t + 1),
          if (CellSupport c).card = d then compCount d t else 0 := by
      simp only [hcard, ← hsum]
    _ = ∑ d ∈ Finset.range (t + 1), ∑ c : Cell T,
          if (CellSupport c).card = d then compCount d t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter]
      simp [cellCount, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

private theorem filledCells_match {n m t : ℕ} (T U : Triangulation n m) (ht : 0 < t) :
    Nat.card (FilledCells T t) = Nat.card (FilledCells U t) := by
  let e (S : Triangulation n m) :=
    (cellsEquiv S t).symm.trans ((breakupEquiv S).trans (weightedEquiv S ht))
  exact Nat.card_congr ((e T).trans (e U).symm)

-- The positive composition counts vanish above the diagonal and equal one on it.
private theorem cellCount_match {n m : ℕ} (T U : Triangulation n m) (d : ℕ) :
    cellCount T d = cellCount U d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd, cellCount_zero]
    have ht : 0 < d := Nat.pos_of_ne_zero hd
    have h := filledCells_match T U ht
    rw [filledCells_card, filledCells_card, Finset.sum_range_succ, Finset.sum_range_succ,
      compCount_diag, mul_one, mul_one] at h
    have eq :
        (∑ j ∈ Finset.range d, cellCount T j * compCount j d) =
          ∑ j ∈ Finset.range d, cellCount U j * compCount j d := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [eq] at h
    exact Nat.add_left_cancel h

private abbrev SizedFaces {n m : ℕ} (T : Triangulation n m) (d : ℕ) :=
  {s : Face T // s.val.card = d}

private theorem sizedFaces_card {n m : ℕ} (T : Triangulation n m) (k : ℕ) :
    Nat.card (SizedFaces T (k + 1)) = faceNumber T k := by
  classical
  let e : SizedFaces T (k + 1) ≃ ↥(T.faces.filter fun s => s.card = k + 1) :=
    { toFun := fun s => ⟨s.val.val, Finset.mem_filter.mpr ⟨s.val.2, s.2⟩⟩
      invFun := fun s => ⟨⟨s.val, (Finset.mem_filter.mp s.2).1⟩, (Finset.mem_filter.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, faceNumber])

private noncomputable def faceCell {n m : ℕ} (T : Triangulation n m) (d : ℕ)
    (s : SizedFaces T d) : {c : Cell T // (CellSupport c).card = d} :=
  ⟨⟨s.val, allOnes s.val, Finset.univ, Finset.subset_univ _⟩, by
    change (Finset.univ : Finset s.val.val).card = d
    rw [Finset.card_univ, Fintype.card_coe]
    exact s.property⟩

private theorem faceCell_inj {n m : ℕ} (T : Triangulation n m) (d : ℕ) :
    Function.Injective (faceCell T d) := by
  intro s s' h
  exact Subtype.ext (congrArg (fun c => c.val.1) h)

private theorem faceCell_surj {n m : ℕ} (T : Triangulation n m) (d : ℕ) (hT : Unimodular T) :
    Function.Surjective (faceCell T d) := by
  rintro ⟨⟨s, r, B⟩, hd⟩
  have hr := residue_unimodular hT r
  subst r
  have ha : anchor (allOnes s) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [allOnes] using anchor_card (allOnes s))
  have hB : B.val = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    simpa only [ha] using B.property
  have hx : B = ⟨Finset.univ, Finset.subset_univ _⟩ := Subtype.ext hB
  subst B
  change (Finset.univ : Finset s.val).card = d at hd
  rw [Finset.card_univ, Fintype.card_coe] at hd
  have hs : s.val.card = d := hd
  exact ⟨⟨s, hs⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_492446.main := by
  intro n m _ T U hU k
  let d := k + 1
  have hT : Nat.card (SizedFaces T d) ≤ cellCount T d :=
    Nat.card_le_card_of_injective _ (faceCell_inj T d)
  have hU' : Nat.card (SizedFaces U d) = cellCount U d :=
    Nat.card_congr (Equiv.ofBijective _ ⟨faceCell_inj U d, faceCell_surj U d hU⟩)
  calc
    faceNumber T k = Nat.card (SizedFaces T d) := (sizedFaces_card T k).symm
    _ ≤ cellCount T d := hT
    _ = cellCount U d := cellCount_match T U d
    _ = Nat.card (SizedFaces U d) := hU'.symm
    _ = faceNumber U k := sizedFaces_card U k
