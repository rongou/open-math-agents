import OMAStatements.S_mo_504791

-- Problem: mo-504791 (statement written in this run, statements/mo-504791.lean)
-- Credit: @julianibarz

namespace IteratedCompletion

-- At each k, x moves along the finite left chain and y moves down the
-- infinite right chain. Both chains end at (k, .inl k).
abbrev Index := ℕ × (ℕ ⊕ ℕ)
abbrev V := Index →₀ ℤ

noncomputable def basis (i : Index) : V := Finsupp.single i 1

noncomputable def xBasis : Index → V
  | (k, .inl i) => if i < k then basis (k, .inl (i + 1)) else 0
  | (_, .inr _) => 0

noncomputable def yBasis : Index → V
  | (k, .inr 0) => basis (k, .inl k)
  | (k, .inr (i + 1)) => basis (k, .inr i)
  | (_, .inl _) => 0

noncomputable def xOp : Module.End ℤ V :=
  Finsupp.lsum ℤ fun i => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (xBasis i)

noncomputable def yOp : Module.End ℤ V :=
  Finsupp.lsum ℤ fun i => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (yBasis i)

@[simp] lemma xOp_basis (i : Index) : xOp (basis i) = xBasis i := by
  simp [xOp, basis, Finsupp.lsum_single]

@[simp] lemma yOp_basis (i : Index) : yOp (basis i) = yBasis i := by
  simp [yOp, basis, Finsupp.lsum_single]

lemma xOp_yOp (v : V) : xOp (yOp v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a t =>
    have ht : Finsupp.single a t = t • basis a := by simp [basis, Finsupp.smul_single]
    rw [ht, map_smul, map_smul, yOp_basis]
    rcases a with ⟨k, i | i⟩
    · simp [yBasis]
    · cases i with
      | zero => simp [yBasis, xBasis]
      | succ i => simp [yBasis, xBasis]

lemma yOp_xOp (v : V) : yOp (xOp v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a t =>
    have ht : Finsupp.single a t = t • basis a := by simp [basis, Finsupp.smul_single]
    rw [ht, map_smul, map_smul, xOp_basis]
    rcases a with ⟨k, i | i⟩
    · by_cases h : i < k <;> simp [xBasis, h, yBasis]
    · simp [xBasis]

-- The center of the common centralizer gives a commutative scalar ring
-- containing both endomorphisms.
abbrev EndV := Module.End ℤ V
noncomputable abbrev C := Subring.centralizer ({xOp, yOp} : Set EndV)
noncomputable def R : Type := ↥(Subring.center C)

noncomputable instance : CommRing R := inferInstanceAs (CommRing ↥(Subring.center C))

lemma x_mem : xOp ∈ C := by
  rw [Subring.mem_centralizer_iff]
  intro a ha
  rcases ha with h | h
  · subst a
    rfl
  · have h' : a = yOp := h
    subst a
    apply LinearMap.ext
    intro v
    change yOp (xOp v) = xOp (yOp v)
    rw [yOp_xOp, xOp_yOp]

lemma y_mem : yOp ∈ C := by
  rw [Subring.mem_centralizer_iff]
  intro a ha
  rcases ha with h | h
  · subst a
    apply LinearMap.ext
    intro v
    change xOp (yOp v) = yOp (xOp v)
    rw [xOp_yOp, yOp_xOp]
  · have h' : a = yOp := h
    subst a
    rfl

noncomputable def x : R := ⟨⟨xOp, x_mem⟩, by
  rw [Subring.mem_center_iff]
  intro a
  apply Subtype.ext
  exact ((Subring.mem_centralizer_iff.mp a.property) xOp (by simp)).symm⟩

noncomputable def y : R := ⟨⟨yOp, y_mem⟩, by
  rw [Subring.mem_center_iff]
  intro a
  apply Subtype.ext
  exact ((Subring.mem_centralizer_iff.mp a.property) yOp (by simp)).symm⟩

noncomputable instance : Module R V where
  smul r m := r.val.val m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero r := map_zero r.val.val
  smul_add r := map_add r.val.val
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

@[simp] lemma x_smul (v : V) : x • v = xOp v := rfl
@[simp] lemma y_smul (v : V) : y • v = yOp v := rfl

lemma xy_zero : x * y = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  exact xOp_yOp

lemma x_pow_basis (k i n : ℕ) (h : i + n ≤ k) :
    x ^ n • basis (k, .inl i) = basis (k, .inl (i + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih (by omega)]
    simp [xBasis, show i + n < k by omega, Nat.add_assoc]

lemma y_pow_basis (k n : ℕ) :
    y ^ (n + 1) • basis (k, .inr n) = basis (k, .inl k) := by
  induction n with
  | zero => simp [yBasis]
  | succ n ih =>
    rw [pow_succ, mul_smul, y_smul, yOp_basis]
    exact ih

lemma basis_val (p q : Index) :
    basis p q = if p = q then 1 else 0 := by
  classical
  simp [basis, Finsupp.single_apply]

lemma xOp_coord_zero (v : V) (k : ℕ) : xOp v (k, .inl 0) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a t =>
    have ht : Finsupp.single a t = t • basis a := by simp [basis, Finsupp.smul_single]
    rw [ht, map_smul, xOp_basis]
    rcases a with ⟨l, i | i⟩
    · by_cases h : i < l <;> simp [xBasis, h, basis_val]
    · simp [xBasis]

lemma xOp_coord_succ (v : V) (k i : ℕ) :
    xOp v (k, .inl (i + 1)) = if i < k then v (k, .inl i) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => by_cases h : i < k <;> simp [h, ha, hb]
  | single a t =>
    have ht : Finsupp.single a t = t • basis a := by simp [basis, Finsupp.smul_single]
    rw [ht, map_smul, xOp_basis]
    rcases a with ⟨l, j | j⟩
    · by_cases e : l = k
      · subst l
        by_cases e' : j = i
        · subst j
          by_cases h : i < k <;> simp [xBasis, h, basis_val]
        · by_cases h : j < k <;> by_cases h' : i < k <;>
            simp [xBasis, h, h', e', basis_val]
      · by_cases h : j < l <;> by_cases h' : i < k <;>
          simp [xBasis, h, h', e, basis_val]
    · simp [xBasis, basis_val]

lemma x_pow_coord_zero (v : V) (k i n : ℕ) (h : i < n) :
    (x ^ n • v) (k, .inl i) = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', mul_smul, x_smul]
    cases i with
    | zero => exact xOp_coord_zero _ _
    | succ i =>
      rw [xOp_coord_succ, ih i (by omega)]
      simp


section Generic

variable {A W : Type} [CommRing A] [AddCommGroup W] [Module A W]

lemma mem_principal_pow_smul (a : A) (n : ℕ) (w : W) :
    w ∈ (Ideal.span {a}) ^ n • (⊤ : Submodule A W) ↔ ∃ u : W, a ^ n • u = w := by
  rw [Ideal.span_singleton_pow]
  constructor
  · intro hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro r hr u _
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨c • u, by rw [← mul_smul, ← hc]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, smul_add _ _ _⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

lemma eval_principal_one_zero (a : A) (w : AdicCompletion (Ideal.span {a}) W)
    (hw : AdicCompletion.eval (Ideal.span {a}) W 1 w = 0) :
    ∃ u : AdicCompletion (Ideal.span {a}) W, a • u = w := by
  have h : w ∈ (AdicCompletion.eval (Ideal.span {a}) W 1).ker := hw
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton a)] at h
  simpa using (mem_principal_pow_smul a 1 w).mp h

lemma of_eq_zero_of_divisible (a : A) (w : W) (hw : ∀ n : ℕ, ∃ u : W, a ^ n • u = w) :
    AdicCompletion.of (Ideal.span {a}) W w = 0 := by
  apply AdicCompletion.ext
  intro n
  change AdicCompletion.eval (Ideal.span {a}) W n
    (AdicCompletion.of (Ideal.span {a}) W w) = 0
  rw [AdicCompletion.eval_of]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_principal_pow_smul a n w).mpr (hw n))

lemma unique_divisible_zero (K : Ideal A) (a : A) (ha : a ∈ K) (w : AdicCompletion K W)
    (hw : ∀ n : ℕ, ∃ u : AdicCompletion K W, a ^ n • u = w) : w = 0 := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨u, hu⟩ := hw n
  change AdicCompletion.eval K W n w = 0
  rw [← hu]
  apply AdicCompletion.pow_smul_top_le_ker_eval K n
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  exact Ideal.pow_mem_pow ha n

end Generic


noncomputable abbrev I : Ideal R := Ideal.span {x}
noncomputable abbrev J : Ideal R := Ideal.span {y}

-- The k-th summand starts in x^k V, so the partial sums define a completion element.
noncomputable def finitePrefix (m n : ℕ) : V :=
  ∑ k ∈ Finset.range n, x ^ k • basis (m + k, .inl 0)

noncomputable def prefixSequence (m : ℕ) : AdicCompletion.AdicCauchySequence I V :=
  AdicCompletion.AdicCauchySequence.mk I V (finitePrefix m) fun n => by
    apply SModEq.symm
    apply SModEq.sub_mem.mpr
    simp only [finitePrefix, Finset.sum_range_succ, add_sub_cancel_left]
    exact (mem_principal_pow_smul x n _).mpr ⟨_, rfl⟩

noncomputable def tail (m : ℕ) : AdicCompletion I V :=
  AdicCompletion.mk I V (prefixSequence m)

lemma eval_tail (m n : ℕ) :
    AdicCompletion.eval I V n (tail m) = (I ^ n • (⊤ : Submodule R V)).mkQ (finitePrefix m n) := rfl

lemma prefix_join (m n : ℕ) :
    finitePrefix 0 m + x ^ m • finitePrefix m n = finitePrefix 0 (m + n) := by
  simp only [finitePrefix, Nat.zero_add, Finset.sum_range_add, Finset.smul_sum, pow_add, mul_smul]

lemma tail_join (m : ℕ) :
    tail 0 = AdicCompletion.of I V (finitePrefix 0 m) + x ^ m • tail m := by
  apply AdicCompletion.ext
  intro n
  change AdicCompletion.eval I V n (tail 0) =
    AdicCompletion.eval I V n (AdicCompletion.of I V (finitePrefix 0 m) + x ^ m • tail m)
  rw [map_add, map_smul, eval_tail, eval_tail, AdicCompletion.eval_of,
    ← map_smul, ← map_add, prefix_join]
  exact (AdicCompletion.AdicCauchySequence.mk_eq_mk (by omega) (prefixSequence 0)).symm

lemma prefix_coord (k : ℕ) : finitePrefix 0 (k + 1) (k, .inl k) = 1 := by
  classical
  change Finsupp.lapply (R := ℤ) (k, .inl k) (finitePrefix 0 (k + 1)) = 1
  rw [finitePrefix, map_sum, Finset.sum_eq_single k]
  · simp [x_pow_basis, basis_val]
  · intro j _ hjk
    simp [x_pow_basis, basis_val, hjk]
  · simp

lemma tail_not_from_base (v : V) : tail 0 ≠ AdicCompletion.of I V v := by
  classical
  intro h
  obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range (v.support.image Prod.fst)
  have hv : v (k, .inl k) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    have hlt := hk (Finset.mem_image_of_mem Prod.fst hmem)
    simp at hlt
  have hq := congrArg (fun u => AdicCompletion.eval I V (k + 1) u) h
  change AdicCompletion.eval I V (k + 1) (tail 0) =
    AdicCompletion.eval I V (k + 1) (AdicCompletion.of I V v) at hq
  rw [eval_tail, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.mkQ_apply] at hq
  obtain ⟨u, hu⟩ := (mem_principal_pow_smul x (k + 1) _).mp
    ((Submodule.Quotient.eq (I ^ (k + 1) • ⊤)).mp hq)
  have hcoord := congrArg (fun w : V => w (k, .inl k)) hu
  simp [x_pow_coord_zero u k k (k + 1) (by omega), prefix_coord, hv] at hcoord

-- Modulo x, each completed vector has a representative in V. Since yx = 0,
-- multiplying by y discards the difference.
lemma y_smul_from_base (w : AdicCompletion I V) :
    ∃ v : V, y • w = AdicCompletion.of I V v := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective (I ^ 1 • (⊤ : Submodule R V))
    (AdicCompletion.eval I V 1 w)
  have he : AdicCompletion.eval I V 1 (w - AdicCompletion.of I V v) = 0 := by
    rw [map_sub, AdicCompletion.eval_of, Submodule.mkQ_apply, hv, sub_self]
  obtain ⟨u, hu⟩ := eval_principal_one_zero x _ he
  refine ⟨y • v, ?_⟩
  have hy := congrArg (fun a : AdicCompletion I V => y • a) hu
  rw [← mul_smul, mul_comm y x, xy_zero, zero_smul, smul_sub, ← map_smul] at hy
  exact (sub_eq_zero.mp hy.symm)

abbrev D := AdicCompletion J (AdicCompletion I V)

lemma terminal_vanishes (k : ℕ) :
    AdicCompletion.of J (AdicCompletion I V) (AdicCompletion.of I V (basis (k, .inl k))) = 0 := by
  apply of_eq_zero_of_divisible y
  intro n
  cases n with
  | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n =>
    refine ⟨AdicCompletion.of I V (basis (k, .inr n)), ?_⟩
    rw [← map_smul, y_pow_basis]

lemma prefix_vanishes (m : ℕ) :
    AdicCompletion.of J (AdicCompletion I V) (AdicCompletion.of I V (finitePrefix 0 m)) = 0 := by
  simp only [finitePrefix, Nat.zero_add, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [x_pow_basis k 0 k (by simp), Nat.zero_add, terminal_vanishes]

noncomputable def witness : D :=
  AdicCompletion.of J (AdicCompletion I V) (tail 0)

lemma witness_ne_zero : witness ≠ 0 := by
  intro h
  have he := congrArg (AdicCompletion.eval J (AdicCompletion I V) 1) h
  change AdicCompletion.eval J (AdicCompletion I V) 1
    (AdicCompletion.of J (AdicCompletion I V) (tail 0)) =
      AdicCompletion.eval J (AdicCompletion I V) 1 0 at he
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply] at he
  obtain ⟨w, hw⟩ := (mem_principal_pow_smul y 1 _).mp ((Submodule.Quotient.mk_eq_zero _).mp he)
  rw [pow_one] at hw
  obtain ⟨v, hv⟩ := y_smul_from_base w
  exact tail_not_from_base v (hw.symm.trans hv)

-- Finite initial segments vanish after y-adic completion, leaving an x^m-multiple.
lemma witness_divisible (m : ℕ) : ∃ u : D, x ^ m • u = witness := by
  refine ⟨AdicCompletion.of J (AdicCompletion I V) (tail m), ?_⟩
  unfold witness
  rw [tail_join m, map_add, prefix_vanishes, zero_add, map_smul]

lemma no_equiv : ¬ Nonempty (D ≃ₗ[R] AdicCompletion (I ⊔ J) V) := by
  rintro ⟨e⟩
  apply witness_ne_zero
  apply e.injective
  rw [map_zero]
  have hIJ : I ≤ I ⊔ J := le_sup_left
  have hx : x ∈ I ⊔ J := hIJ (Ideal.subset_span (Set.mem_singleton x))
  apply unique_divisible_zero (I ⊔ J) x hx
  intro n
  obtain ⟨u, hu⟩ := witness_divisible n
  exact ⟨e u, by rw [← map_smul, hu]⟩

end IteratedCompletion

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504791.main) := by
  open IteratedCompletion in
  intro h
  rcases h with hc | hp
  · have hspan : Ideal.span {a : R | a ∈ [x, y]} = I ⊔ J := by
      rw [← Ideal.span_union]
      congr 1
      ext a
      simp [or_comm]
    have he := hc R [x, y] (ModuleCat.of R V)
    rw [hspan] at he
    exact no_equiv he
  · exact no_equiv (hp R I J (Submodule.fg_span_singleton x) (Submodule.fg_span_singleton y) V)
