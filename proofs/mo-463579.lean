import OMAStatements.S_mo_463579

/- Crux (a triangular form of Phillips' lemma).
For every sequence μ : ℕ → Set ℕ → ℝ of set functions, suppose that for
every n and A, |μ n A| ≤ 1, for every n and disjoint A,B,
μ n (A ∪ B) = μ n A + μ n B, for every n, 1/2 ≤ μ n {n}, and for every
n and A ⊆ {m | m < n}, μ n A = 0. Then there exists an infinite set
A ⊆ ℕ such that for every n ∈ A, 1/4 ≤ μ n A.
-/

open Set Function
open scoped BigOperators Cardinal BoundedContinuousFunction Topology
open Cardinal OMA.S_mo_463579

universe u v w

private theorem additive_sum (μ : Set ℕ → ℝ)
    (hadd : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    {v : Fin 5 → Set ℕ} (hd : Pairwise (Disjoint on v)) (s : Finset (Fin 5)) :
    μ (⋃ j ∈ s, v j) = ∑ j ∈ s, μ (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hadd ∅ ∅ disjoint_bot_left
    simpa using (show μ ∅ = 0 by simp only [empty_union] at h; linarith)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, hadd, ih]
    rw [disjoint_iUnion_right]
    intro b
    rw [disjoint_iUnion_right]
    intro hb
    exact hd (fun h => ha (h ▸ hb))

private theorem thin_tail (μ : Set ℕ → ℝ)
    (hb : ∀ A, |μ A| ≤ 1)
    (ha : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (T : Set ℕ) (hT : T.Infinite) :
    ∃ U : Set ℕ, U.Infinite ∧ U ⊆ T ∧ ∀ A ⊆ U, -(1/4 : ℝ) ≤ μ A := by
  classical
  let e := hT.natEmbedding T
  let g (j : Fin 5) (n : ℕ) : ℕ := (e (5 * n + j.val)).val
  let U (j : Fin 5) : Set ℕ := range (g j)
  have hUi (j : Fin 5) : (U j).Infinite :=
    infinite_range_of_injective (fun a b h => by
      have hh := e.injective (Subtype.ext h)
      omega)
  have hUs (j : Fin 5) : U j ⊆ T := by
    rintro _ ⟨n, rfl⟩
    exact (e _).property
  have hUd : Pairwise (Disjoint on U) := by
    intro i j hij
    change Disjoint (U i) (U j)
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    apply hij
    apply Fin.ext
    have hh := e.injective (Subtype.ext h)
    have hi := i.isLt
    have hj := j.isLt
    omega
  by_contra! h
  have ex (j : Fin 5) : ∃ A ⊆ U j, μ A < -(1/4 : ℝ) :=
    h (U j) (hUi j) (hUs j)
  choose v hvs hv using ex
  have hd : Pairwise (Disjoint on v) := fun i j hne =>
    (hUd hne).mono (hvs i) (hvs j)
  have he := additive_sum μ ha hd Finset.univ
  have hl := (abs_le.mp (hb (⋃ j ∈ (Finset.univ : Finset (Fin 5)), v j))).1
  have hs := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5)))
    Finset.univ_nonempty (fun j _ => hv j)
  simp at hs
  linarith

private theorem triangularPhillips (μ : ℕ → Set ℕ → ℝ)
    (hb : ∀ n A, |μ n A| ≤ 1)
    (ha : ∀ n A B, Disjoint A B → μ n (A ∪ B) = μ n A + μ n B)
    (hd : ∀ n, (1/2 : ℝ) ≤ μ n {n})
    (hz : ∀ n A, A ⊆ Iio n → μ n A = 0) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n ∈ A, (1/4 : ℝ) ≤ μ n A := by
  classical
  let cut (T : {T : Set ℕ // T.Infinite}) : ℕ := T.property.nonempty.some
  have hc (T : {T : Set ℕ // T.Infinite}) : cut T ∈ T.val :=
    T.property.nonempty.some_mem
  have step (T : {T : Set ℕ // T.Infinite}) :
      ∃ U : Set ℕ, U.Infinite ∧ U ⊆ T.val ∩ Ioi (cut T) ∧
        ∀ A ⊆ U, -(1/4 : ℝ) ≤ μ (cut T) A := by
    apply thin_tail _ (hb _) (ha _)
    have hh := T.property.sdiff (finite_Iic (cut T))
    convert hh using 1
    ext n
    simp
  let next (T : {T : Set ℕ // T.Infinite}) : {T : Set ℕ // T.Infinite} :=
    ⟨(step T).choose, (step T).choose_spec.1⟩
  let T : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec ⟨univ, infinite_univ⟩ (fun _ t => next t)
  let a (n : ℕ) := cut (T n)
  have step_sub (n : ℕ) : (T (n+1)).val ⊆ (T n).val ∩ Ioi (a n) :=
    (step (T n)).choose_spec.2.1
  have anti : Antitone (fun n => (T n).val) :=
    antitone_nat_of_succ_le (fun n x hx => (step_sub n hx).1)
  have astrict : StrictMono a :=
    strictMono_nat_of_lt_succ (fun n => (step_sub n (hc (T (n+1)))).2)
  let A := range a
  refine ⟨A, infinite_range_of_injective astrict.injective, ?_⟩
  rintro _ ⟨n, rfl⟩
  let L := A ∩ Iio (a n)
  let R := A ∩ Ioi (a n)
  have hR : R ⊆ (T (n+1)).val := by
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    exact anti (Nat.succ_le_of_lt (astrict.lt_iff_lt.mp hm)) (hc (T m))
  have hval : -(1/4 : ℝ) ≤ μ (a n) R := (step (T n)).choose_spec.2.2 R hR
  have hL : μ (a n) L = 0 := hz _ _ inter_subset_right
  have h₁ : Disjoint L ({a n} : Set ℕ) := by
    simp [L, Set.disjoint_singleton_right]
  have h₂ : Disjoint (L ∪ {a n}) R := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hy
    · have hlt : x < a n := hx.2
      have hgt : a n < x := hy.2
      omega
    · have heq : x = a n := hx
      have hgt : a n < x := hy.2
      omega
  have hsplit : L ∪ {a n} ∪ R = A := by
    ext x
    have hn : a n ∈ A := mem_range_self n
    change ((x ∈ A ∧ x < a n) ∨ x = a n) ∨ (x ∈ A ∧ a n < x) ↔ x ∈ A
    constructor
    · rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _⟩)
      · exact hx
      · exact hn
      · exact hx
    · intro hx
      rcases lt_trichotomy x (a n) with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hx, h⟩
  rw [← hsplit, ha _ _ _ h₂, ha _ _ _ h₁, hL, zero_add]
  linarith [hd (a n)]

private abbrev Coordinates := Set (ℕ → ℝ)

local instance : TopologicalSpace Coordinates := ⊥
local instance : DiscreteTopology Coordinates := ⟨rfl⟩

private def countableSupport : Submodule ℝ (Coordinates →ᵇ ℝ) where
  carrier := {f | (support (f : Coordinates → ℝ)).Countable}
  zero_mem' := by
    change (support (fun _ : Coordinates => (0 : ℝ))).Countable
    simp
  add_mem' := by
    intro f g hf hg
    exact (hf.union hg).mono (fun a ha => by
      by_contra hn
      have h₁ : f a = 0 := notMem_support.mp (fun h => hn (Or.inl h))
      have h₂ : g a = 0 := notMem_support.mp (fun h => hn (Or.inr h))
      exact ha (by change f a + g a = 0; rw [h₁, h₂, add_zero]))
  smul_mem' := by
    intro r f hf
    apply hf.mono
    intro a ha
    by_contra hn
    exact ha (by change r • f a = 0; simp [notMem_support.mp hn])

private abbrev X := ↥countableSupport

private abbrev NormDual (K : Type v) (E : Type u) [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] := StrongDual K E

private noncomputable abbrev normDualNorm (K : Type v) (E : Type u) [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E] : Norm (NormDual K E) := inferInstance

private abbrev RealDual := NormDual ℝ X

noncomputable local instance : Norm RealDual := normDualNorm ℝ X

private theorem countableSupport_closed : IsClosed (countableSupport : Set (Coordinates →ᵇ ℝ)) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  change (support (x : Coordinates → ℝ)).Countable
  refine (countable_iUnion (fun n => hf n)).mono ?_
  intro a ha
  by_contra hn
  have hz (n : ℕ) : f n a = 0 := by
    apply notMem_support.mp
    exact fun h => hn (mem_iUnion.mpr ⟨n, h⟩)
  have ht := ((BoundedContinuousFunction.evalCLM ℝ a).continuous.tendsto x).comp hlim
  change Filter.Tendsto (fun n => f n a) Filter.atTop (𝓝 (x a)) at ht
  have he : (fun n => f n a) = (fun _ : ℕ => (0 : ℝ)) := funext hz
  rw [he] at ht
  exact ha (tendsto_nhds_unique ht tendsto_const_nhds)

local instance : CompleteSpace X := countableSupport_closed.isComplete.completeSpace_coe

private theorem X_ext {x y : X} (h : ∀ a, x.val a = y.val a) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

private noncomputable def make (f : Coordinates → ℝ) (C : ℝ)
    (hb : ∀ a, ‖f a‖ ≤ C) (hs : (support f).Countable) : X :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C hb, hs⟩

private noncomputable def unitVector (a : Coordinates) : X := by
  classical
  refine make (fun b => if a = b then 1 else 0) 1 (fun b => by split <;> simp) ?_
  refine (countable_singleton a).mono ?_
  intro b hb
  by_contra hn
  exact hb (if_neg (Ne.symm hn))

private theorem unit_apply (a b : Coordinates) [Decidable (a = b)] :
    (unitVector a).val b = if a = b then 1 else 0 := by
  unfold unitVector
  split <;> rename_i h
  · simp [make, h]
  · simp [make, h]

private noncomputable def evaluation (a : Coordinates) : RealDual :=
  (BoundedContinuousFunction.evalCLM ℝ a).comp countableSupport.subtypeL

private theorem evaluation_apply (a : Coordinates) (x : X) : evaluation a x = x.val a := rfl

private theorem eval_norm (a : Coordinates) : ‖evaluation a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, evaluation_apply]
  exact x.val.norm_coe_le_norm a

set_option maxHeartbeats 800000 in
private theorem unit_independent : LinearIndependent ℝ unitVector := by
  classical
  refine (linearIndependent_iff' (R := ℝ) (v := unitVector)).mpr ?_
  intro s c hsum a ha
  have he := congrArg (fun x : X => evaluation a x) hsum
  change evaluation a (∑ i ∈ s, c i • unitVector i) = evaluation a 0 at he
  rw [map_sum, map_zero] at he
  simp only [map_smul, evaluation_apply, unit_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', ha, if_true] at he
  exact he

private theorem coordinates_infinite : Infinite Coordinates := by
  let he : ℕ → Coordinates := fun n => {fun _ => (n : ℝ)}
  have hei : Injective he := by
    intro m n hmn
    have hmem : (fun _ : ℕ => (m : ℝ)) ∈ he m := by simp [he]
    have hm : (fun _ : ℕ => (m : ℝ)) ∈ he n := hmn ▸ hmem
    change (fun _ : ℕ => (m : ℝ)) ∈ ({fun _ : ℕ => (n : ℝ)} : Coordinates) at hm
    have heq := congrFun (mem_singleton_iff.mp hm) 0
    exact_mod_cast heq
  exact Infinite.of_injective he hei

private theorem X_smul_norm_le (r : ℝ) (x : X) : ‖r • x‖ ≤ ‖r‖ * ‖x‖ := by
  change ‖(r • x).val‖ ≤ ‖r‖ * ‖x.val‖
  refine (BoundedContinuousFunction.norm_le (f := (r • x).val)
    (mul_nonneg (norm_nonneg r) (norm_nonneg x.val))).mpr ?_
  intro a
  change ‖r * x.val a‖ ≤ ‖r‖ * ‖x.val‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (x.val.norm_coe_le_norm a) (norm_nonneg r)


private abbrev Supported (S : Set Coordinates) :=
  {x : X // support (x.val : Coordinates → ℝ) ⊆ S}

private theorem supported_card {S : Set Coordinates} (hS : S.Countable) :
    #(Supported S) ≤ #(ℕ → ℝ) := by
  classical
  let : Countable S := hS
  obtain ⟨e, he⟩ := exists_injective_nat S
  let encode (x : Supported S) : ℕ → ℝ :=
    Function.extend e (fun a : S => x.val.val a.val) (fun _ => 0)
  apply mk_le_of_injective (f := encode)
  intro x y heq
  apply Subtype.ext
  apply X_ext
  intro a
  by_cases ha : a ∈ S
  · have h := congrFun heq (e ⟨a, ha⟩)
    simpa only [encode, he.extend_apply] using h
  · have hx : x.val.val a = 0 := notMem_support.mp (fun h => ha (x.property h))
    have hy : y.val.val a = 0 := notMem_support.mp (fun h => ha (y.property h))
    exact hx.trans hy.symm

private noncomputable def restrictTo (S : Set Coordinates) (x : X) : X := by
  classical
  refine make (S.indicator (x.val : Coordinates → ℝ)) ‖x‖ ?_ ?_
  · intro a
    by_cases h : a ∈ S
    · simpa [h] using x.val.norm_coe_le_norm a
    · simp [h]
  · apply x.property.mono
    intro a ha
    by_contra hn
    exact ha (by simp [notMem_support.mp hn])

private theorem restrictTo_apply (S : Set Coordinates) (x : X) (a : Coordinates) :
    (restrictTo S x).val a = S.indicator (x.val : Coordinates → ℝ) a := rfl

private theorem restrictTo_supported (S : Set Coordinates) (x : X) :
    support ((restrictTo S x).val : Coordinates → ℝ) ⊆ S :=
  Set.support_indicator_subset

private theorem restrictTo_norm (S : Set Coordinates) (x : X) :
    ‖restrictTo S x‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (f := (restrictTo S x).val) (norm_nonneg x)).mpr
  intro a
  rw [restrictTo_apply]
  by_cases h : a ∈ S
  · simpa [h] using x.val.norm_coe_le_norm a
  · simp [h]

private theorem restrictTo_add_compl (S : Set Coordinates) (x : X) :
    restrictTo S x + restrictTo Sᶜ x = x := by
  apply X_ext
  intro a
  change (restrictTo S x).val a + (restrictTo Sᶜ x).val a = x.val a
  rw [restrictTo_apply, restrictTo_apply]
  by_cases h : a ∈ S <;> simp [h]

private theorem nonzero_countable {I : Type w} (f : I → RealDual)
    (h : ∀ (x : X) (ε : ℝ), 0 < ε → {i | ε ≤ ‖f i x‖}.Finite) (x : X) :
    {i | f i x ≠ 0}.Countable := by
  refine (countable_iUnion (fun n : ℕ =>
    (h x (1 / (n + 1 : ℝ)) (by positivity)).countable)).mono ?_
  intro i hi
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hi)
  exact mem_iUnion.mpr ⟨n, hn.le⟩

private theorem exists_vanishing {I : Type w} (f : I → RealDual)
    (hI : lift.{w} #(ℕ → ℝ) < #I)
    (h : ∀ (x : X) (ε : ℝ), 0 < ε → {i | ε ≤ ‖f i x‖}.Finite)
    {S : Set Coordinates} (hS : S.Countable) :
    ∃ i, ∀ x : Supported S, f i x.val = 0 := by
  let B (x : ULift.{w} (Supported S)) : Set I := {i | f i x.down.val ≠ 0}
  have hB : #(⋃ x, B x) ≤ lift.{w} #(ℕ → ℝ) := calc
    _ ≤ #(ULift.{w} (Supported S)) * ⨆ x, #(B x) := mk_iUnion_le B
    _ ≤ lift.{w} #(ℕ → ℝ) * ℵ₀ := by
      gcongr
      · rw [Cardinal.mk_uLift]
        exact Cardinal.lift_le.mpr (supported_card hS)
      · exact ciSup_le' (fun x => le_aleph0_iff_set_countable.mpr (nonzero_countable f h x.down.val))
    _ = _ := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_lift.mpr (aleph0_le_mk _))
  by_contra! hn
  have hu : (⋃ x, B x) = Set.univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x, hx⟩ := hn i
    exact mem_iUnion.mpr ⟨ULift.up x, hx⟩
  rw [hu, mk_univ] at hB
  exact hI.not_ge hB

private noncomputable def pasteFun (x : ℕ → X) (A : Set ℕ) (a : Coordinates) : ℝ := by
  classical
  exact if h : ∃ n, (x n).val a ≠ 0 then
    if h.choose ∈ A then (x h.choose).val a else 0
  else 0

private theorem paste_support (x : ℕ → X) (A : Set ℕ) :
    support (pasteFun x A) ⊆ ⋃ n ∈ A, support ((x n).val : Coordinates → ℝ) := by
  classical
  intro a ha
  change pasteFun x A a ≠ 0 at ha
  unfold pasteFun at ha
  split at ha
  · rename_i h
    split at ha
    · rename_i hn
      exact mem_iUnion.mpr ⟨h.choose, mem_iUnion.mpr ⟨hn, h.choose_spec⟩⟩
    · exact (ha rfl).elim
  · exact (ha rfl).elim

private theorem pasteFun_bound (x : ℕ → X) (hb : ∀ n, ‖x n‖ ≤ 1) (A : Set ℕ)
    (a : Coordinates) : ‖pasteFun x A a‖ ≤ 1 := by
  classical
  unfold pasteFun
  split
  · rename_i h
    split
    · exact ((x h.choose).val.norm_coe_le_norm a).trans (hb h.choose)
    · simp
  · simp

private noncomputable def paste (x : ℕ → X) (hb : ∀ n, ‖x n‖ ≤ 1) (A : Set ℕ) : X := by
  refine make (pasteFun x A) 1 (pasteFun_bound x hb A)
    ((countable_iUnion (fun n => (x n).property)).mono ?_)
  intro a ha
  obtain ⟨n, hn⟩ := mem_iUnion.mp (paste_support x A ha)
  obtain ⟨_, hna⟩ := mem_iUnion.mp hn
  exact mem_iUnion.mpr ⟨n, hna⟩

private theorem paste_norm (x : ℕ → X) (hb : ∀ n, ‖x n‖ ≤ 1) (A : Set ℕ) :
    ‖paste x hb A‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le (f := (paste x hb A).val) zero_le_one).mpr
  intro a
  change ‖pasteFun x A a‖ ≤ 1
  exact pasteFun_bound x hb A a

private theorem paste_union (x : ℕ → X) (hb : ∀ n, ‖x n‖ ≤ 1) {A B : Set ℕ}
    (hAB : Disjoint A B) : paste x hb (A ∪ B) = paste x hb A + paste x hb B := by
  classical
  apply X_ext
  intro a
  change pasteFun x (A ∪ B) a = pasteFun x A a + pasteFun x B a
  by_cases h : ∃ n, (x n).val a ≠ 0
  · simp only [pasteFun, dif_pos h, mem_union]
    by_cases hA : h.choose ∈ A
    · have hB : h.choose ∉ B := fun hn => disjoint_left.mp hAB hA hn
      simp [hA, hB]
    · by_cases hB : h.choose ∈ B <;> simp [hA, hB]
  · simp [pasteFun, h]

private theorem paste_singleton (x : ℕ → X) (hb : ∀ n, ‖x n‖ ≤ 1)
    (hd : Pairwise (Disjoint on fun n => support ((x n).val : Coordinates → ℝ)))
    (n : ℕ) : paste x hb {n} = x n := by
  classical
  apply X_ext
  intro a
  change pasteFun x {n} a = (x n).val a
  by_cases h : ∃ m, (x m).val a ≠ 0
  · simp only [pasteFun, dif_pos h, mem_singleton_iff]
    split
    · rename_i he
      rw [he]
    · rename_i he
      by_contra hn
      exact disjoint_left.mp (hd he) h.choose_spec (Ne.symm hn)
  · rw [pasteFun, dif_neg h]
    by_contra hn
    exact h ⟨n, Ne.symm hn⟩

private theorem positive_on_ball (g : RealDual) (hg : ‖g‖ = 1) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ (1/2 : ℝ) ≤ g x := by
  obtain ⟨x, hx, hv⟩ := g.exists_lt_apply_of_lt_opNorm (r := 1/2) (by rw [hg]; norm_num)
  by_cases hp : 0 ≤ g x
  · rw [Real.norm_eq_abs, abs_of_nonneg hp] at hv
    exact ⟨x, hx.le, hv.le⟩
  · let y : X := (-1 : ℝ) • x
    have hy' := X_smul_norm_le (-1) x
    rw [norm_neg, norm_one, one_mul] at hy'
    have hy : ‖y‖ ≤ 1 := hy'.trans hx.le
    have hgy : g y = -(g x) := by
      change g ((-1 : ℝ) • x) = -(g x)
      rw [g.map_smul]
      simp
    refine ⟨y, hy, ?_⟩
    rw [hgy]
    rw [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hp)] at hv
    exact hv.le

private theorem choose_vectors {I : Type w} (f : I → RealDual)
    (hI : lift.{w} #(ℕ → ℝ) < #I) (hn : ∀ i, ‖f i‖ = 1)
    (h : ∀ (x : X) (ε : ℝ), 0 < ε → {i | ε ≤ ‖f i x‖}.Finite) :
    ∃ (S : ℕ → Set Coordinates) (i : ℕ → I) (x : ℕ → X),
      (∀ n, ‖x n‖ ≤ 1) ∧ (∀ n, (1/2 : ℝ) ≤ f (i n) (x n)) ∧
      (∀ n (y : Supported (S n)), f (i n) y.val = 0) ∧
      (∀ m n, m < n → support ((x m).val : Coordinates → ℝ) ⊆ S n) ∧
      (∀ n, support ((x n).val : Coordinates → ℝ) ⊆ (S n)ᶜ) := by
  classical
  let C := {S : Set Coordinates // S.Countable}
  have step (s : C) : ∃ i x, ‖x‖ ≤ 1 ∧ (1/2 : ℝ) ≤ f i x ∧
      (∀ y : Supported s.val, f i y.val = 0) ∧
      support (x.val : Coordinates → ℝ) ⊆ s.valᶜ := by
    obtain ⟨i, hi⟩ := exists_vanishing f hI h s.property
    obtain ⟨y, hy, hv⟩ := positive_on_ball (f i) (hn i)
    let z := restrictTo s.valᶜ y
    have h0 := hi ⟨restrictTo s.val y, restrictTo_supported s.val y⟩
    have he := congrArg (fun w : X => f i w) (restrictTo_add_compl s.val y)
    change f i (restrictTo s.val y + z) = f i y at he
    change f i (restrictTo s.val y) = 0 at h0
    rw [map_add, h0, zero_add] at he
    exact ⟨i, z, (restrictTo_norm _ _).trans hy, he.symm ▸ hv, hi, restrictTo_supported _ _⟩
  choose idx vec hnorm hpos hvan hsep using step
  let next (s : C) : C := ⟨s.val ∪ support ((vec s).val : Coordinates → ℝ),
    s.property.union (vec s).property⟩
  let S : ℕ → C := Nat.rec ⟨∅, countable_empty⟩ (fun _ s => next s)
  have hmono : Monotone (fun n => (S n).val) :=
    monotone_nat_of_le_succ (fun _ _ ha => Or.inl ha)
  refine ⟨fun n => (S n).val, fun n => idx (S n), fun n => vec (S n),
    fun n => hnorm (S n), fun n => hpos (S n), fun n => hvan (S n), ?_, fun n => hsep (S n)⟩
  intro m n hmn a ha
  exact hmono (Nat.succ_le_of_lt hmn) (Or.inr ha)

private theorem no_large_family {I : Type w} (f : I → RealDual)
    (hI : lift.{w} #(ℕ → ℝ) < #I) (hn : ∀ i, ‖f i‖ = 1)
    (h : ∀ (x : X) (ε : ℝ), 0 < ε → {i | ε ≤ ‖f i x‖}.Finite) : False := by
  classical
  obtain ⟨S, i, x, hb, hp, hz, hs, hc⟩ := choose_vectors f hI hn h
  have hne (m n : ℕ) (hmn : m < n) : i m ≠ i n := by
    intro he
    have hz' : f (i n) (x m) = 0 := hz n ⟨x m, hs m n hmn⟩
    have hp' := hp m
    rw [he, hz'] at hp'
    norm_num at hp'
  have hi : Injective i := by
    intro m n he
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact (hne m n hlt he).elim
    · exact heq
    · exact (hne n m hgt he.symm).elim
  have hdis (m n : ℕ) (hmn : m < n) :
      Disjoint (support ((x m).val : Coordinates → ℝ)) (support ((x n).val : Coordinates → ℝ)) :=
    disjoint_left.mpr (fun _ ha hb' => (hc n hb') (hs m n hmn ha))
  have hd : Pairwise (Disjoint on fun n => support ((x n).val : Coordinates → ℝ)) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hdis m n hlt
    · exact (hdis n m hgt).symm
  let μ (n : ℕ) (A : Set ℕ) := f (i n) (paste x hb A)
  have hμb (n : ℕ) (A : Set ℕ) : |μ n A| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (f (i n)).le_of_opNorm_le_of_le (hn (i n)).le (paste_norm x hb A) |>.trans (by norm_num)
  have hμa (n : ℕ) (A B : Set ℕ) (hAB : Disjoint A B) :
      μ n (A ∪ B) = μ n A + μ n B := by
    simp only [μ, paste_union x hb hAB, map_add]
  have hμd (n : ℕ) : (1/2 : ℝ) ≤ μ n {n} := by
    simpa only [μ, paste_singleton x hb hd n] using hp n
  have hμz (n : ℕ) (A : Set ℕ) (hA : A ⊆ Iio n) : μ n A = 0 := by
    apply hz n (⟨paste x hb A, ?_⟩ : Supported (S n))
    intro a ha
    obtain ⟨m, hm⟩ := mem_iUnion.mp (paste_support x A ha)
    obtain ⟨hmA, hma⟩ := mem_iUnion.mp hm
    exact hs m n (hA hmA) hma
  obtain ⟨A, hA, hμ⟩ := triangularPhillips μ hμb hμa hμd hμz
  apply (hA.image hi.injOn)
  apply (h (paste x hb A) (1/4) (by norm_num)).subset
  rintro _ ⟨n, hnA, rfl⟩
  exact (hμ n hnA).trans (le_abs_self _)

private abbrev LiftReal := ULift.{v} ℝ
private abbrev LiftX := ULift.{u} X

noncomputable local instance : DenselyNormedField LiftReal.{v} where
  dist_eq x y := (NormedField.dist_eq x.down y.down)
  norm_mul x y := norm_mul x.down y.down
  lt_norm_lt x y hx hxy := by
    obtain ⟨r, hl, hr⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hxy
    exact ⟨ULift.up r, hl, hr⟩

local instance : StarRing LiftReal.{v} where
  star := id
  star_involutive _ := rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl

noncomputable local instance : NormedAlgebra ℝ LiftReal.{v} where
  norm_smul_le r x := by
    change ‖r * x.down‖ ≤ ‖r‖ * ‖x.down‖
    rw [norm_mul]

noncomputable local instance : RCLike LiftReal.{v} where
  re := ULift.ringEquiv.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply ULift.down_injective
    change z.down + 0 * 0 = z.down
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0 * 0
    ring
  mul_im_ax z w := by
    change (0 : ℝ) = z.down * 0 + 0 * w.down
    ring
  conj_re_ax _ := rfl
  conj_im_ax _ := neg_zero.symm
  conj_I_ax := neg_zero.symm
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    rw [Real.norm_eq_abs, sq_abs, pow_two, mul_zero, add_zero]
  mul_im_I_ax _ := mul_zero _
  le_iff_re_im := (and_iff_left rfl).symm

noncomputable local instance : NormedSpace LiftReal.{v} LiftX.{u} where
  norm_smul_le r x := by
    change ‖r.down • x.down‖ ≤ ‖r.down‖ * ‖x.down‖
    exact X_smul_norm_le r.down x.down

private abbrev LiftDual.{ul,vl} := NormDual LiftReal.{vl} LiftX.{ul}

noncomputable local instance : Norm LiftDual.{u,v} := normDualNorm LiftReal.{v} LiftX.{u}

private noncomputable def liftDual (g : RealDual) : LiftDual.{u,v} where
  toFun x := ULift.up (g x.down)
  map_add' x y := ULift.down_injective (g.map_add x.down y.down)
  map_smul' r x := ULift.down_injective (g.map_smul r.down x.down)
  cont := continuous_uliftUp.comp (g.continuous.comp continuous_uliftDown)

private noncomputable def downDual (g : LiftDual.{u,v}) : RealDual where
  toFun x := (g (ULift.up x)).down
  map_add' x y := congrArg ULift.down (g.map_add (ULift.up x) (ULift.up y))
  map_smul' r x := congrArg ULift.down (g.map_smul (ULift.up r) (ULift.up x))
  cont := continuous_uliftDown.comp (g.continuous.comp continuous_uliftUp)

private theorem liftDual_norm_le (g : RealDual) : ‖liftDual g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖g x.down‖ ≤ ‖g‖ * ‖x.down‖
  exact g.le_opNorm _

private theorem downDual_norm (g : LiftDual.{u,v}) : ‖downDual g‖ = ‖g‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact g.le_opNorm (ULift.up x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (downDual g).le_opNorm x.down

set_option maxHeartbeats 1200000 in
private theorem lift_infinite_dimensional : ¬ FiniteDimensional LiftReal.{v} LiftX.{u} := by
  intro h
  let j : X →+ LiftX.{u} := AddEquiv.ulift.symm.toAddMonoidHom
  have hj : ∀ m, j m = 0 → m = 0 := fun m hm => congrArg ULift.down hm
  have hi : LinearIndependent LiftReal.{v} (j ∘ unitVector) :=
    unit_independent.map_of_surjective_injective (M' := LiftX.{u})
      (ULift.up : ℝ → LiftReal.{v}) j
      ULift.up_surjective hj (fun _ _ => rfl)
  exact @not_finite Coordinates coordinates_infinite hi.finite

private theorem lift_density_lower :
    lift.{max u v} #Coordinates ≤ densityCharacter (WeakStarDualUnitBall LiftReal.{v} LiftX.{u}) := by
  classical
  rw [← Cardinal.mk_uLift]
  unfold densityCharacter
  apply le_csInf
  · exact ⟨_, Set.univ, dense_univ, rfl⟩
  rintro c ⟨s, hs, rfl⟩
  have hchoose (a : Coordinates) :
      ∃ f : s, (1/2 : ℝ) < (f.val.val (ULift.up (unitVector a))).down := by
    let U : Set (WeakStarDualUnitBall LiftReal.{v} LiftX.{u}) :=
      {f | (1/2 : ℝ) < (f.val (ULift.up (unitVector a))).down}
    have ho : IsOpen U := isOpen_lt continuous_const
      (continuous_uliftDown.comp ((WeakDual.eval_continuous (ULift.up (unitVector a))).comp
        continuous_subtype_val))
    have he : U.Nonempty := by
      refine ⟨⟨(liftDual (evaluation a)).toWeakDual, (liftDual_norm_le _).trans (eval_norm a)⟩, ?_⟩
      change (1/2 : ℝ) < (unitVector a).val a
      norm_num [unit_apply]
    obtain ⟨f, hf, hfs⟩ := hs.inter_open_nonempty U ho he
    exact ⟨⟨f, hfs⟩, hf⟩
  choose f hf using hchoose
  have hinj : Injective f := by
    intro a b hab
    by_contra hn
    have h₁ := hf a
    have h₂ := hf b
    rw [← hab] at h₂
    let g := downDual (f a).val.val.toStrongDual
    have hsum : ‖unitVector a + unitVector b‖ ≤ 1 := by
      apply (BoundedContinuousFunction.norm_le (f := (unitVector a + unitVector b).val)
        (by norm_num)).mpr
      intro x
      change ‖(unitVector a).val x + (unitVector b).val x‖ ≤ (1 : ℝ)
      by_cases ha : a = x
      · have hb : b ≠ x := fun hh => hn (ha.trans hh.symm)
        simp [unit_apply, ha, hb]
      · by_cases hb : b = x <;> simp [unit_apply, ha, hb]
    have hg : ‖g‖ ≤ 1 := (downDual_norm _).trans_le (f a).val.property
    have hle := g.le_of_opNorm_le hg (unitVector a + unitVector b)
    rw [one_mul, map_add] at hle
    have hval : g (unitVector a) + g (unitVector b) ≤ 1 :=
      (le_abs_self _).trans (hle.trans hsum)
    change (1/2 : ℝ) < g (unitVector a) at h₁
    change (1/2 : ℝ) < g (unitVector b) at h₂
    linarith
  exact mk_le_of_injective (hinj.comp ULift.down_injective)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463579.main) := by
  intro hmain
  obtain ⟨f, hn, h⟩ := hmain LiftReal LiftX lift_infinite_dimensional _ rfl
  apply no_large_family (fun i => downDual (f i))
  · rw [Cardinal.mk_ord_toType]
    refine lt_of_lt_of_le (Cardinal.lift_lt.mpr ?_) lift_density_lower
    change #(ℕ → ℝ) < #(Set (ℕ → ℝ))
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  · intro i
    rw [downDual_norm, hn]
  · intro x ε hε
    exact h (ULift.up x) ε hε
