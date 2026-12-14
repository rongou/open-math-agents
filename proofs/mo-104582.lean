import OMAStatements.S_mo_104582

-- Problem: Is the set of real-valued lower semi-continuous functions measurable in epigraph topology?
-- Upstream: statements/mo-104582.lean (declaration OMA.S_mo_104582.main)
-- Credit: @elisemory

/-!
We prove that the set `{f : LSC | ∀ x, f.1 x ≠ ⊤}` is not Borel in `epiTopology` by constructing
a continuous reduction `Φ : (ℕ → Bool) → LSC` from the diagonal `D` of a universal analytic
relation in Cantor space `P := ℕ → Bool`:

1. Every Borel set `A : Set P` satisfies `IsAnalytic A ∧ IsAnalytic Aᶜ`, where `IsAnalytic A`
   means `A` is the projection of a closed set (tree of equal-length prefixes) in `P × (ℕ → ℕ)`.
2. Enumerating finite prefix pairs by an injection `code : PrefixCode → ℕ`, the diagonal
   `D := {e : P | ∀ α : ℕ → ℕ, ∃ k, e (code ⟨k, e|k, α|k⟩) = false}` is not analytic, hence not
   Borel.
3. Embedding `P` into `[0, 1]` via the middle-thirds Cantor map `γ` and `ℕ → ℕ` into `P` via unary
   run-length coding `unary`, we build a sequence of closed sets `F n e = B n ∪ E n e ⊆ [0, 1]`
   such that:
   - `⋃ n, B n = [0, 1] \ γ '' range unary`,
   - each `E n e` depends only on finitely many coordinates of `e` and covers `γ (unary α)` iff
     `code ⟨k, e|k, α|k⟩ = n` and `e n = false`.
4. Setting `Φ e x := ⨅ (n : ℕ) (_ : x ∈ F n e), (n : ℝ≥0∞)` gives a lower semicontinuous function
   whose epigraph slice below any height `N` depends only on finitely many coordinates of `e`.
   Hence `Φ` is continuous for `epiTopology`, and `Φ ⁻¹' {f | ∀ x, f.1 x ≠ ⊤} = D`.
-/

namespace OMA.P_mo_104582

open OMA.S_mo_104582 Set Filter
open scoped NNReal ENNReal Topology

/-! ### Part 1: Analytic and Borel sets in Cantor space `P := ℕ → Bool` -/

private abbrev P : Type := ℕ → Bool

private abbrev PrefixCode : Type := Σ k : ℕ, (Fin k → Bool) × (Fin k → ℕ)

private def prefixOf {α : Type*} (f : ℕ → α) (k : ℕ) : Fin k → α :=
  fun i => f i.1

private def Cyl (k : ℕ) (u : Fin k → Bool) : Set P :=
  {e | prefixOf e k = u}

private lemma isOpen_cyl (k : ℕ) (u : Fin k → Bool) : IsOpen (Cyl k u) := by
  have hEq : Cyl k u = ⋂ i : Fin k, (fun e : P => e i.1) ⁻¹' {u i} := by
    ext e
    simp only [Cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff, prefixOf]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_discrete {u i}).preimage (continuous_apply i.1)

private lemma isClosed_cyl (k : ℕ) (u : Fin k → Bool) : IsClosed (Cyl k u) := by
  have hEq : Cyl k u = ⋂ i : Fin k, {e : P | e i.1 = u i} := by
    ext e
    simp only [Cyl, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, prefixOf]
  rw [hEq]
  refine isClosed_iInter fun i => ?_
  exact isClosed_eq (continuous_apply i.1) continuous_const

private lemma isOpen_iff_exists_cyl {U : Set P} (hU : IsOpen U) {e : P} (he : e ∈ U) :
    ∃ k : ℕ, Cyl k (prefixOf e k) ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hIU⟩ := hU e he
  let k : ℕ := I.sup id + 1
  refine ⟨k, fun e' he' => hIU fun i hi => ?_⟩
  have hik : i < k := by
    have := Finset.le_sup (f := id) hi
    simp only [id_eq] at this
    omega
  have hEq : e' i = e i := congrFun he' ⟨i, hik⟩
  rw [hEq]
  exact (hu i hi).2

private lemma tendsto_of_prefixOf_eq {seq : ℕ → P} {e : P}
    (h : ∀ k : ℕ, prefixOf (seq k) k = prefixOf e k) :
    Tendsto seq atTop (𝓝 e) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun k hk => ?_
  have hik : i < k := by omega
  exact congrFun (h k) ⟨i, hik⟩

private def IsAnalytic (A : Set P) : Prop :=
  ∃ T : Set PrefixCode, ∀ e : P, e ∈ A ↔
    ∃ α : ℕ → ℕ, ∀ k : ℕ, (⟨k, prefixOf e k, prefixOf α k⟩ : PrefixCode) ∈ T

private lemma isAnalytic_of_isClosed {K : Set P} (hK : IsClosed K) : IsAnalytic K := by
  refine ⟨{c | ∃ e ∈ K, prefixOf e c.1 = c.2.1}, fun e => ?_⟩
  constructor
  · intro he
    exact ⟨fun _ => 0, fun k => ⟨e, he, rfl⟩⟩
  · rintro ⟨_, hα⟩
    choose seq hseqK hseqP using hα
    exact hK.mem_of_tendsto (tendsto_of_prefixOf_eq hseqP) (Eventually.of_forall hseqK)

private lemma isAnalytic_iUnion {A : ℕ → Set P} (hA : ∀ m, IsAnalytic (A m)) :
    IsAnalytic (⋃ m, A m) := by
  choose T hT using hA
  let Tall : Set PrefixCode :=
    {c | match c with
      | ⟨0, _, _⟩ => True
      | ⟨j + 1, u, v⟩ =>
          (⟨j, fun i => u i.castSucc, fun i => v i.succ⟩ : PrefixCode) ∈ T (v 0)}
  refine ⟨Tall, fun e => ?_⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨β, hβ⟩ := (hT m e).mp hm
    refine ⟨fun i => match i with | 0 => m | j + 1 => β j, fun k => ?_⟩
    cases k with
    | zero => trivial
    | succ j => exact hβ j
  · rintro ⟨α, hα⟩
    refine ⟨α 0, (hT (α 0) e).mpr ⟨fun i => α (i + 1), fun j => ?_⟩⟩
    exact hα (j + 1)

private lemma isAnalytic_iInter {A : ℕ → Set P} (hA : ∀ m, IsAnalytic (A m)) :
    IsAnalytic (⋂ m, A m) := by
  choose T hT using hA
  let Tall : Set PrefixCode :=
    {c | ∀ (m d : ℕ) (hd : d ≤ c.1) (hp : ∀ j : Fin d, Nat.pair m j.1 < c.1),
      (⟨d, fun i => c.2.1 ⟨i.1, lt_of_lt_of_le i.2 hd⟩,
           fun i => c.2.2 ⟨Nat.pair m i.1, hp i⟩⟩ : PrefixCode) ∈ T m}
  refine ⟨Tall, fun e => ?_⟩
  simp only [Set.mem_iInter]
  constructor
  · intro he
    have hβ : ∀ m, ∃ β : ℕ → ℕ, ∀ d, (⟨d, prefixOf e d, prefixOf β d⟩ : PrefixCode) ∈ T m :=
      fun m => (hT m e).mp (he m)
    choose β hβ using hβ
    refine ⟨fun n => β (Nat.unpair n).1 (Nat.unpair n).2, fun k m d hd hp => ?_⟩
    have hEq : (⟨d, fun i : Fin d => prefixOf e k ⟨i.1, lt_of_lt_of_le i.2 hd⟩,
        fun i : Fin d => prefixOf (fun n => β (Nat.unpair n).1 (Nat.unpair n).2) k
          ⟨Nat.pair m i.1, hp i⟩⟩ : PrefixCode) = ⟨d, prefixOf e d, prefixOf (β m) d⟩ := by
      congr 1
      ext i
      · rfl
      · simp [prefixOf, Nat.unpair_pair]
    rw [hEq]
    exact hβ m d
  · rintro ⟨α, hα⟩ m
    refine (hT m e).mpr ⟨fun j => α (Nat.pair m j), fun d => ?_⟩
    let k : ℕ := max d ((Finset.range d).sup (fun j => Nat.pair m j) + 1)
    have hd : d ≤ k := le_max_left _ _
    have hp : ∀ j : Fin d, Nat.pair m j.1 < k := fun j => by
      have hj : Nat.pair m j.1 ≤ (Finset.range d).sup (fun i => Nat.pair m i) :=
        Finset.le_sup (f := fun i => Nat.pair m i) (Finset.mem_range.mpr j.2)
      have hle : (Finset.range d).sup (fun i => Nat.pair m i) + 1 ≤ k := le_max_right _ _
      omega
    exact hα k m d hd hp

private lemma isAnalytic_of_isOpen {U : Set P} (hU : IsOpen U) : IsAnalytic U := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Σ k : ℕ, Fin k → Bool)
  let A : ℕ → Set P := fun m =>
    if Cyl (f m).1 (f m).2 ⊆ U then Cyl (f m).1 (f m).2 else ∅
  have hEq : U = ⋃ m, A m := by
    ext e
    simp only [Set.mem_iUnion, A]
    constructor
    · intro he
      obtain ⟨k, hk⟩ := isOpen_iff_exists_cyl hU he
      obtain ⟨m, hm⟩ := hf ⟨k, prefixOf e k⟩
      refine ⟨m, ?_⟩
      rw [hm, if_pos hk]
      rfl
    · rintro ⟨m, hm⟩
      by_cases hsub : Cyl (f m).1 (f m).2 ⊆ U
      · rw [if_pos hsub] at hm
        exact hsub hm
      · rw [if_neg hsub] at hm
        exact False.elim hm
  rw [hEq]
  refine isAnalytic_iUnion fun m => ?_
  by_cases hsub : Cyl (f m).1 (f m).2 ⊆ U
  · change IsAnalytic (if Cyl (f m).1 (f m).2 ⊆ U then Cyl (f m).1 (f m).2 else ∅)
    rw [if_pos hsub]
    exact isAnalytic_of_isClosed (isClosed_cyl _ _)
  · change IsAnalytic (if Cyl (f m).1 (f m).2 ⊆ U then Cyl (f m).1 (f m).2 else ∅)
    rw [if_neg hsub]
    exact isAnalytic_of_isClosed isClosed_empty

private lemma isAnalytic_of_borel {A : Set P} (hA : @MeasurableSet P (@borel P _) A) :
    IsAnalytic A ∧ IsAnalytic Aᶜ := by
  induction hA with
  | basic U hU =>
    have hU' : IsOpen U := hU
    exact ⟨isAnalytic_of_isOpen hU', isAnalytic_of_isClosed hU'.isClosed_compl⟩
  | empty =>
    exact ⟨isAnalytic_of_isClosed isClosed_empty,
           by rw [Set.compl_empty]; exact isAnalytic_of_isClosed isClosed_univ⟩
  | compl B _ ih =>
    exact ⟨ih.2, by rw [compl_compl]; exact ih.1⟩
  | iUnion f _ ih =>
    exact ⟨isAnalytic_iUnion fun n => (ih n).1,
           by rw [Set.compl_iUnion]; exact isAnalytic_iInter fun n => (ih n).2⟩

/-! ### Part 2: Universal coanalytic diagonal `D` is not Borel -/

private noncomputable def code : PrefixCode → ℕ :=
  Classical.choose (Countable.exists_injective_nat PrefixCode)

private lemma code_injective : Function.Injective code :=
  Classical.choose_spec (Countable.exists_injective_nat PrefixCode)

private def D : Set P :=
  {e | ∀ α : ℕ → ℕ, ∃ k : ℕ, e (code ⟨k, prefixOf e k, prefixOf α k⟩) = false}

private lemma not_isAnalytic_D : ¬ IsAnalytic D := by
  rintro ⟨T, hT⟩
  classical
  let e₀ : P := fun n => decide (∃ c : PrefixCode, code c = n ∧ c ∈ T)
  have he₀ : ∀ c : PrefixCode, e₀ (code c) = true ↔ c ∈ T := fun c => by
    simp only [e₀, decide_eq_true_eq]
    constructor
    · rintro ⟨c', hcc, hcT⟩
      rw [← code_injective hcc]
      exact hcT
    · intro hcT
      exact ⟨c, rfl, hcT⟩
  have h1 : e₀ ∈ D ↔ ∃ α : ℕ → ℕ, ∀ k : ℕ, e₀ (code ⟨k, prefixOf e₀ k, prefixOf α k⟩) = true := by
    rw [hT e₀]
    exact ⟨fun ⟨α, hα⟩ => ⟨α, fun k => (he₀ _).mpr (hα k)⟩,
           fun ⟨α, hα⟩ => ⟨α, fun k => (he₀ _).mp (hα k)⟩⟩
  have h2 : e₀ ∈ D ↔ ¬ ∃ α : ℕ → ℕ, ∀ k : ℕ, e₀ (code ⟨k, prefixOf e₀ k, prefixOf α k⟩) = true := by
    simp only [D, Set.mem_ofPred_eq, not_exists, not_forall, Bool.not_eq_true]
  have h3 := h1.symm.trans h2
  by_cases h : ∃ α : ℕ → ℕ, ∀ k : ℕ, e₀ (code ⟨k, prefixOf e₀ k, prefixOf α k⟩) = true
  · exact h3.mp h h
  · exact h (h3.mpr h)

private lemma not_borel_D : ¬ @MeasurableSet P (@borel P _) D :=
  fun h => not_isAnalytic_D (isAnalytic_of_borel h).1

/-! ### Part 3: Middle-thirds Cantor embedding `γ : P → Icc 0 1` -/

private noncomputable def cantorTerm (x : P) (n : ℕ) : ℝ :=
  (if x n then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1)

private lemma cantorTerm_nonneg (x : P) (n : ℕ) : 0 ≤ cantorTerm x n := by
  unfold cantorTerm
  split_ifs <;> positivity

private lemma cantorTerm_le (x : P) (n : ℕ) : cantorTerm x n ≤ 2 / (3 : ℝ) ^ (n + 1) := by
  unfold cantorTerm
  split_ifs
  · exact le_rfl
  · rw [zero_div]
    positivity

private lemma summable_cantorBound : Summable (fun n : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => ((1 : ℝ) / 3) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hEq : (fun n : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + 1)) =
      fun n : ℕ => (2 / 3 : ℝ) * ((1 : ℝ) / 3) ^ n := by
    ext n
    rw [one_div, inv_pow, pow_succ']
    ring
  rw [hEq]
  exact h.mul_left _

private lemma tsum_cantorBound : (∑' n : ℕ, (2 : ℝ) / (3 : ℝ) ^ (n + 1)) = 1 := by
  have hEq : (fun n : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + 1)) =
      fun n : ℕ => (2 / 3 : ℝ) * ((1 : ℝ) / 3) ^ n := by
    ext n
    rw [one_div, inv_pow, pow_succ']
    ring
  rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_cantorTerm (x : P) : Summable (cantorTerm x) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg x) (cantorTerm_le x) summable_cantorBound

private noncomputable def gammaVal (x : P) : ℝ :=
  ∑' n : ℕ, cantorTerm x n

private lemma gammaVal_mem_Icc (x : P) : gammaVal x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (cantorTerm_nonneg x), ?_⟩
  rw [← tsum_cantorBound]
  exact (summable_cantorTerm x).tsum_le_tsum (cantorTerm_le x) summable_cantorBound

private noncomputable def gamma (x : P) : Set.Icc (0 : ℝ) 1 :=
  ⟨gammaVal x, gammaVal_mem_Icc x⟩

private lemma continuous_gamma : Continuous gamma := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_tsum (fun n => ?_) summable_cantorBound (fun n x => ?_)
  · unfold cantorTerm
    have hcont : Continuous (fun x : P => if x n then (2 : ℝ) else 0) :=
      Continuous.comp (continuous_of_discreteTopology (f := fun b : Bool => if b then (2 : ℝ) else 0))
        (continuous_apply n)
    exact hcont.div_const _
  · rw [Real.norm_of_nonneg (cantorTerm_nonneg x n)]
    exact cantorTerm_le x n

private lemma tsum_tail_bound (m : ℕ) :
    (∑' j : ℕ, (2 : ℝ) / (3 : ℝ) ^ (m + 1 + j + 1)) = 1 / (3 : ℝ) ^ (m + 1) := by
  have hEq : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (m + 1 + j + 1)) =
      fun j : ℕ => (1 / (3 : ℝ) ^ (m + 1)) * ((2 : ℝ) / (3 : ℝ) ^ (j + 1)) := by
    ext j
    have hpow : (3 : ℝ) ^ (m + 1 + j + 1) = (3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ (j + 1) := by
      rw [← pow_add, add_assoc]
    rw [hpow]
    ring
  rw [hEq, tsum_mul_left, tsum_cantorBound, mul_one]

private lemma gammaVal_lt_of_first_diff {x y : P} {m : ℕ}
    (hpre : ∀ i < m, x i = y i) (hx : x m = false) (hy : y m = true) :
    gammaVal x < gammaVal y := by
  have hsum_x := (summable_cantorTerm x).sum_add_tsum_nat_add (m + 1)
  have hsum_y := (summable_cantorTerm y).sum_add_tsum_nat_add (m + 1)
  have hpre_sum : (∑ i ∈ Finset.range m, cantorTerm x i) = ∑ i ∈ Finset.range m, cantorTerm y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [cantorTerm, hpre i (Finset.mem_range.mp hi)]
  have hx_split : gammaVal x = (∑ i ∈ Finset.range m, cantorTerm x i) +
      cantorTerm x m + ∑' j : ℕ, cantorTerm x (j + (m + 1)) := by
    rw [gammaVal, ← hsum_x, Finset.sum_range_succ]
  have hy_split : gammaVal y = (∑ i ∈ Finset.range m, cantorTerm y i) +
      cantorTerm y m + ∑' j : ℕ, cantorTerm y (j + (m + 1)) := by
    rw [gammaVal, ← hsum_y, Finset.sum_range_succ]
  have hxm : cantorTerm x m = 0 := by simp [cantorTerm, hx]
  have hym : cantorTerm y m = 2 / (3 : ℝ) ^ (m + 1) := by simp [cantorTerm, hy]
  have htail_y : 0 ≤ ∑' j : ℕ, cantorTerm y (j + (m + 1)) :=
    tsum_nonneg fun j => cantorTerm_nonneg y _
  have htail_x : (∑' j : ℕ, cantorTerm x (j + (m + 1))) ≤ 1 / (3 : ℝ) ^ (m + 1) := by
    rw [← tsum_tail_bound m]
    have hsum_tail_x : Summable (fun j : ℕ => cantorTerm x (j + (m + 1))) :=
      (summable_cantorTerm x).comp_injective (add_left_injective (m + 1))
    have hsum_tail_b : Summable (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (m + 1 + j + 1)) := by
      have hEq : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (m + 1 + j + 1)) =
          fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1) := by
        ext j; congr 2; omega
      rw [hEq]
      exact summable_cantorBound.comp_injective (add_left_injective (m + 1))
    refine hsum_tail_x.tsum_le_tsum (fun j => ?_) hsum_tail_b
    have hpow : (m + 1 + j + 1) = (j + (m + 1) + 1) := by omega
    rw [hpow]
    exact cantorTerm_le x (j + (m + 1))
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (m + 1) := by positivity
  have h2 : (2 : ℝ) / (3 : ℝ) ^ (m + 1) = 2 * (1 / (3 : ℝ) ^ (m + 1)) := by ring
  linarith

private lemma gamma_injective : Function.Injective gamma := by
  intro x y hxy
  by_contra hne
  have hex : ∃ n : ℕ, x n ≠ y n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let m := Nat.find hex
  have hm_ne : x m ≠ y m := Nat.find_spec hex
  have hpre : ∀ i < m, x i = y i := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  have hval : gammaVal x = gammaVal y := congrArg Subtype.val hxy
  cases hxm : x m <;> cases hym : y m
  · exact hm_ne (by rw [hxm, hym])
  · exact ne_of_lt (gammaVal_lt_of_first_diff hpre hxm hym) hval
  · exact ne_of_gt (gammaVal_lt_of_first_diff (fun i hi => (hpre i hi).symm) hym hxm) hval
  · exact hm_ne (by rw [hxm, hym])

private lemma isClosed_gamma_image {S : Set P} (hS : IsClosed S) : IsClosed (gamma '' S) :=
  (hS.isCompact.image continuous_gamma).isClosed

/-! ### Part 4: Unary coding of Baire space `ℕ → ℕ` inside `P` -/

private def unaryPos (α : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, (α i + 1)

private lemma unaryPos_strictMono (α : ℕ → ℕ) : StrictMono (unaryPos α) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  simp only [unaryPos, Finset.sum_range_succ]
  omega

private lemma unaryPos_ge (α : ℕ → ℕ) (m : ℕ) : m ≤ unaryPos α m := by
  induction m with
  | zero => simp [unaryPos]
  | succ m ih =>
    simp only [unaryPos, Finset.sum_range_succ] at ih ⊢
    omega

private noncomputable def unary (α : ℕ → ℕ) : P :=
  fun n => by
    classical
    exact decide (∃ m : ℕ, n + 1 = unaryPos α (m + 1))

private lemma unary_eq_true_iff (α : ℕ → ℕ) (n : ℕ) :
    unary α n = true ↔ ∃ m : ℕ, n + 1 = unaryPos α (m + 1) := by
  classical
  simp [unary]

private lemma unary_infinitely_many_true (α : ℕ → ℕ) :
    ∀ N : ℕ, ∃ n ≥ N, unary α n = true := by
  intro N
  have hge : N + 1 ≤ unaryPos α (N + 1) := unaryPos_ge α (N + 1)
  refine ⟨unaryPos α (N + 1) - 1, by omega, (unary_eq_true_iff α _).mpr ⟨N, by omega⟩⟩

private lemma exists_unary_of_infinitely_many_true {x : P}
    (hx : ∀ N : ℕ, ∃ n ≥ N, x n = true) : ∃ α : ℕ → ℕ, unary α = x := by
  classical
  let nextIdx : ℕ → ℕ :=
    Nat.rec (Nat.find (hx 0)) (fun _ prev => Nat.find (hx (prev + 1)))
  have hnext_true : ∀ m : ℕ, x (nextIdx m) = true := fun m => by
    cases m with
    | zero => exact (Nat.find_spec (hx 0)).2
    | succ m => exact (Nat.find_spec (hx (nextIdx m + 1))).2
  have hnext_lt : ∀ m : ℕ, nextIdx m < nextIdx (m + 1) := fun m => by
    have hge := (Nat.find_spec (hx (nextIdx m + 1))).1
    change nextIdx m + 1 ≤ nextIdx (m + 1) at hge
    omega
  have hnext_strictMono : StrictMono nextIdx := strictMono_nat_of_lt_succ hnext_lt
  have hnext_ge : ∀ m : ℕ, m ≤ nextIdx m := fun m => by
    induction m with
    | zero => omega
    | succ m ih =>
      have := hnext_lt m
      omega
  have hnext_surj : ∀ n : ℕ, x n = true → ∃ m : ℕ, nextIdx m = n := by
    intro n hn
    have hmem : ∃ m : ℕ, n ≤ nextIdx m := ⟨n, hnext_ge n⟩
    let dec : DecidablePred (fun k => n ≤ nextIdx k) := fun k => Nat.decLe n (nextIdx k)
    let m := @Nat.find (fun k => n ≤ nextIdx k) dec hmem
    have hm_le : n ≤ nextIdx m := @Nat.find_spec (fun k => n ≤ nextIdx k) dec hmem
    refine ⟨m, ?_⟩
    cases hm : m with
    | zero =>
      rw [hm] at hm_le
      have hmin : nextIdx 0 ≤ n := Nat.find_min' (hx 0) ⟨Nat.zero_le n, hn⟩
      omega
    | succ m' =>
      rw [hm] at hm_le
      have hlt : nextIdx m' < n :=
        Nat.lt_of_not_ge fun hge =>
          @Nat.find_min (fun k => n ≤ nextIdx k) dec hmem m' (by omega) hge
      have hmin : nextIdx (m' + 1) ≤ n := Nat.find_min' (hx (nextIdx m' + 1)) ⟨by omega, hn⟩
      omega
  let α : ℕ → ℕ := fun m =>
    match m with
    | 0 => nextIdx 0
    | m' + 1 => nextIdx (m' + 1) - nextIdx m' - 1
  have hpos : ∀ m : ℕ, unaryPos α (m + 1) = nextIdx m + 1 := by
    intro m
    induction m with
    | zero => simp [unaryPos, α]
    | succ m ih =>
      have hstep : unaryPos α (m + 1 + 1) = unaryPos α (m + 1) + (α (m + 1) + 1) := by
        simp [unaryPos, Finset.sum_range_succ]
      have hlt := hnext_lt m
      have hval : α (m + 1) = nextIdx (m + 1) - nextIdx m - 1 := rfl
      omega
  refine ⟨α, ?_⟩
  ext n
  rw [Bool.eq_iff_iff, unary_eq_true_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [hpos m] at hm
    have hEq : n = nextIdx m := by omega
    rw [hEq]
    exact hnext_true m
  · intro hn
    obtain ⟨m, rfl⟩ := hnext_surj n hn
    exact ⟨m, (hpos m).symm⟩

private lemma mem_range_unary_iff (x : P) :
    x ∈ Set.range unary ↔ ∀ N : ℕ, ∃ n ≥ N, x n = true := by
  constructor
  · rintro ⟨α, rfl⟩
    exact unary_infinitely_many_true α
  · exact exists_unary_of_infinitely_many_true

/-- Length and finite prefix of the unary encoding of `v : Fin k → ℕ`. -/
private def unaryLen {k : ℕ} (v : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, (v i + 1)

private def unaryWord {k : ℕ} (v : Fin k → ℕ) : Fin (unaryLen v) → Bool :=
  fun j =>
    decide (∃ m : Fin k, j.1 + 1 = ∑ i : Fin k with i.1 ≤ m.1, (v i + 1))

private lemma unaryPos_eq_fin_sum {k : ℕ} (α : ℕ → ℕ) (m : Fin k) :
    unaryPos α (m.1 + 1) = ∑ i : Fin k with i.1 ≤ m.1, (prefixOf α k i + 1) := by
  unfold unaryPos
  let embFin : {x : ℕ // x ∈ Finset.range (m.1 + 1)} ↪ Fin k :=
    ⟨fun x => ⟨x.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)) m.2⟩,
     fun a b h => Subtype.ext (congrArg Fin.val h)⟩
  have hEq : (Finset.univ.filter fun i : Fin k => i.1 ≤ m.1) =
      (Finset.range (m.1 + 1)).attach.map embFin := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      true_and]
    constructor
    · intro hi
      exact ⟨⟨i.1, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩
    · rintro ⟨⟨a, ha⟩, hia⟩
      have hval : a = i.1 := congrArg Fin.val hia
      have hlt := Finset.mem_range.mp ha
      omega
  rw [hEq, Finset.sum_map]
  have hsum : (∑ x ∈ (Finset.range (m.1 + 1)).attach, (prefixOf α k (embFin x) + 1)) =
      ∑ x ∈ (Finset.range (m.1 + 1)).attach, (α x.1 + 1) := by
    refine Finset.sum_congr rfl fun x _ => rfl
  rw [hsum, Finset.sum_attach (Finset.range (m.1 + 1)) (fun i => α i + 1)]

private lemma unaryLen_eq_unaryPos {k : ℕ} (α : ℕ → ℕ) :
    unaryLen (prefixOf α k) = unaryPos α k := by
  unfold unaryLen unaryPos prefixOf
  exact Fin.sum_univ_eq_sum_range (fun i => α i + 1) k

private lemma unary_matches_word_iff {k : ℕ} (α : ℕ → ℕ) (v : Fin k → ℕ) :
    (∀ j : Fin (unaryLen v), unary α j.1 = unaryWord v j) ↔ prefixOf α k = v := by
  have hfin_pos : ∀ (v : Fin k → ℕ) (m : Fin k),
      (∑ i : Fin k with i.1 ≤ m.1, (v i + 1)) ≤ unaryLen v := fun v m =>
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hfin_pos_gt0 : ∀ (v : Fin k → ℕ) (m : Fin k),
      0 < ∑ i : Fin k with i.1 ≤ m.1, (v i + 1) := fun v m => by
    have hm : m ∈ Finset.univ.filter (fun i : Fin k => i.1 ≤ m.1) := by simp
    have hle : v m + 1 ≤ ∑ i : Fin k with i.1 ≤ m.1, (v i + 1) :=
      Finset.single_le_sum (f := fun i : Fin k => v i + 1) (fun _ _ => Nat.zero_le _) hm
    omega
  constructor
  · intro hmatch
    let s : Fin k → ℕ := fun m => ∑ i : Fin k with i.1 ≤ m.1, (v i + 1)
    have hs_mono : ∀ m₁ m₂ : Fin k, m₁.1 ≤ m₂.1 → s m₁ ≤ s m₂ := fun m₁ m₂ h12 => by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => Nat.zero_le _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hs_lt : ∀ m₁ m₂ : Fin k, m₁.1 < m₂.1 → s m₁ < s m₂ := fun m₁ m₂ h12 => by
      have hsub : (Finset.univ.filter fun i : Fin k => i.1 ≤ m₁.1) ⊆
          (Finset.univ.filter fun i : Fin k => i.1 ≤ m₂.1) := fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hmem : m₂ ∈ Finset.univ.filter (fun i : Fin k => i.1 ≤ m₂.1) := by simp
      have hnot : m₂ ∉ Finset.univ.filter (fun i : Fin k => i.1 ≤ m₁.1) := by simp; omega
      have hsub2 : insert m₂ (Finset.univ.filter fun i : Fin k => i.1 ≤ m₁.1) ⊆
          Finset.univ.filter (fun i : Fin k => i.1 ≤ m₂.1) := by
        intro i hi
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi'
        · exact hmem
        · exact hsub hi'
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2
        (f := fun i : Fin k => v i + 1) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hnot, add_comm] at hle
      change s m₁ + (v m₂ + 1) ≤ s m₂ at hle
      omega
    have hs_in_alpha : ∀ m : Fin k, ∃ r : ℕ, s m = unaryPos α (r + 1) := fun m => by
      have hpos : 0 < s m := hfin_pos_gt0 v m
      have hle : s m ≤ unaryLen v := hfin_pos v m
      let j : Fin (unaryLen v) := ⟨s m - 1, by omega⟩
      have hjval : j.1 + 1 = s m := by show s m - 1 + 1 = s m; omega
      have hw : unaryWord v j = true := by
        simp only [unaryWord, decide_eq_true_eq]
        exact ⟨m, hjval⟩
      have ha : unary α j.1 = true := (hmatch j).trans hw
      obtain ⟨r, hr⟩ := (unary_eq_true_iff α j.1).mp ha
      exact ⟨r, hjval.symm.trans hr⟩
    have halpha_in_s : ∀ r : ℕ, unaryPos α (r + 1) ≤ unaryLen v →
        ∃ m : Fin k, unaryPos α (r + 1) = s m := fun r hr => by
      have hpos : 0 < unaryPos α (r + 1) := by
        have := unaryPos_ge α (r + 1)
        omega
      let j : Fin (unaryLen v) := ⟨unaryPos α (r + 1) - 1, by omega⟩
      have hjval : j.1 + 1 = unaryPos α (r + 1) := by
        show unaryPos α (r + 1) - 1 + 1 = unaryPos α (r + 1); omega
      have ha : unary α j.1 = true := (unary_eq_true_iff α j.1).mpr ⟨r, hjval⟩
      have hw : unaryWord v j = true := (hmatch j).symm.trans ha
      simp only [unaryWord, decide_eq_true_eq] at hw
      obtain ⟨m, hm⟩ := hw
      exact ⟨m, hjval.symm.trans hm⟩
    have hpos_eq_nat : ∀ t : ℕ, (ht : t < k) → unaryPos α (t + 1) = s ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero =>
        intro ht
        obtain ⟨r, hr⟩ := hs_in_alpha ⟨0, ht⟩
        have hle1 : unaryPos α 1 ≤ s ⟨0, ht⟩ := by
          rw [hr]
          exact (unaryPos_strictMono α).monotone (by omega)
        obtain ⟨m', hm'⟩ := halpha_in_s 0 (hle1.trans (hfin_pos v ⟨0, ht⟩))
        have hle2 : s ⟨0, ht⟩ ≤ unaryPos α 1 := by
          rw [hm']
          exact hs_mono ⟨0, ht⟩ m' (Nat.zero_le _)
        exact le_antisymm hle1 hle2
      | succ t ih =>
        intro ht
        have iht := ih (by omega)
        obtain ⟨r, hr⟩ := hs_in_alpha ⟨t + 1, ht⟩
        have hlt_r : unaryPos α (t + 1) < unaryPos α (r + 1) := by
          rw [iht, ← hr]
          exact hs_lt ⟨t, by omega⟩ ⟨t + 1, ht⟩ (Nat.lt_succ_self t)
        have htr : t + 1 ≤ r := by
          have := (unaryPos_strictMono α).lt_iff_lt.mp hlt_r
          omega
        have hle1 : unaryPos α (t + 2) ≤ s ⟨t + 1, ht⟩ := by
          rw [hr]
          exact (unaryPos_strictMono α).monotone (by omega)
        obtain ⟨m', hm'⟩ := halpha_in_s (t + 1) (hle1.trans (hfin_pos v ⟨t + 1, ht⟩))
        have hlt_m : s ⟨t, by omega⟩ < s m' := by
          rw [← iht, ← hm']
          exact unaryPos_strictMono α (Nat.lt_succ_self (t + 1))
        have htm : t + 1 ≤ m'.1 := by
          by_contra hle_m
          have hge : m'.1 ≤ t := by omega
          have := hs_mono m' ⟨t, by omega⟩ hge
          omega
        have hle2 : s ⟨t + 1, ht⟩ ≤ unaryPos α (t + 2) := by
          rw [hm']
          exact hs_mono ⟨t + 1, ht⟩ m' htm
        exact le_antisymm hle1 hle2
    have hpos_eq : ∀ m : Fin k, unaryPos α (m.1 + 1) =
        ∑ i : Fin k with i.1 ≤ m.1, (v i + 1) := fun m => hpos_eq_nat m.1 m.2
    ext m
    have h1 := hpos_eq m
    cases hm : m.1 with
    | zero =>
      have hk0 : 0 < k := by omega
      have hm0 : m = ⟨0, hk0⟩ := Fin.ext hm
      rw [hm0] at h1 ⊢
      have h2 : unaryPos α (0 + 1) = α 0 + 1 := by simp [unaryPos]
      have h3 : (∑ i : Fin k with i.1 ≤ 0, (v i + 1)) = v ⟨0, hk0⟩ + 1 := by
        have hfilt : (Finset.univ.filter fun i : Fin k => i.1 ≤ 0) = {⟨0, hk0⟩} := by
          ext i; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
      simp only [prefixOf] at *
      omega
    | succ r =>
      have hr : r < k := by omega
      have hprev : unaryPos α (r + 1) = ∑ i : Fin k with i.1 ≤ r, (v i + 1) := hpos_eq ⟨r, hr⟩
      have hstep1 : unaryPos α (r + 1 + 1) = unaryPos α (r + 1) + (α (r + 1) + 1) := by
        simp [unaryPos, Finset.sum_range_succ]
      have hstep2 : (∑ i : Fin k with i.1 ≤ r + 1, (v i + 1)) =
          (∑ i : Fin k with i.1 ≤ r, (v i + 1)) + (v m + 1) := by
        have hfilt : (Finset.univ.filter fun i : Fin k => i.1 ≤ r + 1) =
            insert m (Finset.univ.filter fun i : Fin k => i.1 ≤ r) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hm]
          omega
        have hmnot : m ∉ Finset.univ.filter (fun i : Fin k => i.1 ≤ r) := by
          simp [hm]
        rw [hfilt, Finset.sum_insert hmnot, add_comm]
      rw [hm] at h1
      simp only [prefixOf, hm]
      omega
  · rintro rfl j
    rw [Bool.eq_iff_iff, unary_eq_true_iff]
    simp only [unaryWord, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm⟩
      have hlen : unaryLen (prefixOf α k) = unaryPos α k := unaryLen_eq_unaryPos α
      have hj : j.1 + 1 ≤ unaryLen (prefixOf α k) := j.2
      have hlt : unaryPos α (m + 1) ≤ unaryPos α k := by omega
      have hmk : m < k := by
        by_contra hge
        have hlt2 : unaryPos α k < unaryPos α (m + 1) :=
          unaryPos_strictMono α (by omega)
        omega
      refine ⟨⟨m, hmk⟩, ?_⟩
      rw [← unaryPos_eq_fin_sum α ⟨m, hmk⟩]
      exact hm
    · rintro ⟨m, hm⟩
      refine ⟨m.1, ?_⟩
      rw [unaryPos_eq_fin_sum α m]
      exact hm

/-! ### Part 5: Covering `[0, 1] \ γ '' range unary` by fixed closed sets `B n` -/

private lemma range_gamma_nonempty : (Set.range gamma).Nonempty :=
  ⟨gamma (fun _ => false), ⟨fun _ => false, rfl⟩⟩

private lemma isClosed_range_gamma : IsClosed (Set.range gamma) := by
  rw [← Set.image_univ]
  exact isClosed_gamma_image isClosed_univ

private noncomputable def B : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n =>
  if n % 2 = 0 then
    {x | 1 / ((n / 2 : ℕ) + 1 : ℝ) ≤ Metric.infDist x (Set.range gamma)}
  else
    gamma '' {y : P | ∀ j ≥ n / 2, y j = false}

private lemma isClosed_B (n : ℕ) : IsClosed (B n) := by
  unfold B
  split_ifs
  · exact isClosed_le continuous_const (Metric.continuous_infDist_pt (Set.range gamma))
  · refine isClosed_gamma_image ?_
    have hEq : {y : P | ∀ j ≥ n / 2, y j = false} =
        ⋂ j : ℕ, ⋂ (_ : j ≥ n / 2), {y : P | y j = false} := by
      ext y; simp
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const

private lemma mem_iUnion_B_iff (x : Set.Icc (0 : ℝ) 1) :
    (∃ n : ℕ, x ∈ B n) ↔ x ∉ gamma '' Set.range unary := by
  constructor
  · rintro ⟨n, hn⟩ ⟨y, hy, rfl⟩
    unfold B at hn
    by_cases heven : n % 2 = 0
    · rw [if_pos heven] at hn
      have hpos : (0 : ℝ) < Metric.infDist (gamma y) (Set.range gamma) :=
        lt_of_lt_of_le (by positivity) hn
      have hzero : Metric.infDist (gamma y) (Set.range gamma) = 0 :=
        Metric.infDist_zero_of_mem ⟨y, rfl⟩
      linarith
    · rw [if_neg heven] at hn
      obtain ⟨y', hy', hgy⟩ := hn
      have hyEq : y' = y := gamma_injective hgy
      subst hyEq
      obtain ⟨k, hkge, hkt⟩ := (mem_range_unary_iff y').mp hy (n / 2)
      have hkf := hy' k hkge
      rw [hkt] at hkf
      exact Bool.noConfusion hkf
  · intro hx
    by_cases hrg : x ∈ Set.range gamma
    · obtain ⟨y, rfl⟩ := hrg
      have hy : y ∉ Set.range unary := fun h => hx ⟨y, h, rfl⟩
      rw [mem_range_unary_iff] at hy
      push Not at hy
      obtain ⟨N, hN⟩ := hy
      refine ⟨2 * N + 1, ?_⟩
      unfold B
      have hodd : ¬ (2 * N + 1) % 2 = 0 := by omega
      rw [if_neg hodd]
      refine ⟨y, fun j hj => ?_, rfl⟩
      have hdiv : (2 * N + 1) / 2 = N := by omega
      rw [hdiv] at hj
      exact Bool.eq_false_iff.mpr (hN j hj)
    · have hpos : 0 < Metric.infDist x (Set.range gamma) :=
        (isClosed_range_gamma.notMem_iff_infDist_pos range_gamma_nonempty).mp hrg
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨2 * m, ?_⟩
      unfold B
      have hev : (2 * m) % 2 = 0 := by omega
      rw [if_pos hev]
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv]
      exact le_of_lt hm

/-! ### Part 6: Locally constant closed slices `E n e`, `F n e`, and reduction `Φ : P → LSC` -/

private noncomputable def E_slice (n : ℕ) (e : P) : Set (Set.Icc (0 : ℝ) 1) := by
  classical
  exact if h : ∃ c : PrefixCode, code c = n then
    let c := Classical.choose h
    if prefixOf e c.1 = c.2.1 ∧ e n = false then
      gamma '' {x : P | ∀ j : Fin (unaryLen c.2.2), x j.1 = unaryWord c.2.2 j}
    else ∅
  else ∅

private lemma isClosed_E_slice (n : ℕ) (e : P) : IsClosed (E_slice n e) := by
  classical
  unfold E_slice
  by_cases h : ∃ c : PrefixCode, code c = n
  · rw [dif_pos h]
    set c := Classical.choose h
    by_cases hcond : prefixOf e c.1 = c.2.1 ∧ e n = false
    · rw [if_pos hcond]
      refine isClosed_gamma_image ?_
      have hEq : {x : P | ∀ j : Fin (unaryLen c.2.2), x j.1 = unaryWord c.2.2 j} =
          ⋂ j : Fin (unaryLen c.2.2), {x : P | x j.1 = unaryWord c.2.2 j} := by
        ext x; simp
      rw [hEq]
      exact isClosed_iInter fun j => isClosed_eq (continuous_apply j.1) continuous_const
    · rw [if_neg hcond]
      exact isClosed_empty
  · rw [dif_neg h]
    exact isClosed_empty

private lemma E_slice_depends_fin (n : ℕ) :
    ∃ M : ℕ, ∀ e₁ e₂ : P, (∀ i < M, e₁ i = e₂ i) → E_slice n e₁ = E_slice n e₂ := by
  classical
  by_cases h : ∃ c : PrefixCode, code c = n
  · set c := Classical.choose h
    refine ⟨max c.1 (n + 1), fun e₁ e₂ hEq => ?_⟩
    unfold E_slice
    rw [dif_pos h, dif_pos h]
    have hpre : prefixOf e₁ c.1 = prefixOf e₂ c.1 := by
      ext i
      exact hEq i.1 (lt_of_lt_of_le i.2 (le_max_left _ _))
    have hen : e₁ n = e₂ n := hEq n (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _))
    change (if prefixOf e₁ c.1 = c.2.1 ∧ e₁ n = false then _ else ∅) =
      if prefixOf e₂ c.1 = c.2.1 ∧ e₂ n = false then _ else ∅
    rw [hpre, hen]
  · refine ⟨0, fun e₁ e₂ _ => ?_⟩
    unfold E_slice
    rw [dif_neg h, dif_neg h]

private lemma mem_iUnion_E_slice_iff (e : P) (α : ℕ → ℕ) :
    (∃ n : ℕ, gamma (unary α) ∈ E_slice n e) ↔
      ∃ k : ℕ, e (code ⟨k, prefixOf e k, prefixOf α k⟩) = false := by
  classical
  constructor
  · rintro ⟨n, hn⟩
    unfold E_slice at hn
    by_cases h : ∃ c : PrefixCode, code c = n
    · rw [dif_pos h] at hn
      set c := Classical.choose h
      have hc : code c = n := Classical.choose_spec h
      by_cases hcond : prefixOf e c.1 = c.2.1 ∧ e n = false
      · rw [if_pos hcond] at hn
        obtain ⟨x, hx, hgx⟩ := hn
        have hxEq : x = unary α := gamma_injective hgx
        subst hxEq
        have hv : prefixOf α c.1 = c.2.2 := (unary_matches_word_iff α c.2.2).mp hx
        refine ⟨c.1, ?_⟩
        have hcEq : (⟨c.1, prefixOf e c.1, prefixOf α c.1⟩ : PrefixCode) = c :=
          Sigma.ext rfl (heq_of_eq (Prod.ext hcond.1 hv))
        rw [hcEq, hc]
        exact hcond.2
      · rw [if_neg hcond] at hn
        exact False.elim hn
    · rw [dif_neg h] at hn
      exact False.elim hn
  · rintro ⟨k, hk⟩
    let c₀ : PrefixCode := ⟨k, prefixOf e k, prefixOf α k⟩
    refine ⟨code c₀, ?_⟩
    unfold E_slice
    have h : ∃ c : PrefixCode, code c = code c₀ := ⟨c₀, rfl⟩
    rw [dif_pos h]
    have hcEq : Classical.choose h = c₀ := code_injective (Classical.choose_spec h)
    rw [hcEq]
    have hcond : prefixOf e c₀.1 = c₀.2.1 ∧ e (code c₀) = false := ⟨rfl, hk⟩
    rw [if_pos hcond]
    exact ⟨unary α, (unary_matches_word_iff α (prefixOf α k)).mpr rfl, rfl⟩

private noncomputable def F_slice (n : ℕ) (e : P) : Set (Set.Icc (0 : ℝ) 1) :=
  B n ∪ E_slice n e

private lemma isClosed_F_slice (n : ℕ) (e : P) : IsClosed (F_slice n e) :=
  (isClosed_B n).union (isClosed_E_slice n e)

private lemma F_slice_depends_fin (n : ℕ) :
    ∃ M : ℕ, ∀ e₁ e₂ : P, (∀ i < M, e₁ i = e₂ i) → F_slice n e₁ = F_slice n e₂ := by
  obtain ⟨M, hM⟩ := E_slice_depends_fin n
  exact ⟨M, fun e₁ e₂ h => by simp [F_slice, hM e₁ e₂ h]⟩

private noncomputable def phiVal (e : P) (x : Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : x ∈ F_slice n e), (n : ℝ≥0∞)

private lemma phiVal_le_coe_iff (e : P) (x : Set.Icc (0 : ℝ) 1) (y : ℝ≥0) :
    phiVal e x ≤ (y : ℝ≥0∞) ↔ ∃ n : ℕ, (n : ℝ≥0∞) ≤ (y : ℝ≥0∞) ∧ x ∈ F_slice n e := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    let m : ℕ := Nat.floor (y : ℝ) + 1
    have hbound : (m : ℝ≥0∞) ≤ phiVal e x := by
      refine le_iInf fun n => le_iInf fun hnx => ?_
      have hgt : (y : ℝ≥0∞) < (n : ℝ≥0∞) := by
        by_contra hle'
        push Not at hle'
        exact hno n hle' hnx
      have hgtR : (y : ℝ) < (n : ℝ) := by
        have h1 : ((y : ℝ≥0) : ℝ≥0∞) < ((n : ℝ≥0) : ℝ≥0∞) := by simpa using hgt
        exact_mod_cast ENNReal.coe_lt_coe.mp h1
      have hmn : m ≤ n := by
        have hfl : Nat.floor (y : ℝ) < n := (Nat.floor_lt y.2).mpr hgtR
        omega
      exact Nat.cast_le.mpr hmn
    have hmy : (y : ℝ≥0∞) < (m : ℝ≥0∞) := by
      have hltR : (y : ℝ) < (m : ℝ) := by
        simpa [m] using Nat.lt_floor_add_one (y : ℝ)
      have hltNN : y < (m : ℝ≥0) := by exact_mod_cast hltR
      simpa using ENNReal.coe_lt_coe.mpr hltNN
    exact not_lt_of_ge (hbound.trans hle) hmy
  · rintro ⟨n, hny, hnx⟩
    exact (iInf₂_le n hnx).trans hny

private lemma phiVal_ne_top_iff (e : P) (x : Set.Icc (0 : ℝ) 1) :
    phiVal e x ≠ ⊤ ↔ ∃ n : ℕ, x ∈ F_slice n e := by
  constructor
  · intro hne
    have hle : phiVal e x ≤ ((phiVal e x).toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hne]
    obtain ⟨n, _, hnx⟩ := (phiVal_le_coe_iff e x (phiVal e x).toNNReal).mp hle
    exact ⟨n, hnx⟩
  · rintro ⟨n, hnx⟩
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iInf₂_le n hnx)

private lemma lowerSemicontinuous_phiVal (e : P) : LowerSemicontinuous (phiVal e) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  cases y with
  | top =>
    have hEq : {x | phiVal e x ≤ ⊤} = Set.univ := by ext x; simp
    change IsClosed {x | phiVal e x ≤ ⊤}
    rw [hEq]
    exact isClosed_univ
  | coe r =>
    have hEq : {x | phiVal e x ≤ (r : ℝ≥0∞)} =
        ⋃ n ∈ Finset.range (Nat.floor (r : ℝ) + 1), F_slice n e := by
      ext x
      simp only [Set.mem_ofPred_eq, phiVal_le_coe_iff, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨n, hnr, hnx⟩
        have hnrR : (n : ℝ) ≤ (r : ℝ) := by
          have h1 : ((n : ℝ≥0) : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by simpa using hnr
          exact_mod_cast ENNReal.coe_le_coe.mp h1
        have hlt : n < Nat.floor (r : ℝ) + 1 := by
          have := Nat.le_floor hnrR
          omega
        exact ⟨n, hlt, hnx⟩
      · rintro ⟨n, hlt, hnx⟩
        have hle : n ≤ Nat.floor (r : ℝ) := by omega
        have hnrR : (n : ℝ) ≤ (r : ℝ) :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le r.2)
        have hnrNN : (n : ℝ≥0) ≤ r := by exact_mod_cast hnrR
        exact ⟨n, by simpa using ENNReal.coe_le_coe.mpr hnrNN, hnx⟩
    change IsClosed {x | phiVal e x ≤ (r : ℝ≥0∞)}
    rw [hEq]
    exact (Finset.finite_toSet _).isClosed_biUnion fun n _ => isClosed_F_slice n e

private noncomputable def Phi (e : P) : LSC :=
  ⟨phiVal e, lowerSemicontinuous_phiVal e⟩

private lemma continuous_Phi : @Continuous P LSC _ epiTopology Phi := by
  unfold epiTopology
  rw [continuous_generateFrom_iff]
  rintro s (⟨U, _, rfl⟩ | ⟨K, hK, rfl⟩)
  · rw [isOpen_iff_forall_mem_open]
    intro e ⟨z, hzEpi, hzU⟩
    obtain ⟨n, hny, hnx⟩ := (phiVal_le_coe_iff e z.1 z.2).mp hzEpi
    obtain ⟨M, hM⟩ := F_slice_depends_fin n
    refine ⟨Cyl M (prefixOf e M), ?_, isOpen_cyl M _, rfl⟩
    intro e' he'
    refine ⟨z, ?_, hzU⟩
    refine (phiVal_le_coe_iff e' z.1 z.2).mpr ⟨n, hny, ?_⟩
    rw [← hM e e' fun i hi => (congrFun he' ⟨i, hi⟩).symm]
    exact hnx
  · rw [isOpen_iff_forall_mem_open]
    intro e hdisj
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    obtain ⟨Bnd, hBnd⟩ := hK2.isBounded.subset_closedBall (0 : ℝ≥0)
    let N : ℕ := Nat.floor (Bnd : ℝ) + 1
    have hKN : ∀ z ∈ K, (z.2 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      intro z hz
      have hmem : z.2 ∈ Metric.closedBall (0 : ℝ≥0) Bnd := hBnd ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, NNReal.dist_eq, NNReal.coe_zero, sub_zero] at hmem
      have habs : (z.2 : ℝ) ≤ |(z.2 : ℝ)| := le_abs_self _
      have hleR : (z.2 : ℝ) ≤ (N : ℝ) := by
        have hNR : (N : ℝ) = (Nat.floor (Bnd : ℝ) : ℝ) + 1 := by simp [N]
        have := Nat.lt_floor_add_one (Bnd : ℝ)
        linarith
      have hleNN : z.2 ≤ (N : ℝ≥0) := by exact_mod_cast hleR
      simpa using ENNReal.coe_le_coe.mpr hleNN
    choose Mf hMf using F_slice_depends_fin
    let M : ℕ := (Finset.range (N + 1)).sup Mf
    refine ⟨Cyl M (prefixOf e M), ?_, isOpen_cyl M _, rfl⟩
    intro e' he'
    change Disjoint (epi (Phi e)) K at hdisj
    change Disjoint (epi (Phi e')) K
    rw [Set.disjoint_left] at hdisj ⊢
    intro z hzEpi hzK
    obtain ⟨n, hnz, hnx⟩ := (phiVal_le_coe_iff e' z.1 z.2).mp hzEpi
    have hnN : n ≤ N := by
      have h1 : (n : ℝ≥0∞) ≤ (N : ℝ≥0∞) := hnz.trans (hKN z hzK)
      exact Nat.cast_le.mp h1
    have hMn : Mf n ≤ M :=
      Finset.le_sup (f := Mf) (Finset.mem_range.mpr (by omega))
    have hEqF : F_slice n e = F_slice n e' :=
      hMf n e e' fun i hi => (congrFun he' ⟨i, lt_of_lt_of_le hi hMn⟩).symm
    have hzEpi_e : z ∈ epi (Phi e) :=
      (phiVal_le_coe_iff e z.1 z.2).mpr ⟨n, hnz, hEqF.symm ▸ hnx⟩
    exact hdisj hzEpi_e hzK

private lemma preimage_Phi : Phi ⁻¹' {f : LSC | ∀ x, f.1 x ≠ ⊤} = D := by
  ext e
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Phi, phiVal_ne_top_iff, D]
  constructor
  · intro h α
    obtain ⟨n, hn⟩ := h (gamma (unary α))
    rcases hn with hB | hE
    · exfalso
      exact (mem_iUnion_B_iff (gamma (unary α))).mp ⟨n, hB⟩ ⟨unary α, ⟨α, rfl⟩, rfl⟩
    · exact (mem_iUnion_E_slice_iff e α).mp ⟨n, hE⟩
  · intro he x
    by_cases hx : x ∈ gamma '' Set.range unary
    · rcases hx with ⟨_, ⟨α, rfl⟩, rfl⟩
      obtain ⟨n, hn⟩ := (mem_iUnion_E_slice_iff e α).mpr (he α)
      exact ⟨n, Or.inr hn⟩
    · obtain ⟨n, hn⟩ := (mem_iUnion_B_iff x).mpr hx
      exact ⟨n, Or.inl hn⟩

private lemma measurable_of_continuous_borel {X Y : Type*}
    [tX : TopologicalSpace X] (tY : TopologicalSpace Y) {f : X → Y}
    (hf : @Continuous X Y tX tY f) :
    @Measurable X Y (@borel X tX) (@borel Y tY) f := by
  intro s hs
  induction hs with
  | basic U hU =>
    exact MeasurableSpace.GenerateMeasurable.basic _ (hf.isOpen_preimage U hU)
  | empty =>
    exact MeasurableSpace.GenerateMeasurable.empty
  | compl A _ ih =>
    exact MeasurableSpace.GenerateMeasurable.compl _ ih
  | iUnion g _ ih =>
    rw [Set.preimage_iUnion]
    exact MeasurableSpace.GenerateMeasurable.iUnion _ ih

end OMA.P_mo_104582

theorem OMA.solution : type_of% @OMA.S_mo_104582.main := by
  intro hMeas
  have hMeasPhi := OMA.P_mo_104582.measurable_of_continuous_borel
    OMA.S_mo_104582.epiTopology OMA.P_mo_104582.continuous_Phi
  have hBorelD : @MeasurableSet OMA.P_mo_104582.P (@borel OMA.P_mo_104582.P _)
      OMA.P_mo_104582.D := by
    rw [← OMA.P_mo_104582.preimage_Phi]
    exact hMeasPhi hMeas
  exact OMA.P_mo_104582.not_borel_D hBorelD
