import OMAReductions.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1

-- Step Erdos1166.erdos_1166.variants.erdos_taylor.R1.H3: hypothesis H3 of reduction Erdos1166.erdos_1166.variants.erdos_taylor.R1
-- Credit: @koolkao
--
-- Proof: the independent-blocks argument of Erdős and Taylor (1960, p. 162), made elementary
-- (see also Révész, Random Walk in Random and Non-Random Environments, ch. 22). It uses only the
-- fixed-time Markov property and block independence (OMA.H1Proof, shared with the proof of H1).
-- (1) Exact return probabilities: u_{2j} >= (C(2j, j) / 4^j)^2 >= 1/(pi (j + 1)) (Wallis, W_le),
--     so G_{2M} = sum_{t <= 2M} u_t >= log(M + 1)/pi.
-- (2) Last exit is a disjoint decomposition, so q_n G_n <= 1, where q_n = P(no return in 1..n).
-- (3) Lower q39: P(L_{k s}(0) >= k + 1) >= (1 - q_s)^k.
-- (4) Master estimate: N disjoint blocks of k s steps are independent and the block start is a
--     visited site, so P(T_n < k + 1) <= (1 - (1 - q_s)^k)^N whenever N k s <= n.
-- (5) With n_j = 4^(b j), N = 2^(b j), s = 2^((b - 1) j + 1), k = ceil(kappa1 (log n_j)^2),
--     kappa1 = 1/(4 pi) - eps/2 and b large in terms of eps, the failure probability is at most
--     2^(-j/2) for large j. Borel-Cantelli and monotone interpolation between n_j and n_{j+1}
--     finish the proof.
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Erdos1165 Erdos1166

namespace OMA.H1Proof

/-- Partial sums of a step sequence. -/
def q3 (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ range t, y i

/-- Number of q4 to the origin at times `0, …, n`. -/
def q4 (y : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun t ↦ q3 y t = 0).card

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def q1 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

/-- `A` depends only on the first `m` coordinates. -/
def q50 (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma q34 (y : ℕ → ℤ × ℤ) (t s : ℕ) : q3 y (t + s) = q3 y t + q3 (sh t y) s :=
  sum_range_add _ _ _

lemma q11 {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    q3 y t = q3 y' t :=
  sum_congr rfl fun i hi ↦ h i (by rw [mem_range] at hi; omega)

lemma q36 {y y' : ℕ → ℤ × ℤ} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    q4 y n = q4 y' n := by
  unfold q4
  congr 1
  refine filter_congr fun m hm ↦ ?_
  rw [mem_range] at hm
  rw [q11 h (by omega)]

/-- extension by zero of a finite window -/
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma q29 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma q42 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : q50 m A)
    (j : ℕ) : {ω | sh j (q1 X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, q1]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, q1]

lemma q14 {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma q8 {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : q50 m A) (j : ℕ) :
    MeasurableSet {ω | sh j (q1 X ω) ∈ A} := by
  rw [q42 X hA j]
  exact q14 hX m j (Set.to_countable _).measurableSet

lemma q37 (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma q13 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | q1 X ω ∈ A} = {ω | sh 0 (q1 X ω) ∈ A} := by
  simp only [q37]

/-- fixed-time Markov property: shifting does not change probabilities -/
lemma q52 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : q50 m A) (j : ℕ) :
    ℙ {ω | sh j (q1 X ω) ∈ A} = ℙ {ω | q1 X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [q13, q42 X hA, q42 X hA, ← Measure.map_apply (q14 hX m j) hT,
    ← Measure.map_apply (q14 hX m 0) hT, q29 hX, q29 hX]

end OMA.H1Proof

namespace OMA.H1Proof

lemma q86 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : q50 t A) :
    {ω | q1 X ω ∈ A} = (fun ω (i : range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, q1]
  · exact hA _ _ fun i hi ↦ by simp [hi, q1]

lemma q85 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : q50 s B) :
    {ω | sh t (q1 X ω) ∈ B} = (fun ω (i : Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (q1 X ω) i =
      (fun i ↦ if h : t + i ∈ Ico t (t + s) then
        (fun (i : Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Ico t (t + s) := mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, q1]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

/-- independence of disjoint blocks, combined with the Markov property -/
lemma q5 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : q50 t A) (hB : q50 s B) :
    ℙ {ω | q1 X ω ∈ A ∧ sh t (q1 X ω) ∈ B} =
      ℙ {ω | q1 X ω ∈ A} * ℙ {ω | q1 X ω ∈ B} := by
  have hdisj : Disjoint (range t) (Ico t (t + s)) := by
    rw [disjoint_left]
    intro a ha hb
    rw [mem_range] at ha
    rw [mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (range t) (Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | q1 X ω ∈ A ∧ sh t (q1 X ω) ∈ B} =
      {ω | q1 X ω ∈ A} ∩ {ω | sh t (q1 X ω) ∈ B} := rfl
  rw [hset, ← q52 hX hB t, q86 X hA, q85 X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

end OMA.H1Proof

namespace OMA.H1Proof

/-- number of `±1` paths of length `t` ending at `u` -/
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma q71 : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [q71 t (u - 1) (by push_cast at h; omega), q71 t (u + 1) (by push_cast at h; omega)]

lemma q70 : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [q70 t (u - 1) (by push_cast at h; omega), q70 t (u + 1) (by push_cast at h; omega)]

lemma q24 : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [q71 t _ (by push_cast; omega)]
    have := q24 t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := q24 t i
    have h2 := q24 t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma q72 (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := q24 (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

lemma q81 (j : ℕ) : c (2 * j + 1) 0 = 0 := q70 _ _ (by push_cast; omega)

/-- the 2D count factorizes after the 45 degree rotation -/
lemma q69 (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

end OMA.H1Proof

namespace OMA.H1Proof

def q61 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma q60 : steps = (q61 : Set (ℤ × ℤ)) := by
  simp [steps, q61]

lemma q33 {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, q60,
    Measure.count_apply_finset]
  rfl

lemma q40 {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [q33 hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma q31 {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [q33 hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma q23 (t : ℕ) (z : ℤ × ℤ) : q50 t {y | q3 y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [← q11 h le_rfl, hy]

lemma q48 (e : ℤ × ℤ) : q50 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma q18 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | q1 X ω ∈ {y | q3 y t = x - e} ∧ sh t (q1 X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | q3 (q1 X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [q5 hX (q23 t (x - e)) (q48 e)]
  congr 1
  exact q40 hX 0 he

lemma q45 (y : ℕ → ℤ × ℤ) (t : ℕ) : q3 y (t + 1) = q3 y t + y t :=
  sum_range_succ _ _

/-- the return probability bound, in counting form -/
lemma q6 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | q3 (q1 X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | q3 (q1 X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [q3, range_zero, sum_empty, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | q1 X ω ∈ {y | q3 y t = x - e} ∧ sh t (q1 X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | q3 (q1 X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_setOf_eq, q45] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : q3 (q1 X ω) t = x - X t ω := by rw [← hω]; simp [q1]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [q18 hX t x e he, pow_succ]
      calc ℙ {ω | q3 (q1 X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | q3 (q1 X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [q31 hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | q3 (q1 X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact q6 hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact q6 hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact q6 hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact q6 hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [q69]; push_cast; ring

end OMA.H1Proof

namespace OMA.H1Proof

lemma q67 (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

/-- return probability, as a real number -/
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | q3 (q1 X ω) t = 0}).toReal

lemma q22 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) :
    u X t * 4 ^ t ≤ (c t 0 : ℝ) ^ 2 := by
  have h := q6 hX t 0 0
  simp only [add_zero, sub_zero] at h
  change ℙ {ω | q3 (q1 X ω) t = 0} * 4 ^ t ≤ _ at h
  have h' : (ℙ {ω | q3 (q1 X ω) t = 0} * 4 ^ t).toReal ≤ ((c t 0 * c t 0 : ℕ) : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  unfold u
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4] at h'
  calc (ℙ {ω | q3 (q1 X ω) t = 0}).toReal * 4 ^ t ≤ ((c t 0 * c t 0 : ℕ) : ℝ) := h'
    _ = (c t 0 : ℝ) ^ 2 := by push_cast; ring

lemma q20 {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

lemma q58 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : u X t ≤ 1 := by
  unfold u
  have : ℙ {ω | q3 (q1 X ω) t = 0} ≤ 1 := prob_le_one
  calc (ℙ {ω | q3 (q1 X ω) t = 0}).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) this
    _ = 1 := by simp

lemma q77 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) : u X (2 * j + 1) = 0 := by
  have h := q22 hX (2 * j + 1)
  rw [q81] at h
  have h0 := q20 X (2 * j + 1)
  have hp : (0 : ℝ) < 4 ^ (2 * j + 1) := by positivity
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  nlinarith

lemma q59 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) (hj : 1 ≤ j) :
    u X (2 * j) ≤ 1 / (Real.pi * j) := by
  have h := q22 hX (2 * j)
  rw [q72, pow_mul] at h
  norm_num at h
  refine le_trans ?_ (q67 j hj)
  rw [le_div_iff₀ (by positivity)]
  exact h

lemma q82 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (ht : 1 ≤ t) :
    u X t ≤ 2 / (Real.pi * t) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hj : 1 ≤ j := by omega
    refine (q59 hX j hj).trans (le_of_eq ?_)
    have : (j : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · rw [q77 hX]
    positivity

lemma q80 {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    u X (2 * j + 1) + u X (2 * j + 2) ≤ 1 / (Real.pi * ((j : ℝ) + 1)) := by
  rw [q77 hX, zero_add, show 2 * j + 2 = 2 * (j + 1) by ring]
  have := q59 hX (j + 1) (by omega)
  push_cast at this
  exact this

end OMA.H1Proof

namespace OMA.H1Proof

def q2 (m : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ s, 1 ≤ s → s ≤ m → q3 y s ≠ 0}

def FR (t : ℕ) : Set (ℕ → ℤ × ℤ) := {y | q3 y t = 0 ∧ ∀ s, 1 ≤ s → s < t → q3 y s ≠ 0}

def q16 (n k : ℕ) : Set (ℕ → ℤ × ℤ) := {y | k ≤ q4 y n}

lemma q12 (m : ℕ) : q50 m (q2 m) := fun y y' h hy s h1 h2 ↦ by
  rw [← q11 h h2]; exact hy s h1 h2

lemma q30 (t : ℕ) : q50 t (FR t) := fun y y' h hy ↦
  ⟨by rw [← q11 h le_rfl]; exact hy.1,
   fun s h1 h2 ↦ by rw [← q11 h h2.le]; exact hy.2 s h1 h2⟩

lemma q15 (n k : ℕ) : q50 n (q16 n k) := fun y y' h hy ↦ by
  simp only [q16, Set.mem_setOf_eq] at hy ⊢
  rw [← q36 h]; exact hy

lemma q43 (y : ℕ → ℤ × ℤ) {m n : ℕ} (h : m ≤ n) : q4 y m ≤ q4 y n :=
  card_le_card (filter_subset_filter _ (range_mono (by omega)))

lemma q10 (y : ℕ → ℤ × ℤ) : q3 y 0 = 0 := by simp [q3]

lemma q27 (y : ℕ → ℤ × ℤ) {t : ℕ} (ht : q3 y t = 0) (s : ℕ) :
    q3 (sh t y) s = q3 y (t + s) := by
  rw [q34, ht, zero_add]

lemma q26 (n k : ℕ) (hk : 1 ≤ k) :
    q16 n (k + 1) ⊆ {y | ∃ t ∈ Icc 1 n, y ∈ FR t ∧ sh t y ∈ q16 (n - t) k} := by
  intro y hy
  simp only [q16, Set.mem_setOf_eq, q4] at hy
  set V := (range (n + 1)).filter fun t ↦ q3 y t = 0 with hV
  have h0 : 0 ∈ V := mem_filter.mpr ⟨by simp, q10 y⟩
  have hcard : k ≤ (V.erase 0).card := by rw [card_erase_of_mem h0]; omega
  have hne : (V.erase 0).Nonempty := card_pos.mp (by omega)
  set t := (V.erase 0).min' hne with ht
  have htm : t ∈ V.erase 0 := min'_mem _ hne
  have htm' := mem_erase.mp htm
  have htV := mem_filter.mp htm'.2
  have htn : t < n + 1 := mem_range.mp htV.1
  refine ⟨t, mem_Icc.mpr ⟨by omega, by omega⟩, ⟨htV.2, fun s h1 h2 hs ↦ ?_⟩, ?_⟩
  · have hsV : s ∈ V.erase 0 :=
      mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩⟩
    have := min'_le (V.erase 0) s hsV
    omega
  · simp only [q16, Set.mem_setOf_eq, q4]
    refine hcard.trans (card_le_card_of_injOn (fun a ↦ a - t) ?_ ?_)
    · intro a ha
      have ha' := mem_erase.mp ha
      have haV := mem_filter.mp ha'.2
      have hta : t ≤ a := min'_le (V.erase 0) a ha
      have han : a < n + 1 := mem_range.mp haV.1
      refine mem_filter.mpr ⟨mem_range.mpr (show a - t < n - t + 1 by omega), ?_⟩
      rw [q27 y htV.2, show t + (a - t) = a by omega]
      exact haV.2
    · intro a ha b hb hab
      have hta : t ≤ a := min'_le (V.erase 0) a ha
      have htb : t ≤ b := min'_le (V.erase 0) b hb
      have hab' : a - t = b - t := hab
      omega

lemma q25 (n : ℕ) :
    Set.univ ⊆ {y | ∃ t ∈ range (n + 1), y ∈ {y | q3 y t = 0} ∧ sh t y ∈ q2 (n - t)} := by
  intro y _
  set V := (range (n + 1)).filter fun t ↦ q3 y t = 0 with hV
  have h0 : 0 ∈ V := mem_filter.mpr ⟨by simp, q10 y⟩
  have hne : V.Nonempty := ⟨0, h0⟩
  set t := V.max' hne with ht
  have htV := mem_filter.mp (max'_mem V hne)
  refine ⟨t, htV.1, htV.2, fun s h1 h2 hs ↦ ?_⟩
  rw [q27 y htV.2] at hs
  have htn : t < n + 1 := mem_range.mp htV.1
  have hsV : t + s ∈ V := mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩
  have := le_max' V (t + s) hsV
  omega

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma q38 (hX : IsSimpleRandomWalkSteps X) (n k : ℕ) (hk : 1 ≤ k) :
    ℙ {ω | q1 X ω ∈ q16 n (k + 1)} ≤
      ℙ {ω | q1 X ω ∈ q2 n}ᶜ * ℙ {ω | q1 X ω ∈ q16 n k} := by
  have hU : {ω | q1 X ω ∈ q2 n}ᶜ = ⋃ t ∈ Icc 1 n, {ω | q1 X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, q2, Set.mem_iUnion, FR,
      mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ q3 (q1 X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Icc 1 n)) fun t ↦ {ω | q1 X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (mem_Icc.mp hb).1 h h2.1
  have hmeasFR : ∀ t, MeasurableSet {ω | q1 X ω ∈ FR t} := fun t ↦ by
    rw [q13]; exact q8 hX (q30 t) 0
  have hsum : ℙ {ω | q1 X ω ∈ q2 n}ᶜ = ∑ t ∈ Icc 1 n, ℙ {ω | q1 X ω ∈ FR t} := by
    rw [hU, measure_biUnion_finset hdisj fun t _ ↦ hmeasFR t]
  calc ℙ {ω | q1 X ω ∈ q16 n (k + 1)}
      ≤ ℙ (⋃ t ∈ Icc 1 n, {ω | q1 X ω ∈ FR t ∧ sh t (q1 X ω) ∈ q16 (n - t) k}) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨t, ht, h⟩ := q26 n k hk hω
        exact Set.mem_iUnion₂.mpr ⟨t, ht, h⟩
    _ ≤ ∑ t ∈ Icc 1 n, ℙ {ω | q1 X ω ∈ FR t ∧ sh t (q1 X ω) ∈ q16 (n - t) k} :=
        measure_biUnion_finset_le _ _
    _ = ∑ t ∈ Icc 1 n, ℙ {ω | q1 X ω ∈ FR t} * ℙ {ω | q1 X ω ∈ q16 (n - t) k} :=
        sum_congr rfl fun t _ ↦ q5 hX (q30 t) (q15 (n - t) k)
    _ ≤ ∑ t ∈ Icc 1 n, ℙ {ω | q1 X ω ∈ FR t} * ℙ {ω | q1 X ω ∈ q16 n k} := by
        gcongr with t ht
        intro ω hω
        simp only [Set.mem_setOf_eq, q16] at hω ⊢
        exact hω.trans (q43 _ (Nat.sub_le n t))
    _ = ℙ {ω | q1 X ω ∈ q2 n}ᶜ * ℙ {ω | q1 X ω ∈ q16 n k} := by
        rw [hsum, sum_mul]

lemma q39 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∀ k : ℕ, ℙ {ω | q1 X ω ∈ q16 n (k + 1)} ≤ ℙ {ω | q1 X ω ∈ q2 n}ᶜ ^ k
  | 0 => by rw [pow_zero]; exact prob_le_one
  | k + 1 => by
    rw [pow_succ']
    refine (q38 hX n (k + 1) (by omega)).trans ?_
    gcongr
    exact q39 hX n k

lemma q64 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    1 ≤ ∑ t ∈ range (n + 1),
      ℙ {ω | q3 (q1 X ω) t = 0} * ℙ {ω | q1 X ω ∈ q2 (n - t)} := by
  calc (1 : ℝ≥0∞) = ℙ (Set.univ : Set Ω) := measure_univ.symm
    _ ≤ ℙ (⋃ t ∈ range (n + 1),
          {ω | q1 X ω ∈ {y | q3 y t = 0} ∧ sh t (q1 X ω) ∈ q2 (n - t)}) := by
        refine measure_mono fun ω _ ↦ ?_
        obtain ⟨t, ht, h⟩ := q25 n (Set.mem_univ (q1 X ω))
        exact Set.mem_iUnion₂.mpr ⟨t, ht, h⟩
    _ ≤ ∑ t ∈ range (n + 1),
          ℙ {ω | q1 X ω ∈ {y | q3 y t = 0} ∧ sh t (q1 X ω) ∈ q2 (n - t)} :=
        measure_biUnion_finset_le _ _
    _ = _ := sum_congr rfl fun t _ ↦ q5 hX (q23 t 0) (q12 (n - t))

end OMA.H1Proof

namespace OMA.H1Proof

open Real

lemma q32 (u : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ range (2 * M + 1), u t =
      u 0 + ∑ j ∈ range M, (u (2 * j + 1) + u (2 * j + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring_nf

lemma q65 (u : ℕ → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu00 : u 0 ≤ 1)
    (hpair : ∀ j : ℕ, u (2 * j + 1) + u (2 * j + 2) ≤ 1 / (π * ((j : ℝ) + 1))) (n : ℕ) :
    ∑ t ∈ range (n + 1), u t ≤ 1 + (1 + Real.log n) / π := by
  have hsub : ∑ t ∈ range (n + 1), u t ≤ ∑ t ∈ range (2 * n + 1), u t :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun t _ _ ↦ hu0 t
  refine hsub.trans ?_
  rw [q32]
  have hh : ∑ j ∈ range n, (u (2 * j + 1) + u (2 * j + 2)) ≤ (harmonic n : ℝ) / π := by
    calc ∑ j ∈ range n, (u (2 * j + 1) + u (2 * j + 2))
        ≤ ∑ j ∈ range n, 1 / (π * ((j : ℝ) + 1)) := sum_le_sum fun j _ ↦ hpair j
      _ = (harmonic n : ℝ) / π := by
        rw [harmonic, Rat.cast_sum, sum_div]
        refine sum_congr rfl fun j _ ↦ ?_
        push_cast
        rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hlog := harmonic_le_one_add_log n
  have : (harmonic n : ℝ) / π ≤ (1 + Real.log n) / π := by gcongr
  linarith

/-- the two-scale lower bound on the escape probability -/
lemma q74 (u q : ℕ → ℝ) (hu0 : ∀ t, 0 ≤ u t) (hu00 : u 0 ≤ 1)
    (hut : ∀ t : ℕ, 1 ≤ t → u t ≤ 2 / (π * t))
    (hpair : ∀ j : ℕ, u (2 * j + 1) + u (2 * j + 2) ≤ 1 / (π * ((j : ℝ) + 1)))
    (hq0 : ∀ m, 0 ≤ q m) (hq1 : ∀ m, q m ≤ 1) (hqa : Antitone q)
    (hle : ∀ n, 1 ≤ ∑ t ∈ range (n + 1), u t * q (n - t))
    (L : ℕ) (hL : 2 ≤ L) (m : ℕ) (hm : 1 ≤ m) :
    (1 - 2 / (π * ((L : ℝ) - 1))) * π ≤ q m * (π + 1 + Real.log L + Real.log m) := by
  set n := m * L with hn
  have hmn : m ≤ n := by rw [hn]; nlinarith
  have hsplit := sum_range_add_sum_Ico (fun t ↦ u t * q (n - t))
    (show n - m + 1 ≤ n + 1 by omega)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  -- the near part
  have hnear : ∑ t ∈ Ico (n - m + 1) (n + 1), u t * q (n - t) ≤
      2 / (π * ((L : ℝ) - 1)) := by
    have hb : ∀ t ∈ Ico (n - m + 1) (n + 1), u t * q (n - t) ≤ 2 / (π * (m * ((L : ℝ) - 1))) := by
      intro t ht
      have ht' := mem_Ico.mp ht
      have hnat : m * (L - 1) ≤ t := by
        have : m * (L - 1) = n - m := by rw [hn, Nat.mul_sub_one]
        omega
      have hreal : (m : ℝ) * ((L : ℝ) - 1) ≤ t := by
        have := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at this
        exact this
      calc u t * q (n - t) ≤ u t * 1 := by gcongr; exact hu0 t; exact hq1 _
        _ = u t := mul_one _
        _ ≤ 2 / (π * t) := hut t (by
            have : 1 ≤ m * (L - 1) := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
            omega)
        _ ≤ 2 / (π * (m * ((L : ℝ) - 1))) := by gcongr
    refine (sum_le_sum hb).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul,
      show n + 1 - (n - m + 1) = m by omega]
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  -- the far part
  have hfar : ∑ t ∈ range (n - m + 1), u t * q (n - t) ≤
      q m * (1 + (1 + Real.log n) / π) := by
    calc ∑ t ∈ range (n - m + 1), u t * q (n - t)
        ≤ ∑ t ∈ range (n - m + 1), u t * q m := by
          refine sum_le_sum fun t ht ↦ ?_
          have := mem_range.mp ht
          gcongr
          · exact hu0 t
          · exact hqa (by omega)
      _ ≤ ∑ t ∈ range (n + 1), u t * q m :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
            fun t _ _ ↦ mul_nonneg (hu0 t) (hq0 m)
      _ = q m * ∑ t ∈ range (n + 1), u t := by rw [mul_sum]; simp [mul_comm]
      _ ≤ q m * (1 + (1 + Real.log n) / π) := by
          gcongr
          · exact hq0 m
          · exact q65 u hu0 hu00 hpair n
  have h1 := hle n
  rw [← hsplit] at h1
  have hlogn : Real.log n = Real.log m + Real.log L := by
    rw [hn, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [hlogn] at hfar
  have key : 1 - 2 / (π * ((L : ℝ) - 1)) ≤
      q m * (1 + (1 + (Real.log m + Real.log L)) / π) := by linarith
  have e : q m * (1 + (1 + (Real.log m + Real.log L)) / π) * π =
      q m * (π + 1 + Real.log L + Real.log m) := by
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hpi.ne']; ring
  rw [← e]
  exact mul_le_mul_of_nonneg_right key hpi.le

end OMA.H1Proof

namespace OMA.H1Proof

open Real

noncomputable def q {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) : ℝ :=
  (ℙ {ω | q1 X ω ∈ q2 m}).toReal

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q9 (m : ℕ) : 0 ≤ q X m := ENNReal.toReal_nonneg

lemma q21 (m : ℕ) : q X m ≤ 1 := by
  unfold q
  calc (ℙ {ω | q1 X ω ∈ q2 m}).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) prob_le_one
    _ = 1 := by simp

lemma q62 : Antitone (q X) := by
  intro a b hab
  unfold q
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω s h1 h2 ↦ ?_)
  exact hω s h1 (h2.trans hab)

lemma q51 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    1 ≤ ∑ t ∈ range (n + 1), u X t * q X (n - t) := by
  have h := q64 hX n
  have hne : ∑ t ∈ range (n + 1),
      ℙ {ω | q3 (q1 X ω) t = 0} * ℙ {ω | q1 X ω ∈ q2 (n - t)} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun t _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_sum fun t _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul] at h'
  exact h'

lemma q83 (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    ℙ {ω | q1 X ω ∈ q16 n (j + 1)} ≤ ENNReal.ofReal ((1 - q X n) ^ j) := by
  refine (q39 hX n j).trans (le_of_eq ?_)
  have hmeas : MeasurableSet {ω | q1 X ω ∈ q2 n} := by
    rw [q13]; exact q8 hX (q12 n) 0
  rw [prob_compl_eq_one_sub hmeas, ENNReal.ofReal_pow (by linarith [q21 (X := X) n])]
  congr 1
  unfold q
  rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem h1 : OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1.H1 := by
  intro Ω _ _ X hX δ hδ
  have hpi := Real.pi_pos
  set L : ℕ := ⌈4 * (1 + δ) / δ⌉₊ + 2 with hLdef
  have hL : 2 ≤ L := by omega
  set a : ℝ := 2 / (π * ((L : ℝ) - 1)) with ha
  set b : ℝ := π + 1 + Real.log L with hb
  have hLr : 4 * (1 + δ) / δ + 1 ≤ (L : ℝ) - 1 := by
    have h1 : 4 * (1 + δ) / δ ≤ (⌈4 * (1 + δ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (L : ℝ) = (⌈4 * (1 + δ) / δ⌉₊ : ℝ) + 2 := by rw [hLdef]; push_cast; ring
    linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : 0 ≤ 4 * (1 + δ) / δ := by positivity
    linarith
  have hdL : 4 * (1 + δ) ≤ δ * ((L : ℝ) - 1) := by
    have := (div_le_iff₀' hδ).mp (show 4 * (1 + δ) / δ ≤ (L : ℝ) - 1 by linarith)
    linarith
  have haδ : a * (1 + δ) ≤ δ / 2 := by
    rw [ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hb0 : 0 ≤ b := by
    have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    rw [hb]; linarith
  refine ⟨Real.exp ((1 + δ) * b + 1), fun n hn k hk ↦ ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ℓ := Real.log n with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos hn1
  have hk1 : 1 ≤ k := by
    have : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hset : {ω | j + 1 ≤ localTime X n ω 0} = {ω | q1 X ω ∈ q16 n (j + 1)} := rfl
  rw [hset]
  refine (q83 hX n j).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the escape bound
  set Q := q X n with hQ
  have hQ0 : 0 ≤ Q := q9 n
  have hQ1 : Q ≤ 1 := q21 n
  have hqb : (1 - a) * π ≤ Q * (ℓ + b) := by
    have := q74 (u X) (q X) (q20 X) (by rw [show (0:ℕ) = 0 from rfl]; exact q58 X 0)
      (q82 hX) (q80 hX) q9 q21 q62 (q51 hX) L hL n (by omega)
    rw [hQ, hb]; linarith
  have hj : (1 + δ) * ℓ ^ 2 / π - 1 ≤ (j : ℝ) := by push_cast at hk; linarith
  -- (1 - a)(1 + δ) ℓ² ≤ Q (1 + δ) ℓ² / π · (ℓ + b)
  set K := (1 - a) * (1 + δ) with hK
  have hK1 : 1 + δ / 2 ≤ K := by rw [hK]; nlinarith
  have hK2 : K ≤ 1 + δ := by
    have : 0 ≤ a := by rw [ha]; positivity
    rw [hK]; nlinarith
  have hmain : K * (ℓ - b) ≤ Q * (1 + δ) * ℓ ^ 2 / π := by
    have hlb : 0 < ℓ + b := by linarith
    have e1 : K * ℓ ^ 2 ≤ Q * (1 + δ) * ℓ ^ 2 / π * (ℓ + b) := by
      have : (1 - a) * π * ((1 + δ) * ℓ ^ 2) ≤ Q * (ℓ + b) * ((1 + δ) * ℓ ^ 2) := by
        gcongr
      have e0 : Q * (1 + δ) * ℓ ^ 2 / π * π = Q * (1 + δ) * ℓ ^ 2 := div_mul_cancel₀ _ hpi.ne'
      have e : Q * (1 + δ) * ℓ ^ 2 / π * (ℓ + b) * π = Q * (ℓ + b) * ((1 + δ) * ℓ ^ 2) := by
        calc Q * (1 + δ) * ℓ ^ 2 / π * (ℓ + b) * π = (Q * (1 + δ) * ℓ ^ 2 / π * π) * (ℓ + b) := by
              ring
          _ = Q * (ℓ + b) * ((1 + δ) * ℓ ^ 2) := by rw [e0]; ring
      have e2 : K * ℓ ^ 2 * π = (1 - a) * π * ((1 + δ) * ℓ ^ 2) := by rw [hK]; ring
      have : K * ℓ ^ 2 * π ≤ Q * (1 + δ) * ℓ ^ 2 / π * (ℓ + b) * π := by rw [e, e2]; exact this
      exact le_of_mul_le_mul_right this hpi
    have e3 : K * (ℓ - b) * (ℓ + b) ≤ K * ℓ ^ 2 := by
      have hK0 : 0 ≤ K := by linarith
      have e4 : K * (ℓ - b) * (ℓ + b) = K * ℓ ^ 2 - K * b ^ 2 := by ring
      have e5 : 0 ≤ K * b ^ 2 := mul_nonneg hK0 (sq_nonneg b)
      rw [e4]; linarith
    exact le_of_mul_le_mul_right (e3.trans e1) hlb
  have hexp : -(Q * j) ≤ (1 + δ) * b + 1 + ℓ * (-(1 + δ / 2)) := by
    have hQj : Q * ((1 + δ) * ℓ ^ 2 / π - 1) ≤ Q * j := by gcongr
    have : Q * ((1 + δ) * ℓ ^ 2 / π - 1) = Q * (1 + δ) * ℓ ^ 2 / π - Q := by ring
    rw [this] at hQj
    have : (1 + δ / 2) * ℓ - (1 + δ) * b ≤ K * (ℓ - b) := by nlinarith
    linarith
  calc (1 - Q) ^ j ≤ Real.exp (-Q) ^ j :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg Q) j
    _ = Real.exp (-(Q * j)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp ((1 + δ) * b + 1 + ℓ * (-(1 + δ / 2))) := Real.exp_le_exp.mpr hexp
    _ = Real.exp ((1 + δ) * b + 1) * (n : ℝ) ^ (-(1 + δ / 2)) := by
        rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]

end OMA.H1Proof

namespace OMA.H3Proof
open OMA.H1Proof

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q19 (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : q50 t A) (hB : q50 s B) :
    MeasurableSet {ω | q1 X ω ∈ A ∧ sh t (q1 X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | q1 X ω ∈ A} := by rw [q13]; exact q8 hX hA 0
  exact h1.inter (q8 hX hB t)

/-- the return probability lower bound, in counting form -/
lemma q7 (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | q3 (q1 X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | q3 (q1 X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, q10]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | q1 X ω ∈ {y | q3 y t = x - e} ∧ sh t (q1 X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ q19 hX (q23 t _) (q48 e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | q3 (q1 X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, q45]
      have key : ∀ e, ω ∈ E e → q3 (q1 X ω) t + q1 X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_setOf_eq] at h1 h2
        have : q1 X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show q1 X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | q3 (q1 X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [q18 hX t x e he, pow_succ]
      calc ℙ {ω | q3 (q1 X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | q3 (q1 X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [q69]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact q7 hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact q7 hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact q7 hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact q7 hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | q3 (q1 X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma q68 (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma q56 (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := q7 hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | q3 (q1 X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | q3 (q1 X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, q72, pow_mul] at h'
  norm_num at h'
  refine (q68 j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

lemma q66 (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    Real.log (M + 1) / π ≤ ∑ t ∈ range (2 * M + 1), u X t := by
  have hpi := Real.pi_pos
  rw [q32]
  have h0 : 1 ≤ u X 0 := by
    have hu : u X 0 = 1 := by
      unfold u
      have : {ω | q3 (q1 X ω) 0 = 0} = Set.univ := by
        ext ω; simp [q10]
      rw [this, measure_univ]; simp
    rw [hu]
  have hs : ∑ j ∈ range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) ≤
      ∑ j ∈ range M, (u X (2 * j + 1) + u X (2 * j + 2)) := by
    refine sum_le_sum fun j _ ↦ ?_
    have := q56 hX (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
    linarith [q20 X (2 * j + 1)]
  have hH : ∑ j ∈ range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) =
      ((harmonic (M + 1) : ℝ) - 1) / π := by
    rw [harmonic, sum_range_succ', Rat.cast_add, Rat.cast_sum]
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, zero_add, inv_one, add_sub_cancel_right]
    rw [sum_div]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hlog := log_add_one_le_harmonic (M + 1)
  have hcast : Real.log ((M : ℝ) + 1) ≤ Real.log (((M + 1 + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have e : Real.log (M + 1) / π ≤ 1 + ((harmonic (M + 1) : ℝ) - 1) / π := by
    have h1 : Real.log (M + 1) / π ≤ (harmonic (M + 1) : ℝ) / π := by
      gcongr; exact hcast.trans hlog
    have h2 : (harmonic (M + 1) : ℝ) / π = ((harmonic (M + 1) : ℝ) - 1) / π + 1 / π := by ring
    have h3 : 1 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    linarith
  linarith

lemma q46 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∑ t ∈ range (n + 1),
      ℙ {ω | q3 (q1 X ω) t = 0} * ℙ {ω | q1 X ω ∈ q2 (n - t)} ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(range (n + 1))) fun t ↦
      {ω | q1 X ω ∈ {y | q3 y t = 0} ∧ sh t (q1 X ω) ∈ q2 (n - t)} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_setOf_eq] at h1 h3
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · apply h2 (b - a) (by omega) (by omega)
      rw [q27 _ h1, show a + (b - a) = b by omega]; exact h3
    · apply h4 (a - b) (by omega) (by omega)
      rw [q27 _ h3, show b + (a - b) = a by omega]; exact h1
  calc ∑ t ∈ range (n + 1),
        ℙ {ω | q3 (q1 X ω) t = 0} * ℙ {ω | q1 X ω ∈ q2 (n - t)}
      = ∑ t ∈ range (n + 1),
          ℙ {ω | q1 X ω ∈ {y | q3 y t = 0} ∧ sh t (q1 X ω) ∈ q2 (n - t)} :=
        sum_congr rfl fun t _ ↦ (q5 hX (q23 t 0) (q12 (n - t))).symm
    _ = ℙ (⋃ t ∈ range (n + 1),
          {ω | q1 X ω ∈ {y | q3 y t = 0} ∧ sh t (q1 X ω) ∈ q2 (n - t)}) :=
        (measure_biUnion_finset hdisj fun t _ ↦ q19 hX (q23 t 0)
          (q12 (n - t))).symm
    _ ≤ 1 := prob_le_one

lemma q75 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    q X n * ∑ t ∈ range (n + 1), u X t ≤ 1 := by
  have h := q46 hX n
  have hne : ∀ t ∈ range (n + 1), ℙ {ω | q3 (q1 X ω) t = 0} *
      ℙ {ω | q1 X ω ∈ q2 (n - t)} ≠ ⊤ := fun t _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum hne] at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul] at h'
  rw [mul_sum]
  refine le_trans (sum_le_sum fun t ht ↦ ?_) h'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (q62 (Nat.sub_le n t)) (q20 X t)

/-- the upper bound on the escape probability at even times -/
lemma q84 (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    q X (2 * M) * Real.log (M + 1) ≤ π := by
  have hpi := Real.pi_pos
  have h1 := q75 hX (2 * M)
  have h2 := q66 hX M
  have h3 : q X (2 * M) * (Real.log (M + 1) / π) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (q9 _)) h1
  have e : q X (2 * M) * Real.log (M + 1) = q X (2 * M) * (Real.log (M + 1) / π) * π := by
    rw [mul_assoc, div_mul_cancel₀ _ hpi.ne']
  rw [e]
  nlinarith

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real

lemma q35 (y : ℕ → ℤ × ℤ) {t n N : ℕ} (ht : 1 ≤ t) (hp : q3 y t = 0)
    (hN : t + n ≤ N) : q4 (sh t y) n + 1 ≤ q4 y N := by
  unfold q4
  set V := (range (N + 1)).filter fun a ↦ q3 y a = 0
  have h0 : 0 ∈ V := mem_filter.mpr ⟨by simp, q10 y⟩
  have hc := card_erase_of_mem h0
  have hle : ((range (n + 1)).filter fun a ↦ q3 (sh t y) a = 0).card ≤ (V.erase 0).card := by
    refine card_le_card_of_injOn (fun a ↦ t + a) ?_ ?_
    · intro a ha
      have ha' := mem_filter.mp ha
      have han := mem_range.mp ha'.1
      refine mem_erase.mpr ⟨show t + a ≠ 0 by omega, mem_filter.mpr
        ⟨mem_range.mpr (show t + a < N + 1 by omega), ?_⟩⟩
      show q3 y (t + a) = 0
      rw [← q27 y hp]; exact ha'.2
    · intro a _ b _ hab
      have : t + a = t + b := hab
      omega
  have hpos : 0 < V.card := card_pos.mpr ⟨0, h0⟩
  omega

lemma q57 {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : q50 m A) : q50 m Aᶜ :=
  fun y y' h hy hy' ↦ hy (hA y' y (fun i hi ↦ (h i hi).symm) hy')

lemma q78 (a b : ℕ) (y : ℕ → ℤ × ℤ) : sh a (sh b y) = sh (b + a) y :=
  funext fun i ↦ by simp [sh, add_assoc]

/-- no block of length `M` among the first `N` blocks has `v` q4 to its start -/
def q79 (M v N : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ i < N, sh (i * M) y ∉ q16 M v}

lemma q76 (M v N : ℕ) : q50 (N * M) (q79 M v N) := by
  intro y y' h hy i hi hv
  apply hy i hi
  refine q15 M v _ _ (fun j hj ↦ ?_) hv
  simp only [sh]
  have : i * M + j < N * M := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  exact (h _ this).symm

lemma q73 (M v N : ℕ) :
    q79 M v (N + 1) = {y | y ∈ (q16 M v)ᶜ ∧ sh M y ∈ q79 M v N} := by
  ext y
  simp only [q79, Set.mem_setOf_eq, Set.mem_compl_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have := h 0 (by omega)
      rwa [Nat.zero_mul, q37] at this
    rw [q78, show M + i * M = (i + 1) * M by ring]
    exact h (i + 1) (by omega)
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · rw [Nat.zero_mul, q37]; exact h0
    · have := h i (by omega)
      rwa [q78, show M + i * M = (i + 1) * M by ring] at this

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma q44 (hX : IsSimpleRandomWalkSteps X) (M v : ℕ) :
    ∀ N, ℙ {ω | q1 X ω ∈ q79 M v N} = ℙ {ω | q1 X ω ∈ (q16 M v)ᶜ} ^ N
  | 0 => by
    have : {ω | q1 X ω ∈ q79 M v 0} = Set.univ := by
      ext ω; simp [q79]
    rw [this, measure_univ, pow_zero]
  | N + 1 => by
    rw [q73, pow_succ', ← q44 hX M v N]
    exact q5 hX (q57 (q15 M v)) (q76 M v N)

omit [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q55 (n M v N : ℕ) (hNM : N * M ≤ n) :
    {ω | maxLocalTime X n ω < v} ⊆ {ω | q1 X ω ∈ q79 M v N} := by
  intro ω hω i hi hv
  simp only [Set.mem_setOf_eq] at hω
  simp only [q16, Set.mem_setOf_eq] at hv
  have hiM : i * M + M ≤ n := by
    have : (i + 1) * M ≤ N * M := Nat.mul_le_mul_right M hi
    nlinarith
  have h1 : q4 (sh (i * M) (q1 X ω)) M ≤ localTime X n ω (position X (i * M) ω) := by
    unfold q4 localTime
    refine card_le_card_of_injOn (fun a ↦ i * M + a) ?_ ?_
    · intro a ha
      have ha' := mem_filter.mp ha
      have han := mem_range.mp ha'.1
      refine mem_filter.mpr ⟨mem_range.mpr (show i * M + a < n + 1 by omega), ?_⟩
      show q3 (q1 X ω) (i * M + a) = q3 (q1 X ω) (i * M)
      have e := q34 (q1 X ω) (i * M) a
      rw [ha'.2, add_zero] at e
      exact e
    · intro a _ b _ hab
      have : i * M + a = i * M + b := hab
      omega
  have h2 : localTime X n ω (position X (i * M) ω) ≤ maxLocalTime X n ω :=
    le_sup (f := fun k ↦ localTime X n ω (position X k ω))
      (mem_range.mpr (by omega))
  omega

omit [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma q49 (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ℙ {ω | q1 X ω ∈ q2 n}ᶜ = ∑ t ∈ Icc 1 n, ℙ {ω | q1 X ω ∈ FR t} := by
  have hU : {ω | q1 X ω ∈ q2 n}ᶜ = ⋃ t ∈ Icc 1 n, {ω | q1 X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, q2, Set.mem_iUnion, FR,
      mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ q3 (q1 X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Icc 1 n)) fun t ↦ {ω | q1 X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_setOf_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (mem_Icc.mp hb).1 h h2.1
  rw [hU, measure_biUnion_finset hdisj fun t _ ↦ by rw [q13]; exact q8 hX (q30 t) 0]

lemma q17 (hX : IsSimpleRandomWalkSteps X) (s : ℕ) :
    ∀ k, ℙ {ω | q1 X ω ∈ q2 s}ᶜ ^ k ≤ ℙ {ω | q1 X ω ∈ q16 (k * s) (k + 1)}
  | 0 => by
    have : {ω | q1 X ω ∈ q16 (0 * s) (0 + 1)} = Set.univ := by
      ext ω
      simp only [q16, Set.mem_setOf_eq, Set.mem_univ, iff_true, q4]
      exact card_pos.mpr ⟨0, mem_filter.mpr ⟨by simp, q10 _⟩⟩
    rw [this, measure_univ, pow_zero]
  | k + 1 => by
    have hdisj : Set.PairwiseDisjoint (↑(Icc 1 s)) fun t ↦
        {ω | q1 X ω ∈ FR t ∧ sh t (q1 X ω) ∈ q16 (k * s) (k + 1)} := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      simp only [FR, Set.mem_setOf_eq] at h1 h2
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2.2 a (mem_Icc.mp ha).1 h h1.1
      · exact h1.2 b (mem_Icc.mp hb).1 h h2.1
    calc ℙ {ω | q1 X ω ∈ q2 s}ᶜ ^ (k + 1)
        = ℙ {ω | q1 X ω ∈ q2 s}ᶜ * ℙ {ω | q1 X ω ∈ q2 s}ᶜ ^ k := pow_succ' _ _
      _ ≤ ℙ {ω | q1 X ω ∈ q2 s}ᶜ * ℙ {ω | q1 X ω ∈ q16 (k * s) (k + 1)} := by
          gcongr; exact q17 hX s k
      _ = ∑ t ∈ Icc 1 s,
            ℙ {ω | q1 X ω ∈ FR t ∧ sh t (q1 X ω) ∈ q16 (k * s) (k + 1)} := by
          rw [q49 hX, sum_mul]
          exact sum_congr rfl fun t _ ↦
            (q5 hX (q30 t) (q15 (k * s) (k + 1))).symm
      _ = ℙ (⋃ t ∈ Icc 1 s,
            {ω | q1 X ω ∈ FR t ∧ sh t (q1 X ω) ∈ q16 (k * s) (k + 1)}) :=
          (measure_biUnion_finset hdisj fun t _ ↦
            q19 hX (q30 t) (q15 _ _)).symm
      _ ≤ ℙ {ω | q1 X ω ∈ q16 ((k + 1) * s) (k + 1 + 1)} := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨t, ht, h1, h2⟩ := Set.mem_iUnion₂.mp hω
          have ht' := mem_Icc.mp ht
          simp only [q16, Set.mem_setOf_eq] at h2 ⊢
          have := q35 (q1 X ω) ht'.1 h1.1
            (show t + k * s ≤ (k + 1) * s by nlinarith)
          omega

/-- the q63 estimate: independent blocks of `k` excursions of length `s` -/
lemma q63 (hX : IsSimpleRandomWalkSteps X) (n s k N : ℕ) (h : N * (k * s) ≤ n) :
    ℙ {ω | maxLocalTime X n ω < k + 1} ≤
      ENNReal.ofReal ((1 - (1 - q X s) ^ k) ^ N) := by
  refine (measure_mono (q55 n (k * s) (k + 1) N h)).trans ?_
  rw [q44 hX]
  have hmV : MeasurableSet {ω | q1 X ω ∈ q16 (k * s) (k + 1)} := by
    rw [q13]; exact q8 hX (q15 _ _) 0
  have hmN : MeasurableSet {ω | q1 X ω ∈ q2 s} := by
    rw [q13]; exact q8 hX (q12 s) 0
  have e1 : ℙ {ω | q1 X ω ∈ (q16 (k * s) (k + 1))ᶜ} =
      1 - ℙ {ω | q1 X ω ∈ q16 (k * s) (k + 1)} := prob_compl_eq_one_sub hmV
  have e2 : ℙ {ω | q1 X ω ∈ q2 s}ᶜ = ENNReal.ofReal (1 - q X s) := by
    rw [prob_compl_eq_one_sub hmN]
    unfold q
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hq1 := q21 (X := X) s
  have hq0 := q9 (X := X) s
  have hr : (1 - q X s) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [e1, ENNReal.ofReal_pow (by linarith [pow_nonneg (show 0 ≤ 1 - q X s by linarith) k]),
    ENNReal.ofReal_sub _ (pow_nonneg (by linarith) k), ENNReal.ofReal_one]
  gcongr
  rw [ENNReal.ofReal_pow (by linarith), ← e2]
  exact q17 hX s k

end OMA.H3Proof

namespace OMA.H3Proof
open Real

lemma q28 {x : ℝ} (h1 : x < 1) : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [div_add_one hp.ne', show x + (1 - x) = 1 by ring]
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := by
        gcongr
    _ = 1 - x := by rw [one_div, inv_inv]

lemma q54 (b k N : ℕ) (hb : 2 ≤ b) (θ ℓ q : ℝ) (hθ0 : 0 ≤ θ) (hθ : 2 * b ≤ (1 - θ) * b ^ 2)
    (hℓ : b * π + 1 ≤ ℓ) (hk : (k : ℝ) * π ≤ θ * b ^ 2 * ℓ ^ 2 + π) (hq0 : 0 ≤ q)
    (hq : q * ((b - 1) * ℓ) ≤ π) (hN : (N : ℝ) = Real.exp (b * ℓ)) :
    (1 - (1 - q) ^ k) ^ N ≤ Real.exp (-(ℓ / 2)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hℓ0 : 0 < ℓ := by nlinarith
  have hD : 0 < (b - 1) * ℓ := by nlinarith
  set x := π / ((b - 1) * ℓ) with hx
  have hqx : q ≤ x := by rw [hx, le_div_iff₀ hD]; exact hq
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hD]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hD2 : 0 < (b - 1) * ℓ - π := by nlinarith
  -- k x/(1-x) ≤ (b - 1/2) ℓ
  have hkx : (k : ℝ) * (x / (1 - x)) ≤ (b - 1 / 2) * ℓ := by
    have e : x / (1 - x) = π / ((b - 1) * ℓ - π) := by
      rw [hx, one_sub_div hD.ne', div_div_div_cancel_right₀ hD.ne']
    rw [e, mul_div_assoc', div_le_iff₀ hD2]
    have hgap : 1 ≤ ((b : ℝ) - 1 / 2) * (b - 1) - θ * b ^ 2 := by nlinarith
    have hl : (b : ℝ) * π * ℓ + π ≤ ℓ ^ 2 := by nlinarith
    nlinarith
  have hpow : Real.exp (-((b - 1 / 2) * ℓ)) ≤ (1 - q) ^ k := by
    calc Real.exp (-((b - 1 / 2) * ℓ)) ≤ Real.exp (-((k : ℝ) * (x / (1 - x)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(x / (1 - x))) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - x) ^ k := pow_le_pow_left₀ (by positivity) (q28 hx1) k
      _ ≤ (1 - q) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hr1 : (1 - q) ^ k ≤ 1 := by
    rcases le_or_gt q 1 with h | h
    · exact pow_le_one₀ (by linarith) (by linarith)
    · linarith [hqx]
  have hbase : 1 - (1 - q) ^ k ≤ Real.exp (-Real.exp (-((b - 1 / 2) * ℓ))) := by
    have := Real.one_sub_le_exp_neg (Real.exp (-((b - 1 / 2) * ℓ)))
    linarith
  calc (1 - (1 - q) ^ k) ^ N ≤ Real.exp (-Real.exp (-((b - 1 / 2) * ℓ))) ^ N :=
        pow_le_pow_left₀ (by linarith) hbase N
    _ = Real.exp (-(N * Real.exp (-((b - 1 / 2) * ℓ)))) := by rw [← Real.exp_nat_mul]; ring_nf
    _ = Real.exp (-Real.exp (ℓ / 2)) := by
        rw [hN, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(ℓ / 2)) := by
        have := Real.add_one_le_exp (ℓ / 2)
        exact Real.exp_le_exp.mpr (by linarith)

end OMA.H3Proof

namespace OMA.H3Proof
open OMA.H1Proof Real Filter

lemma q53 {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) {n m : ℕ} (h : n ≤ m) :
    maxLocalTime X n ω ≤ maxLocalTime X m ω := by
  have hl : ∀ x, localTime X n ω x ≤ localTime X m ω x := fun x ↦
    card_le_card (filter_subset_filter _ (range_mono (by omega)))
  refine Finset.sup_le fun k hk ↦ (hl _).trans ?_
  exact le_sup (f := fun k ↦ localTime X m ω (position X k ω))
    (mem_range.mpr (by have := mem_range.mp hk; omega))

/-- interpolation from the geometric times `B ^ j` to all times -/
lemma q41 (f : ℕ → ℕ) (hf : Monotone f) (B : ℕ) (hB : 2 ≤ B) {κ κ1 ε : ℝ}
    (hε : 0 < ε) (hκ0 : 0 < κ) (hκ1 : κ1 = κ + ε / 2) (hκ : κ < 1)
    (h : ∀ᶠ j : ℕ in atTop, κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2 ≤ f (B ^ j)) :
    ∀ᶠ n : ℕ in atTop, κ * Real.log n ^ 2 ≤ f n := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  set J2 := max J (⌈6 / ε⌉₊ + 1)
  refine eventually_atTop.mpr ⟨B ^ J2, fun n hn ↦ ?_⟩
  set j := Nat.log B n
  have hjJ : J2 ≤ j := Nat.le_log_of_pow_le (by omega) hn
  have hn0 : n ≠ 0 := by
    have : 0 < B ^ J2 := by positivity
    omega
  have hlow : B ^ j ≤ n := Nat.pow_log_le_self B hn0
  have hup : n < B ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hfj := hJ j (le_trans (le_max_left _ _) hjJ)
  have hfn : (f (B ^ j) : ℝ) ≤ f n := by exact_mod_cast hf hlow
  have hLB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlogj : Real.log ((B ^ j : ℕ) : ℝ) = j * Real.log B := by
    push_cast; rw [Real.log_pow]
  have hlogn : Real.log n ≤ (j + 1) * Real.log B := by
    calc Real.log n ≤ Real.log ((B ^ (j + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hup.le)
      _ = (j + 1) * Real.log B := by push_cast; rw [Real.log_pow]; push_cast; ring
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
  have hj6 : 6 / ε ≤ (j : ℝ) := by
    have h1 : ⌈6 / ε⌉₊ + 1 ≤ j := le_trans (le_max_right _ _) hjJ
    have h2 : (6 / ε) ≤ (⌈6 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈6 / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
    linarith
  have hej : 6 ≤ ε * j := by
    have := (div_le_iff₀ hε).mp hj6
    linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hsq : κ * ((j : ℝ) + 1) ^ 2 ≤ κ1 * (j : ℝ) ^ 2 := by
    have hj1 : (1 : ℝ) ≤ j := by
      have hne : j ≠ 0 := by
        rintro h0
        rw [h0, Nat.cast_zero, mul_zero] at hej
        linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h3j : 3 * (j : ℝ) ≤ ε / 2 * (j : ℝ) ^ 2 := by nlinarith
    have hk2 : κ * (2 * j + 1) ≤ 2 * j + 1 := by nlinarith
    rw [hκ1]; nlinarith
  calc κ * Real.log n ^ 2 ≤ κ * (((j : ℝ) + 1) * Real.log B) ^ 2 := by
        gcongr
    _ = κ * ((j : ℝ) + 1) ^ 2 * Real.log B ^ 2 := by ring
    _ ≤ κ1 * (j : ℝ) ^ 2 * Real.log B ^ 2 := by gcongr
    _ = κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2 := by rw [hlogj]; ring
    _ ≤ f (B ^ j) := hfj
    _ ≤ f n := hfn

theorem h3 : OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1.H3 := by
  intro Ω _ _ X hX ε hε
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set κ := 1 / (4 * π) - ε with hκdef
  rcases le_or_gt κ 0 with hκ | hκ
  · refine ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦ ?_
    have : κ * Real.log n ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg _)
    exact this.trans (Nat.cast_nonneg _)
  set κ1 := κ + ε / 2 with hκ1
  set θ := 4 * π * κ1 with hθ
  have hθe : 1 - θ = 2 * π * ε := by
    rw [hθ, hκ1, hκdef]
    have : 4 * π * (1 / (4 * π)) = 1 := by rw [mul_one_div_cancel (by positivity)]
    linear_combination (-1 : ℝ) * this
  have hθ0 : 0 ≤ θ := by positivity
  set b : ℕ := ⌈2 / (1 - θ)⌉₊ + 2 with hbdef
  have hb2 : 2 ≤ b := by omega
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have h1θ : 0 < 1 - θ := by rw [hθe]; positivity
  have hbθ : 2 * (b : ℝ) ≤ (1 - θ) * b ^ 2 := by
    have h1 : 2 / (1 - θ) ≤ (⌈2 / (1 - θ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (b : ℝ) = (⌈2 / (1 - θ)⌉₊ : ℝ) + 2 := by rw [hbdef]; push_cast; ring
    have h3 : 2 ≤ (1 - θ) * b := by
      have := (div_le_iff₀ h1θ).mp (show 2 / (1 - θ) ≤ (b : ℝ) by linarith)
      linarith
    nlinarith
  set B : ℕ := 2 ^ (2 * b) with hB
  have hB2 : 2 ≤ B := by
    rw [hB]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let k : ℕ → ℕ := fun j ↦ ⌈κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2⌉₊
  let fail : ℕ → Set Ω := fun j ↦ {ω | maxLocalTime X (B ^ j) ω < k j + 1}
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL21 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  -- the eventual conditions
  set C : ℝ := 4 * κ1 * b ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  have ev1 : ∀ᶠ j : ℕ in atTop, (b : ℝ) * π + 1 ≤ j * Real.log 2 := by
    refine eventually_atTop.mpr ⟨⌈(b * π + 1) / Real.log 2⌉₊, fun j hj ↦ ?_⟩
    have := (Nat.ceil_le).mp hj
    rwa [div_le_iff₀ hL2] at this
  have ev2 : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ 2 / 2 ^ j ≤ 1 / (2 * C) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
      (ge_mem_nhds (by positivity))
  have hlogB : ∀ j : ℕ, Real.log ((B ^ j : ℕ) : ℝ) = 2 * b * (j * Real.log 2) := by
    intro j
    rw [hB]; push_cast; rw [← pow_mul, Real.log_pow]; push_cast; ring
  have hkle : ∀ j : ℕ, (k j : ℝ) ≤ κ1 * (2 * b * (j * Real.log 2)) ^ 2 + 1 := by
    intro j
    have h' : (k j : ℝ) < κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (show 0 ≤ κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2 by positivity)
    rw [hlogB j] at h'
    exact h'.le
  have hfail : ∀ᶠ j : ℕ in atTop, ℙ (fail j) ≤
      ENNReal.ofReal (Real.exp (-(Real.log 2 / 2)) ^ j) := by
    filter_upwards [ev1, ev2, eventually_ge_atTop 1] with j h1 h2 hj1
    set ℓ := (j : ℝ) * Real.log 2 with hℓ
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    -- 2 k ≤ 2 ^ j
    have hk2 : 2 * k j ≤ 2 ^ j := by
      have hpos : (0 : ℝ) < 2 ^ j := by positivity
      have h2' : (j : ℝ) ^ 2 * (2 * C) ≤ 2 ^ j := by
        rw [div_le_div_iff₀ hpos (by positivity), one_mul] at h2; linarith
      have hℓj : ℓ ^ 2 ≤ (j : ℝ) ^ 2 := by
        rw [hℓ]; have : (j : ℝ) * Real.log 2 ≤ j := by nlinarith
        exact pow_le_pow_left₀ (by positivity) this 2
      have : (2 * k j : ℝ) ≤ 2 ^ j := by
        have hk := hkle j
        rw [← hℓ] at hk
        have : κ1 * (2 * b * ℓ) ^ 2 + 1 ≤ C * (j : ℝ) ^ 2 := by
          rw [hC]
          have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
          have hκ10 : 0 ≤ κ1 := by positivity
          have e1 : κ1 * (2 * b * ℓ) ^ 2 = 4 * κ1 * b ^ 2 * ℓ ^ 2 := by ring
          have e2 : 4 * κ1 * b ^ 2 * ℓ ^ 2 ≤ 4 * κ1 * b ^ 2 * (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hℓj (by positivity)
          rw [e1]
          linarith
        nlinarith
      exact_mod_cast this
    have hcount : 2 ^ (b * j) * (k j * (2 * 2 ^ ((b - 1) * j))) ≤ B ^ j := by
      have e : B ^ j = 2 ^ (b * j) * (2 ^ ((b - 1) * j) * 2 ^ j) := by
        rw [hB, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have : (b - 1) * j + j = b * j := by
          rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
        rw [this]; ring
      rw [e]
      have : k j * (2 * 2 ^ ((b - 1) * j)) = 2 ^ ((b - 1) * j) * (2 * k j) := by ring
      rw [this]
      gcongr
    refine (q63 hX (B ^ j) (2 * 2 ^ ((b - 1) * j)) (k j) (2 ^ (b * j)) hcount).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hqle := q84 hX (2 ^ ((b - 1) * j))
    have hlogM : (b - 1 : ℝ) * ℓ ≤ Real.log (((2 ^ ((b - 1) * j) : ℕ) : ℝ) + 1) := by
      have : Real.log (((2 ^ ((b - 1) * j) : ℕ) : ℝ)) = (b - 1 : ℝ) * ℓ := by
        push_cast; rw [Real.log_pow, hℓ]; push_cast [Nat.cast_sub (show 1 ≤ b by omega)]; ring
      rw [← this]
      exact Real.log_le_log (by positivity) (by linarith)
    have hq : q X (2 * 2 ^ ((b - 1) * j)) * ((b - 1) * ℓ) ≤ π :=
      le_trans (mul_le_mul_of_nonneg_left hlogM (q9 _)) hqle
    have hkπ : (k j : ℝ) * π ≤ θ * b ^ 2 * ℓ ^ 2 + π := by
      have hk := hkle j
      rw [← hℓ] at hk
      have : (k j : ℝ) * π ≤ (κ1 * (2 * b * ℓ) ^ 2 + 1) * π := by gcongr
      rw [hθ]; nlinarith
    have hN : ((2 ^ (b * j) : ℕ) : ℝ) = Real.exp (b * ℓ) := by
      rw [hℓ, show (b : ℝ) * (j * Real.log 2) = ((b * j : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      push_cast; ring
    have := q54 b (k j) (2 ^ (b * j)) hb2 θ ℓ (q X (2 * 2 ^ ((b - 1) * j))) hθ0 hbθ h1
      hkπ (q9 _) hq hN
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, hℓ]; ring_nf
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hfail
  set r := Real.exp (-(Real.log 2 / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hsum : ∑' j, ℙ (fail (j + J)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j ↦ hJ (j + J) (by omega))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective J)
  have hκlt : κ < 1 := by
    have : 1 / (4 * π) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  refine q41 (fun n ↦ maxLocalTime X n ω) (fun a b hab ↦ q53 X ω hab) B hB2
    hε hκ hκ1 hκlt ?_
  obtain ⟨J', hJ'⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨J' + J, fun j hj ↦ ?_⟩
  have := hJ' (j - J) (by omega)
  rw [show j - J + J = j by omega] at this
  simp only [fail, Set.mem_setOf_eq, not_lt] at this
  calc κ1 * Real.log ((B ^ j : ℕ) : ℝ) ^ 2 ≤ k j := Nat.le_ceil _
    _ ≤ maxLocalTime X (B ^ j) ω := by exact_mod_cast (Nat.le_succ _).trans this

end OMA.H3Proof

theorem OMA.solution : OMA.R_Erdos1166_erdos_1166_variants_erdos_taylor_R1.H3 :=
  OMA.H3Proof.h3
