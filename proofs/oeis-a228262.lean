import OMAStatements.S_oeis_a228262

/-!
# Counting the third differences of six-term arrays

Choose the first representative of each fiber in lexicographic order.
The kernel is the lattice of quadratic sequences. A finite integer-linear
case split proves that 35 moves detect all nonminimal representatives.
Each move excludes one box. Signed inclusion-exclusion combines equal
intersections. Kernel-checked checkpoints give 930 boxes, and grouping
equal side lengths gives 142 contributions to the count.
-/
namespace A228262Proof

def D {n : ℕ} (x : Fin 6 → Fin (n + 1)) : Fin 3 → ℤ :=
  OMA.S_oeis_a228262.thirdDiff (fun i => (x i).val)

def aBox (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 6 → Fin (n+1))).image D).card

def moves : List (Fin 6 → ℤ) :=
  [![1, 1, 1, 1, 1, 1],
   ![2, 0, -1, -1, 0, 2],
   ![1, -1, -2, -2, -1, 1],
   ![3, 1, 0, 0, 1, 3],
   ![0, 1, 1, 0, -2, -5],
   ![2, 1, 0, -1, -2, -3],
   ![3, 2, 1, 0, -1, -2],
   ![5, 2, 0, -1, -1, 0],
   ![0, 2, 3, 3, 2, 0],
   ![1, 0, -1, -2, -3, -4],
   ![1, 0, 0, 1, 3, 6],
   ![1, 2, 2, 1, -1, -4],
   ![4, 1, -1, -2, -2, -1],
   ![4, 3, 2, 1, 0, -1],
   ![6, 3, 1, 0, 0, 1],
   ![2, 3, 3, 2, 0, -3],
   ![3, 0, -2, -3, -3, -2],
   ![0, 1, 2, 3, 4, 5],
   ![0, 3, 4, 3, 0, -5],
   ![1, -2, -3, -2, 1, 6],
   ![3, 0, -1, 0, 3, 8],
   ![5, 0, -3, -4, -3, 0],
   ![5, 4, 3, 2, 1, 0],
   ![6, 1, -2, -3, -2, 1],
   ![8, 3, 0, -1, 0, 3],
   ![2, -1, -3, -4, -4, -3],
   ![3, 4, 4, 3, 1, -2],
   ![1, 1, 0, -2, -5, -9],
   ![9, 5, 2, 0, -1, -1],
   ![1, 4, 5, 4, 1, -4],
   ![4, -1, -4, -5, -4, -1],
   ![0, 0, 1, 3, 6, 10],
   ![10, 6, 3, 1, 0, 0],
   ![0, 1, 0, -3, -8, -15],
   ![15, 8, 3, 0, -1, 0]]

def feasible (n : ℕ) (x : Fin 6 → Fin (n + 1)) (v : Fin 6 → ℤ) : Prop :=
  ∀ i, 0 ≤ ((x i).val : ℤ) - v i ∧ ((x i).val : ℤ) - v i ≤ n

instance (n : ℕ) (x : Fin 6 → Fin (n + 1)) (v : Fin 6 → ℤ) :
    Decidable (feasible n x v) := Fintype.decidableForallFintype

end A228262Proof

namespace A228262Proof

def isQuadratic (q : Fin 6 → ℤ) : Prop :=
  (q 0 + 3 * q 2 = 3 * q 1 + q 3) ∧ (q 1 + 3 * q 3 = 3 * q 2 + q 4) ∧
    (q 2 + 3 * q 4 = 3 * q 3 + q 5)

def startsPositive (q : Fin 6 → ℤ) : Prop :=
  ∃ i, (∀ j, j < i → q j = 0) ∧ 0 < q i

def deltaArray {n : ℕ} (x y : Fin 6 → Fin (n + 1)) (i : Fin 6) : ℤ :=
  ((x i).val : ℤ) - (y i).val

theorem diffCharacterization {n : ℕ} (x y : Fin 6 → Fin (n + 1)) :
    D x = D y ↔ isQuadratic (deltaArray x y) := by
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    change ((x 3).val : ℤ) - 3 * ((x 2).val : ℤ) + 3 * ((x 1).val : ℤ) - ((x 0).val : ℤ) = ((y 3).val : ℤ) - 3 * ((y 2).val : ℤ) + 3 * ((y 1).val : ℤ) - ((y 0).val : ℤ) at e0
    change ((x 4).val : ℤ) - 3 * ((x 3).val : ℤ) + 3 * ((x 2).val : ℤ) - ((x 1).val : ℤ) = ((y 4).val : ℤ) - 3 * ((y 3).val : ℤ) + 3 * ((y 2).val : ℤ) - ((y 1).val : ℤ) at e1
    change ((x 5).val : ℤ) - 3 * ((x 4).val : ℤ) + 3 * ((x 3).val : ℤ) - ((x 2).val : ℤ) = ((y 5).val : ℤ) - 3 * ((y 4).val : ℤ) + 3 * ((y 3).val : ℤ) - ((y 2).val : ℤ) at e2
    dsimp [isQuadratic, deltaArray]
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨e0, e1, e2⟩
    dsimp [deltaArray] at e0 e1 e2
    funext i
    fin_cases i
    · change ((x 3).val : ℤ) - 3 * ((x 2).val : ℤ) + 3 * ((x 1).val : ℤ) - ((x 0).val : ℤ) = ((y 3).val : ℤ) - 3 * ((y 2).val : ℤ) + 3 * ((y 1).val : ℤ) - ((y 0).val : ℤ)
      omega
    · change ((x 4).val : ℤ) - 3 * ((x 3).val : ℤ) + 3 * ((x 2).val : ℤ) - ((x 1).val : ℤ) = ((y 4).val : ℤ) - 3 * ((y 3).val : ℤ) + 3 * ((y 2).val : ℤ) - ((y 1).val : ℤ)
      omega
    · change ((x 5).val : ℤ) - 3 * ((x 4).val : ℤ) + 3 * ((x 3).val : ℤ) - ((x 2).val : ℤ) = ((y 5).val : ℤ) - 3 * ((y 4).val : ℤ) + 3 * ((y 3).val : ℤ) - ((y 2).val : ℤ)
      omega

theorem orderCharacterization {n : ℕ} (x y : Fin 6 → Fin (n + 1)) :
    toLex y < toLex x ↔ startsPositive (deltaArray x y) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have heq : y j = x j := hi j hj
      simp [deltaArray, heq]
    · change (y i).val < (x i).val at hlt
      dsimp [deltaArray]
      omega
  · rintro ⟨i, hi, hlt⟩
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have h := hi j hj
      dsimp [deltaArray] at h
      change y j = x j
      apply Fin.ext
      omega
    · dsimp [deltaArray] at hlt
      change (y i).val < (x i).val
      omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem allMovesCorrect : ∀ v ∈ moves, startsPositive v ∧ isQuadratic v := by
  unfold startsPositive isQuadratic
  decide

theorem smallerFromMove {n : ℕ} (x : Fin 6 → Fin (n + 1))
    (v : Fin 6 → ℤ) (mem : v ∈ moves) (hf : feasible n x v) :
    ∃ y, D x = D y ∧ toLex y < toLex x := by
  let y (i : Fin 6) : Fin (n + 1) :=
    ⟨(((x i).val : ℤ) - v i).toNat, by obtain ⟨hlo, hhi⟩ := hf i; omega⟩
  have hv : deltaArray x y = v := by
    funext i
    change ((x i).val : ℤ) - (((x i).val : ℤ) - v i).toNat = v i
    obtain ⟨hlo, hhi⟩ := hf i
    omega
  obtain ⟨hpos, hquad⟩ := allMovesCorrect v mem
  exact ⟨y, (diffCharacterization x y).2 (hv ▸ hquad), (orderCharacterization x y).2 (hv ▸ hpos)⟩

theorem avoidanceIffLeast
    (cover : ∀ q, isQuadratic q → startsPositive q →
      ∃ v ∈ moves, ∀ i, (0 < v i → v i ≤ q i) ∧ (v i < 0 → q i ≤ v i))
    {n : ℕ} (x : Fin 6 → Fin (n + 1)) :
    (∀ v ∈ moves, ¬ feasible n x v) ↔ ∀ y, D x = D y → ¬ toLex y < toLex x := by
  constructor
  · intro h y hd hlt
    obtain ⟨v, hv, hc⟩ := cover (deltaArray x y) ((diffCharacterization x y).1 hd)
      ((orderCharacterization x y).1 hlt)
    apply h v hv
    intro i
    obtain ⟨hp, hm⟩ := hc i
    dsimp [deltaArray] at hp hm
    have hx := (x i).isLt
    have hy := (y i).isLt
    rcases lt_trichotomy (v i) 0 with hneg | heq | hpos
    · specialize hm hneg
      constructor <;> omega
    · rw [heq]
      constructor <;> omega
    · specialize hp hpos
      constructor <;> omega
  · intro h v mem hf
    obtain ⟨y, hd, hlt⟩ := smallerFromMove x v mem hf
    exact h y hd hlt

theorem canonicalWithMoves
    (cover : ∀ q, isQuadratic q → startsPositive q →
      ∃ v ∈ moves, ∀ i, (0 < v i → v i ≤ q i) ∧ (v i < 0 → q i ≤ v i))
    (n : ℕ) : aBox n = ((Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter
      (fun x => ∀ v ∈ moves, ¬ feasible n x v)).card := by
  classical
  let s := (Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter
      (fun x => ∀ v ∈ moves, ¬ feasible n x v)
  have incl : (Finset.univ : Finset (Fin 6 → Fin (n + 1))).image D = s.image D := by
    ext t
    constructor
    · intro ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      let f := (Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter (fun y => D y = D x)
      have hxf : x ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      obtain ⟨y, hyf, hymin⟩ := f.exists_min_image toLex ⟨x, hxf⟩
      have hyx := (Finset.mem_filter.mp hyf).2
      refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hyx⟩
      apply (avoidanceIffLeast cover y).2
      intro z hyz
      have hzf : z ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm.trans hyx⟩
      exact not_lt.mpr (hymin z hzf)
    · intro ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  rw [aBox, incl]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  obtain hxleast := (avoidanceIffLeast cover x).1 (Finset.mem_filter.mp hx).2
  obtain hyleast := (avoidanceIffLeast cover y).1 (Finset.mem_filter.mp hy).2
  exact toLex.injective (le_antisymm (not_lt.mp (hxleast y hxy)) (not_lt.mp (hyleast x hxy.symm)))

end A228262Proof

namespace A228262Proof

open OMA.S_oeis_a228262

def hasMove (q : Fin 6 → ℤ) : Prop :=
  ∃ v ∈ moves, ∀ i, (0 < v i → v i ≤ q i) ∧ (v i < 0 → q i ≤ v i)

theorem moveFits0 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : 1 ≤ q 1) (h2 : 1 ≤ q 2) (h3 : 1 ≤ q 3) (h4 : 1 ≤ q 4) (h5 : 1 ≤ q 5) : hasMove q := by
  refine ⟨![1, 1, 1, 1, 1, 1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits1 (q : Fin 6 → ℤ) (h0 : 2 ≤ q 0) (h2 : q 2 ≤ -1) (h3 : q 3 ≤ -1) (h5 : 2 ≤ q 5) : hasMove q := by
  refine ⟨![2, 0, -1, -1, 0, 2], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits2 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : q 1 ≤ -1) (h2 : q 2 ≤ -2) (h3 : q 3 ≤ -2) (h4 : q 4 ≤ -1) (h5 : 1 ≤ q 5) : hasMove q := by
  refine ⟨![1, -1, -2, -2, -1, 1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits3 (q : Fin 6 → ℤ) (h0 : 3 ≤ q 0) (h1 : 1 ≤ q 1) (h4 : 1 ≤ q 4) (h5 : 3 ≤ q 5) : hasMove q := by
  refine ⟨![3, 1, 0, 0, 1, 3], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits4 (q : Fin 6 → ℤ) (h1 : 1 ≤ q 1) (h2 : 1 ≤ q 2) (h4 : q 4 ≤ -2) (h5 : q 5 ≤ -5) : hasMove q := by
  refine ⟨![0, 1, 1, 0, -2, -5], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits5 (q : Fin 6 → ℤ) (h0 : 2 ≤ q 0) (h1 : 1 ≤ q 1) (h3 : q 3 ≤ -1) (h4 : q 4 ≤ -2) (h5 : q 5 ≤ -3) : hasMove q := by
  refine ⟨![2, 1, 0, -1, -2, -3], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits6 (q : Fin 6 → ℤ) (h0 : 3 ≤ q 0) (h1 : 2 ≤ q 1) (h2 : 1 ≤ q 2) (h4 : q 4 ≤ -1) (h5 : q 5 ≤ -2) : hasMove q := by
  refine ⟨![3, 2, 1, 0, -1, -2], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits7 (q : Fin 6 → ℤ) (h0 : 5 ≤ q 0) (h1 : 2 ≤ q 1) (h3 : q 3 ≤ -1) (h4 : q 4 ≤ -1) : hasMove q := by
  refine ⟨![5, 2, 0, -1, -1, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits8 (q : Fin 6 → ℤ) (h1 : 2 ≤ q 1) (h2 : 3 ≤ q 2) (h3 : 3 ≤ q 3) (h4 : 2 ≤ q 4) : hasMove q := by
  refine ⟨![0, 2, 3, 3, 2, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits9 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h2 : q 2 ≤ -1) (h3 : q 3 ≤ -2) (h4 : q 4 ≤ -3) (h5 : q 5 ≤ -4) : hasMove q := by
  refine ⟨![1, 0, -1, -2, -3, -4], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits10 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h3 : 1 ≤ q 3) (h4 : 3 ≤ q 4) (h5 : 6 ≤ q 5) : hasMove q := by
  refine ⟨![1, 0, 0, 1, 3, 6], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits11 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : 2 ≤ q 1) (h2 : 2 ≤ q 2) (h3 : 1 ≤ q 3) (h4 : q 4 ≤ -1) (h5 : q 5 ≤ -4) : hasMove q := by
  refine ⟨![1, 2, 2, 1, -1, -4], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits12 (q : Fin 6 → ℤ) (h0 : 4 ≤ q 0) (h1 : 1 ≤ q 1) (h2 : q 2 ≤ -1) (h3 : q 3 ≤ -2) (h4 : q 4 ≤ -2) (h5 : q 5 ≤ -1) : hasMove q := by
  refine ⟨![4, 1, -1, -2, -2, -1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits13 (q : Fin 6 → ℤ) (h0 : 4 ≤ q 0) (h1 : 3 ≤ q 1) (h2 : 2 ≤ q 2) (h3 : 1 ≤ q 3) (h5 : q 5 ≤ -1) : hasMove q := by
  refine ⟨![4, 3, 2, 1, 0, -1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits14 (q : Fin 6 → ℤ) (h0 : 6 ≤ q 0) (h1 : 3 ≤ q 1) (h2 : 1 ≤ q 2) (h5 : 1 ≤ q 5) : hasMove q := by
  refine ⟨![6, 3, 1, 0, 0, 1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits15 (q : Fin 6 → ℤ) (h0 : 2 ≤ q 0) (h1 : 3 ≤ q 1) (h2 : 3 ≤ q 2) (h3 : 2 ≤ q 3) (h5 : q 5 ≤ -3) : hasMove q := by
  refine ⟨![2, 3, 3, 2, 0, -3], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits16 (q : Fin 6 → ℤ) (h0 : 3 ≤ q 0) (h2 : q 2 ≤ -2) (h3 : q 3 ≤ -3) (h4 : q 4 ≤ -3) (h5 : q 5 ≤ -2) : hasMove q := by
  refine ⟨![3, 0, -2, -3, -3, -2], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits17 (q : Fin 6 → ℤ) (h1 : 1 ≤ q 1) (h2 : 2 ≤ q 2) (h3 : 3 ≤ q 3) (h4 : 4 ≤ q 4) (h5 : 5 ≤ q 5) : hasMove q := by
  refine ⟨![0, 1, 2, 3, 4, 5], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits18 (q : Fin 6 → ℤ) (h1 : 3 ≤ q 1) (h2 : 4 ≤ q 2) (h3 : 3 ≤ q 3) (h5 : q 5 ≤ -5) : hasMove q := by
  refine ⟨![0, 3, 4, 3, 0, -5], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits19 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : q 1 ≤ -2) (h2 : q 2 ≤ -3) (h3 : q 3 ≤ -2) (h4 : 1 ≤ q 4) (h5 : 6 ≤ q 5) : hasMove q := by
  refine ⟨![1, -2, -3, -2, 1, 6], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits20 (q : Fin 6 → ℤ) (h0 : 3 ≤ q 0) (h2 : q 2 ≤ -1) (h4 : 3 ≤ q 4) (h5 : 8 ≤ q 5) : hasMove q := by
  refine ⟨![3, 0, -1, 0, 3, 8], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits21 (q : Fin 6 → ℤ) (h0 : 5 ≤ q 0) (h2 : q 2 ≤ -3) (h3 : q 3 ≤ -4) (h4 : q 4 ≤ -3) : hasMove q := by
  refine ⟨![5, 0, -3, -4, -3, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits22 (q : Fin 6 → ℤ) (h0 : 5 ≤ q 0) (h1 : 4 ≤ q 1) (h2 : 3 ≤ q 2) (h3 : 2 ≤ q 3) (h4 : 1 ≤ q 4) : hasMove q := by
  refine ⟨![5, 4, 3, 2, 1, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits23 (q : Fin 6 → ℤ) (h0 : 6 ≤ q 0) (h1 : 1 ≤ q 1) (h2 : q 2 ≤ -2) (h3 : q 3 ≤ -3) (h4 : q 4 ≤ -2) (h5 : 1 ≤ q 5) : hasMove q := by
  refine ⟨![6, 1, -2, -3, -2, 1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits24 (q : Fin 6 → ℤ) (h0 : 8 ≤ q 0) (h1 : 3 ≤ q 1) (h3 : q 3 ≤ -1) (h5 : 3 ≤ q 5) : hasMove q := by
  refine ⟨![8, 3, 0, -1, 0, 3], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits25 (q : Fin 6 → ℤ) (h0 : 2 ≤ q 0) (h1 : q 1 ≤ -1) (h2 : q 2 ≤ -3) (h3 : q 3 ≤ -4) (h4 : q 4 ≤ -4) (h5 : q 5 ≤ -3) : hasMove q := by
  refine ⟨![2, -1, -3, -4, -4, -3], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits26 (q : Fin 6 → ℤ) (h0 : 3 ≤ q 0) (h1 : 4 ≤ q 1) (h2 : 4 ≤ q 2) (h3 : 3 ≤ q 3) (h4 : 1 ≤ q 4) (h5 : q 5 ≤ -2) : hasMove q := by
  refine ⟨![3, 4, 4, 3, 1, -2], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits27 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : 1 ≤ q 1) (h3 : q 3 ≤ -2) (h4 : q 4 ≤ -5) (h5 : q 5 ≤ -9) : hasMove q := by
  refine ⟨![1, 1, 0, -2, -5, -9], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits28 (q : Fin 6 → ℤ) (h0 : 9 ≤ q 0) (h1 : 5 ≤ q 1) (h2 : 2 ≤ q 2) (h4 : q 4 ≤ -1) (h5 : q 5 ≤ -1) : hasMove q := by
  refine ⟨![9, 5, 2, 0, -1, -1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits29 (q : Fin 6 → ℤ) (h0 : 1 ≤ q 0) (h1 : 4 ≤ q 1) (h2 : 5 ≤ q 2) (h3 : 4 ≤ q 3) (h4 : 1 ≤ q 4) (h5 : q 5 ≤ -4) : hasMove q := by
  refine ⟨![1, 4, 5, 4, 1, -4], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits30 (q : Fin 6 → ℤ) (h0 : 4 ≤ q 0) (h1 : q 1 ≤ -1) (h2 : q 2 ≤ -4) (h3 : q 3 ≤ -5) (h4 : q 4 ≤ -4) (h5 : q 5 ≤ -1) : hasMove q := by
  refine ⟨![4, -1, -4, -5, -4, -1], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits31 (q : Fin 6 → ℤ) (h2 : 1 ≤ q 2) (h3 : 3 ≤ q 3) (h4 : 6 ≤ q 4) (h5 : 10 ≤ q 5) : hasMove q := by
  refine ⟨![0, 0, 1, 3, 6, 10], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits32 (q : Fin 6 → ℤ) (h0 : 10 ≤ q 0) (h1 : 6 ≤ q 1) (h2 : 3 ≤ q 2) (h3 : 1 ≤ q 3) : hasMove q := by
  refine ⟨![10, 6, 3, 1, 0, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits33 (q : Fin 6 → ℤ) (h1 : 1 ≤ q 1) (h3 : q 3 ≤ -3) (h4 : q 4 ≤ -8) (h5 : q 5 ≤ -15) : hasMove q := by
  refine ⟨![0, 1, 0, -3, -8, -15], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

theorem moveFits34 (q : Fin 6 → ℤ) (h0 : 15 ≤ q 0) (h1 : 8 ≤ q 1) (h2 : 3 ≤ q 2) (h4 : q 4 ≤ -1) : hasMove q := by
  refine ⟨![15, 8, 3, 0, -1, 0], by decide +kernel, ?_⟩
  intro i
  fin_cases i <;> simp <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem coverRegion0 (q : Fin 6 → ℤ) (e0 : q 0 + 3 * q 2 = 3 * q 1 + q 3) (e1 : q 1 + 3 * q 3 = 3 * q 2 + q 4) (e2 : q 2 + 3 * q 4 = 3 * q 3 + q 5)  (pos : 0 < q 0) : hasMove q := by
  have h0123 : 1 * q 0 + 3 * q 2 = 3 * q 1 + 1 * q 3 := by omega
  have h0124 : 3 * q 0 + 6 * q 2 = 8 * q 1 + 1 * q 4 := by omega
  have h0125 : 6 * q 0 + 10 * q 2 = 15 * q 1 + 1 * q 5 := by omega
  have h0134 : 1 * q 0 + 2 * q 3 = 2 * q 1 + 1 * q 4 := by omega
  have h0135 : 8 * q 0 + 10 * q 3 = 15 * q 1 + 3 * q 5 := by omega
  have h0145 : 3 * q 0 + 5 * q 4 = 5 * q 1 + 3 * q 5 := by omega
  have h0234 : 1 * q 0 + 8 * q 3 = 6 * q 2 + 3 * q 4 := by omega
  have h0235 : 1 * q 0 + 5 * q 3 = 5 * q 2 + 1 * q 5 := by omega
  have h0245 : 3 * q 0 + 15 * q 4 = 10 * q 2 + 8 * q 5 := by omega
  have h0345 : 1 * q 0 + 15 * q 4 = 10 * q 3 + 6 * q 5 := by omega
  have h1234 : 1 * q 1 + 3 * q 3 = 3 * q 2 + 1 * q 4 := by omega
  have h1235 : 3 * q 1 + 6 * q 3 = 8 * q 2 + 1 * q 5 := by omega
  have h1245 : 1 * q 1 + 2 * q 4 = 2 * q 2 + 1 * q 5 := by omega
  have h1345 : 1 * q 1 + 8 * q 4 = 6 * q 3 + 3 * q 5 := by omega
  have h2345 : 1 * q 2 + 3 * q 4 = 3 * q 3 + 1 * q 5 := by omega
  by_cases hx : q 3 < 1
  · by_cases hxl : q 1 < 1
    · by_cases hxll : q 2 < 0
      · by_cases hxlll : q 4 < -2
        · by_cases hxllll : q 3 < -1
          · by_cases hxlllll : q 5 < -3
            · exact moveFits9 q (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hxlllllr : q 0 < 2
              · by_cases hxlllllrl : q 1 < 0
                · by_cases hxlllllrll : q 2 < -1
                  · by_cases hxlllllrlll : q 5 < 1
                    · by_cases cut : 3 * q 1 - 2 * q 2 < 2 <;> omega
                    · exact moveFits2 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  · omega
                · omega
              · by_cases hxlllllrr : q 5 < 2
                · by_cases hxlllllrrl : q 2 < -1
                  · by_cases hxlllllrrll : q 1 < 0
                    · by_cases hxlllllrrlll : q 5 < 1
                      · by_cases hxlllllrrllll : q 2 < -2
                        · by_cases hxlllllrrlllll : q 3 < -3
                          · by_cases hxlllllrrllllll : q 0 < 5
                            · by_cases hxlllllrrlllllll : q 4 < -3
                              · by_cases hxlllllrrllllllll : q 5 < -2
                                · exact moveFits25 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                                · by_cases hxlllllrrllllllllr : q 0 < 3
                                  · by_cases cut : 3 * q 1 - 2 * q 2 < 3 <;> omega
                                  · by_cases hxlllllrrllllllllrr : q 5 < -1
                                    · exact moveFits16 q (by omega) (by omega) (by omega) (by omega) (by omega)
                                    · by_cases hxlllllrrllllllllrrr : q 0 < 4
                                      · by_cases cut : 3 * q 1 - 2 * q 2 < 4 <;> omega
                                      · by_cases hxlllllrrllllllllrrrr : q 2 < -3
                                        · by_cases hxlllllrrllllllllrrrrl : q 3 < -4
                                          · by_cases hxlllllrrllllllllrrrrll : q 5 < 0
                                            · exact moveFits30 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                                            · by_cases cut : 3 * q 1 - 2 * q 2 < 5 <;> omega
                                          · omega
                                        · omega
                              · by_cases hxlllllrrlllllllr : q 0 < 3
                                · by_cases cut : 1 * q 2 < -3 <;> omega
                                · by_cases hxlllllrrlllllllrr : q 5 < -1
                                  · omega
                                  · by_cases cut : 1 * q 2 < -3 <;> omega
                            · exact moveFits21 q (by omega) (by omega) (by omega) (by omega)
                          · omega
                        · omega
                      · exact moveFits2 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    · by_cases hxlllllrrllr : q 0 < 3
                      · omega
                      · by_cases hxlllllrrllrr : q 3 < -2
                        · by_cases hxlllllrrllrrl : q 5 < -1
                          · exact moveFits16 q (by omega) (by omega) (by omega) (by omega) (by omega)
                          · by_cases hxlllllrrllrrlr : q 0 < 5
                            · by_cases cut : 1 * q 2 < -2 <;> omega
                            · by_cases hxlllllrrllrrlrr : q 2 < -2
                              · by_cases hxlllllrrllrrlrrl : q 3 < -3
                                · exact moveFits21 q (by omega) (by omega) (by omega) (by omega)
                                · omega
                              · omega
                        · omega
                  · omega
                · exact moveFits1 q (by omega) (by omega) (by omega) (by omega)
          · omega
        · by_cases hxlllr : q 0 < 2
          · by_cases hxlllrl : q 3 < -1
            · by_cases hxlllrll : q 1 < 0
              · by_cases hxlllrlll : q 2 < -1
                · by_cases hxlllrllll : q 4 < 0
                  · by_cases hxlllrlllll : q 5 < 1
                    · by_cases cut : 1 * q 2 < -2 <;> omega
                    · exact moveFits2 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  · by_cases hxlllrllllr : q 1 < -1
                    · by_cases hxlllrllllrl : q 2 < -2
                      · by_cases hxlllrllllrll : q 4 < 1
                        · by_cases cut : 4 * q 1 - 3 * q 2 < 2 <;> omega
                        · by_cases hxlllrllllrllr : q 5 < 6
                          · omega
                          · exact moveFits19 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      · omega
                    · omega
                · omega
              · omega
            · by_cases cut : 1 * q 1 - 1 * q 2 < 1 <;> omega
          · by_cases hxlllrr : q 3 < 0
            · by_cases hxlllrrl : q 5 < 2
              · by_cases hxlllrrll : q 1 < 0
                · by_cases hxlllrrlll : q 2 < -1
                  · by_cases hxlllrrllll : q 3 < -1
                    · by_cases hxlllrrlllll : q 4 < 0
                      · by_cases hxlllrrllllll : q 5 < 1
                        · omega
                        · exact moveFits2 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      · omega
                    · omega
                  · omega
                · by_cases cut : 1 * q 0 + 2 * q 2 < 0 <;> omega
              · exact moveFits1 q (by omega) (by omega) (by omega) (by omega)
            · by_cases hxlllrrr : q 0 < 3
              · by_cases cut : 1 * q 1 - 1 * q 2 < 1 <;> omega
              · by_cases hxlllrrrr : q 4 < 3
                · omega
                · by_cases hxlllrrrrr : q 5 < 8
                  · omega
                  · exact moveFits20 q (by omega) (by omega) (by omega) (by omega)
      · omega
    · by_cases hxlr : q 0 < 3
      · by_cases hxlrl : q 4 < -1
        · by_cases hxlrll : q 2 < 1
          · by_cases hxlrlll : q 0 < 2
            · by_cases hxlrllll : q 3 < -1
              · by_cases hxlrlllll : q 4 < -4
                · by_cases hxlrllllll : q 5 < -8
                  · exact moveFits27 q (by omega) (by omega) (by omega) (by omega) (by omega)
                  · omega
                · omega
              · omega
            · by_cases hxlrlllr : q 3 < 0
              · by_cases hxlrlllrl : q 5 < -2
                · exact moveFits5 q (by omega) (by omega) (by omega) (by omega) (by omega)
                · omega
              · omega
          · by_cases hxlrllr : q 5 < -4
            · exact moveFits4 q (by omega) (by omega) (by omega) (by omega)
            · omega
        · by_cases hxlrlr : q 0 < 2
          · by_cases cut : 1 * q 2 < 1 <;> omega
          · by_cases hxlrlrr : q 2 < 0
            · omega
            · by_cases cut : 1 * q 2 < 1 <;> omega
      · by_cases hxlrr : q 5 < 3
        · by_cases hxlrrl : q 3 < 0
          · by_cases hxlrrll : q 4 < -1
            · by_cases hxlrrlll : q 5 < -2
              · exact moveFits5 q (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases hxlrrlllr : q 1 < 2
                · by_cases hxlrrlllrl : q 2 < 0
                  · by_cases hxlrrlllrll : q 5 < 2
                    · by_cases hxlrrlllrlll : q 0 < 4
                      · omega
                      · by_cases hxlrrlllrlllr : q 3 < -1
                        · by_cases hxlrrlllrlllrl : q 5 < 0
                          · exact moveFits12 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                          · by_cases hxlrrlllrlllrlr : q 0 < 5
                            · omega
                            · by_cases hxlrrlllrlllrlrr : q 2 < -2
                              · by_cases hxlrrlllrlllrlrrl : q 3 < -3
                                · by_cases hxlrrlllrlllrlrrll : q 4 < -2
                                  · exact moveFits21 q (by omega) (by omega) (by omega) (by omega)
                                  · omega
                                · omega
                              · by_cases hxlrrlllrlllrlrrr : q 0 < 6
                                · by_cases cut : 1 * q 2 < -1 <;> omega
                                · by_cases hxlrrlllrlllrlrrrr : q 2 < -1
                                  · by_cases hxlrrlllrlllrlrrrrl : q 3 < -2
                                    · by_cases hxlrrlllrlllrlrrrrll : q 5 < 1
                                      · omega
                                      · exact moveFits23 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                                    · omega
                                  · omega
                        · omega
                    · exact moveFits1 q (by omega) (by omega) (by omega) (by omega)
                  · omega
                · by_cases hxlrrlllrr : q 0 < 5
                  · omega
                  · exact moveFits7 q (by omega) (by omega) (by omega) (by omega)
            · by_cases hxlrrllr : q 2 < 0
              · by_cases hxlrrllrl : q 5 < 2
                · by_cases hxlrrllrll : q 0 < 5
                  · omega
                  · omega
                · exact moveFits1 q (by omega) (by omega) (by omega) (by omega)
              · by_cases hxlrrllrr : q 4 < 0
                · by_cases hxlrrllrrl : q 1 < 2
                  · omega
                  · by_cases hxlrrllrrlr : q 0 < 5
                    · omega
                    · exact moveFits7 q (by omega) (by omega) (by omega) (by omega)
                · omega
          · by_cases hxlrrlr : q 2 < 1
            · omega
            · by_cases hxlrrlrr : q 4 < -1
              · by_cases hxlrrlrrl : q 5 < -4
                · exact moveFits4 q (by omega) (by omega) (by omega) (by omega)
                · by_cases hxlrrlrrlr : q 1 < 2
                  · omega
                  · by_cases hxlrrlrrlrr : q 5 < -1
                    · exact moveFits6 q (by omega) (by omega) (by omega) (by omega) (by omega)
                    · by_cases hxlrrlrrlrrr : q 0 < 6
                      · omega
                      · by_cases hxlrrlrrlrrrr : q 1 < 3
                        · omega
                        · by_cases hxlrrlrrlrrrrr : q 5 < 1
                          · by_cases hxlrrlrrlrrrrrl : q 0 < 15
                            · omega
                            · by_cases hxlrrlrrlrrrrrlr : q 1 < 8
                              · omega
                              · by_cases hxlrrlrrlrrrrrlrr : q 2 < 3
                                · omega
                                · exact moveFits34 q (by omega) (by omega) (by omega) (by omega)
                          · exact moveFits14 q (by omega) (by omega) (by omega) (by omega)
              · by_cases hxlrrlrrr : q 4 < 0
                · by_cases hxlrrlrrrl : q 1 < 2
                  · omega
                  · by_cases hxlrrlrrrlr : q 5 < -1
                    · exact moveFits6 q (by omega) (by omega) (by omega) (by omega) (by omega)
                    · by_cases hxlrrlrrrlrr : q 0 < 6
                      · omega
                      · by_cases hxlrrlrrrlrrr : q 1 < 3
                        · omega
                        · by_cases hxlrrlrrrlrrrr : q 5 < 1
                          · by_cases hxlrrlrrrlrrrrl : q 0 < 15
                            · by_cases hxlrrlrrrlrrrrll : q 0 < 9
                              · omega
                              · by_cases hxlrrlrrrlrrrrllr : q 1 < 5
                                · omega
                                · by_cases hxlrrlrrrlrrrrllrr : q 2 < 2
                                  · omega
                                  · by_cases hxlrrlrrrlrrrrllrrr : q 5 < 0
                                    · exact moveFits28 q (by omega) (by omega) (by omega) (by omega) (by omega)
                                    · omega
                            · by_cases hxlrrlrrrlrrrrlr : q 1 < 8
                              · omega
                              · by_cases hxlrrlrrrlrrrrlrr : q 2 < 3
                                · omega
                                · exact moveFits34 q (by omega) (by omega) (by omega) (by omega)
                          · exact moveFits14 q (by omega) (by omega) (by omega) (by omega)
                · by_cases hxlrrlrrrr : q 0 < 6
                  · omega
                  · by_cases hxlrrlrrrrr : q 1 < 3
                    · omega
                    · by_cases hxlrrlrrrrrr : q 5 < 1
                      · omega
                      · exact moveFits14 q (by omega) (by omega) (by omega) (by omega)
        · by_cases hxlrrr : q 4 < 1
          · by_cases hxlrrrl : q 3 < 0
            · by_cases hxlrrrll : q 2 < 0
              · exact moveFits1 q (by omega) (by omega) (by omega) (by omega)
              · by_cases hxlrrrllr : q 1 < 3
                · omega
                · by_cases hxlrrrllrr : q 0 < 8
                  · omega
                  · exact moveFits24 q (by omega) (by omega) (by omega) (by omega)
            · by_cases hxlrrrlr : q 0 < 6
              · omega
              · by_cases hxlrrrlrr : q 1 < 3
                · omega
                · by_cases hxlrrrlrrr : q 2 < 1
                  · omega
                  · exact moveFits14 q (by omega) (by omega) (by omega) (by omega)
          · exact moveFits3 q (by omega) (by omega) (by omega) (by omega)
  · by_cases hxr : q 4 < 3
    · by_cases hxrl : q 2 < 3
      · by_cases hxrll : q 2 < 1
        · omega
        · by_cases hxrllr : q 1 < 1
          · omega
          · by_cases hxrllrr : q 4 < 1
            · by_cases hxrllrrl : q 4 < -1
              · omega
              · by_cases hxrllrrlr : q 1 < 3
                · by_cases hxrllrrlrl : q 1 < 2
                  · omega
                  · by_cases hxrllrrlrlr : q 4 < 0
                    · by_cases hxrllrrlrlrl : q 0 < 3
                      · by_cases hxrllrrlrlrll : q 2 < 2
                        · omega
                        · by_cases hxrllrrlrlrllr : q 5 < -3
                          · exact moveFits11 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                          · omega
                      · omega
                    · by_cases cut : 1 * q 0 + 1 * q 2 < 4 <;> omega
                · by_cases hxrllrrlrr : q 0 < 6
                  · by_cases hxrllrrlrrl : q 4 < 0
                    · omega
                    · by_cases hxrllrrlrrlr : q 0 < 4
                      · omega
                      · by_cases hxrllrrlrrlrr : q 2 < 2
                        · omega
                        · by_cases hxrllrrlrrlrrr : q 5 < 0
                          · exact moveFits13 q (by omega) (by omega) (by omega) (by omega) (by omega)
                          · omega
                  · omega
            · by_cases hxrllrrr : q 5 < 1
              · by_cases hxrllrrrl : q 0 < 4
                · by_cases cut : 1 * q 0 - 1 * q 1 < 0 <;> omega
                · omega
              · exact moveFits0 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hxrlr : q 0 < 10
        · by_cases hxrlrl : q 1 < 3
          · omega
          · by_cases hxrlrlr : q 5 < 1
            · by_cases hxrlrlrl : q 4 < 0
              · by_cases hxrlrlrll : q 5 < -3
                · exact moveFits11 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hxrlrlrllr : q 5 < 0
                  · by_cases hxrlrlrllrl : q 0 < 4
                    · omega
                    · exact moveFits13 q (by omega) (by omega) (by omega) (by omega) (by omega)
                  · omega
              · by_cases hxrlrlrlr : q 3 < 3
                · by_cases hxrlrlrlrl : q 0 < 4
                  · by_cases hxrlrlrlrll : q 0 < 2
                    · omega
                    · by_cases hxrlrlrlrllr : q 3 < 2
                      · omega
                      · by_cases hxrlrlrlrllrr : q 5 < -2
                        · exact moveFits15 q (by omega) (by omega) (by omega) (by omega) (by omega)
                        · by_cases cut : 1 * q 1 < 4 <;> omega
                  · by_cases hxrlrlrlrlr : q 5 < 0
                    · exact moveFits13 q (by omega) (by omega) (by omega) (by omega) (by omega)
                    · by_cases hxrlrlrlrlrr : q 0 < 5
                      · omega
                      · by_cases hxrlrlrlrlrrr : q 1 < 4
                        · omega
                        · by_cases hxrlrlrlrlrrrr : q 3 < 2
                          · omega
                          · by_cases hxrlrlrlrlrrrrr : q 4 < 1
                            · omega
                            · exact moveFits22 q (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hxrlrlrlrr : q 4 < 2
                  · by_cases hxrlrlrlrrl : q 2 < 4
                    · omega
                    · by_cases hxrlrlrlrrlr : q 5 < -4
                      · exact moveFits18 q (by omega) (by omega) (by omega) (by omega)
                      · by_cases hxrlrlrlrrlrr : q 0 < 4
                        · by_cases hxrlrlrlrrlrrl : q 0 < 2
                          · by_cases hxrlrlrlrrlrrll : q 1 < 4
                            · omega
                            · by_cases hxrlrlrlrrlrrllr : q 2 < 5
                              · omega
                              · by_cases hxrlrlrlrrlrrllrr : q 3 < 4
                                · omega
                                · by_cases hxrlrlrlrrlrrllrrr : q 4 < 1
                                  · omega
                                  · by_cases hxrlrlrlrrlrrllrrrr : q 5 < -3
                                    · exact moveFits29 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                                    · omega
                          · by_cases hxrlrlrlrrlrrlr : q 5 < -2
                            · exact moveFits15 q (by omega) (by omega) (by omega) (by omega) (by omega)
                            · by_cases hxrlrlrlrrlrrlrr : q 0 < 3
                              · omega
                              · by_cases hxrlrlrlrrlrrlrrr : q 1 < 4
                                · omega
                                · by_cases hxrlrlrlrrlrrlrrrr : q 4 < 1
                                  · omega
                                  · by_cases hxrlrlrlrrlrrlrrrrr : q 5 < -1
                                    · exact moveFits26 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                                    · omega
                        · by_cases hxrlrlrlrrlrrr : q 5 < 0
                          · exact moveFits13 q (by omega) (by omega) (by omega) (by omega) (by omega)
                          · omega
                  · exact moveFits8 q (by omega) (by omega) (by omega) (by omega)
            · by_cases hxrlrlrr : q 4 < 1
              · omega
              · exact moveFits0 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hxrlrr : q 1 < 6
          · omega
          · exact moveFits32 q (by omega) (by omega) (by omega) (by omega)
    · by_cases hxrr : q 5 < 6
      · by_cases hxrrl : q 2 < 3
        · by_cases hxrrll : q 1 < 1
          · omega
          · by_cases hxrrllr : q 2 < 1
            · omega
            · by_cases hxrrllrr : q 5 < 1
              · omega
              · exact moveFits0 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hxrrlr : q 1 < 1
          · omega
          · by_cases hxrrlrr : q 5 < 1
            · by_cases hxrrlrrl : q 3 < 3
              · omega
              · by_cases hxrrlrrlr : q 1 < 2
                · omega
                · exact moveFits8 q (by omega) (by omega) (by omega) (by omega)
            · exact moveFits0 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact moveFits10 q (by omega) (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem coverRegion1 (q : Fin 6 → ℤ) (e0 : q 0 + 3 * q 2 = 3 * q 1 + q 3) (e1 : q 1 + 3 * q 3 = 3 * q 2 + q 4) (e2 : q 2 + 3 * q 4 = 3 * q 3 + q 5) (z0 : q 0 = 0) (pos : 0 < q 1) : hasMove q := by
  have h0123 : 1 * q 0 + 3 * q 2 = 3 * q 1 + 1 * q 3 := by omega
  have h0124 : 3 * q 0 + 6 * q 2 = 8 * q 1 + 1 * q 4 := by omega
  have h0125 : 6 * q 0 + 10 * q 2 = 15 * q 1 + 1 * q 5 := by omega
  have h0134 : 1 * q 0 + 2 * q 3 = 2 * q 1 + 1 * q 4 := by omega
  have h0135 : 8 * q 0 + 10 * q 3 = 15 * q 1 + 3 * q 5 := by omega
  have h0145 : 3 * q 0 + 5 * q 4 = 5 * q 1 + 3 * q 5 := by omega
  have h0234 : 1 * q 0 + 8 * q 3 = 6 * q 2 + 3 * q 4 := by omega
  have h0235 : 1 * q 0 + 5 * q 3 = 5 * q 2 + 1 * q 5 := by omega
  have h0245 : 3 * q 0 + 15 * q 4 = 10 * q 2 + 8 * q 5 := by omega
  have h0345 : 1 * q 0 + 15 * q 4 = 10 * q 3 + 6 * q 5 := by omega
  have h1234 : 1 * q 1 + 3 * q 3 = 3 * q 2 + 1 * q 4 := by omega
  have h1235 : 3 * q 1 + 6 * q 3 = 8 * q 2 + 1 * q 5 := by omega
  have h1245 : 1 * q 1 + 2 * q 4 = 2 * q 2 + 1 * q 5 := by omega
  have h1345 : 1 * q 1 + 8 * q 4 = 6 * q 3 + 3 * q 5 := by omega
  have h2345 : 1 * q 2 + 3 * q 4 = 3 * q 3 + 1 * q 5 := by omega
  by_cases hx : q 2 < 1
  · by_cases hxl : q 3 < -2
    · by_cases hxll : q 4 < -7
      · by_cases hxlll : q 5 < -14
        · exact moveFits33 q (by omega) (by omega) (by omega) (by omega)
        · omega
      · omega
    · omega
  · by_cases hxr : q 5 < -4
    · by_cases hxrl : q 4 < -1
      · exact moveFits4 q (by omega) (by omega) (by omega) (by omega)
      · by_cases hxrlr : q 3 < 3
        · by_cases cut : 1 * q 1 - 1 * q 2 < 0 <;> omega
        · by_cases hxrlrr : q 1 < 3
          · omega
          · by_cases hxrlrrr : q 2 < 4
            · omega
            · exact moveFits18 q (by omega) (by omega) (by omega) (by omega)
    · by_cases hxrr : q 3 < 3
      · by_cases cut : 1 * q 1 - 1 * q 2 < 0 <;> omega
      · by_cases hxrrr : q 4 < 6
        · by_cases hxrrrl : q 1 < 2
          · by_cases hxrrrll : q 2 < 2
            · omega
            · by_cases hxrrrllr : q 4 < 4
              · omega
              · by_cases hxrrrllrr : q 5 < 5
                · omega
                · exact moveFits17 q (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hxrrrlr : q 2 < 3
            · omega
            · by_cases hxrrrlrr : q 4 < 2
              · by_cases cut : 3 * q 1 - 2 * q 2 < 1 <;> omega
              · exact moveFits8 q (by omega) (by omega) (by omega) (by omega)
        · by_cases hxrrrr : q 5 < 10
          · by_cases hxrrrrl : q 1 < 2
            · by_cases hxrrrrll : q 2 < 2
              · omega
              · by_cases hxrrrrllr : q 5 < 5
                · omega
                · exact moveFits17 q (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hxrrrrlr : q 2 < 3
              · omega
              · exact moveFits8 q (by omega) (by omega) (by omega) (by omega)
          · exact moveFits31 q (by omega) (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem coverRegion2 (q : Fin 6 → ℤ) (e0 : q 0 + 3 * q 2 = 3 * q 1 + q 3) (e1 : q 1 + 3 * q 3 = 3 * q 2 + q 4) (e2 : q 2 + 3 * q 4 = 3 * q 3 + q 5) (z0 : q 0 = 0) (z1 : q 1 = 0) (pos : 0 < q 2) : hasMove q := by
  have h0123 : 1 * q 0 + 3 * q 2 = 3 * q 1 + 1 * q 3 := by omega
  have h0124 : 3 * q 0 + 6 * q 2 = 8 * q 1 + 1 * q 4 := by omega
  have h0125 : 6 * q 0 + 10 * q 2 = 15 * q 1 + 1 * q 5 := by omega
  have h0134 : 1 * q 0 + 2 * q 3 = 2 * q 1 + 1 * q 4 := by omega
  have h0135 : 8 * q 0 + 10 * q 3 = 15 * q 1 + 3 * q 5 := by omega
  have h0145 : 3 * q 0 + 5 * q 4 = 5 * q 1 + 3 * q 5 := by omega
  have h0234 : 1 * q 0 + 8 * q 3 = 6 * q 2 + 3 * q 4 := by omega
  have h0235 : 1 * q 0 + 5 * q 3 = 5 * q 2 + 1 * q 5 := by omega
  have h0245 : 3 * q 0 + 15 * q 4 = 10 * q 2 + 8 * q 5 := by omega
  have h0345 : 1 * q 0 + 15 * q 4 = 10 * q 3 + 6 * q 5 := by omega
  have h1234 : 1 * q 1 + 3 * q 3 = 3 * q 2 + 1 * q 4 := by omega
  have h1235 : 3 * q 1 + 6 * q 3 = 8 * q 2 + 1 * q 5 := by omega
  have h1245 : 1 * q 1 + 2 * q 4 = 2 * q 2 + 1 * q 5 := by omega
  have h1345 : 1 * q 1 + 8 * q 4 = 6 * q 3 + 3 * q 5 := by omega
  have h2345 : 1 * q 2 + 3 * q 4 = 3 * q 3 + 1 * q 5 := by omega
  by_cases hx : q 3 < 3
  · omega
  · by_cases hxr : q 4 < 6
    · omega
    · by_cases hxrr : q 5 < 10
      · omega
      · exact moveFits31 q (by omega) (by omega) (by omega) (by omega)

end A228262Proof

namespace A228262Proof

theorem coverageAll (q : Fin 6 → ℤ) (h : isQuadratic q) (hp : startsPositive q) : hasMove q := by
  obtain ⟨e0, e1, e2⟩ := h
  obtain ⟨i, hi, hpos⟩ := hp
  fin_cases i
  · exact coverRegion0 q e0 e1 e2 hpos
  · exact coverRegion1 q e0 e1 e2 (hi 0 (by decide)) hpos
  · exact coverRegion2 q e0 e1 e2 (hi 0 (by decide)) (hi 1 (by decide)) hpos
  · have z0 := hi 0 (by decide)
    have z1 := hi 1 (by decide)
    have z2 := hi 2 (by decide)
    change 0 < q 3 at hpos
    omega
  · have z0 := hi 0 (by decide)
    have z1 := hi 1 (by decide)
    have z2 := hi 2 (by decide)
    change 0 < q 4 at hpos
    omega
  · have z0 := hi 0 (by decide)
    have z1 := hi 1 (by decide)
    have z2 := hi 2 (by decide)
    change 0 < q 5 at hpos
    omega

theorem canonical (n : ℕ) : aBox n = ((Finset.univ : Finset (Fin 6 → Fin (n + 1))).filter
    (fun x => ∀ v ∈ moves, ¬ feasible n x v)).card :=
  canonicalWithMoves coverageAll n

end A228262Proof

namespace A228262Proof

theorem eq_aBox (n : ℕ) : OMA.S_oeis_a228262.a n = aBox n := by
  classical
  unfold OMA.S_oeis_a228262.a aBox
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u : Fin 6 → Fin (n + 1) := fun i => ⟨(x i).toNat, by
      have := hx i
      omega⟩
    refine ⟨u, ?_⟩
    unfold D
    congr 1
    funext i
    exact Int.toNat_of_nonneg (hx i).1
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => ((x i).val : ℤ), fun i => ⟨by positivity, ?_⟩, rfl⟩
    change ((x i).val : ℤ) ≤ n
    have := (x i).isLt
    omega

end A228262Proof

namespace A228262Proof

def wValue {α : Type} (e : α → ℤ) (l : List (α × ℤ)) : ℤ :=
  (l.map fun p => p.2 * e p.1).sum

def storeW {α : Type} (k : α) (c : ℤ) (ts : List (α × ℤ)) :=
  if c = 0 then ts else (k, c) :: ts

theorem value_storeW {α : Type} (e : α → ℤ) (k : α) (c : ℤ) (ts : List (α × ℤ)) :
    wValue e (storeW k c ts) = c * e k + wValue e ts := by
  by_cases hc : c = 0 <;> simp [storeW, hc, wValue]

def gatherW {α : Type} [DecidableEq α] (k : α) (c : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => storeW k c []
  | (a,t) :: xs =>
    if k = a then gatherW k (c+t) xs else storeW k c (gatherW a t xs)

theorem value_gatherW {α : Type} [DecidableEq α] (e : α → ℤ) (k : α) (c : ℤ)
    (xs : List (α × ℤ)) : wValue e (gatherW k c xs) = c * e k + wValue e xs := by
  induction xs generalizing k c with
  | nil => exact value_storeW e k c []
  | cons p xs ih =>
    obtain ⟨a, t⟩ := p
    change wValue e (gatherW k c ((a,t) :: xs)) = c * e k + (t * e a + wValue e xs)
    rw [gatherW]
    split
    · rename_i h
      subst a
      rw [ih]
      ring
    · rw [value_storeW, ih]

def groupW {α : Type} [DecidableEq α] : List (α × ℤ) → List (α × ℤ)
  | [] => []
  | (a,t) :: xs => gatherW a t xs

/-- Bottom-up merge sort with explicit structural recursion for kernel reduction. -/
def mergeRuns {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, a :: xs, [] => a :: xs
  | k+1, a :: xs, b :: ys =>
    if le a b then a :: mergeRuns le k xs (b :: ys)
    else b :: mergeRuns le k (a :: xs) ys

theorem mergeRuns_perm {α : Type} (le : α → α → Bool) (k : ℕ) (xs ys : List α) :
    (mergeRuns le k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp [mergeRuns]
    | cons a xs =>
      cases ys with
      | nil => simp [mergeRuns]
      | cons b ys =>
        rw [mergeRuns]
        split
        · exact (ih xs (b :: ys)).cons a
        · exact ((ih (a :: xs) ys).cons b).trans (List.perm_middle.symm)

def pairRuns {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [a] => [a]
  | a :: b :: l => mergeRuns le (a.length+b.length) a b :: pairRuns le l

theorem pairRuns_perm {α : Type} (le : α → α → Bool) :
    ∀ l : List (List α), (pairRuns le l).flatten.Perm l.flatten
  | [] => by rfl
  | [a] => by rfl
  | a :: b :: l => by
    simpa only [pairRuns, List.flatten_cons, List.append_assoc] using
      (mergeRuns_perm le (a.length+b.length) a b).append (pairRuns_perm le l)

def sortRuns {α : Type} (le : α → α → Bool) : ℕ → List (List α) → List α
  | 0, l => l.flatten
  | k+1, l => sortRuns le k (pairRuns le l)

theorem sortRuns_perm {α : Type} (le : α → α → Bool) (k : ℕ) (l : List (List α)) :
    (sortRuns le k l).Perm l.flatten := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => exact (ih (pairRuns le l)).trans (pairRuns_perm le l)

def normW {α : Type} [DecidableEq α] (le : α → α → Bool) (xs : List (α × ℤ)) :=
  groupW (sortRuns (fun p q => le p.1 q.1) 12 (xs.map (fun p => [p])))

theorem normW_value {α : Type} [DecidableEq α] (e : α → ℤ)
    (le : α → α → Bool) (xs : List (α × ℤ)) :
    wValue e (normW le xs) = wValue e xs := by
  have hg (ys : List (α × ℤ)) : wValue e (groupW ys) = wValue e ys := by
    cases ys with
    | nil => rfl
    | cons p ys => exact value_gatherW e p.1 p.2 ys
  rw [normW, hg]
  have h := (sortRuns_perm (fun p q : α × ℤ => le p.1 q.1) 12 (xs.map (fun p => [p])))
  have hflat (ts : List (α × ℤ)) : (ts.map (fun p => [p])).flatten = ts := by
    induction ts with
    | nil => rfl
    | cons p xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  rw [hflat xs] at h
  exact (h.map (fun p => p.2 * e p.1)).sum_eq

end A228262Proof

namespace A228262Proof

abbrev Box := Fin 6 → ℕ × ℕ

def boxZero : Box := fun _ => (0, 0)

def moveBox (v : Fin 6 → ℤ) : Box := fun i => ((v i).toNat, (-v i).toNat)

def boxMeet (a b : Box) : Box := fun i => (max (a i).1 (b i).1, max (a i).2 (b i).2)

def insideBox (n : ℕ) (x : Fin 6 → Fin (n+1)) (b : Box) : Prop :=
  ∀ i, (b i).1 ≤ (x i).val ∧ (x i).val + (b i).2 ≤ n

instance (n : ℕ) (x : Fin 6 → Fin (n+1)) (b : Box) : Decidable (insideBox n x b) :=
  Fintype.decidableForallFintype

def boxVolume (n : ℕ) (b : Box) : ℤ :=
  ∏ i : Fin 6, ((n+1 - ((b i).1 + (b i).2) : ℕ) : ℤ)

def boxKey (b : Box) : ℕ := (List.ofFn b).foldl (fun a p => (a * 32 + p.1) * 32 + p.2) 0

def boxLe (a b : Box) : Bool := decide (boxKey a ≤ boxKey b)

theorem insideBox_zero (n : ℕ) (x : Fin 6 → Fin (n+1)) : insideBox n x boxZero := by
  intro i
  have h := (x i).isLt
  simp only [boxZero, Nat.zero_le, Nat.add_zero, true_and]
  omega

theorem insideBox_move (n : ℕ) (x : Fin 6 → Fin (n+1)) (v : Fin 6 → ℤ) :
    insideBox n x (moveBox v) ↔ feasible n x v := by
  constructor <;> intro h i <;> specialize h i <;> have hx := (x i).isLt <;>
    simp only [moveBox] at * <;> omega

theorem insideBox_meet (n : ℕ) (x : Fin 6 → Fin (n+1)) (a b : Box) :
    insideBox n x (boxMeet a b) ↔ insideBox n x a ∧ insideBox n x b := by
  constructor
  · intro h
    constructor <;> intro i <;> specialize h i <;> simp only [boxMeet] at h <;> omega
  · rintro ⟨ha,hb⟩ i
    specialize ha i
    specialize hb i
    simp only [boxMeet]
    omega

def boxIndicator (n : ℕ) (x : Fin 6 → Fin (n+1)) (b : Box) : ℤ :=
  if insideBox n x b then 1 else 0

theorem boxInterval_card (n l h : ℕ) :
    ((Finset.univ : Finset (Fin (n+1))).filter (fun z => l ≤ z.val ∧ z.val + h ≤ n)).card
      = n+1-(l+h) := by
  rw [← Finset.card_range (n+1-(l+h))]
  apply Finset.card_bij (fun (a : Fin (n+1)) _ => a.val - l)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    apply Fin.ext
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨⟨j+l, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp

theorem sum_indicator_boxVolume (n : ℕ) (b : Box) :
    (∑ x : Fin 6 → Fin (n+1), boxIndicator n x b) = boxVolume n b := by
  let s (i : Fin 6) := (Finset.univ : Finset (Fin (n+1))).filter
    (fun z => (b i).1 ≤ z.val ∧ z.val + (b i).2 ≤ n)
  have eqs : Finset.univ.filter (fun x => insideBox n x b) = Fintype.piFinset s := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, insideBox]
  simp only [boxIndicator, Finset.sum_boole, eqs, Fintype.card_piFinset,
    s, boxInterval_card, Nat.cast_prod, boxVolume]

def boxStep (bs : List (Box × ℤ)) (v : Fin 6 → ℤ) : List (Box × ℤ) :=
  normW boxLe (bs ++ bs.map (fun p => (boxMeet p.1 (moveBox v), -p.2)))

def boxTerms : List (Box × ℤ) := moves.foldl boxStep [(boxZero, 1)]

theorem boxStep_point (n : ℕ) (x : Fin 6 → Fin (n+1)) (bs : List (Box × ℤ)) (v : Fin 6 → ℤ) :
    wValue (boxIndicator n x) (boxStep bs v) =
      if feasible n x v then 0 else wValue (boxIndicator n x) bs := by
  rw [boxStep, normW_value]
  have hind (b : Box) :
      boxIndicator n x (boxMeet b (moveBox v)) =
      (if feasible n x v then boxIndicator n x b else 0) := by
    by_cases h : feasible n x v <;> simp [boxIndicator, insideBox_meet, insideBox_move, h]
  by_cases hv : feasible n x v
  · simp only [hv, if_true, wValue, List.map_append, List.sum_append, List.map_map]
    induction bs with
    | nil => simp
    | cons p bs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, hind, hv, if_true]
      linarith
  · simp only [hv, if_false, wValue, List.map_append, List.sum_append, List.map_map]
    have hz : (bs.map ((fun p : Box × ℤ => p.2 * boxIndicator n x p.1) ∘
        (fun p => (boxMeet p.1 (moveBox v), -p.2)))).sum = 0 := by
      induction bs with
      | nil => simp
      | cons p bs ih => simp [Function.comp_apply, hind, hv, ih]
    omega

theorem boxTerms_point (n : ℕ) (x : Fin 6 → Fin (n+1)) :
    wValue (boxIndicator n x) boxTerms = if ∀ v ∈ moves, ¬ feasible n x v then 1 else 0 := by
  classical
  have h (vs : List (Fin 6 → ℤ)) (bs : List (Box × ℤ)) :
      wValue (boxIndicator n x) (vs.foldl boxStep bs) =
      if ∀ v ∈ vs, ¬ feasible n x v then wValue (boxIndicator n x) bs else 0 := by
    induction vs generalizing bs with
    | nil => simp
    | cons v vs ih =>
      rw [List.foldl_cons, ih, boxStep_point]
      by_cases hv : feasible n x v <;> by_cases ht : ∀ u ∈ vs, ¬ feasible n x u <;>
        simp [hv, ht]
  simpa [boxTerms, wValue, boxIndicator, insideBox_zero] using h moves [(boxZero, 1)]

theorem boxVolume_total (n : ℕ) (bs : List (Box × ℤ)) :
    (∑ x : Fin 6 → Fin (n+1), wValue (boxIndicator n x) bs) = wValue (boxVolume n) bs := by
  induction bs with
  | nil => simp [wValue]
  | cons p bs ih =>
    have hw (e : Box → ℤ) : wValue e (p :: bs) = p.2 * e p.1 + wValue e bs := rfl
    simp only [hw, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_boxVolume, ih]

theorem boxTerms_count (n : ℕ) :
    (((Finset.univ : Finset (Fin 6 → Fin (n+1))).filter
      (fun x => ∀ v ∈ moves, ¬ feasible n x v)).card : ℤ) = wValue (boxVolume n) boxTerms := by
  classical
  rw [Finset.natCast_card_filter, ← boxVolume_total]
  exact Finset.sum_congr rfl (fun x _ => (boxTerms_point n x).symm)

end A228262Proof

namespace A228262Proof

/-! Each box has twelve boundary offsets between 0 and 15, two per coordinate.
The low nibble is the first lower offset. Taking a maximum independently in
each nibble encodes box intersection. The equality below checks the encoding
of every move against its original integer coordinates. -/

def digitAt (k : ℕ) : ℕ → ℕ
  | 0 => k % 16
  | i + 1 => digitAt (k / 16) i

def meetDigits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, a, b => max (a % 16) (b % 16) + 16 * meetDigits d (a/16) (b/16)

theorem meet_digitAt (d a b i : ℕ) (hi : i < d) :
    digitAt (meetDigits d a b) i = max (digitAt a i) (digitAt b i) := by
  induction d generalizing a b i with
  | zero => omega
  | succ d ih =>
    have h : max (a % 16) (b % 16) < 16 := by omega
    cases i with
    | zero =>
      simp only [meetDigits, digitAt]
      omega
    | succ i =>
      simp only [meetDigits, digitAt]
      have hq : (max (a % 16) (b % 16) + 16 * meetDigits d (a/16) (b/16)) / 16 =
          meetDigits d (a/16) (b/16) := by omega
      rw [hq]
      exact ih _ _ _ (by omega)

def readBox (k : ℕ) : Box := fun i => (digitAt k (2*i.val), digitAt k (2*i.val+1))

theorem readBox_meet (a b : ℕ) : readBox (meetDigits 12 a b) = boxMeet (readBox a) (readBox b) := by
  funext i
  have hi := i.isLt
  simp [readBox, boxMeet, meet_digitAt _ _ _ _ (show 2*i.val < 12 by omega),
    meet_digitAt _ _ _ _ (show 2*i.val+1 < 12 by omega)]

def moveKeys : List ℕ := [1103823438081, 2199292739586, 1168770076673, 3302829850883, 88098369241344, 52914265522434, 35253091631619, 68987912709, 8640463360, 70575440527361, 6609971445761, 70437480563201, 17730162917636, 17592202953476, 1099511694086, 52776591885058, 35391337922563, 5514788471040, 87960980816640, 6601904758785, 8808978972675, 207235317765, 4328719365, 1237757985030, 3298803319560, 53052512931842, 35188717650947, 158673808654593, 17660905653513, 70373106582529, 17868410327044, 11020936478720, 16975370, 264433351786752, 68719675407]

set_option maxRecDepth 4096 in
theorem moveKeys_agree : moves.map moveBox = moveKeys.map readBox := by decide

def keyStep (ds : List (ℕ × ℤ)) (k : ℕ) : List (ℕ × ℤ) :=
  normW (fun a b => decide (a ≤ b)) (ds ++ ds.map (fun p => (meetDigits 12 p.1 k, -p.2)))

def packedTerms : List (ℕ × ℤ) := moveKeys.foldl keyStep [(0,1)]

theorem value_cut {α : Type} (e : α → ℤ) (f : α → α) (xs : List (α × ℤ)) :
    wValue e (xs ++ xs.map (fun p => (f p.1, -p.2))) =
    wValue e xs - wValue (fun a => e (f a)) xs := by
  simp only [wValue, List.map_append, List.sum_append, List.map_map]
  have h : (xs.map (fun p => -p.2 * e (f p.1))).sum =
      - (xs.map (fun p => p.2 * e (f p.1))).sum := by
    induction xs with
    | nil => simp
    | cons p xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  change _ + (xs.map (fun p => -p.2 * e (f p.1))).sum = _
  rw [h]
  ring

theorem packed_agrees (e : Box → ℤ) :
    wValue e boxTerms = wValue (fun k => e (readBox k)) packedTerms := by
  have go (vs : List (Fin 6 → ℤ)) (ks : List ℕ) (bs : List (Box × ℤ)) (cs : List (ℕ × ℤ))
      (hk : vs.map moveBox = ks.map readBox)
      (hs : ∀ f : Box → ℤ, wValue f bs = wValue (fun k => f (readBox k)) cs) :
      ∀ f : Box → ℤ, wValue f (vs.foldl boxStep bs) =
        wValue (fun k => f (readBox k)) (ks.foldl keyStep cs) := by
    induction vs generalizing ks bs cs with
    | nil =>
      cases ks with
      | nil => exact hs
      | cons => simp at hk
    | cons v vs ih =>
      cases ks with
      | nil => simp at hk
      | cons k ks =>
        obtain ⟨hb,ht⟩ := List.cons.inj hk
        apply ih ks (boxStep bs v) (keyStep cs k) ht
        intro f
        rw [boxStep, keyStep, normW_value, normW_value,
          value_cut f (fun b => boxMeet b (moveBox v)) bs,
          value_cut (fun j => f (readBox j)) (fun j => meetDigits 12 j k) cs, hs f,
          hs (fun b => f (boxMeet b (moveBox v)))]
        simp only [readBox_meet, hb]
  apply go moves moveKeys [(boxZero,1)] [(0,1)] moveKeys_agree _ e
  intro f
  have hz : readBox 0 = boxZero := by decide
  simp [wValue,hz]

end A228262Proof

namespace A228262Proof

/-! Each integer below is twice a packed box key, plus one for a negative
coefficient. The kernel recomputes the signed intersections between successive
checkpoints. Splitting the computation keeps its reduction costs bounded. -/

def decodeTerms (xs : List ℕ) : List (ℕ × ℤ) :=
  xs.map fun k => (k / 2, if k % 2 = 0 then 1 else -1)

set_option maxRecDepth 8192 in
def stage4 : List (ℕ × ℤ) := decodeTerms [0, 2207646876163, 2337540153347, 2346163773954, 4398585479173, 4407209099780, 4536563408900, 4545187029509, 6605659701767, 6605693387270, 6606198669830, 6606232355335]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step4 : ([1103823438081, 2199292739586, 1168770076673, 3302829850883] : List ℕ).foldl keyStep [(0, 1)] = stage4 := by decide +kernel

set_option maxRecDepth 8192 in
def stage8 : List (ℕ × ℤ) := decodeTerms [0, 137975825419, 2207646876163, 2337540153347, 2337540154378, 2345622701066, 2346163773954, 2346163774475, 4398585479173, 4407209099780, 4536024433674, 4536563408900, 4536563409931, 4544648053771, 4545187029509, 4545187030026, 6605659701767, 6605693387270, 6606198669830, 6606232355335, 6743635526666, 6743637623819, 6743669212171, 6743671309322, 70506183263239, 70506720134154, 72706284463110, 72706284463115, 72713830007814, 72714366878731, 72714907952135, 72714907952138, 74904768742406, 74904768742411, 74905307718663, 74905307718666, 74913392231431, 74913392231434, 74913931207686, 74913931207691, 77111842964486, 77111876518919, 77112379835403, 77112381932551, 77112381932554, 77112413389834, 77112415486982, 77112415486987, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 108028095373828, 108028095374347, 108028095505415, 108028095505418, 108036177920516, 108036177921031, 108036718993925, 108036718994438, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110227118629381, 110227118629898, 110227118760966, 110227118760971, 110235203273221, 110235203273734, 110235742249476, 110235742249991, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 176196738482689, 176196738483206, 176197275353604, 176197275354119, 178396839682562, 178396839682565, 178404385227266, 178404385227783, 178404922098181, 178404922098694, 178405463171587, 178405463171588, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step8 : ([88098369241344, 52914265522434, 35253091631619, 68987912709] : List ℕ).foldl keyStep stage4 = stage8 := by decide +kernel

set_option maxRecDepth 8192 in
def stage12 : List (ℕ × ℤ) := decodeTerms [0, 17280926721, 137975825419, 155256751114, 2207646876163, 2216304182274, 2337540153347, 2337540154378, 2345622701066, 2346163773954, 2346163774475, 2354280006667, 4398585479173, 4407209099780, 4536024433674, 4536563408900, 4536563409931, 4544648053771, 4545187029509, 4545187030026, 6605659701767, 6605693387270, 6606198669830, 6606232355335, 6743635526666, 6743637623819, 6743669212171, 6743671309322, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 70506183263239, 70506720134154, 70523464057862, 70524000928779, 72706284463110, 72706284463115, 72713830007814, 72714366878731, 72714907952135, 72714907952138, 72722487313415, 72723024184330, 74904768742406, 74904768742411, 74905307718663, 74905307718666, 74913392231431, 74913392231434, 74913931207686, 74913931207691, 77111842964486, 77111876518919, 77112379835403, 77112381932551, 77112381932554, 77112413389834, 77112415486982, 77112415486987, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105845811971076, 105845811971079, 108028095373828, 108028095374347, 108028095505415, 108028095505418, 108036177920516, 108036177921031, 108036718993925, 108036718994438, 108044835226629, 108044835226630, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110227118629381, 110227118629898, 110227118760966, 110227118760971, 110235203273221, 110235203273734, 110235742249476, 110235742249991, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140874961126403, 140874961126406, 140892208235522, 140892208235527, 141012936950788, 141012936950791, 141030184059909, 141030184059910, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 143075062326274, 143075062326279, 143082574316546, 143082574316551, 143083652260867, 143083652260870, 143091231491075, 143091231491078, 143212501279749, 143212501279750, 143220550140933, 143220550140934, 143221091214340, 143221091214343, 143229207315460, 143229207315463, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 145273546605572, 145273546605575, 145274085581829, 145274085581830, 145282136540165, 145282136540166, 145282675516420, 145282675516423, 145410985559045, 145410985559046, 145411524535300, 145411524535303, 145419575493636, 145419575493639, 145420114469893, 145420114469894, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step12 : ([8640463360, 70575440527361, 6609971445761, 70437480563201] : List ℕ).foldl keyStep stage8 = stage12 := by decide +kernel

set_option maxRecDepth 8192 in
def stage16 : List (ℕ × ℤ) := decodeTerms [0, 17280926721, 137975825419, 155256751114, 2199023388173, 2207646876163, 2207646877196, 2216304182274, 2336999212556, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2346163773954, 2346163774475, 2354280006667, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606198669830, 6606198801933, 6606232355335, 6606232356364, 6743635526666, 6743635658253, 6743637623819, 6743637755404, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 35184405906953, 35201653016072, 35322381731338, 35339628840459, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 37383429162508, 37392019097096, 37392019097101, 37400676271625, 37521404986893, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530535994889, 37530535994890, 37538652096010, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 70506183263239, 70506216949256, 70506720134154, 70506753820171, 70523464057862, 70523464058377, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 72705206519308, 72705240204813, 72705743390221, 72705777075724, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105570397193732, 105570397193737, 105690622723590, 105690622723593, 105707836147207, 105707836147208, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 107760796960260, 107760796960265, 107769420449285, 107769420449288, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step16 : ([17730162917636, 17592202953476, 1099511694086, 52776591885058] : List ℕ).foldl keyStep stage12 = stage16 := by decide +kernel

set_option maxRecDepth 8192 in
def stage20 : List (ℕ × ℤ) := decodeTerms [0, 17280926721, 137975825419, 155256751114, 2199023388173, 2207646876163, 2207646877196, 2216304182274, 2336999212556, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2346163773954, 2346163774475, 2354280006667, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606198669830, 6606198801933, 6606232355335, 6606232356364, 6743635526666, 6743635658253, 6743637623819, 6743637755404, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 11029576942081, 11029576942082, 11029577073664, 11029577073667, 13203809517571, 13203809517572, 13203843203586, 13203843203589, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13221022941186, 13221022941189, 13221023072771, 13221023072772, 13341248471042, 13341248471045, 13341282157059, 13341282157060, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 13358461894659, 13358461894660, 13358462026242, 13358462026245, 35184405906953, 35201653016072, 35322381731338, 35339628840459, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 37383429162508, 37392019097096, 37392019097101, 37400676271625, 37521404986893, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530535994889, 37530535994890, 37538652096010, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 70506183263239, 70506216949256, 70506720134154, 70506753820171, 70523464057862, 70523464058377, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 70782675845127, 70782675845640, 70782675977222, 70782675977225, 72705206519308, 72705240204813, 72705743390221, 72705777075724, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 72981699108870, 72981699109385, 72981699240967, 72981699240968, 72990322721286, 72990322721289, 72990322721799, 72990322721800, 72990322729479, 72990322729480, 72990322729990, 72990322729993, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 75180722356230, 75180722356745, 75180722364423, 75180722364936, 75180722488327, 75180722488328, 75180722496518, 75180722496521, 75189345976839, 75189345976840, 75189345977350, 75189345977353, 75189345985030, 75189345985033, 75189345985543, 75189345985544, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105570397193732, 105570397193737, 105690622723590, 105690622723593, 105707836147207, 105707836147208, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 105967047934470, 105967047934473, 105967048066055, 105967048066056, 107760796960260, 107760796960265, 107769420449285, 107769420449288, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 108166071198215, 108166071198216, 108166071329798, 108166071329801, 108174694810119, 108174694810120, 108174694810630, 108174694810633, 108174694818310, 108174694818313, 108174694818823, 108174694818824, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 110365094445575, 110365094445576, 110365094453766, 110365094453769, 110365094577158, 110365094577161, 110365094585351, 110365094585352, 110373718065670, 110373718065673, 110373718066183, 110373718066184, 110373718073863, 110373718073864, 110373718074374, 110373718074377, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 141151420022790, 141151420023303, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143350443286535, 143350443287046, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 145549466533895, 145549466534406, 145549466542086, 145549466542599, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 175921961633281, 175921961633284, 175939141502464, 175939141502469, 176059400586754, 176059400586757, 176076580455939, 176076580455940, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176196839540224, 176196839540227, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176214019409409, 176214019409410, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178129574823426, 178129574823429, 178138164758019, 178138164758020, 178267013776899, 178267013776900, 178275603711490, 178275603711493, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799, 187226315293184, 187226315293187, 187226315424769, 187226315424770]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step20 : ([35391337922563, 5514788471040, 87960980816640, 6601904758785] : List ℕ).foldl keyStep stage16 = stage20 := by decide +kernel

set_option maxRecDepth 8192 in
def stage24 : List (ℕ × ℤ) := decodeTerms [0, 8657438731, 17280926721, 17280927754, 137975825419, 146633263114, 155256751114, 155256752139, 414470635531, 414470636554, 2199023388173, 2207646876163, 2207646877196, 2207680694282, 2216304182274, 2216304183307, 2336999212556, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2345656518667, 2346163773954, 2346163774475, 2354280006667, 2354280007690, 2475515970061, 2475515970572, 2475515978252, 2475515978765, 2484139590156, 2484139590669, 2484139598349, 2484139598860, 2613493891596, 2613493892109, 2613493899274, 2613493899789, 2613493900299, 2613493900300, 2622117511690, 2622117511693, 2622117512203, 2622117512204, 2622117519883, 2622117519884, 2622117520394, 2622117520397, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 4674539225612, 4674539226125, 4674539233805, 4674539234316, 4683162845709, 4683162846220, 4683162853900, 4683162854413, 4812517146634, 4812517147149, 4812517147659, 4812517147660, 4812517154827, 4812517155340, 4812517155850, 4812517155853, 4821140767243, 4821140767244, 4821140767754, 4821140767757, 4821140775434, 4821140775437, 4821140775947, 4821140775948, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606198669830, 6606198801933, 6606232355335, 6606232356364, 6743635526666, 6743635658253, 6743637623819, 6743637755404, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 11029576942081, 11029576942082, 11029577073664, 11029577073667, 13203809517571, 13203809517572, 13203843203586, 13203843203589, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13221022941186, 13221022941189, 13221023072771, 13221023072772, 13341248471042, 13341248471045, 13341282157059, 13341282157060, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 13358461894659, 13358461894660, 13358462026242, 13358462026245, 17617957945351, 17617957945862, 17617991499782, 17617991500295, 17618494816262, 17618494816775, 17618528370695, 17618528371206, 35184405906953, 35193029527562, 35201653016072, 35201653016587, 35322381731338, 35331005351947, 35339628840459, 35339628840970, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 35598842724874, 35598842725387, 37383429162508, 37392019097096, 37392019097101, 37392052783115, 37400676271625, 37400676272138, 37521404986893, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530028607498, 37530535994889, 37530535994890, 37538652096010, 37538652096523, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37659888058892, 37659888059405, 37659888067085, 37659888067596, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37668511678989, 37668511679500, 37668511687180, 37668511687693, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 37797865980429, 37797865980940, 37797865988619, 37797865988620, 37797865989130, 37797865989133, 37806489600523, 37806489600524, 37806489601034, 37806489601037, 37806489608714, 37806489608717, 37806489609227, 37806489609228, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39858911314445, 39858911314956, 39858911322636, 39858911323149, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 39867534934540, 39867534935053, 39867534942733, 39867534943244, 39996889235979, 39996889235980, 39996889236490, 39996889236493, 39996889244170, 39996889244173, 39996889244683, 39996889244684, 40005512856074, 40005512856077, 40005512856587, 40005512856588, 40005512864267, 40005512864268, 40005512864778, 40005512864781, 70506183263239, 70506216949256, 70506720134154, 70506753820171, 70523464057862, 70523464058377, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 70782675845127, 70782675845640, 70782675977222, 70782675977225, 70783214813194, 70783214813707, 72705206519308, 72705240204813, 72705743390221, 72705777075724, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 72981699108870, 72981699109385, 72981699240967, 72981699240968, 72982238076939, 72982238077450, 72990322721286, 72990322721289, 72990322721799, 72990322721800, 72990322729479, 72990322729480, 72990322729990, 72990322729993, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 75180722356230, 75180722356745, 75180722364423, 75180722364936, 75180722488327, 75180722488328, 75180722496518, 75180722496521, 75181261324299, 75181261324810, 75181261332490, 75181261333003, 75189345976839, 75189345976840, 75189345977350, 75189345977353, 75189345985030, 75189345985033, 75189345985543, 75189345985544, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105570397193732, 105570397193737, 105690622723590, 105690622723593, 105707836147207, 105707836147208, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 105967047934470, 105967047934473, 105967048066055, 105967048066056, 107760796960260, 107760796960265, 107769420449285, 107769420449288, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 108166071198215, 108166071198216, 108166071329798, 108166071329801, 108174694810119, 108174694810120, 108174694810630, 108174694810633, 108174694818310, 108174694818313, 108174694818823, 108174694818824, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 110365094445575, 110365094445576, 110365094453766, 110365094453769, 110365094577158, 110365094577161, 110365094585351, 110365094585352, 110373718065670, 110373718065673, 110373718066183, 110373718066184, 110373718073863, 110373718073864, 110373718074374, 110373718074377, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 141151420022790, 141151420023303, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143350443286535, 143350443287046, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 145549466533895, 145549466534406, 145549466542086, 145549466542599, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 175921961633281, 175921961633284, 175939141502464, 175939141502469, 176059400586754, 176059400586757, 176076580455939, 176076580455940, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176196839540224, 176196839540227, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176214019409409, 176214019409410, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178129574823426, 178129574823429, 178138164758019, 178138164758020, 178267013776899, 178267013776900, 178275603711490, 178275603711493, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799, 187226315293184, 187226315293187, 187226315424769, 187226315424770]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step24 : ([8808978972675, 207235317765, 4328719365, 1237757985030] : List ℕ).foldl keyStep stage20 = stage24 := by decide +kernel

set_option maxRecDepth 8192 in
def stage28 : List (ℕ × ℤ) := decodeTerms [0, 8657438731, 17280926721, 17280927754, 137975825419, 146633263114, 155256751114, 155256752139, 414470635531, 414470636554, 2199023388173, 2207646876163, 2207646877196, 2207680694282, 2216304182274, 2216304183307, 2336999212556, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2345656518667, 2346163773954, 2346163774475, 2354280006667, 2354280007690, 2475515970061, 2475515970572, 2475515978252, 2475515978765, 2484139590156, 2484139590669, 2484139598349, 2484139598860, 2613493891596, 2613493892109, 2613493899274, 2613493899789, 2613493900299, 2613493900300, 2622117511690, 2622117511693, 2622117512203, 2622117512204, 2622117519883, 2622117519884, 2622117520394, 2622117520397, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 4674539225612, 4674539226125, 4674539233805, 4674539234316, 4683162845709, 4683162846220, 4683162853900, 4683162854413, 4812517146634, 4812517147149, 4812517147659, 4812517147660, 4812517154827, 4812517155340, 4812517155850, 4812517155853, 4821140767243, 4821140767244, 4821140767754, 4821140767757, 4821140775434, 4821140775437, 4821140775947, 4821140775948, 6597606639121, 6597606770192, 6597608736272, 6597608867345, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606196573712, 6606196704785, 6606198669830, 6606198670865, 6606198801933, 6606198801936, 6606232355335, 6606232356364, 6735045592592, 6735045723665, 6735047689745, 6735047820816, 6743635526666, 6743635527185, 6743635658253, 6743635658256, 6743637623819, 6743637624336, 6743637755404, 6743637755409, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 11029576942081, 11029576942082, 11029577073664, 11029577073667, 13203809517571, 13203809517572, 13203843203586, 13203843203589, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13221022941186, 13221022941189, 13221023072771, 13221023072772, 13341248471042, 13341248471045, 13341282157059, 13341282157060, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 13358461894659, 13358461894660, 13358462026242, 13358462026245, 17617957945351, 17617957945862, 17617991499782, 17617991500295, 17618494816262, 17618494816775, 17618528370695, 17618528371206, 35184405906953, 35193029527562, 35201653016072, 35201653016587, 35322381731338, 35331005351947, 35339628840459, 35339628840970, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 35598842724874, 35598842725387, 37383429162508, 37392019097096, 37392019097101, 37392052783115, 37400676271625, 37400676272138, 37521404986893, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530028607498, 37530535994889, 37530535994890, 37538652096010, 37538652096523, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37659888058892, 37659888059405, 37659888067085, 37659888067596, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37668511678989, 37668511679500, 37668511687180, 37668511687693, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 37797865980429, 37797865980940, 37797865988619, 37797865988620, 37797865989130, 37797865989133, 37806489600523, 37806489600524, 37806489601034, 37806489601037, 37806489608714, 37806489608717, 37806489609227, 37806489609228, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39858911314445, 39858911314956, 39858911322636, 39858911323149, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 39867534934540, 39867534935053, 39867534942733, 39867534943244, 39996889235979, 39996889235980, 39996889236490, 39996889236493, 39996889244170, 39996889244173, 39996889244683, 39996889244684, 40005512856074, 40005512856077, 40005512856587, 40005512856588, 40005512864267, 40005512864268, 40005512864778, 40005512864781, 70377435301895, 70377435301896, 70386025236486, 70386025236489, 70506183263239, 70506216949256, 70506720134154, 70506753820171, 70514874255366, 70514874255369, 70523464057862, 70523464058377, 70523464189959, 70523464189960, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 70782675845127, 70782675845640, 70782675977222, 70782675977225, 70783214813194, 70783214813707, 72576458557446, 72576458557449, 72585048492039, 72585048492040, 72705206519308, 72705240204813, 72705743390221, 72705777075724, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72713897510919, 72713897510920, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72722487445510, 72722487445513, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 72981699108870, 72981699109385, 72981699240967, 72981699240968, 72982238076939, 72982238077450, 72990322721286, 72990322721289, 72990322721799, 72990322721800, 72990322729479, 72990322729480, 72990322729990, 72990322729993, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 75180722356230, 75180722356745, 75180722364423, 75180722364936, 75180722488327, 75180722488328, 75180722496518, 75180722496521, 75181261324299, 75181261324810, 75181261332490, 75181261333003, 75189345976839, 75189345976840, 75189345977350, 75189345977353, 75189345985030, 75189345985033, 75189345985543, 75189345985544, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105561807390726, 105561807390729, 105570397193732, 105570397193737, 105570397325319, 105570397325320, 105690622723590, 105690622723593, 105699246344199, 105699246344200, 105707836147207, 105707836147208, 105707836278790, 105707836278793, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 105967047934470, 105967047934473, 105967048066055, 105967048066056, 106105025863685, 106105025863686, 106105025864196, 106105025864199, 107760796960260, 107760796960265, 107760830646279, 107760830646280, 107769420449285, 107769420449288, 107769420580870, 107769420580873, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107898269599750, 107898269599753, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 107906859534343, 107906859534344, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 108166071198215, 108166071198216, 108166071329798, 108166071329801, 108174694810119, 108174694810120, 108174694810630, 108174694810633, 108174694818310, 108174694818313, 108174694818823, 108174694818824, 108304049119236, 108304049119239, 108304049119749, 108304049119750, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 110365094445575, 110365094445576, 110365094453766, 110365094453769, 110365094577158, 110365094577161, 110365094585351, 110365094585352, 110373718065670, 110373718065673, 110373718066183, 110373718066184, 110373718073863, 110373718073864, 110373718074374, 110373718074377, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 141151420022790, 141151420023303, 141289397952516, 141289397952519, 141289397953029, 141289397953030, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143350443286535, 143350443287046, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 143488421208069, 143488421208070, 143488421208580, 143488421208583, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 145549466533895, 145549466534406, 145549466542086, 145549466542599, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 175921961633281, 175921961633284, 175939141502464, 175939141502469, 176059400586754, 176059400586757, 176076580455939, 176076580455940, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176196839540224, 176196839540227, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176214019409409, 176214019409410, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178129574823426, 178129574823429, 178138164758019, 178138164758020, 178267013776899, 178267013776900, 178275603711490, 178275603711493, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799, 187226315293184, 187226315293187, 187226315424769, 187226315424770, 317347617309187, 317347617309188, 317347617440258, 317347617440261, 317347619406338, 317347619406341, 317347619537411, 317347619537412, 330567560200706, 330567560200709, 330567560331779, 330567560331780, 330567562297859, 330567562297860, 330567562428930, 330567562428933]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step28 : ([3298803319560, 53052512931842, 35188717650947, 158673808654593] : List ℕ).foldl keyStep stage24 = stage28 := by decide +kernel

set_option maxRecDepth 8192 in
def stage32 : List (ℕ × ℤ) := decodeTerms [0, 8657438731, 17280926721, 17280927754, 137975825419, 146633263114, 155256751114, 155256752139, 414470635531, 414470636554, 2199023388173, 2207646876163, 2207646877196, 2207680694282, 2216304182274, 2216304183307, 2336999212556, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2345656518667, 2346163773954, 2346163774475, 2354280006667, 2354280007690, 2475515970061, 2475515970572, 2475515978252, 2475515978765, 2484139590156, 2484139590669, 2484139598349, 2484139598860, 2613493891596, 2613493892109, 2613493899274, 2613493899789, 2613493900299, 2613493900300, 2622117511690, 2622117511693, 2622117512203, 2622117512204, 2622117519883, 2622117519884, 2622117520394, 2622117520397, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 4674539225612, 4674539226125, 4674539233805, 4674539234316, 4683162845709, 4683162846220, 4683162853900, 4683162854413, 4812517146634, 4812517147149, 4812517147659, 4812517147660, 4812517154827, 4812517155340, 4812517155850, 4812517155853, 4821140767243, 4821140767244, 4821140767754, 4821140767757, 4821140775434, 4821140775437, 4821140775947, 4821140775948, 6597606639121, 6597606770192, 6597608736272, 6597608867345, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606196573712, 6606196704785, 6606198669830, 6606198670865, 6606198801933, 6606198801936, 6606232355335, 6606232356364, 6735045592592, 6735045723665, 6735047689745, 6735047820816, 6743635526666, 6743635527185, 6743635658253, 6743635658256, 6743637623819, 6743637624336, 6743637755404, 6743637755409, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 11029576942081, 11029576942082, 11029577073664, 11029577073667, 13203809517571, 13203809517572, 13203843203586, 13203843203589, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13221022941186, 13221022941189, 13221023072771, 13221023072772, 13341248471042, 13341248471045, 13341282157059, 13341282157060, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 13358461894659, 13358461894660, 13358462026242, 13358462026245, 17617957945351, 17617957945862, 17617991499782, 17617991500295, 17618494816262, 17618494816775, 17618528370695, 17618528371206, 22041872957441, 22041872957442, 22041873089024, 22041873089027, 35184405906953, 35193029527562, 35201653016072, 35201653016587, 35321811307027, 35321844861458, 35322348177938, 35322381731338, 35322381732371, 35331005351947, 35339628840459, 35339628840970, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 35598842724874, 35598842725387, 35736820654089, 35736820654090, 35736820654600, 35736820654603, 37383429162508, 37392019097096, 37392019097101, 37392052783115, 37400676271625, 37400676272138, 37520834562578, 37520868117011, 37521371433491, 37521404986893, 37521404987922, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530028607498, 37530535994889, 37530535994890, 37538652096010, 37538652096523, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37659888058892, 37659888059405, 37659888067085, 37659888067596, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37668511678989, 37668511679500, 37668511687180, 37668511687693, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 37797865980429, 37797865980940, 37797865988619, 37797865988620, 37797865989130, 37797865989133, 37806489600523, 37806489600524, 37806489601034, 37806489601037, 37806489608714, 37806489608717, 37806489609227, 37806489609228, 37935843909640, 37935843909643, 37935843910153, 37935843910154, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39858911314445, 39858911314956, 39858911322636, 39858911323149, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 39867534934540, 39867534935053, 39867534942733, 39867534943244, 39996889235979, 39996889235980, 39996889236490, 39996889236493, 39996889244170, 39996889244173, 39996889244683, 39996889244684, 40005512856074, 40005512856077, 40005512856587, 40005512856588, 40005512864267, 40005512864268, 40005512864778, 40005512864781, 70377435301895, 70377435301896, 70386025236486, 70386025236489, 70506183263239, 70506183395858, 70506216949256, 70506216950291, 70506720134154, 70506720266771, 70506753820171, 70506753821202, 70514874255366, 70514874255369, 70523464057862, 70523464058377, 70523464189959, 70523464189960, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 70782675845127, 70782675845640, 70782675977222, 70782675977225, 70783214813194, 70783214813707, 70921192742920, 70921192742923, 70921192743433, 70921192743434, 72576458557446, 72576458557449, 72585048492039, 72585048492040, 72705206519308, 72705206651411, 72705240204813, 72705240205842, 72705743390221, 72705743522322, 72705777075724, 72705777076755, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72713897510919, 72713897510920, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72722487445510, 72722487445513, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 72981699108870, 72981699109385, 72981699240967, 72981699240968, 72982238076939, 72982238077450, 72990322721286, 72990322721289, 72990322721799, 72990322721800, 72990322729479, 72990322729480, 72990322729990, 72990322729993, 73120215998473, 73120215998474, 73120215998984, 73120215998987, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 75180722356230, 75180722356745, 75180722364423, 75180722364936, 75180722488327, 75180722488328, 75180722496518, 75180722496521, 75181261324299, 75181261324810, 75181261332490, 75181261333003, 75189345976839, 75189345976840, 75189345977350, 75189345977353, 75189345985030, 75189345985033, 75189345985543, 75189345985544, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105561807390726, 105561807390729, 105570397193732, 105570397193737, 105570397325319, 105570397325320, 105690622723590, 105690622723593, 105699246344199, 105699246344200, 105707836147207, 105707836147208, 105707836278790, 105707836278793, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 105967047934470, 105967047934473, 105967048066055, 105967048066056, 106105025863685, 106105025863686, 106105025864196, 106105025864199, 107760796960260, 107760796960265, 107760830646279, 107760830646280, 107769420449285, 107769420449288, 107769420580870, 107769420580873, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107898269599750, 107898269599753, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 107906859534343, 107906859534344, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 108166071198215, 108166071198216, 108166071329798, 108166071329801, 108174694810119, 108174694810120, 108174694810630, 108174694810633, 108174694818310, 108174694818313, 108174694818823, 108174694818824, 108304049119236, 108304049119239, 108304049119749, 108304049119750, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 110365094445575, 110365094445576, 110365094453766, 110365094453769, 110365094577158, 110365094577161, 110365094585351, 110365094585352, 110373718065670, 110373718065673, 110373718066183, 110373718066184, 110373718073863, 110373718073864, 110373718074374, 110373718074377, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140746213165059, 140746213165060, 140754803099650, 140754803099653, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140883652118530, 140883652118533, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 140892242053123, 140892242053124, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 141151420022790, 141151420023303, 141289397952516, 141289397952519, 141289397953029, 141289397953030, 142945236420610, 142945236420613, 142953826355203, 142953826355204, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143082675374083, 143082675374084, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143091265308674, 143091265308677, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143350443286535, 143350443287046, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 143488421208069, 143488421208070, 143488421208580, 143488421208583, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 145549466533895, 145549466534406, 145549466542086, 145549466542599, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 175921961633281, 175921961633284, 175930585253890, 175930585253893, 175939141502464, 175939141502469, 175939175188483, 175939175188484, 176059400586754, 176059400586757, 176068024207363, 176068024207364, 176076580455939, 176076580455940, 176076614141954, 176076614141957, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176196839540224, 176196839540227, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176214019409409, 176214019409410, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178129574823426, 178129574823429, 178129608509443, 178129608509444, 178138164758019, 178138164758020, 178138198444034, 178138198444037, 178267013776899, 178267013776900, 178267047462914, 178267047462917, 178275603711490, 178275603711493, 178275637397507, 178275637397508, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799, 187226315293184, 187226315293187, 187226315424769, 187226315424770, 198238611309056, 198238611309059, 198238611440129, 198238611440130, 317347617309187, 317347617309188, 317347617440258, 317347617440261, 317347619406338, 317347619406341, 317347619537411, 317347619537412, 330567560200706, 330567560200709, 330567560331779, 330567560331780, 330567562297859, 330567562297860, 330567562428930, 330567562428933]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step32 : ([17660905653513, 70373106582529, 17868410327044, 11020936478720] : List ℕ).foldl keyStep stage28 = stage32 := by decide +kernel

set_option maxRecDepth 8192 in
def stage35 : List (ℕ × ℤ) := decodeTerms [0, 33950741, 8657438731, 8657439764, 17280926721, 17280927754, 137439350815, 137472905246, 137975825419, 137976221726, 138009775124, 138009776159, 146633263114, 146633264149, 155256751114, 155256752139, 414470635531, 414470636554, 2199023388173, 2199057206292, 2207646876163, 2207646877196, 2207680694282, 2207680695317, 2216304182274, 2216304183307, 2336462606366, 2336496160799, 2336999212556, 2336999477279, 2337033030677, 2337033031710, 2337540153347, 2337540154378, 2345622701066, 2345622701581, 2345656518667, 2345656519700, 2346163773954, 2346163774475, 2354280006667, 2354280007690, 2475515970061, 2475515970572, 2475515978252, 2475515978765, 2484139590156, 2484139590669, 2484139598349, 2484139598860, 2613493891596, 2613493892109, 2613493899274, 2613493899789, 2613493900299, 2613493900300, 2622117511690, 2622117511693, 2622117512203, 2622117512204, 2622117519883, 2622117519884, 2622117520394, 2622117520397, 4398585479173, 4398585611788, 4407209099780, 4407209100813, 4536024433674, 4536024565261, 4536563408900, 4536563409931, 4544648053771, 4544648054284, 4545187029509, 4545187030026, 4674539225612, 4674539226125, 4674539233805, 4674539234316, 4683162845709, 4683162846220, 4683162853900, 4683162854413, 4812517146634, 4812517147149, 4812517147659, 4812517147660, 4812517154827, 4812517155340, 4812517155850, 4812517155853, 4821140767243, 4821140767244, 4821140767754, 4821140767757, 4821140775434, 4821140775437, 4821140775947, 4821140775948, 6597606639121, 6597606770192, 6597608736272, 6597608867345, 6605659701767, 6605659833868, 6605693387270, 6605693388301, 6606196573712, 6606196704785, 6606198669830, 6606198670865, 6606198801933, 6606198801936, 6606232355335, 6606232356364, 6735045592592, 6735045723665, 6735047689745, 6735047820816, 6743635526666, 6743635527185, 6743635658253, 6743635658256, 6743637623819, 6743637624336, 6743637755404, 6743637755409, 6743669212171, 6743669212684, 6743671309322, 6743671309837, 11029576942081, 11029576942082, 11029577073664, 11029577073667, 13203809517571, 13203809517572, 13203843203586, 13203843203589, 13219942891523, 13219942892038, 13219943023106, 13219943023111, 13220481859588, 13220481860103, 13220481991173, 13220481991174, 13221022941186, 13221022941189, 13221023072771, 13221023072772, 13341248471042, 13341248471045, 13341282157059, 13341282157060, 13358459789314, 13358459789317, 13358459920899, 13358459920900, 13358461894659, 13358461894660, 13358462026242, 13358462026245, 17617957945351, 17617957945862, 17617991499782, 17617991500295, 17618494816262, 17618494816775, 17618528370695, 17618528371206, 22041872957441, 22041872957442, 22041873089024, 22041873089027, 35184405906953, 35184406039572, 35193029527562, 35193029528597, 35201653016072, 35201653016587, 35321811307027, 35321811439646, 35321844861458, 35321844994079, 35322348177938, 35322348310559, 35322381731338, 35322381732371, 35322381863957, 35322381864990, 35331005351947, 35331005352980, 35339628840459, 35339628840970, 35460325835273, 35460325835786, 35460359652872, 35460359652875, 35477606761480, 35477606761483, 35477606761993, 35477606761994, 35598842724874, 35598842725387, 35736820654089, 35736820654090, 35736820654600, 35736820654603, 37383429162508, 37383429295125, 37392019097096, 37392019097101, 37392052783115, 37392052784148, 37400676271625, 37400676272138, 37520834562578, 37520834695199, 37520868117011, 37520868249630, 37521371433491, 37521371566110, 37521404986893, 37521404987922, 37521405119508, 37521405120543, 37521946060296, 37521946060299, 37529994921483, 37529994921484, 37530028607498, 37530028608533, 37530535994889, 37530535994890, 37538652096010, 37538652096523, 37659351196168, 37659351196683, 37659385013769, 37659385013770, 37659888058892, 37659888059405, 37659888067085, 37659888067596, 37667972710920, 37667972711435, 37667972843017, 37667972843018, 37667974816265, 37667974816778, 37667974948360, 37667974948363, 37668511678989, 37668511679500, 37668511687180, 37668511687693, 37676630017033, 37676630017034, 37676630017544, 37676630017547, 37797865980429, 37797865980940, 37797865988619, 37797865988620, 37797865989130, 37797865989133, 37806489600523, 37806489600524, 37806489601034, 37806489601037, 37806489608714, 37806489608717, 37806489609227, 37806489609228, 37935843909640, 37935843909643, 37935843910153, 37935843910154, 39582991386120, 39582991386125, 39591581320713, 39591581320716, 39720430339595, 39720430339596, 39720969315849, 39720969315850, 39729020274186, 39729020274189, 39729559250440, 39729559250443, 39858372346376, 39858372346891, 39858374451721, 39858374452234, 39858406163977, 39858406163978, 39858408269320, 39858408269323, 39858911314445, 39858911314956, 39858911322636, 39858911323149, 39866995966473, 39866995966986, 39866996098568, 39866996098571, 39866998071816, 39866998072331, 39866998203913, 39866998203914, 39867534934540, 39867534935053, 39867534942733, 39867534943244, 39996889235979, 39996889235980, 39996889236490, 39996889236493, 39996889244170, 39996889244173, 39996889244683, 39996889244684, 40005512856074, 40005512856077, 40005512856587, 40005512856588, 40005512864267, 40005512864268, 40005512864778, 40005512864781, 70377435301895, 70377435301896, 70386025236486, 70386025236489, 70506183263239, 70506183395858, 70506216949256, 70506216950291, 70506720134154, 70506720266771, 70506753820171, 70506753821202, 70514874255366, 70514874255369, 70523464057862, 70523464058377, 70523464189959, 70523464189960, 70524000928779, 70524000929290, 70644698055688, 70644698055691, 70644731741705, 70644731741706, 70661978850313, 70661978850314, 70661978850824, 70661978850827, 70782675845127, 70782675845640, 70782675977222, 70782675977225, 70783214813194, 70783214813707, 70921192742920, 70921192742923, 70921192743433, 70921192743434, 72576458557446, 72576458557449, 72585048492039, 72585048492040, 72705206519308, 72705206651411, 72705240204813, 72705240205842, 72705743390221, 72705743522322, 72705777075724, 72705777076755, 72706284463110, 72706284463115, 72706318149129, 72706318149130, 72713830007814, 72713830008333, 72713830139401, 72713830139404, 72713897510919, 72713897510920, 72714366878731, 72714366879244, 72714367010314, 72714367010317, 72714907952135, 72714907952138, 72714908083720, 72714908083723, 72722487313415, 72722487313928, 72722487445510, 72722487445513, 72723024184330, 72723024184843, 72843723416585, 72843723416586, 72843757102600, 72843757102603, 72852344800265, 72852344800266, 72852344931848, 72852344931851, 72852346905608, 72852346905611, 72852347037193, 72852347037194, 72861002105864, 72861002105867, 72861002106377, 72861002106378, 72981699108870, 72981699109385, 72981699240967, 72981699240968, 72982238076939, 72982238077450, 72990322721286, 72990322721289, 72990322721799, 72990322721800, 72990322729479, 72990322729480, 72990322729990, 72990322729993, 73120215998473, 73120215998474, 73120215998984, 73120215998987, 74904768742406, 74904768742411, 74904802428425, 74904802428426, 74905307718663, 74905307718666, 74905341404680, 74905341404683, 74913392231431, 74913392231434, 74913392363016, 74913392363019, 74913931207686, 74913931207691, 74913931339273, 74913931339274, 75042744566793, 75042744566794, 75042746672136, 75042746672139, 75042778252808, 75042778252811, 75042780358153, 75042780358154, 75051368055816, 75051368055819, 75051368187401, 75051368187402, 75051370161161, 75051370161162, 75051370292744, 75051370292747, 75180722356230, 75180722356745, 75180722364423, 75180722364936, 75180722488327, 75180722488328, 75180722496518, 75180722496521, 75181261324299, 75181261324810, 75181261332490, 75181261333003, 75189345976839, 75189345976840, 75189345977350, 75189345977353, 75189345985030, 75189345985033, 75189345985543, 75189345985544, 77111842964486, 77111842965005, 77111876518919, 77111876519436, 77112379835403, 77112379835916, 77112381932551, 77112381932554, 77112413389834, 77112413390349, 77112415486982, 77112415486987, 105553183770117, 105553183770120, 105561807390726, 105561807390729, 105570397193732, 105570397193737, 105570397325319, 105570397325320, 105690622723590, 105690622723593, 105699246344199, 105699246344200, 105707836147207, 105707836147208, 105707836278790, 105707836278793, 105828531044869, 105828531045386, 105828531176454, 105828531176459, 105828598547972, 105828598547975, 105829070012936, 105829070013451, 105829070144521, 105829070144522, 105845811971076, 105845811971079, 105845811971589, 105845811971590, 105967047934470, 105967047934473, 105967048066055, 105967048066056, 106105025863685, 106105025863686, 106105025864196, 106105025864199, 107760796960260, 107760796960265, 107760830646279, 107760830646280, 107769420449285, 107769420449288, 107769420580870, 107769420580873, 107890723923460, 107890723923463, 107898235913735, 107898235913736, 107898269599750, 107898269599753, 107899313858053, 107899313858054, 107906859402758, 107906859402761, 107906859534343, 107906859534344, 108028095373828, 108028095373833, 108028095505415, 108028095505416, 108028162876933, 108028162876934, 108036177920516, 108036177921031, 108036211738117, 108036211738118, 108036716888585, 108036716889096, 108036718993925, 108036718993928, 108036718994438, 108036718994441, 108036752811524, 108036752811527, 108044835226629, 108044835226630, 108044835227140, 108044835227143, 108166071198215, 108166071198216, 108166071329798, 108166071329801, 108174694810119, 108174694810120, 108174694810630, 108174694810633, 108174694818310, 108174694818313, 108174694818823, 108174694818824, 108304049119236, 108304049119239, 108304049119749, 108304049119750, 109951769249284, 109951769249289, 109960359183877, 109960359183880, 110089208202759, 110089208202760, 110089747179013, 110089747179014, 110097798137350, 110097798137353, 110098337113604, 110098337113607, 110226579653124, 110226579653643, 110226579784711, 110226579784714, 110226647156229, 110226647156230, 110227116524041, 110227116524554, 110227116655624, 110227116655627, 110227118629381, 110227118629384, 110227118760966, 110227118760969, 110227186132484, 110227186132487, 110235203273221, 110235203273734, 110235237090820, 110235237090823, 110235740144136, 110235740144649, 110235742249476, 110235742249481, 110235742249991, 110235742249992, 110235776067077, 110235776067078, 110365094445575, 110365094445576, 110365094453766, 110365094453769, 110365094577158, 110365094577161, 110365094585351, 110365094585352, 110373718065670, 110373718065673, 110373718066183, 110373718066184, 110373718073863, 110373718073864, 110373718074374, 110373718074377, 112434190746118, 112434190746635, 112434190877703, 112434190877706, 112434192843271, 112434192843786, 112434192974854, 112434192974859, 112434224431623, 112434224432134, 112434226528774, 112434226529287, 119048473936388, 119048473936391, 119048474067461, 119048474067462, 119048476033541, 119048476033542, 119048476164612, 119048476164615, 140746213165059, 140746213165060, 140754803099650, 140754803099653, 140874961126403, 140874961126406, 140874994812420, 140874994812423, 140883652118530, 140883652118533, 140892208235522, 140892208235527, 140892208236037, 140892208236038, 140892242053123, 140892242053124, 141012936950788, 141012936950791, 141012970636805, 141012970636806, 141030184059909, 141030184059910, 141030184060420, 141030184060423, 141150881054723, 141150881055236, 141150914872322, 141150914872325, 141151420022790, 141151420023303, 141289397952516, 141289397952519, 141289397953029, 141289397953030, 142945236420610, 142945236420613, 142953826355203, 142953826355204, 143075062326274, 143075062326279, 143075096012293, 143075096012294, 143082574316546, 143082574316551, 143082608002565, 143082608002566, 143082675374083, 143082675374084, 143083652260867, 143083652260870, 143083685946884, 143083685946887, 143091231491075, 143091231491078, 143091231491588, 143091231491591, 143091265308674, 143091265308677, 143212501279749, 143212501279750, 143212534965764, 143212534965767, 143220550140933, 143220550140934, 143220583826948, 143220583826951, 143221091214340, 143221091214343, 143221124900357, 143221124900358, 143229207315460, 143229207315463, 143229207315973, 143229207315974, 143349906415618, 143349906416133, 143349940233219, 143349940233220, 143350443286535, 143350443287046, 143358527930882, 143358527930885, 143358528062467, 143358528062468, 143358530036227, 143358530036228, 143358530167810, 143358530167813, 143488421208069, 143488421208070, 143488421208580, 143488421208583, 145273546605572, 145273546605575, 145273580291589, 145273580291590, 145274085581829, 145274085581830, 145274119267844, 145274119267847, 145282136540165, 145282136540166, 145282170226180, 145282170226183, 145282675516420, 145282675516423, 145282709202437, 145282709202438, 145410985559045, 145410985559046, 145411019245060, 145411019245063, 145411524535300, 145411524535303, 145411558221317, 145411558221318, 145419575493636, 145419575493639, 145419609179653, 145419609179654, 145420114469893, 145420114469894, 145420148155908, 145420148155911, 145548927565828, 145548927566341, 145548929671173, 145548929671684, 145549466533895, 145549466534406, 145549466542086, 145549466542599, 154370823946242, 154370823946245, 154370824077827, 154370824077828, 154370826051587, 154370826051588, 154370826183170, 154370826183173, 175921961633281, 175921961633284, 175930585253890, 175930585253893, 175939141502464, 175939141502469, 175939175188483, 175939175188484, 176059400586754, 176059400586757, 176068024207363, 176068024207364, 176076580455939, 176076580455940, 176076614141954, 176076614141957, 176196738482689, 176196738483206, 176196772168706, 176196772168711, 176196839540224, 176196839540227, 176197275353604, 176197275354119, 176197309039621, 176197309039622, 176214019277824, 176214019277827, 176214019409409, 176214019409410, 176335253275138, 176335253275141, 176335286961155, 176335286961156, 178129574823426, 178129574823429, 178129608509443, 178129608509444, 178138164758019, 178138164758020, 178138198444034, 178138198444037, 178267013776899, 178267013776900, 178267047462914, 178267047462917, 178275603711490, 178275603711493, 178275637397507, 178275637397508, 178396839682562, 178396839682565, 178396873368579, 178396873368580, 178404385227266, 178404385227783, 178404385358851, 178404385358854, 178404922098181, 178404922098694, 178404922229764, 178404922229767, 178405463171587, 178405463171588, 178405463303170, 178405463303173, 178534278636035, 178534278636036, 178534312322050, 178534312322053, 178542900019715, 178542900019716, 178542900151298, 178542900151301, 178542902125058, 178542902125061, 178542902256643, 178542902256644, 182802398183942, 182802398184455, 182802431738375, 182802431738886, 182802935054855, 182802935055366, 182802968609286, 182802968609799, 187226315293184, 187226315293187, 187226315424769, 187226315424770, 198238611309056, 198238611309059, 198238611440129, 198238611440130, 317347617309187, 317347617309188, 317347617440258, 317347617440261, 317347619406338, 317347619406341, 317347619537411, 317347619537412, 330567560200706, 330567560200709, 330567560331779, 330567560331780, 330567562297859, 330567562297860, 330567562428930, 330567562428933, 528866703573505, 528866703573506, 528866703704576, 528866703704579]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem step35 : ([16975370, 264433351786752, 68719675407] : List ℕ).foldl keyStep stage32 = stage35 := by decide +kernel

theorem packed_checked : packedTerms = stage35 := by
  have hk : moveKeys = [1103823438081,2199292739586,1168770076673,3302829850883] ++ [88098369241344,52914265522434,35253091631619,68987912709] ++ [8640463360,70575440527361,6609971445761,70437480563201] ++ [17730162917636,17592202953476,1099511694086,52776591885058] ++ [35391337922563,5514788471040,87960980816640,6601904758785] ++ [8808978972675,207235317765,4328719365,1237757985030] ++ [3298803319560,53052512931842,35188717650947,158673808654593] ++ [17660905653513,70373106582529,17868410327044,11020936478720] ++ [16975370,264433351786752,68719675407] := rfl
  rw [packedTerms, hk]
  simp only [List.foldl_append, step4, step8, step12, step16, step20, step24, step28, step32, step35]

end A228262Proof

namespace A228262Proof

/-- Integer coefficients in increasing degree, evaluated by Horner's rule. -/
def evalCo (t : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: p => a + t * evalCo t p

def plusCo : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plusCo p q

theorem eval_plusCo (t : ℤ) (p q : List ℤ) :
    evalCo t (plusCo p q) = evalCo t p + evalCo t q := by
  induction p generalizing q with
  | nil => simp [plusCo, evalCo]
  | cons a p ih =>
    cases q with
    | nil => simp [plusCo, evalCo]
    | cons b q => simp only [plusCo, evalCo, ih]; ring

theorem eval_scaleCo (t c : ℤ) (p : List ℤ) :
    evalCo t (p.map (c * ·)) = c * evalCo t p := by
  induction p with
  | nil => simp [evalCo]
  | cons a p ih => simp only [List.map_cons, evalCo, ih]; ring

def factCo : List ℕ → List ℤ
  | [] => [1]
  | d :: ds => let p := factCo ds
               plusCo (p.map (((1 : ℤ) - d) * ·)) (0 :: p)

def evalWidths (n : ℕ) (ds : List ℕ) : ℤ :=
  (ds.map fun d => ((n + 1 - d : ℕ) : ℤ)).prod

theorem eval_factCo (n : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ n + 1) :
    evalWidths n ds = evalCo n (factCo ds) := by
  induction ds with
  | nil => simp [evalWidths, factCo, evalCo]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    simp only [factCo, eval_plusCo, eval_scaleCo, evalCo, zero_add]
    change ((n + 1 - d : ℕ) : ℤ) * evalWidths n ds = _
    rw [ht, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
    ring

end A228262Proof

namespace A228262Proof

/-! For a width tuple d the box contributes the product of max(0,n+1-dᵢ).
Sorting the six coordinates collects boxes with equal cardinalities.
Above the largest width these are ordinary degree-six polynomials. -/

def weights : List (List ℕ × ℤ) :=
  [([0,0,0,0,0,0], 1),
   ([0,0,1,1,2,2], -1),
   ([0,0,1,1,2,5], -2),
   ([0,0,1,1,3,3], -1),
   ([0,0,1,1,3,6], -2),
   ([0,0,1,3,3,8], -2),
   ([0,0,1,3,6,10], -2),
   ([0,0,1,3,8,15], -2),
   ([0,0,2,2,3,3], -1),
   ([0,0,3,3,4,5], -2),
   ([0,1,1,2,2,3], -2),
   ([0,1,1,2,3,4], -2),
   ([0,1,1,2,5,9], -2),
   ([0,1,1,3,3,6], 4),
   ([0,1,1,3,3,8], 8),
   ([0,1,1,3,6,10], 4),
   ([0,1,1,3,8,15], 8),
   ([0,1,2,2,3,5], 4),
   ([0,1,2,2,3,6], 4),
   ([0,1,2,2,5,9], 4),
   ([0,1,2,3,3,8], -4),
   ([0,1,2,3,4,5], -2),
   ([0,1,2,3,5,6], -2),
   ([0,1,2,3,5,9], -2),
   ([0,1,2,3,6,10], 2),
   ([0,1,2,3,8,15], -4),
   ([0,2,2,3,3,3], -2),
   ([0,2,3,3,3,4], 4),
   ([0,2,3,3,3,6], -2),
   ([0,2,3,3,4,5], 12),
   ([0,2,3,3,6,10], -2),
   ([0,3,3,4,4,5], -4),
   ([1,1,1,1,1,1], -1),
   ([1,1,1,1,2,2], -1),
   ([1,1,1,1,3,3], 2),
   ([1,1,1,1,3,6], 4),
   ([1,1,1,2,2,4], -2),
   ([1,1,1,2,2,5], 4),
   ([1,1,1,2,5,9], 4),
   ([1,1,1,3,3,6], -4),
   ([1,1,1,3,3,8], -8),
   ([1,1,1,3,8,15], -8),
   ([1,1,2,2,2,2], 2),
   ([1,1,2,2,2,5], 4),
   ([1,1,2,2,3,3], 3),
   ([1,1,2,2,3,4], 8),
   ([1,1,2,2,3,6], -8),
   ([1,1,2,2,4,5], -2),
   ([1,1,2,2,5,5], -2),
   ([1,1,2,2,5,9], -10),
   ([1,1,2,3,3,6], -8),
   ([1,1,2,3,3,8], 8),
   ([1,1,2,3,4,5], 4),
   ([1,1,2,3,5,6], 4),
   ([1,1,2,3,5,9], 4),
   ([1,1,2,3,6,10], -8),
   ([1,1,2,3,8,15], 8),
   ([1,1,3,3,4,5], 4),
   ([1,1,3,3,4,6], 4),
   ([1,1,4,4,4,5], -2),
   ([1,1,4,4,5,5], 4),
   ([1,1,4,4,5,6], -2),
   ([1,2,2,2,3,5], -12),
   ([1,2,2,2,3,6], 4),
   ([1,2,2,2,5,5], 4),
   ([1,2,2,2,5,9], 4),
   ([1,2,2,3,3,4], 2),
   ([1,2,2,3,3,6], 8),
   ([1,2,2,3,3,8], -2),
   ([1,2,2,3,4,5], -2),
   ([1,2,2,3,5,6], -2),
   ([1,2,2,3,5,9], -2),
   ([1,2,2,3,6,10], 4),
   ([1,2,2,3,8,15], -2),
   ([1,2,3,3,3,3], 4),
   ([1,2,3,3,3,4], -4),
   ([1,2,3,3,3,5], -8),
   ([1,2,3,3,3,6], 4),
   ([1,2,3,3,4,4], -6),
   ([1,2,3,3,4,5], -12),
   ([1,2,3,3,4,6], -16),
   ([1,2,3,3,6,10], 4),
   ([1,2,3,4,4,4], 4),
   ([1,2,3,4,4,5], -2),
   ([1,2,4,4,4,5], 8),
   ([1,2,4,4,5,5], -16),
   ([1,2,4,4,5,6], 8),
   ([1,3,3,3,4,4], 4),
   ([1,3,3,3,4,5], -8),
   ([1,3,3,3,4,6], 8),
   ([1,3,3,4,4,4], -10),
   ([1,3,3,4,4,5], 12),
   ([1,3,4,4,4,4], 4),
   ([1,3,4,4,4,5], -6),
   ([1,3,4,4,5,5], 8),
   ([1,3,4,4,5,6], -4),
   ([2,2,2,2,2,4], 4),
   ([2,2,2,2,2,5], -4),
   ([2,2,2,2,3,3], -1),
   ([2,2,2,2,3,4], -4),
   ([2,2,2,2,3,6], -4),
   ([2,2,2,2,4,4], -2),
   ([2,2,2,2,4,5], 4),
   ([2,2,2,2,5,5], -2),
   ([2,2,2,3,3,5], 2),
   ([2,2,2,3,3,6], 4),
   ([2,2,3,3,3,3], 4),
   ([2,2,3,3,3,4], -14),
   ([2,2,3,3,3,5], 12),
   ([2,2,3,3,3,6], -4),
   ([2,2,3,3,4,4], 12),
   ([2,2,3,3,4,5], -8),
   ([2,2,3,3,4,6], 16),
   ([2,2,3,3,6,10], -2),
   ([2,2,3,4,4,4], -8),
   ([2,2,3,4,4,5], 4),
   ([2,2,4,4,4,5], -8),
   ([2,2,4,4,5,5], 16),
   ([2,2,4,4,5,6], -8),
   ([2,3,3,3,3,3], -4),
   ([2,3,3,3,3,4], -4),
   ([2,3,3,3,3,5], 8),
   ([2,3,3,3,4,4], -6),
   ([2,3,3,3,4,5], 12),
   ([2,3,3,3,4,6], -16),
   ([2,3,3,4,4,4], 24),
   ([2,3,3,4,4,5], -14),
   ([2,3,4,4,4,4], -8),
   ([2,3,4,4,4,5], 12),
   ([2,3,4,4,5,5], -16),
   ([2,3,4,4,5,6], 8),
   ([3,3,3,3,3,3], -2),
   ([3,3,3,3,3,4], 12),
   ([3,3,3,3,3,5], -8),
   ([3,3,3,3,4,4], -2),
   ([3,3,3,3,4,6], 4),
   ([3,3,3,4,4,4], -10),
   ([3,3,3,4,4,5], 4),
   ([3,3,4,4,4,4], 4),
   ([3,3,4,4,4,5], -4),
   ([3,3,4,4,5,5], 4),
   ([3,3,4,4,5,6], -2)]

def evalTerms (n : ℕ) (w : List (List ℕ × ℤ)) : ℤ :=
  (w.map fun t => t.2 * evalWidths n t.1).sum

def termsCo : List (List ℕ × ℤ) → List ℤ
  | [] => []
  | (ds, c) :: w => plusCo ((factCo ds).map (c * ·)) (termsCo w)

theorem eval_termsCo (n : ℕ) (w : List (List ℕ × ℤ))
    (h : ∀ t ∈ w, ∀ d ∈ t.1, d ≤ n + 1) :
    evalTerms n w = evalCo n (termsCo w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨ds, c⟩ := t
    have hd : ∀ d ∈ ds, d ≤ n + 1 := h (ds, c) (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    change c * evalWidths n ds + evalTerms n w = _
    rw [termsCo, eval_plusCo, eval_scaleCo, eval_factCo n ds hd, ht]

def predicted (n : ℕ) : ℤ :=
  if n = 0 then 1 else if n = 1 then 63 else if n = 2 then 621 else
  if n = 3 then 2511 else if n = 4 then 6419 else
    112 * (n : ℤ)^3 - 34 * (n : ℤ)^2 - 38 * n - 13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem weightsBound : ∀ t ∈ weights, ∀ d ∈ t.1, d ≤ 15 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem weightsCoeff : termsCo weights = [-13,-38,-34,112,0,0,0] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem weightsSmall : ∀ k : Fin 15, evalTerms k weights = predicted k := by decide

theorem weightsFormula (n : ℕ) : evalTerms n weights = predicted n := by
  by_cases hn : n < 15
  · exact weightsSmall ⟨n, hn⟩
  · rw [eval_termsCo n weights (fun t ht d hd => by
      have := weightsBound t ht d hd
      omega), weightsCoeff]
    simp [evalCo, predicted, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
    ring

end A228262Proof

namespace A228262Proof

def sortedWidths (b : Box) : List ℕ :=
  (List.ofFn (fun i : Fin 6 => (b i).1 + (b i).2)).insertionSort (· ≤ ·)

theorem volume_widths (n : ℕ) (b : Box) : boxVolume n b = evalWidths n (sortedWidths b) := by
  let g : ℕ → ℤ := fun d => ((n+1-d : ℕ) : ℤ)
  have hp := ((List.perm_insertionSort (· ≤ ·) (List.ofFn (fun i : Fin 6 => (b i).1 + (b i).2))).map g).prod_eq
  unfold evalWidths sortedWidths
  change _ = (List.map g _).prod
  rw [hp, List.map_ofFn, List.prod_ofFn]
  rfl

def widthTerms (cs : List (ℕ × ℤ)) : List (List ℕ × ℤ) :=
  normW (fun a b => decide (a ≤ b)) (cs.map (fun p => (sortedWidths (readBox p.1), p.2)))

theorem widthTerms_eval (n : ℕ) (cs : List (ℕ × ℤ)) :
    wValue (fun k => boxVolume n (readBox k)) cs = evalTerms n (widthTerms cs) := by
  change _ = wValue (evalWidths n) (normW _ _)
  rw [normW_value]
  simp [wValue, List.map_map, Function.comp_def, volume_widths]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem actualWidths : widthTerms stage35 = weights := by decide +kernel

theorem count_formula (n : ℕ) : (OMA.S_oeis_a228262.a n : ℤ) = predicted n := by
  rw [eq_aBox, canonical, boxTerms_count, packed_agrees, packed_checked,
    widthTerms_eval, actualWidths, weightsFormula]

end A228262Proof

namespace A228262Proof

open OMA.S_oeis_a228262 PowerSeries

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem conclusion (counted : ∀ n : ℕ, (a n : ℤ) =
    if n=0 then 1 else if n=1 then 63 else if n=2 then 621 else
    if n=3 then 2511 else if n=4 then 6419 else
      112 * (n : ℤ)^3 - 34*(n : ℤ)^2 - 38*n - 13) :
    type_of% @OMA.S_oeis_a228262.main := by
  have cubic (n : ℕ) (hn : n > 4) : (a n : ℤ) =
      112 * (n : ℤ)^3 - 34*(n : ℤ)^2 - 38*n - 13 := by
    rw [counted]
    simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega)]
  have recA (n : ℕ) (hn : n > 8) : (a n : ℤ) =
      4 * a (n-1) - 6 * a (n-2) + 4 * a (n-3) - a (n-4) := by
    rw [cubic n (by omega), cubic (n-1) (by omega), cubic (n-2) (by omega),
      cubic (n-3) (by omega), cubic (n-4) (by omega)]
    simp only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
      Nat.cast_ofNat, Nat.cast_one]
    ring
  refine ⟨cubic, ?_, recA⟩
  let S : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n : ℚ)
  change S * _ = _
  have expandL : S * (1-X)^4 = S - C (4 : ℚ) * (S*X^1) + C (6 : ℚ) * (S*X^2) -
      C (4 : ℚ) * (S*X^3) + S*X^4 := by simp only [map_ofNat]; ring
  have expandR : (X : PowerSeries ℚ) * (63 + 369*X + 405*X^2 - 151*X^3 -
      84*X^4 + 30*X^5 + 80*X^6 - 40*X^7) =
      C (63 : ℚ) * X^1 + C (369 : ℚ) * X^2 + C (405 : ℚ) * X^3 -
      C (151 : ℚ) * X^4 - C (84 : ℚ) * X^5 + C (30 : ℚ) * X^6 +
      C (80 : ℚ) * X^7 - C (40 : ℚ) * X^8 := by simp only [map_ofNat]; ring
  rw [expandL, expandR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, S, coeff_mk]
  by_cases hn : n ≤ 8
  · have small (m : ℕ) : (a m : ℚ) =
        ((if m=0 then 1 else if m=1 then 63 else if m=2 then 621 else
        if m=3 then 2511 else if m=4 then 6419 else
          112 * (m : ℤ)^3 - 34*(m : ℤ)^2 - 38*m - 13 : ℤ) : ℚ) := by
      exact_mod_cast counted m
    simp only [small]
    interval_cases n <;> norm_num
  · have hrec : (a n : ℚ) = 4 * a (n-1) - 6 * a (n-2) + 4 * a (n-3) - a (n-4) := by
      exact_mod_cast recA n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linarith

end A228262Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a228262.main := by
  exact A228262Proof.conclusion A228262Proof.count_formula
