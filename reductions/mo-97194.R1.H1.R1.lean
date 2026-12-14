import OMAReductions.R_mo_97194_R1
import Mathlib

/-! Credit: @gearashi. This refines the circulant step of @mfmiami's reduction.
Every unit difference gives a Hamilton cycle by translation, so any directions
left outside a switching construction can be filled in independently.

In order nine, multiplication by units reduces the sixteen connection sets
to four representatives: {1,2,3,4}, {1,2,3,5}, {1,3,4,7}, and {1,4,6,7}.
The table records the resulting permutations for all sixteen orientations.
Lean checks their bijectivity, arc directions, disjointness, and full orbits. -/

namespace OMA.R_mo_97194_R1_H1_R1
open Finset Equiv
open scoped Classical

/-- Distinct outgoing differences at each vertex and transitivity of each permutation
give an arc partition into directed Hamilton cycles. -/
private def Factors {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : Prop :=
  ∃ f : S → Perm (ZMod n), (∀ i x, f i x-x ∈ S) ∧
    (∀ i j x, i ≠ j → f i x ≠ f j x) ∧ ∀ i z, ∃ m : ℕ, (f i ^ m) 0 = z

private theorem reaches {n : ℕ} [NeZero n] {d : ZMod n} (unit : IsUnit d) (z : ZMod n) :
    ∃ m : ℕ, (Equiv.addRight d ^ m) 0 = z := by
  obtain ⟨u,rfl⟩ := unit
  refine ⟨(z * (↑u⁻¹ : ZMod n)).val, ?_⟩
  simp [mul_assoc]

private theorem extend {n : ℕ} [NeZero n] {R S : Finset (ZMod n)} (sub : R ⊆ S)
    (units : ∀ d ∈ S, d ∉ R → IsUnit d) (fac : Factors R) : Factors S := by
  classical
  obtain ⟨g,arcs,separate,reach⟩ := fac
  let f (i : S) := if h : i.val ∈ R then g ⟨i.val,h⟩ else Equiv.addRight i.val
  refine ⟨f,?_,?_,?_⟩
  · intro i x
    by_cases h : i.val ∈ R
    · simpa [f,h] using sub (arcs ⟨i.val,h⟩ x)
    · simp [f,h]
  · intro i j x ne eq
    by_cases hi : i.val ∈ R <;> by_cases hj : j.val ∈ R
    · exact separate ⟨i,hi⟩ ⟨j,hj⟩ x
        (fun e => ne (Subtype.ext (congrArg (fun z : R => z.val) e))) (by simpa [f,hi,hj] using eq)
    · have h := arcs ⟨i.val,hi⟩ x
      have e : g ⟨i.val,hi⟩ x = x+j.val := by simpa [f,hi,hj] using eq
      simp [e,hj] at h
    · have h := arcs ⟨j.val,hj⟩ x
      have e : g ⟨j.val,hj⟩ x = x+i.val := by simpa [f,hi,hj] using eq.symm
      simp [e,hi] at h
    · exact ne (Subtype.ext (by simpa [f,hi,hj] using eq))
  · intro i z
    by_cases h : i.val ∈ R
    · simpa [f,h] using reach ⟨i.val,h⟩ z
    · simpa [f,h] using reaches (units i i.property h) z

private theorem primeFactors {n : ℕ} [NeZero n] (pn : n.Prime) (S : Finset (ZMod n))
    (zero : 0 ∉ S) : Factors S := by
  have : Fact n.Prime := ⟨pn⟩
  apply extend (R := ∅) (empty_subset _)
  · intro d h _
    exact isUnit_iff_ne_zero.mpr (fun e => zero (e ▸ h))
  · exact ⟨fun i => False.elim (notMem_empty _ i.property),by simp⟩

private theorem relabel {n k : ℕ} [NeZero n] (S : Finset (ZMod n)) (card : S.card = k)
    (zero : 0 ∉ S) (e : Fin n ≃ ZMod n) (T : Fin n → Fin n → Prop)
    (rule : ∀ x y, T x y ↔ e y-e x ∈ S) (fac : Factors S) :
    ∃ f : Fin k → Perm (Fin n), (∀ i x, T x (f i x)) ∧
      (∀ i j x, i ≠ j → f i x ≠ f j x) ∧ ∀ i, (f i).IsCycle ∧ (f i).support = univ := by
  classical
  obtain ⟨g,arcs,apart,orbit⟩ := fac
  let idx : Fin k ≃ S := Fintype.equivOfCardEq (by simpa using card.symm)
  let f (i : Fin k) := e.trans ((g (idx i)).trans e.symm)
  have comm (i x) : e (f i x) = g (idx i) (e x) := by simp [f]
  have nofix (i x) : f i x ≠ x := by
    intro eq
    have h := arcs (idx i) (e x)
    rw [← comm,eq,sub_self] at h
    exact zero h
  refine ⟨f,fun i x => (rule _ _).2 (by simpa [comm] using arcs (idx i) (e x)),?_,?_⟩
  · intro i j x ne eq
    exact apart _ _ _ (idx.injective.ne ne) (by simpa [comm] using congrArg e eq)
  · intro i
    refine ⟨⟨e.symm 0,nofix _ _,?_⟩,?_⟩
    · intro x _
      obtain ⟨m,hm⟩ := orbit (idx i) (e x)
      refine ⟨(m:ℤ),e.injective ?_⟩
      have powers (j : ℕ) : e ((f i ^ j) (e.symm 0)) = (g (idx i) ^ j) 0 := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ',pow_succ',Perm.mul_apply,comm,ih,Perm.mul_apply]
      simpa using (powers m).trans hm
    · ext x
      simp [Perm.mem_support,nofix]

/-- The four successor maps for each of the sixteen orientations modulo nine. -/
private def table : Fin 16 → Fin 4 → ZMod 9 → ZMod 9 := ![
  ![![4,2,3,7,5,6,8,0,1],![1,3,5,4,6,0,7,8,2],![2,5,4,6,7,8,0,1,3],![3,4,6,5,8,7,1,2,0]],
  ![![3,2,7,4,5,6,8,0,1],![2,6,3,5,7,8,0,1,4],![1,4,5,8,6,7,2,3,0],![5,3,4,6,0,1,7,8,2]],
  ![![6,3,4,7,5,0,8,2,1],![4,7,3,0,6,2,1,8,5],![2,5,8,4,1,6,7,0,3],![1,2,6,5,8,7,3,4,0]],
  ![![2,6,7,4,5,1,8,3,0],![5,7,3,8,1,6,2,0,4],![1,2,8,0,6,7,3,4,5],![6,3,4,5,0,2,7,8,1]],
  ![![1,2,3,4,5,6,7,8,0],![4,8,5,6,7,3,0,1,2],![3,4,0,7,2,8,1,5,6],![7,5,6,1,8,0,4,2,3]],
  ![![1,8,7,4,0,3,2,5,6],![7,6,5,1,2,8,4,3,0],![5,4,3,6,7,1,0,8,2],![3,2,0,8,5,6,7,1,4]],
  ![![1,2,3,4,5,6,7,8,0],![4,5,0,7,8,3,1,2,6],![6,7,8,1,2,0,3,4,5],![7,8,6,0,1,2,4,5,3]],
  ![![6,8,7,4,5,1,2,3,0],![1,6,8,0,2,3,7,4,5],![5,7,3,1,0,2,4,8,6],![7,2,0,8,1,6,3,5,4]],
  ![![3,0,6,7,8,4,5,2,1],![8,4,5,2,6,7,0,1,3],![4,3,1,5,7,0,8,6,2],![2,5,4,6,3,8,1,0,7]],
  ![![5,6,7,8,0,1,2,3,4],![2,0,4,5,3,7,8,6,1],![3,4,1,6,7,8,5,0,2],![8,3,5,2,6,4,0,1,7]],
  ![![8,3,4,7,6,0,5,2,1],![2,0,6,5,1,7,8,4,3],![4,7,1,0,8,2,3,6,5],![6,5,8,2,3,4,1,0,7]],
  ![![5,6,7,8,0,1,2,3,4],![2,7,8,0,1,4,3,6,5],![6,0,1,5,3,2,8,4,7],![8,3,4,2,6,7,5,0,1]],
  ![![7,0,6,1,8,4,5,2,3],![4,5,0,7,3,8,1,6,2],![8,4,5,6,2,3,0,1,7],![3,8,1,2,7,0,4,5,6]],
  ![![3,8,7,1,0,4,2,5,6],![5,4,1,8,7,3,0,6,2],![7,6,0,2,3,8,5,1,4],![8,0,5,6,2,1,4,3,7]],
  ![![6,8,0,1,3,4,5,2,7],![7,5,8,0,1,2,4,6,3],![8,0,6,7,2,3,1,4,5],![4,7,1,2,8,0,3,5,6]],
  ![![5,8,0,1,3,4,2,6,7],![8,7,1,2,0,3,5,4,6],![7,6,8,0,1,2,3,5,4],![6,0,7,8,2,1,4,3,5]]]

private def directions : Fin 16 → Finset (ZMod 9) := ![
  {1,2,3,4},
  {1,2,3,5},
  {1,2,4,6},
  {1,2,5,6},
  {1,3,4,7},
  {1,3,5,7},
  {1,4,6,7},
  {1,5,6,7},
  {2,3,4,8},
  {2,3,5,8},
  {2,4,6,8},
  {2,5,6,8},
  {3,4,7,8},
  {3,5,7,8},
  {4,6,7,8},
  {5,6,7,8}]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem nine {S : Finset (ZMod 9)} (size : S.card = 4) (zero : 0 ∉ S)
    (skew : ∀ d : ZMod 9, d ≠ 0 → (d ∈ S ↔ -d ∉ S)) : Factors S := by
  have complete : ∀ C : Finset (ZMod 9), 0 ∉ C →
      (∀ d : ZMod 9, d ≠ 0 → (d ∈ C ↔ -d ∉ C)) → ∃ j, directions j = C := by decide
  obtain ⟨j,rfl⟩ := complete S zero skew
  have covers : ∀ j i, Function.Bijective (table j i) := by decide
  have allowed : ∀ j i x, table j i x-x ∈ directions j := by decide
  have distinct : ∀ j i i' x, i ≠ i' → table j i x ≠ table j i' x := by decide
  have connected : ∀ j i x, ∃ m : Fin 9, (table j i)^[m.val] 0 = x := by decide
  let idx : directions j ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using size)
  let f (i : directions j) : Perm (ZMod 9) := Equiv.ofBijective _ (covers j (idx i))
  refine ⟨f,fun i x => allowed j (idx i) x,fun i i' x ne => distinct j _ _ x (idx.injective.ne ne),?_⟩
  intro i z
  obtain ⟨m,hm⟩ := connected j (idx i) z
  refine ⟨m.val,?_⟩
  simpa [Perm.coe_pow,f] using hm

/-- Composite prime-power orders greater than nine. A residual set of differences
contains every nonunit and may borrow any unit directions needed for switching. -/
def H1 : Prop := ∀ k : ℕ, 9 < 2*k+1 → ¬ (2*k+1).Prime → IsPrimePow (2*k+1) →
    ∀ S : Finset (ZMod (2*k+1)), S.card = k → 0 ∉ S →
    (∀ d : ZMod (2*k+1), d ≠ 0 → (d ∈ S ↔ -d ∉ S)) →
    ∃ R ⊆ S, (∀ d ∈ S, d ∉ R → IsUnit d) ∧
      ∃ f : R → Perm (ZMod (2*k+1)), (∀ i x, f i x-x ∈ R) ∧
        (∀ i j x, i ≠ j → f i x ≠ f j x) ∧ ∀ i z, ∃ m : ℕ, (f i ^ m) 0 = z

/-- Composite mixed-prime orders greater than nine. A residual set of differences
contains every nonunit and may borrow any unit directions needed for switching. -/
def H2 : Prop := ∀ k : ℕ, 9 < 2*k+1 → ¬ (2*k+1).Prime → ¬ IsPrimePow (2*k+1) →
    ∀ S : Finset (ZMod (2*k+1)), S.card = k → 0 ∉ S →
    (∀ d : ZMod (2*k+1), d ≠ 0 → (d ∈ S ↔ -d ∉ S)) →
    ∃ R ⊆ S, (∀ d ∈ S, d ∉ R → IsUnit d) ∧
      ∃ f : R → Perm (ZMod (2*k+1)), (∀ i x, f i x-x ∈ R) ∧
        (∀ i j x, i ≠ j → f i x ≠ f j x) ∧ ∀ i z, ∃ m : ℕ, (f i ^ m) 0 = z

theorem main : H1 → H2 → OMA.R_mo_97194_R1.H1 := by
  classical
  intro pp mixed k hk T irr asym total out _ circ
  obtain ⟨e,U,rule⟩ := circ
  let S := U.toFinset
  have image : e '' {y | T (e.symm 0) y} = U := by
    ext z
    constructor
    · rintro ⟨x,h,rfl⟩
      simpa using (rule _ _).1 h
    · intro hz
      exact ⟨e.symm z,(rule _ _).2 (by simpa using hz),e.apply_symm_apply z⟩
  have size : S.card = k := calc
    S.card = U.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (e '' {y | T (e.symm 0) y}).ncard := by rw [image]
    _ = {y | T (e.symm 0) y}.ncard := Set.ncard_image_of_injective _ e.injective
    _ = k := out _
  have rules (x y) : T x y ↔ e y - e x ∈ S := by simpa [S] using rule x y
  have zero : 0 ∉ S := fun h => irr (e.symm 0) ((rules _ _).2 (by simpa using h))
  have skew (d : ZMod (2*k+1)) (ne : d ≠ 0) : d ∈ S ↔ -d ∉ S := by
    have one : T (e.symm 0) (e.symm d) ↔ d ∈ S := by simpa using rules (e.symm 0) (e.symm d)
    have two : T (e.symm d) (e.symm 0) ↔ -d ∈ S := by simpa using rules (e.symm d) (e.symm 0)
    exact ⟨fun h h' => asym _ _ (one.2 h) (two.2 h'),fun h =>
      one.1 ((total _ _ (e.symm.injective.ne ne.symm)).resolve_right (fun r => h (two.1 r)))⟩
  apply relabel S size zero e T rules
  by_cases prime : (2*k+1).Prime
  · exact primeFactors prime S zero
  by_cases small : k = 4
  · subst k
    exact nine size zero skew
  have large : 9 < 2*k+1 := by
    by_contra! h
    have : k = 3 := by omega
    subst k
    exact prime (by decide)
  by_cases power : IsPrimePow (2*k+1)
  · obtain ⟨R,sub,units,f⟩ := pp k large prime power S size zero skew
    exact extend sub units f
  · obtain ⟨R,sub,units,f⟩ := mixed k large prime power S size zero skew
    exact extend sub units f

end OMA.R_mo_97194_R1_H1_R1
