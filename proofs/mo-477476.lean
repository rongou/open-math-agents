import OMAStatements.S_mo_477476
import Mathlib

-- Problem: mo-477476
-- Upstream: https://mathoverflow.net/questions/477476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_477476
open OMA.S_mo_477476
open scoped BigOperators

instance (R : CharZeroDomain) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib


private theorem sum_eq (R : CharZeroDomain) {n : Nat} (f : Fin n → R.Carrier) :
    sumFin R f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change sumFin R (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [ih]

private theorem eval_eq (R : CharZeroDomain) {n : Nat} (p : QuadPoly n R)
    (x : Fin n → R.Carrier) :
    evalQuad p x = (∑ i, ∑ j, p.quad i j * (x i * x j)) +
      (∑ j, p.lin j * x j) + p.const := by
  unfold evalQuad
  simp only [sum_eq]
  rfl

private theorem mem_all (n : Nat) (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [allFin]
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j, ih j, rfl⟩)

private theorem vertex_eval (R : CharZeroDomain) {n : Nat} (i : Fin n)
    (x : Fin n → R.Carrier) :
    evalQuad (vertexQuadPoly R i) x = x i * (x i - 1) := by
  rw [eval_eq]
  change (∑ a, ∑ b, (if a = i ∧ b = i then 1 else 0) * (x a * x b)) +
    (∑ j, (if j = i then -1 else 0) * x j) + 0 = _
  simp only [ite_mul, one_mul, zero_mul, neg_mul, add_zero, Finset.sum_ite_eq']
  simp_rw [ite_and, Finset.sum_ite_irrel]
  simp
  ring

private theorem edge_eval (R : CharZeroDomain) {n : Nat} (u v : Fin n)
    (x : Fin n → R.Carrier) :
    evalQuad (edgeQuadPoly R u v) x = x u * x v := by
  rw [eval_eq]
  change (∑ a, ∑ b, (if a = u ∧ b = v then 1 else 0) * (x a * x b)) +
    (∑ j, 0 * x j) + 0 = _
  simp only [ite_mul, one_mul, zero_mul, add_zero, Finset.sum_const_zero]
  simp_rw [ite_and, Finset.sum_ite_irrel]
  simp

private theorem size_eval (R : CharZeroDomain) {n : Nat} (k : Nat)
    (x : Fin n → R.Carrier) :
    evalQuad (sizeQuadPoly R k) x = (∑ j, x j) - natCast R k := by
  rw [eval_eq]
  change (∑ a, ∑ b, 0 * (x a * x b)) + (∑ j, 1 * x j) + (-natCast R k) = _
  simp [sub_eq_add_neg]

private theorem sum_indicator (R : CharZeroDomain) {n : Nat} (S : Fin n → Bool) :
    (∑ j, indicator R S j) = natCast R (setSize S) := by
  induction n with
  | zero => simp [setSize, natCast]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, indicator R (fun i => S i.castSucc) j) +
      indicator R S (Fin.last n) = _
    rw [ih]
    cases h : S (Fin.last n) <;> simp [indicator, setSize, h, natCast]
    · rfl
    · rfl


private theorem mis_iff (R : CharZeroDomain) {n : Nat} (G : SimpleGraph n)
    (k : Nat) (x : Fin n → R.Carrier) :
    IsSolution (misQuadSystem R G k) x ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧
      (∀ u v, G.adj u v = true → x u = 0 ∨ x v = 0) ∧
      (∑ j, x j) = natCast R k := by
  constructor
  · intro h
    have hv (i : Fin n) : vertexQuadPoly R i ∈ misQuadSystem R G k := by
      simp only [misQuadSystem, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨i, mem_all n i, rfl⟩)
    have he (u v : Fin n) (ha : G.adj u v = true) :
        edgeQuadPoly R u v ∈ misQuadSystem R G k := by
      simp only [misQuadSystem, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter]
      exact Or.inl (Or.inr ⟨u, mem_all n u, v, ⟨mem_all n v, ha⟩, rfl⟩)
    have hs : sizeQuadPoly R k ∈ misQuadSystem R G k := by
      simp [misQuadSystem]
    refine ⟨fun i => ?_, fun u v ha => ?_, ?_⟩
    · have hh := h _ (hv i)
      rw [vertex_eval] at hh
      rcases R.mul_eq_zero _ _ hh with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp (show x i - 1 = 0 from h1))
    · have hh := h _ (he u v ha)
      rw [edge_eval] at hh
      exact R.mul_eq_zero _ _ hh
    · have hh := h _ hs
      rw [size_eval] at hh
      exact sub_eq_zero.mp hh
  · rintro ⟨hv, he, hs⟩ p hp
    simp only [misQuadSystem, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_singleton] at hp
    rcases hp with (⟨i, _, rfl⟩ | ⟨u, _, v, ⟨_, ha⟩, rfl⟩) | rfl
    · rw [vertex_eval]
      rcases hv i with hi | hi <;> rw [hi]
      · exact zero_mul _
      · simp
        rfl
    · rw [edge_eval]
      rcases he u v ha with hi | hi <;> rw [hi]
      · exact zero_mul _
      · exact mul_zero _
    · rw [size_eval, hs]
      exact sub_self _

private theorem indicator_zero (R : CharZeroDomain) {n : Nat} (S : Fin n → Bool)
    (i : Fin n) : indicator R S i = 0 ↔ S i = false := by
  cases h : S i
  · simp [indicator, h]
    rfl
  · simp [indicator, h]
    exact R.one_ne_zero

private theorem ind_injective (R : CharZeroDomain) {n : Nat} (S T : Fin n → Bool)
    (h : indicator R S = indicator R T) : S = T := by
  funext i
  have hi := congrFun h i
  have hz : S i = false ↔ T i = false := by
    rw [← indicator_zero R S i, ← indicator_zero R T i, hi]
  cases hS : S i <;> cases hT : T i <;> simp_all

private theorem mis_forward (R : CharZeroDomain) {n : Nat} (G : SimpleGraph n)
    (k : Nat) (x : Fin n → R.Carrier) (h : IsSolution (misQuadSystem R G k) x) :
    ∃ S : Fin n → Bool, IsIndependentSet G S ∧ setSize S = k ∧ x = indicator R S := by
  classical
  obtain ⟨hv, he, hs⟩ := (mis_iff R G k x).mp h
  let S : Fin n → Bool := fun i => decide (x i = 1)
  have hx : x = indicator R S := by
    funext i
    rcases hv i with hi | hi
    · have hz : x i ≠ 1 := by
        rw [hi]
        exact Ne.symm R.one_ne_zero
      simp only [indicator, S, decide_eq_true_eq, if_neg hz]
      exact hi
    · simp [indicator, S, hi]
      rfl
  refine ⟨S, ?_, ?_, hx⟩
  · intro u v ha
    rw [hx] at he
    simpa only [indicator_zero] using he u v ha
  · rw [hx, sum_indicator] at hs
    exact R.natCast_injective _ _ hs

private theorem mis_backward (R : CharZeroDomain) {n : Nat} (G : SimpleGraph n)
    (k : Nat) (S : Fin n → Bool) (hi : IsIndependentSet G S) (hk : setSize S = k) :
    IsSolution (misQuadSystem R G k) (indicator R S) := by
  apply (mis_iff R G k _).mpr
  refine ⟨fun i => ?_, fun u v ha => ?_, ?_⟩
  · cases h : S i
    · exact Or.inl ((indicator_zero R S i).mpr h)
    · right
      simp [indicator, h]
      rfl
  · simpa only [indicator_zero] using hi u v ha
  · rw [sum_indicator, hk]

private theorem separated (R : CharZeroDomain) {n : Nat} (G : SimpleGraph n)
    (k : Nat) (x y : Fin n → R.Carrier)
    (hx : IsSolution (misQuadSystem R G k) x)
    (hy : IsSolution (misQuadSystem R G k) y) (hne : x ≠ y) :
    ∃ i : Fin n, sub R (x i) (y i) = R.one ∨ sub R (y i) (x i) = R.one := by
  classical
  have h : ∃ i, x i ≠ y i := by
    by_contra hh
    push Not at hh
    exact hne (funext hh)
  obtain ⟨i, hi⟩ := h
  have hv := ((mis_iff R G k x).mp hx).1 i
  have hw := ((mis_iff R G k y).mp hy).1 i
  refine ⟨i, ?_⟩
  change x i - y i = 1 ∨ y i - x i = 1
  rcases hv with h0 | h1 <;> rcases hw with g0 | g1
  · exact (hi (h0.trans g0.symm)).elim
  · right
    rw [h0, g1, sub_zero]
  · left
    rw [h1, g0, sub_zero]
  · exact (hi (h1.trans g1.symm)).elim

private theorem diag_iff (R : CharZeroDomain) {n : Nat}
    (a b : Fin n → Fin n → R.Carrier) (x : Fin n → R.Carrier) :
    IsSolution (diagFamilySystem R a b) x ↔
      ∀ i, evalQuad (diagFamilyEq R a b i) x = R.zero := by
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨i, mem_all n i, rfl⟩)
  · intro h p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact h i

private theorem isolated_eval (R : CharZeroDomain) (x : Fin 2 → R.Carrier) (i : Fin 2) :
    evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) i) x =
      (x i - 1) * (x i - 1) := by
  rw [eval_eq]
  change (∑ r, ∑ c, (if r = i then (if i = c then 1 else 0) else 0) * (x r * x c)) +
    (∑ j, (if i = j then -(1 + 1) else 0) * x j) + 1 = _
  fin_cases i <;>
    simp [Fin.isValue] <;> ring

private theorem shared_eval (R : CharZeroDomain) (x : Fin 2 → R.Carrier) (i : Fin 2) :
    evalQuad (diagFamilyEq R (sharedCompA R) (sharedCompB R) i) x =
      (x 0 - 1) * (x 1 - 1) := by
  rw [eval_eq]
  change (∑ r, ∑ c, (if r = i then (if i = c then 0 else 1) else 0) * (x r * x c)) +
    (∑ j, (-1 : R.Carrier) * x j) + 1 = _
  fin_cases i <;>
    simp [Fin.sum_univ_two, Fin.isValue] <;> ring


private theorem isolated_solution (R : CharZeroDomain) (x : Fin 2 → R.Carrier) :
    IsSolution (diagFamilySystem R (isolatedA R) (isolatedB R)) x ↔
      (x ⟨0, by decide⟩ = R.one ∧ x ⟨1, by decide⟩ = R.one) := by
  rw [diag_iff]
  simp only [isolated_eval]
  constructor
  · intro h
    have hh (i : Fin 2) : x i = R.one := by
      rcases R.mul_eq_zero _ _ (h i) with h0 | h0 <;> exact sub_eq_zero.mp h0
    exact ⟨hh _, hh _⟩
  · rintro ⟨h0, h1⟩ i
    have hh : x i = (1 : R.Carrier) := by
      fin_cases i
      · exact h0
      · exact h1
    rw [hh, sub_self, zero_mul]
    rfl

private theorem shared_line (R : CharZeroDomain) :
    let line : Nat → Fin 2 → R.Carrier :=
      fun t i => if i = ⟨0, by decide⟩ then R.one else natCast R t
    (∀ t : Nat, IsSolution (diagFamilySystem R (sharedCompA R) (sharedCompB R)) (line t)) ∧
    (∀ t₁ t₂ : Nat, line t₁ = line t₂ → t₁ = t₂) := by
  dsimp only
  constructor
  · intro t
    rw [diag_iff]
    intro i
    rw [shared_eval]
    have h : (if (0 : Fin 2) = ⟨0, by decide⟩ then R.one else natCast R t) = (1 : R.Carrier) := rfl
    rw [h, sub_self, zero_mul]
    rfl
  · intro t₁ t₂ h
    have hh := congrFun h (1 : Fin 2)
    exact R.natCast_injective _ _ hh

private theorem path_example :
    (∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 2) x) ∧
    (¬ ∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 3) x) := by
  constructor
  · let S : Fin 3 → Bool := fun i => i != 1
    refine ⟨indicator intDomain S, mis_backward intDomain path3 2 S ?_ ?_⟩
    · unfold IsIndependentSet
      decide
    · decide
  · rintro ⟨x, hx⟩
    obtain ⟨S, hi, hk, _⟩ := mis_forward intDomain path3 3 x hx
    have hsize : setSize S =
      (if S 0 then 1 else 0) + (if S 1 then 1 else 0) + (if S 2 then 1 else 0) := by
      simp only [setSize, Nat.zero_add]
      rfl
    rw [hsize] at hk
    have he := hi 0 1 (by decide)
    rcases he with h | h
    · simp [h] at hk
      split at hk <;> split at hk <;> omega
    · simp [h] at hk
      split at hk <;> split at hk <;> omega

end OMA.Aux_mo_477476

open OMA.Aux_mo_477476 in
theorem OMA.solution : type_of% @OMA.S_mo_477476.main := by
  refine ⟨?_, ?_, isolated_solution, shared_line, path_example⟩
  · intro R n G k
    exact ⟨fun x hx => mis_forward R G k x hx,
      fun S hi hk => mis_backward R G k S hi hk, fun S T h => ind_injective R S T h⟩
  · intro R n G k x y hx hy hne
    exact separated R G k x y hx hy hne
