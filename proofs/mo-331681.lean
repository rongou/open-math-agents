import OMAStatements.S_mo_331681
open OMA.S_mo_331681

namespace OMA.S_mo_331681

variable {k F : Type*} [Field k]

lemma mo331681_prepend_single {n : ℕ} (a : F) (t : Tuples F n) (r : k) :
    prepend a (Finsupp.single t r) = Finsupp.single (a, t) r := by
  change Finsupp.mapDomain (fun t : Tuples F n => (a, t)) (Finsupp.single t r) = _
  rw [Finsupp.mapDomain_single]

lemma mo331681_boundary_zero_single (t : Tuples F 1) (r : k) :
    boundary 0 (Finsupp.single t r) = Finsupp.single PUnit.unit r := by
  change Finsupp.mapDomain (fun _ : Tuples F 1 => PUnit.unit) (Finsupp.single t r) = _
  rw [Finsupp.mapDomain_single]

lemma mo331681_boundary_single (n : ℕ) (a : F) (t : Tuples F (n + 1)) (r : k) :
    boundary (n + 1) (Finsupp.single (a, t) r) =
      Finsupp.single t r - prepend a (boundary n (Finsupp.single t r)) := by
  have h : boundary (n + 1) (Finsupp.single (a, t) (1 : k)) =
      Finsupp.single t 1 - prepend a (boundary n (Finsupp.single t 1)) := by
    simp [boundary]
  simpa only [smul_sub, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using
    congrArg (fun z : Chains k F (n + 1) => r • z) h

lemma mo331681_boundary_zero_prepend (a : F) (x : Chains k F 0) :
    boundary 0 (prepend a x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single t r =>
    cases t
    rw [mo331681_prepend_single, mo331681_boundary_zero_single]

lemma mo331681_boundary_prepend (n : ℕ) (a : F) (x : Chains k F (n + 1)) :
    boundary (n + 1) (prepend a x) = x - prepend a (boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, add_sub_add_comm]
  | single t r => rw [mo331681_prepend_single, mo331681_boundary_single]

lemma mo331681_boundary_boundary (n : ℕ) (x : Chains k F (n + 2)) :
    boundary n (boundary (n + 1) x) = 0 := by
  induction n with
  | zero =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single t r =>
      rcases t with ⟨a, t⟩
      rw [mo331681_boundary_single, map_sub, mo331681_boundary_zero_prepend, sub_self]
  | succ n ih =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single t r =>
      rcases t with ⟨a, t⟩
      rw [mo331681_boundary_single, map_sub, mo331681_boundary_prepend, ih]
      simp

end OMA.S_mo_331681

theorem OMA.solution : type_of% @OMA.S_mo_331681.main := by
  intro k B C _ _ _ π hπ c
  obtain ⟨b, hb⟩ := hπ c
  let a : {b : B // π b = c} := ⟨b, hb⟩
  constructor
  · intro x
    exact ⟨prepend a x, mo331681_boundary_zero_prepend a x⟩
  · intro n
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (mo331681_boundary_boundary n y)
    · intro hx
      refine ⟨prepend a x, ?_⟩
      rw [mo331681_boundary_prepend, LinearMap.mem_ker.mp hx, map_zero, sub_zero]
