-- Upstream: statements/mo-279926.lean (declaration OMA.S_mo_279926.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_279926
import Mathlib

open OMA.S_mo_279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  intro k edges m
  have hn2 : ∀ x : ZMod 2, -x = x := by decide
  have h22 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h2 : (2 : ZMod 2) = 0 := by decide
  set cp : Arc k → Coord k → ZMod 2 := fun a j => (powers a j : ZMod 2) with hcp
  set r : Walk k → Coord k → ZMod 2 := fun w j => (row w j : ZMod 2) with hr
  have hlift : ∀ (t : Arc k → ZMod 2) (w : Walk k) b,
      liftSheet t w b = b + (w.map fun x => t x.1).sum := by
    intro t w
    induction w with
    | nil => intro b; simp [liftSheet]
    | cons x w ih =>
      intro b
      obtain ⟨a, s⟩ := x
      simp only [liftSheet, ih, List.map_cons, List.sum_cons]
      ring
  have hsum : ∀ (t : Arc k → ZMod 2) (φ : Module.Dual (ZMod 2) (Coord k → ZMod 2)),
      (∀ a, t a = φ (cp a)) → ∀ w : Walk k, (w.map fun x => t x.1).sum = φ (r w) := by
    intro t φ ht w
    induction w with
    | nil =>
      have h0 : r [] = 0 := by funext j; simp [hr, row]
      simp [h0]
    | cons x w ih =>
      obtain ⟨a, s⟩ := x
      have h1 : r ((a, s) :: w) = cp a + r w := by
        funext j
        simp only [hr, hcp, row, Pi.add_apply]
        split_ifs <;> simp [hn2]
      rw [List.map_cons, List.sum_cons, ih, ht, h1, map_add]
  have hadj : adjustable edges m ↔
      r m ∈ Submodule.span (ZMod 2) (Set.range fun i => r (around (edges i))) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨fun i => (n i : ZMod 2), funext fun j => ?_⟩
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (hn j)
      push_cast at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr]
      rw [add_comm, add_eq_zero_iff_eq_neg] at h
      rw [h, hn2]
    · rintro ⟨c, hc⟩
      refine ⟨fun i => ((c i).val : ℤ), fun j => ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
      have h := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr] at h
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      rw [h, h22]
  rw [hadj, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · rintro h t ⟨htri, hed⟩ b
    let c : Coord k → ZMod 2 := fun j => if j.2 then t (j.1, .doublePrime) else t (j.1, .z)
    let φ : Module.Dual (ZMod 2) (Coord k → ZMod 2) := ∑ j, c j • LinearMap.proj j
    have hφ : ∀ v, φ v = ∑ j, c j * v j := fun v => by
      simp [φ, LinearMap.sum_apply]
    have ht : ∀ a, t a = φ (cp a) := by
      rintro ⟨i, sh⟩
      have htr := htri i 0
      rw [hlift] at htr
      simp only [triangle, around, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at htr
      rw [hφ]
      cases sh <;> simp [hcp, powers, Pi.single_apply, c, Finset.sum_add_distrib,
        mul_add, hn2] <;>
        linear_combination htr + (-(t (i, .doublePrime)) - t (i, .z)) * h2
    rw [hlift, hsum t φ ht, h φ ?_, add_zero]
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    have he := hed i 0
    rw [hlift, hsum t φ ht, zero_add] at he
    exact he
  · intro h φ hφ
    have hcov : coversLink edges (fun a => φ (cp a)) := by
      constructor
      · intro i b
        rw [hlift, hsum _ φ (fun a => rfl)]
        have h0 : r (triangle i) = 0 := by
          funext j
          simp only [hr, triangle, around, List.map_cons, List.map_nil, row, powers]
          simp
        rw [h0, map_zero, add_zero]
      · intro i b
        rw [hlift, hsum _ φ (fun a => rfl)]
        rw [Submodule.mem_dualAnnihilator] at hφ
        rw [hφ _ (Submodule.subset_span ⟨i, rfl⟩), add_zero]
    have := h _ hcov 0
    rw [hlift, hsum _ φ (fun a => rfl), zero_add] at this
    exact this
