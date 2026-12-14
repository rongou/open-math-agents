import OMAReductions.R_mo_423714_R1

-- Credit: @zy32tang
/-
The parent problem uses the augmentation ideal. Here any proper ideal works.
Test the action against an arbitrary A-linear functional. Commutators raise
the order of vanishing by one, and perfectness makes this true on all of L.
Krull intersection is only needed in A, so no finite rank assumption on M
enters the argument.
-/

open OMA.S_mo_423714
open scoped OMA.S_mo_423714

theorem OMA.solution : OMA.R_mo_423714_R1.H3 := by
  intro A M L _ _ _ _ _ _ _ _ _ _ _ I hI perfect p linear small
  have vanish (f : M →ₗ[A] A) (x : L) (v : M) : f (p x v) = 0 := by
    have order (n : ℕ) : ∀ y : L, ∀ m : M, f (p y m) ∈ I ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have comp (a b : L) (m : M) : f (p a (p b m)) ∈ I ^ (n + 1) := by
          rw [pow_succ']
          refine Submodule.smul_induction_on
            (p := fun w => f (p a w) ∈ I * I ^ n) (small b m) ?_ ?_
          · intro r hr u _
            rw [linear, map_smul, smul_eq_mul]
            exact Ideal.mul_mem_mul hr (ih a u)
          · intro u w hu hw
            rw [map_add, map_add]
            exact Submodule.add_mem _ hu hw
        intro y m
        have hy : y ∈ Submodule.span ℂ (Set.range fun z : L × L => ⁅z.1, z.2⁆) := by
          rw [show Submodule.span ℂ (Set.range fun z : L × L => ⁅z.1, z.2⁆) = ⊤ from perfect]
          exact Submodule.mem_top
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨⟨a, b⟩, rfl⟩ := hz
          rw [LieHom.map_lie]
          change f (p a (p b m) - p b (p a m)) ∈ I ^ (n + 1)
          rw [map_sub]
          exact Submodule.sub_mem _ (comp a b m) (comp b a m)
        | zero => simp
        | add a b _ _ ha hb =>
          rw [map_add, LinearMap.add_apply, map_add]
          exact Submodule.add_mem _ ha hb
        | smul c a _ ha =>
          rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul A c, map_smul]
          exact Submodule.smul_mem _ _ ha
    have hall : f (p x v) ∈ ⨅ n : ℕ, I ^ n :=
      Ideal.mem_iInf.mpr fun n => order n x v
    rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hall
    exact hall
  intro x v
  let b := Module.Free.chooseBasis A M
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact vanish (b.coord i) x v
