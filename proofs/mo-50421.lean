import OMAStatements.S_mo_50421
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50421.main := by
  intro hcount
  let φ : (ℕ → Bool) → (ℕ → ℝ) := fun f n => if f n then 1 else 0
  have hφ_mem : ∀ f : ℕ → Bool, φ f ∈ {a : ℕ → ℝ | ∀ x : ℝ, |x| < 1 → Summable (fun n => a n * x ^ n)} := by
    intro f x hx
    have hgeom : Summable (fun n : ℕ => |x| ^ n) :=
      summable_geometric_of_lt_one (abs_nonneg x) hx
    refine Summable.of_norm_bounded hgeom (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    dsimp [φ]
    split_ifs
    · simp
    · simp [pow_nonneg (abs_nonneg x) n]
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    funext n
    have hn := congr_fun hfg n
    dsimp [φ] at hn
    cases hfn : f n <;> cases hgn : g n <;> simp_all
  have hcount_bool : Countable (ℕ → Bool) := by
    have : Countable {a : ℕ → ℝ | ∀ x : ℝ, |x| < 1 → Summable (fun n => a n * x ^ n)} :=
      hcount.to_subtype
    exact Function.Injective.countable (f := fun f => (⟨φ f, hφ_mem f⟩ : {a : ℕ → ℝ | ∀ x : ℝ, |x| < 1 → Summable (fun n => a n * x ^ n)}))
      (fun f g h => hφ_inj (congr_arg Subtype.val h))
  have hlt : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id]
    exact Cardinal.cantor Cardinal.aleph0
  exact not_le_of_gt hlt (Cardinal.mk_le_aleph0)
