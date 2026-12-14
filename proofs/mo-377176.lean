import OMAStatements.S_mo_377176
import Mathlib

namespace W271A
open OMA.S_mo_377176

def X : Type := Equiv.Perm (Fin 3)
instance : Group X := inferInstanceAs (Group (Equiv.Perm (Fin 3)))
instance : TopologicalSpace X := ⊤
instance : ContinuousMul X := ⟨continuous_top⟩
def Y : Type := ℤˣ
instance : CommGroup Y := inferInstanceAs (CommGroup ℤˣ)
instance : TopologicalSpace Y := ⊤
instance : ContinuousMul Y := ⟨continuous_top⟩

def c : X := finRotate 3

def m1 : Y := (-1 : ℤˣ)

def p : X →ₜ* Y := { toMonoidHom := (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ), continuous_toFun := continuous_top }

theorem key : ∀ t : Equiv.Perm (Fin 3), t * finRotate 3 = finRotate 3 * t →
    Equiv.Perm.sign t = 1 := by decide

theorem sign_c : Equiv.Perm.sign (finRotate 3) = 1 := by decide

theorem surj {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [Monoid A] [Monoid B]
    (q : A →ₜ* B) (h : AcyclicFibration q) : Function.Surjective q := by
  intro y
  have hb : IsEmpty (Boundary 0) := by
    constructor
    intro b
    have h1 := b.2
    rw [Metric.mem_sphere, Subsingleton.elim b.1 0, dist_self] at h1
    exact zero_ne_one h1
  obtain ⟨l, -, hl⟩ := h 0 (ContinuousMap.const _ 1) (ContinuousMap.const _ y)
    (by ext b; exact isEmptyElim b)
  refine ⟨l ⟨0, by simp⟩, ?_⟩
  have := congrArg (fun f => f ⟨0, by simp⟩) hl
  simpa using this

theorem hp : AcyclicFibration p := by
  intro n u v h
  have hs : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ) :=
    Equiv.Perm.sign_surjective (Fin 3)
  have ex : ∀ d : Disk n, ∃ x : X, p x = v d ∧
      ∀ hd : d.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, x = u ⟨d.1, hd⟩ := by
    intro d
    by_cases hd : d.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    · refine ⟨u ⟨d.1, hd⟩, ?_, fun _ => rfl⟩
      have := congrArg (fun f => f ⟨d.1, hd⟩) h
      simp only [ContinuousMap.comp_apply] at this
      exact this.trans (congrArg v (Subtype.ext rfl))
    · exact ⟨(hs (v d)).choose, (hs (v d)).choose_spec, fun h' => absurd h' hd⟩
  refine ⟨⟨fun d => (ex d).choose, continuous_top⟩, ?_, ?_⟩
  · ext b
    exact ((ex ((inclusion n) b)).choose_spec.2 b.2).trans rfl
  · ext d
    exact (ex d).choose_spec.1

theorem cofib_nat : Cofibrant (Multiplicative ℕ) := by
  intro A B _ _ _ _ _ _ q hq u v huv
  obtain ⟨x, hx⟩ := surj q hq (v (Multiplicative.ofAdd 1))
  refine ⟨{ toMonoidHom := powersHom A x, continuous_toFun := continuous_of_discreteTopology }, ?_, ?_⟩
  · ext a
    rw [Subsingleton.elim a 1, map_one, map_one]
  · ext n
    induction n using Multiplicative.rec with
    | ofAdd k =>
      simp only [ContinuousMonoidHom.comp_toFun]
      show q (x ^ k) = v (Multiplicative.ofAdd k)
      rw [map_pow, hx, ← map_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]

end W271A

open OMA.S_mo_377176 W271A in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377176.main) := by
  intro h
  let u : PUnit.{1} × Multiplicative ℕ →ₜ* X :=
    { toMonoidHom := (powersHom X c).comp (MonoidHom.snd PUnit.{1} _), continuous_toFun := continuous_top }
  let v : Multiplicative ℕ × Multiplicative ℕ →ₜ* Y :=
    { toMonoidHom := (powersHom Y m1).comp (MonoidHom.fst _ _), continuous_toFun := continuous_top }
  have huv : p.comp u = v.comp ((1 : PUnit.{1} →ₜ* Multiplicative ℕ).prodMap
      (ContinuousMonoidHom.id (Multiplicative ℕ))) := by
    ext ⟨a, n⟩
    change Equiv.Perm.sign ((finRotate 3) ^ (Multiplicative.toAdd n)) =
      m1 ^ (Multiplicative.toAdd ((1 : PUnit →ₜ* Multiplicative ℕ) a))
    rw [map_pow, sign_c, one_pow]
    rfl
  obtain ⟨l, hl1, hl2⟩ := h PUnit (Multiplicative ℕ) (Multiplicative ℕ) 1 cofib_nat cofib_nat
    X Y p hp u v huv
  have hw : l (1, Multiplicative.ofAdd 1) = c := by
    have := congrArg (fun f => f ((), Multiplicative.ofAdd 1)) hl1
    simp only [ContinuousMonoidHom.comp_toFun] at this
    exact this.trans (pow_one c)
  have ht : p (l (Multiplicative.ofAdd 1, 1)) = m1 := by
    have := congrArg (fun f => f (Multiplicative.ofAdd 1, 1)) hl2
    simp only [ContinuousMonoidHom.comp_toFun] at this
    exact this.trans (pow_one m1)
  have hcomm : l (Multiplicative.ofAdd 1, 1) * c = c * l (Multiplicative.ofAdd 1, 1) := by
    rw [← hw, ← map_mul, ← map_mul]
    congr 1
  have := key _ hcomm
  have h2 : (1 : ℤˣ) = -1 := this.symm.trans ht
  exact absurd h2 (by decide)
