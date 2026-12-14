import OMAStatements.S_mo_253171
import Mathlib

namespace OMA.MO253171

open OMA.S_mo_253171

open OMA.S_mo_253171

theorem t1 (s t y1 y2 : Int) : onFlag (triv1 s t y1 y2).1 (triv1 s t y1 y2).2 := by
  show (1 : Int) * -(s * y1 + t * y2) + s * y1 + t * y2 = 0
  ring

theorem t2 (s t : Int) (y : Pt3) :
    onFlag ⟨1, s, t⟩ y ↔ ((⟨1, s, t⟩ : Pt3), y) = triv1 s t y.x1 y.x2 := by
  obtain ⟨y0, y1, y2⟩ := y
  show (1 : Int) * y0 + s * y1 + t * y2 = 0 ↔
    ((⟨1, s, t⟩ : Pt3), (⟨y0, y1, y2⟩ : Pt3)) =
      ((⟨1, s, t⟩ : Pt3), (⟨-(s * y1 + t * y2), y1, y2⟩ : Pt3))
  constructor
  · intro h
    have e : y0 = -(s * y1 + t * y2) := by linear_combination h
    rw [e]
  · intro h
    have e : y0 = -(s * y1 + t * y2) := congrArg (fun z : Pt3 × Pt3 => z.2.x0) h
    rw [e]
    ring

theorem t3 (u v x1 x2 : Int) : onFlag (triv2 u v x1 x2).1 (triv2 u v x1 x2).2 := by
  show -(u * x1 + v * x2) * 1 + x1 * u + x2 * v = 0
  ring

theorem t4 (u v : Int) (x : Pt3) :
    onFlag x ⟨1, u, v⟩ ↔ (x, (⟨1, u, v⟩ : Pt3)) = triv2 u v x.x1 x.x2 := by
  obtain ⟨x0, x1, x2⟩ := x
  show x0 * 1 + x1 * u + x2 * v = 0 ↔
    ((⟨x0, x1, x2⟩ : Pt3), (⟨1, u, v⟩ : Pt3)) =
      ((⟨-(u * x1 + v * x2), x1, x2⟩ : Pt3), (⟨1, u, v⟩ : Pt3))
  constructor
  · intro h
    have e : x0 = -(u * x1 + v * x2) := by linear_combination h
    rw [e]
  · intro h
    have e : x0 = -(u * x1 + v * x2) := congrArg (fun z : Pt3 × Pt3 => z.1.x0) h
    rw [e]
    ring

theorem t5 (p q : Int) (h1 : cup3 ⟨p, q⟩ classA classA = 0)
    (h2 : cup3 ⟨p, q⟩ classB classB = 0) : p = 0 ∧ q = 0 := by
  have e1 : cup3 ⟨p, q⟩ classA classA = q := by
    show (p * 1 * 0 + p * 0 * 1 + q * 1 * 1) + (p * 0 * 0 + q * 1 * 0 + q * 0 * 1) = q
    ring
  have e2 : cup3 ⟨p, q⟩ classB classB = p := by
    show (p * 0 * 1 + p * 1 * 0 + q * 0 * 0) + (p * 1 * 1 + q * 0 * 1 + q * 1 * 0) = p
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h2, h1⟩

theorem t6 (u : H2Flag) :
    cup3 u u classA = u.q * (2 * u.p + u.q) ∧ cup3 u u classB = u.p * (u.p + 2 * u.q) := by
  constructor
  · show (u.p * u.p * 0 + u.p * u.q * 1 + u.q * u.p * 1) +
      (u.p * u.q * 0 + u.q * u.p * 0 + u.q * u.q * 1) = u.q * (2 * u.p + u.q)
    ring
  · show (u.p * u.p * 1 + u.p * u.q * 0 + u.q * u.p * 0) +
      (u.p * u.q * 1 + u.q * u.p * 1 + u.q * u.q * 0) = u.p * (u.p + 2 * u.q)
    ring

theorem intfact (p q : Int) :
    (q * (2 * p + q) = 0 ∧ p * (p + 2 * q) = 0) ↔ (p = 0 ∧ q = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.mp h1 with hq | hq
    · have hp : p * p = 0 := by
        rw [hq] at h2
        linear_combination h2
      exact ⟨mul_self_eq_zero.mp hp, hq⟩
    · have h3 : 3 * (p * p) = 0 := by
        linear_combination (-1 : Int) * h2 + (2 * p) * hq
      have hp : p * p = 0 := by
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (by decide)
        · exact h
      have hp0 : p = 0 := mul_self_eq_zero.mp hp
      rw [hp0] at hq
      exact ⟨hp0, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, by norm_num⟩

theorem t7 (u : H2Flag) :
    (cup3 u u classA = 0 ∧ cup3 u u classB = 0) ↔ (u.p = 0 ∧ u.q = 0) := by
  rw [(t6 u).1, (t6 u).2]
  exact intfact u.p u.q

theorem main' : 
    ((∀ s t y1 y2 : Int, onFlag (triv1 s t y1 y2).1 (triv1 s t y1 y2).2) ∧
     (∀ s t : Int, ∀ y : Pt3,
       onFlag ⟨1, s, t⟩ y ↔ (⟨1, s, t⟩, y) = triv1 s t y.x1 y.x2) ∧
     (∀ u v x1 x2 : Int, onFlag (triv2 u v x1 x2).1 (triv2 u v x1 x2).2) ∧
     (∀ u v : Int, ∀ x : Pt3,
       onFlag x ⟨1, u, v⟩ ↔ (x, ⟨1, u, v⟩) = triv2 u v x.x1 x.x2)) ∧
    ((cup3 classA classA classA = 0 ∧ cup3 classB classB classB = 0 ∧
      cup3 classA classA classB = 1 ∧ cup3 classA classB classB = 1) ∧
     (∀ p q : Int,
       cup3 ⟨p, q⟩ classA classA = 0 →
       cup3 ⟨p, q⟩ classB classB = 0 →
       p = 0 ∧ q = 0)) ∧
    ((∀ u : H2Flag,
       cup3 u u classA = u.q * (2 * u.p + u.q) ∧
       cup3 u u classB = u.p * (u.p + 2 * u.q)) ∧
     (∀ u : H2Flag,
       (cup3 u u classA = 0 ∧ cup3 u u classB = 0) ↔ (u.p = 0 ∧ u.q = 0)))
    := by
  exact ⟨⟨t1, t2, t3, t4⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, t5⟩, ⟨t6, t7⟩⟩

end OMA.MO253171

theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  exact OMA.MO253171.main'
