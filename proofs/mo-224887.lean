import OMAStatements.S_mo_224887
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_224887

namespace OMA.P_mo_224887

theorem base {k : Type} [Field k] (a b c : k) :
    (∃ p : k × k, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ projEq1 (invAct a b c p) p) ↔
      ∃ s : k, s * s = a * a + b * c := by
  constructor
  · rintro ⟨⟨x, y⟩, hn, hf⟩
    change (a*x+b*y)*y = x*(c*x-a*y) at hf
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := hn.resolve_right (by simp)
      have hc : c = 0 := by
        simp only [mul_zero, add_zero, sub_zero] at hf
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left hx)).resolve_right hx
      exact ⟨a, by simp [hc]⟩
    · refine ⟨c*x/y-a, ?_⟩
      field_simp [hy]
      linear_combination -c * hf
  · rintro ⟨s, hs⟩
    by_cases hc : c = 0
    · exact ⟨(1, 0), Or.inl one_ne_zero, by simp [projEq1, invAct, hc]⟩
    · refine ⟨(a+s, c), Or.inr hc, ?_⟩
      change (a*(a+s)+b*c)*c = (a+s)*(c*(a+s)-a*c)
      linear_combination -c * hs

theorem qassoc {k : Type} [Field k] (d : k) (x y z : k × k) :
    quadMul d (quadMul d x y) z = quadMul d x (quadMul d y z) := by
  apply Prod.ext <;> simp only [quadMul] <;> ring

theorem qunit {k : Type} [Field k] (d : k) (x : k × k) :
    quadMul d (1, 0) x = x := by
  apply Prod.ext <;> simp [quadMul]

theorem qinv {k : Type} [Field k] (d : k) (hn : ∀ s : k, s*s ≠ d)
    (z : k × k) (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) : ∃ w, quadMul d z w = (1, 0) := by
  rcases z with ⟨u, v⟩
  let n := u*u-d*(v*v)
  have h : n ≠ 0 := by
    intro he
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := hz.resolve_right (by simp)
      exact (mul_ne_zero hu hu) (by simpa [n] using he)
    · apply hn (u/v)
      have he' : u*u-d*(v*v) = 0 := he
      field_simp [hv]
      linear_combination he'
  refine ⟨(u/n, -v/n), ?_⟩
  apply Prod.ext <;> simp only [quadMul]
  · field_simp [h]
    dsimp [n]
    ring
  · field_simp [h]
    ring

theorem qzero {k : Type} [Field k] (d : k) (hn : ∀ s : k, s*s ≠ d)
    {x y : k × k} (h : quadMul d x y = (0, 0)) : x = (0, 0) ∨ y = (0, 0) := by
  by_cases hx : x = (0, 0)
  · exact Or.inl hx
  · have hxy : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra! e
      exact hx (Prod.ext e.1 e.2)
    obtain ⟨w, hw⟩ := qinv d hn x hxy
    have hw' : quadMul d w x = (1, 0) := by
      rw [← hw]
      apply Prod.ext <;> simp only [quadMul] <;> ring
    right
    rw [← qunit d y, ← hw', qassoc, h]
    simp [quadMul]

theorem roots {k : Type} [Field k] (a b c : k)
    (hn : ∀ s : k, s*s ≠ a*a+b*c)
    (P : (k × k) × (k × k))
    (hf : quadProjEq (a*a+b*c) (quadInvAct (a*a+b*c) a b c P) P) :
    quadProjEq (a*a+b*c) P ((a, 1), (c, 0)) ∨
      quadProjEq (a*a+b*c) P ((a, -1), (c, 0)) := by
  rcases P with ⟨⟨x, y⟩, ⟨z, w⟩⟩
  unfold quadProjEq at hf
  have h₁ := congrArg Prod.fst hf
  have h₂ := congrArg Prod.snd hf
  simp [quadInvAct, quadAdd, quadMul] at h₁ h₂
  have h := qzero (a*a+b*c) hn (x := (c*x-a*z-(a*a+b*c)*w, c*y-a*w-z))
    (y := (c*x-a*z+(a*a+b*c)*w, c*y-a*w+z)) (by
      apply Prod.ext <;> simp only [quadMul]
      · linear_combination -c * h₁
      · linear_combination -c * h₂)
  rcases h with h | h
  · left
    unfold quadProjEq
    exact Prod.ext (by
      have e := congrArg Prod.fst h
      simp only [quadMul] at *
      linear_combination e) (by
      have e := congrArg Prod.snd h
      simp only [quadMul] at *
      linear_combination e)
  · right
    unfold quadProjEq
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    dsimp at e₁ e₂
    apply Prod.ext <;> simp only [quadMul]
    · linear_combination e₁
    · linear_combination e₂

theorem intobs (n p q : ℤ) (hq : q ≠ 0) (hn : ¬ IsSquare (n : ℚ)) :
    p*p ≠ n*(q*q) := by
  intro h
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have h' : (p : ℚ)*p = (n : ℚ)*((q : ℚ)*q) := by exact_mod_cast h
  apply hn
  refine ⟨(p : ℚ)/q, ?_⟩
  field_simp [hq']
  linear_combination -h'

end OMA.P_mo_224887

open OMA.P_mo_224887

theorem OMA.solution : type_of% @OMA.S_mo_224887.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k _ a b c _ _
    refine ⟨?_, base a b c⟩
    intro p
    constructor
    · apply Prod.ext <;> simp only [invAct] <;> ring
    · simp only [projEq1, invAct]
      ring
  · intro k _ a b c htwo hn
    dsimp only
    have hb : b ≠ 0 := by intro h; exact hn a (by simp [h])
    have hc : c ≠ 0 := by intro h; exact hn a (by simp [h])
    have hd : a*a+b*c ≠ 0 := by simpa using (Ne.symm (hn 0))
    refine ⟨⟨hb, hc, hd⟩, qassoc _, ?_, qunit _, ?_, qinv _ hn,
      ?_, ?_, ?_, fun p _ => roots a b c hn p, ?_⟩
    · intro x y
      apply Prod.ext <;> simp only [quadMul] <;> ring
    · intro x y z
      apply Prod.ext <;> simp only [quadMul, quadAdd] <;> ring
    · unfold quadProjEq
      apply Prod.ext <;> simp only [quadInvAct, quadAdd, quadMul] <;> ring
    · unfold quadProjEq
      apply Prod.ext <;> simp only [quadInvAct, quadAdd, quadMul] <;> ring
    · intro h
      have h' := congrArg Prod.snd h
      simp [quadMul] at h'
      apply mul_ne_zero htwo hc
      linear_combination h'
    · refine ⟨by simp [quadConj], ?_, ?_, by simp [quadConj], ?_,
        by simp [quadConj], by simp [quadConj]⟩
      · intro x y
        apply Prod.ext <;> simp [quadConj, quadAdd, neg_add, add_comm]
      · intro x y
        apply Prod.ext <;> simp only [quadConj, quadMul] <;> ring
      · intro p
        apply Prod.ext <;> apply Prod.ext <;>
          simp only [quadConj, quadAdd, quadMul, quadInvAct] <;> ring
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    refine ⟨ZMod 3, inferInstance, by decide, ?_⟩
    decide
  · intro k _ h3 hall
    have hone : (1 : k) + 1 = 2 := by ring
    have htwo : (2 : k) = -1 := by linear_combination h3
    have hneg : (-1 : k) ≠ 1 := by
      intro h
      have z : (1 : k) = 0 := by linear_combination h3 + h
      exact one_ne_zero z
    refine ⟨htwo ▸ neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
    · intro s hs
      rcases hall s with h | h | h <;> subst s <;> simp at hs
      all_goals exact hneg hs.symm
    · rintro ⟨lt, hirr, ht, ha, h | h⟩
      · have h12 : lt 1 2 := by simpa [hone] using ha 0 1 1 h
        have h20 : lt 2 0 := by
          have hh : (1 : k) + 2 = 0 := by linear_combination h3
          simpa [hh] using ha 0 1 2 h
        exact hirr 0 (ht _ _ _ (ht _ _ _ h h12) h20)
      · have h21 : lt 2 1 := by simpa [hone] using ha 1 0 1 h
        have h02 : lt 0 2 := by
          have hh : (1 : k) + 2 = 0 := by linear_combination h3
          simpa [hh] using ha 1 0 2 h
        exact hirr 0 (ht _ _ _ (ht _ _ _ h02 h21) h)
  · intro k _ htwo hn u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change u*u+2*(v*v) = 3 at h₁
    change u*v+v*u = 0 at h₂
    have huv : 2*(u*v) = 0 := by linear_combination h₂
    rcases mul_eq_zero.mp ((mul_eq_zero.mp huv).resolve_left htwo) with hu | hv
    · exact (hn (2*v)).2.2 (by rw [hu] at h₁; linear_combination 2 * h₁)
    · exact (hn u).2.1 (by simpa [hv] using h₁)
  · intro p q hq
    exact ⟨intobs 2 p q hq (by decide_cbv), intobs 3 p q hq (by decide_cbv),
      intobs 6 p q hq (by decide_cbv)⟩
