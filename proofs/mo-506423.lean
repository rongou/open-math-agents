import OMAStatements.S_mo_506423
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_506423

open OMA.S_mo_506423

/-!
# Proof of Explicit Crepant Resolution for y^2 = x^3 + u^4 x + u^5 v (mo-506423)
-/

private lemma pow_zero_imp {K : Type} [Field K] {x : K} {n : Nat} (h : x ^ n = 0) : x = 0 := by
  induction n with
  | zero => simp at h
  | succ k ih =>
    have h' : x ^ k * x = 0 := by simpa [pow_succ] using h
    rcases mul_eq_zero.mp h' with hk | hx
    · exact ih hk
    · exact hx

private abbrev sh0 : Fin 4 → Int := fun _ => 0
private abbrev shAt0 : Fin 4 → Int := fun j => if j = 0 then 1 else 0
private abbrev shAt2 : Fin 4 → Int := fun j => if j = 2 then 1 else 0

def resTree : BlowupTree :=
  .node 3 sh0
    .leaf
    .leaf
    (.node 3 sh0
      (.node 2 sh0
        .leaf
        .leaf
        (.node 3 sh0
          (.node 3 sh0 .leaf .leaf .leaf)
          .leaf
          (.node 3 sh0
            (.node 3 sh0
              .leaf
              .leaf
              (.node 3 shAt2 .leaf .leaf .leaf))
            .leaf
            (.node 3 sh0
              (.node 3 shAt0 .leaf .leaf .leaf)
              .leaf
              .leaf))))
      .leaf
      (.node 0 sh0 .leaf .leaf .leaf))

private abbrev v0 : Expr4 := .var 0
private abbrev v1 : Expr4 := .var 1
private abbrev v2 : Expr4 := .var 2
private abbrev v3 : Expr4 := .var 3
private abbrev c1 : Expr4 := .const 1
private abbrev eAdd (a b : Expr4) : Expr4 := .add a b
private abbrev eSub (a b : Expr4) : Expr4 := .sub a b
private abbrev eMul (a b : Expr4) : Expr4 := .mul a b
private abbrev ePow (a : Expr4) (n : Nat) : Expr4 := .pow a n

private def mkMap (m0 m1 m2 m3 : Expr4) : Fin 4 → Expr4
  | ⟨0, _⟩ => m0
  | ⟨1, _⟩ => m1
  | ⟨2, _⟩ => m2
  | ⟨3, _⟩ => m3

private def eq0 : Expr4 := eSub (eSub (eSub (ePow v1 2) v0) (eMul (ePow v0 3) (ePow v2 4))) (eMul (eMul (ePow v0 3) (ePow v2 5)) v3)
private def map0 : Fin 4 → Expr4 := mkMap v0 (eMul v0 v1) (eMul v0 v2) v3
private def exc0 : Expr4 := ePow v0 2
private def eq1 : Expr4 := eSub (eSub (eSub c1 (eMul (ePow v0 3) v1)) (eMul (eMul v0 (ePow v1 3)) (ePow v2 4))) (eMul (eMul (ePow v1 3) (ePow v2 5)) v3)
private def map1 : Fin 4 → Expr4 := mkMap (eMul v0 v1) v1 (eMul v1 v2) v3
private def exc1 : Expr4 := ePow v1 2
private def eq2 : Expr4 := eSub (eSub (eSub (ePow v1 2) v2) (ePow v2 3)) (eMul (ePow v2 3) v3)
private def map2 : Fin 4 → Expr4 := mkMap (eMul (ePow v0 2) v2) (eMul (eMul (ePow v0 3) v1) v2) (eMul v0 v2) (eMul v0 v3)
private def exc2 : Expr4 := eMul (ePow v0 6) (ePow v2 2)
private def eq3 : Expr4 := eSub (eSub (eSub c1 (eMul (ePow v0 2) v2)) (eMul (ePow v0 2) (ePow v2 3))) (eMul (eMul v0 (ePow v2 3)) v3)
private def map3 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 2) (ePow v1 2)) v2) (eMul (eMul (ePow v0 2) (ePow v1 3)) v2) (eMul (eMul v0 v1) v2) (eMul v1 v3)
private def exc3 : Expr4 := eMul (eMul (ePow v0 4) (ePow v1 6)) (ePow v2 2)
private def eq4 : Expr4 := eSub (eSub (eSub (ePow v1 2) v2) (eMul (ePow v0 3) (ePow v2 3))) (eMul (ePow v0 4) (ePow v2 3))
private def map4 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 4) v2) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 6) v1) v2) (ePow v3 3)) (eMul (eMul (ePow v0 3) v2) v3) v3
private def exc4 : Expr4 := eMul (eMul (ePow v0 12) (ePow v2 2)) (ePow v3 6)
private def eq5 : Expr4 := eSub (eSub (eSub c1 (eMul v0 v2)) (eMul (eMul (ePow v0 2) (ePow v1 3)) (ePow v2 3))) (eMul (eMul (ePow v0 3) (ePow v1 4)) (ePow v2 3))
private def map5 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 3) (ePow v1 4)) v2) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 4) (ePow v1 6)) v2) (ePow v3 3)) (eMul (eMul (eMul (ePow v0 2) (ePow v1 3)) v2) v3) v3
private def exc5 : Expr4 := eMul (eMul (eMul (ePow v0 8) (ePow v1 12)) (ePow v2 2)) (ePow v3 6)
private def eq6 : Expr4 := eSub (eSub (eSub (ePow v1 2) v0) (eMul (ePow v0 2) (ePow v2 3))) (eMul (ePow v0 3) (ePow v2 4))
private def map6 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 3) (ePow v2 4)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 4) v1) (ePow v2 6)) (ePow v3 3)) (eMul (eMul (ePow v0 2) (ePow v2 3)) v3) v3
private def exc6 : Expr4 := eMul (eMul (ePow v0 8) (ePow v2 12)) (ePow v3 6)
private def eq7 : Expr4 := eSub (eSub (eSub c1 (eMul (eMul (ePow v0 2) v1) v2)) (eMul (eMul v0 (ePow v1 2)) (ePow v2 3))) (eMul (eMul (ePow v0 2) (ePow v1 3)) (ePow v2 3))
private def map7 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 2) (ePow v1 3)) v2) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 2) (ePow v1 4)) v2) (ePow v3 3)) (eMul (eMul (eMul v0 (ePow v1 2)) v2) v3) v3
private def exc7 : Expr4 := eMul (eMul (eMul (ePow v0 4) (ePow v1 8)) (ePow v2 2)) (ePow v3 6)
private def eq8 : Expr4 := eSub (eSub (eSub (ePow v1 2) v2) (eMul v0 (ePow v2 2))) (eMul (ePow v0 4) (ePow v2 3))
private def map8 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 8) (ePow v2 3)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 12) v1) (ePow v2 4)) (ePow v3 3)) (eMul (eMul (ePow v0 5) (ePow v2 2)) v3) v3
private def exc8 : Expr4 := eMul (eMul (ePow v0 24) (ePow v2 8)) (ePow v3 6)
private def eq9 : Expr4 := eSub (eSub (eSub c1 (eMul v0 v2)) (eMul (eMul v0 v1) (ePow v2 2))) (eMul (eMul (ePow v0 3) (ePow v1 4)) (ePow v2 3))
private def map9 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 5) (ePow v1 8)) (ePow v2 3)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 7) (ePow v1 12)) (ePow v2 4)) (ePow v3 3)) (eMul (eMul (eMul (ePow v0 3) (ePow v1 5)) (ePow v2 2)) v3) v3
private def exc9 : Expr4 := eMul (eMul (eMul (ePow v0 14) (ePow v1 24)) (ePow v2 8)) (ePow v3 6)
private def eq10 : Expr4 := eSub (eSub (ePow v1 2) v2) (eMul v0 (ePow (eSub (eMul v0 v2) c1) 4))
private def map10 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 5) (ePow v3 2)) (ePow (eSub (eMul v0 v2) c1) 8)) (eMul (eMul (eMul (ePow v0 8) v1) (ePow v3 3)) (ePow (eSub (eMul v0 v2) c1) 12)) (eMul (eMul (ePow v0 3) v3) (ePow (eSub (eMul v0 v2) c1) 5)) v3
private def exc10 : Expr4 := eMul (eMul (ePow v0 16) (ePow v3 6)) (ePow (eSub (eMul v0 v2) c1) 24)
private def eq11 : Expr4 := eSub (eSub c1 (eMul v0 v2)) (eMul (eMul (ePow v0 3) v1) (ePow (eSub (eMul v1 v2) c1) 4))
private def map11 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 5) (ePow v1 5)) (ePow v3 2)) (ePow (eSub (eMul v1 v2) c1) 8)) (eMul (eMul (eMul (ePow v0 7) (ePow v1 8)) (ePow v3 3)) (ePow (eSub (eMul v1 v2) c1) 12)) (eMul (eMul (eMul (ePow v0 3) (ePow v1 3)) v3) (ePow (eSub (eMul v1 v2) c1) 5)) v3
private def exc11 : Expr4 := eMul (eMul (eMul (ePow v0 14) (ePow v1 16)) (ePow v3 6)) (ePow (eSub (eMul v1 v2) c1) 24)
private def eq12 : Expr4 := eSub (eSub (ePow v1 2) v0) (eMul (eMul (ePow v0 3) v2) (ePow (eSub v2 c1) 4))
private def map12 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 5) (ePow v2 5)) (ePow v3 2)) (ePow (eSub v2 c1) 8)) (eMul (eMul (eMul (eMul (ePow v0 7) v1) (ePow v2 8)) (ePow v3 3)) (ePow (eSub v2 c1) 12)) (eMul (eMul (eMul (ePow v0 3) (ePow v2 3)) v3) (ePow (eSub v2 c1) 5)) v3
private def exc12 : Expr4 := eMul (eMul (eMul (ePow v0 14) (ePow v2 16)) (ePow v3 6)) (ePow (eSub v2 c1) 24)
private def eq13 : Expr4 := eSub (eSub (eSub c1 (eMul (eMul (ePow v0 2) v1) v2)) (eMul (eMul v0 v1) (ePow v2 2))) (eMul (eMul (ePow v0 2) (ePow v1 3)) (ePow v2 3))
private def map13 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 2) (ePow v1 5)) (ePow v2 3)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 2) (ePow v1 7)) (ePow v2 4)) (ePow v3 3)) (eMul (eMul (eMul v0 (ePow v1 3)) (ePow v2 2)) v3) v3
private def exc13 : Expr4 := eMul (eMul (eMul (ePow v0 4) (ePow v1 14)) (ePow v2 8)) (ePow v3 6)
private def eq14 : Expr4 := eAdd (eSub (ePow v1 2) v2) (eMul (eMul v0 (ePow v2 3)) (ePow (eSub c1 v0) 3))
private def map14 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 5) (ePow v2 5)) (ePow v3 2)) (ePow (eSub v0 c1) 7)) (eMul (eMul (eMul (eMul (ePow v0 8) v1) (ePow v2 7)) (ePow v3 3)) (ePow (eSub v0 c1) 10)) (eMul (eMul (eMul (ePow v0 3) (ePow v2 3)) v3) (ePow (eSub v0 c1) 4)) v3
private def exc14 : Expr4 := eMul (eMul (eMul (ePow v0 16) (ePow v2 14)) (ePow v3 6)) (ePow (eSub v0 c1) 20)
private def eq15 : Expr4 := eAdd (eSub c1 (eMul v0 v2)) (eMul (eMul v1 (ePow v2 3)) (ePow (eSub c1 (eMul v0 v1)) 3))
private def map15 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v1 5) (ePow v2 5)) (ePow v3 2)) (ePow (eSub (eMul v0 v1) c1) 7)) (eMul (eMul (eMul (ePow v1 8) (ePow v2 7)) (ePow v3 3)) (ePow (eSub (eMul v0 v1) c1) 10)) (eMul (eMul (eMul (ePow v1 3) (ePow v2 3)) v3) (ePow (eSub (eMul v0 v1) c1) 4)) v3
private def exc15 : Expr4 := eMul (eMul (eMul (ePow v1 16) (ePow v2 14)) (ePow v3 6)) (ePow (eSub (eMul v0 v1) c1) 20)
private def eq16 : Expr4 := eAdd (eSub (ePow v1 2) v0) (eMul v2 (ePow (eSub c1 (eMul v0 v2)) 3))
private def map16 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v2 5) (ePow v3 2)) (ePow (eSub (eMul v0 v2) c1) 7)) (eMul (eMul (eMul v1 (ePow v2 8)) (ePow v3 3)) (ePow (eSub (eMul v0 v2) c1) 10)) (eMul (eMul (ePow v2 3) v3) (ePow (eSub (eMul v0 v2) c1) 4)) v3
private def exc16 : Expr4 := eMul (eMul (ePow v2 16) (ePow v3 6)) (ePow (eSub (eMul v0 v2) c1) 20)
private def eq17 : Expr4 := eSub (eSub (eSub c1 (eMul v0 v2)) (eMul (eMul (ePow v0 2) v1) v2)) (eMul (eMul (ePow v0 2) (ePow v1 3)) (ePow v2 3))
private def map17 : Fin 4 → Expr4 := mkMap (eMul (eMul (eMul (ePow v0 2) (ePow v1 7)) (ePow v2 5)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 2) (ePow v1 10)) (ePow v2 7)) (ePow v3 3)) (eMul (eMul (eMul v0 (ePow v1 4)) (ePow v2 3)) v3) v3
private def exc17 : Expr4 := eMul (eMul (eMul (ePow v0 4) (ePow v1 20)) (ePow v2 14)) (ePow v3 6)
private def eq18 : Expr4 := eSub (eSub (eSub (ePow v1 2) v0) (eMul (ePow v0 2) v2)) (eMul (ePow v0 2) (ePow v2 3))
private def map18 : Fin 4 → Expr4 := mkMap (eMul (eMul (ePow v0 2) (ePow v2 7)) (ePow v3 2)) (eMul (eMul (eMul (ePow v0 2) v1) (ePow v2 10)) (ePow v3 3)) (eMul (eMul v0 (ePow v2 4)) v3) v3
private def exc18 : Expr4 := eMul (eMul (ePow v0 4) (ePow v2 20)) (ePow v3 6)
private def eq19 : Expr4 := eSub (eSub (eSub c1 (eMul (eMul (ePow v0 3) (ePow v1 2)) v2)) (eMul (eMul v0 (ePow v1 2)) (ePow v2 3))) (eMul (eMul v1 (ePow v2 3)) v3)
private def map19 : Fin 4 → Expr4 := mkMap (eMul (eMul v0 (ePow v1 2)) v2) (eMul (ePow v1 2) v2) (eMul v1 v2) v3
private def exc19 : Expr4 := eMul (ePow v1 4) (ePow v2 2)
private def eq20 : Expr4 := eSub (eSub (eSub c1 (eMul v2 v3)) (eMul v0 (ePow v2 2))) (eMul (ePow v0 3) (ePow v2 2))
private def map20 : Fin 4 → Expr4 := mkMap (eMul (eMul v0 (ePow v1 2)) (ePow v2 2)) (eMul (ePow v1 3) (ePow v2 2)) (eMul v1 v2) (eMul v1 v3)
private def exc20 : Expr4 := eMul (ePow v1 6) (ePow v2 4)
private def eq21 : Expr4 := eSub (eSub (eSub (ePow v1 2) v3) v0) (ePow v0 3)
private def map21 : Fin 4 → Expr4 := mkMap (eMul v0 (ePow v2 2)) (eMul v1 (ePow v2 3)) v2 (eMul v2 v3)
private def exc21 : Expr4 := ePow v2 6
private def eq22 : Expr4 := eSub (eSub (eSub (ePow v1 2) v2) (eMul v0 (ePow v2 2))) (eMul (ePow v0 3) (ePow v2 2))
private def map22 : Fin 4 → Expr4 := mkMap (eMul (eMul v0 (ePow v2 2)) (ePow v3 2)) (eMul (eMul v1 (ePow v2 2)) (ePow v3 3)) (eMul v2 v3) v3
private def exc22 : Expr4 := eMul (ePow v2 4) (ePow v3 6)

def resCharts : List (Expr4 × (Fin 4 → Expr4) × Expr4) := [
  (eq0, map0, exc0),
  (eq1, map1, exc1),
  (eq2, map2, exc2),
  (eq3, map3, exc3),
  (eq4, map4, exc4),
  (eq5, map5, exc5),
  (eq6, map6, exc6),
  (eq7, map7, exc7),
  (eq8, map8, exc8),
  (eq9, map9, exc9),
  (eq10, map10, exc10),
  (eq11, map11, exc11),
  (eq12, map12, exc12),
  (eq13, map13, exc13),
  (eq14, map14, exc14),
  (eq15, map15, exc15),
  (eq16, map16, exc16),
  (eq17, map17, exc17),
  (eq18, map18, exc18),
  (eq19, map19, exc19),
  (eq20, map20, exc20),
  (eq21, map21, exc21),
  (eq22, map22, exc22)
]

private def vec4 {K : Type} (a b c d : K) : Fin 4 → K
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private lemma vec4_eta {K : Type} (p : Fin 4 → K) : vec4 (p 0) (p 1) (p 2) (p 3) = p := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

lemma sing_locus (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ p : Fin 4 → K, IsSingularPoint K weierstrassPoly p ↔ p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 := by
  intro p
  constructor
  · rintro ⟨_, hg⟩
    have hg0 := hg 0; have hg1 := hg 1; have hg3 := hg 3
    simp [weierstrassPoly, pderiv, eval4] at hg0 hg1 hg3
    have hp2 : p 2 = 0 := hg3
    have hp1 : p 1 = 0 := hg1.resolve_left h2
    have hp0 : p 0 = 0 := by
      rw [hp2] at hg0
      have hmul : (3 : K) * p 0 ^ 2 = 0 := by linear_combination -hg0
      exact pow_zero_imp ((mul_eq_zero.mp hmul).resolve_left h3)
    exact ⟨hp0, hp1, hp2⟩
  · rintro ⟨hp0, hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · simp [weierstrassPoly, eval4, hp0, hp1, hp2]
    · intro i
      match i with
      | ⟨0, _⟩ => simp [weierstrassPoly, pderiv, eval4, hp0, hp1, hp2]
      | ⟨1, _⟩ => simp [weierstrassPoly, pderiv, eval4, hp0, hp1, hp2]
      | ⟨2, _⟩ => simp [weierstrassPoly, pderiv, eval4, hp0, hp1, hp2]
      | ⟨3, _⟩ => simp [weierstrassPoly, pderiv, eval4, hp0, hp1, hp2]

private lemma smooth_of_linear_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {f : Expr4} (p : Fin 4 → K) (hs : IsSingularPoint K f p)
    (hcert : ∀ a b c d : K,
      2 * eval4 f (vec4 a b c d) -
      a * eval4 (pderiv 0 f) (vec4 a b c d) +
      b * eval4 (pderiv 1 f) (vec4 a b c d) -
      c * eval4 (pderiv 2 f) (vec4 a b c d) = 2) :
    False := by
  have hc := hcert (p 0) (p 1) (p 2) (p 3)
  rw [vec4_eta, hs.1, hs.2 0, hs.2 1, hs.2 2] at hc
  exact h2 (by linear_combination -hc)

private lemma smooth_0 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq0 := by
  have _ := h2; have _ := h3
  intro p ⟨_, hg⟩
  have hg0 := hg 0; have hg3 := hg 3
  simp [eq0, pderiv, eval4] at hg0 hg3
  rcases hg3 with ha0 | hc0
  · rw [ha0] at hg0; exact one_ne_zero (by linear_combination -hg0)
  · rw [hc0] at hg0; exact one_ne_zero (by linear_combination -hg0)

private lemma smooth_1 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq1 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq1, pderiv, eval4, vec4]; ring

private lemma smooth_2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq2 := by
  have _ := h2; have _ := h3
  intro p ⟨_, hg⟩
  have hg2 := hg 2; have hg3 := hg 3
  simp [eq2, pderiv, eval4] at hg2 hg3
  rw [hg3] at hg2; exact one_ne_zero (by linear_combination -hg2)

private lemma smooth_3 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq3 := by
  have _ := h2; have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg3 := hg 3
  simp [eq3, pderiv, eval4] at hf hg0 hg3
  rcases hg3 with ha0 | hc0
  · rw [ha0] at hf; exact one_ne_zero (by linear_combination hf)
  · rw [hc0] at hf; exact one_ne_zero (by linear_combination hf)

private lemma smooth_4 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq4 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg1 := hg 1; have hg2 := hg 2
  simp [eq4, pderiv, eval4] at hf hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have hc : p 2 = 0 := by
    have hmul : (2 : K) * p 2 = 0 := by linear_combination p 2 * hg2 - 3 * hf + 3 * p 1 * hb
    exact (mul_eq_zero.mp hmul).resolve_left h2
  rw [hc] at hg2
  exact one_ne_zero (by linear_combination -hg2)

private lemma smooth_5 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq5 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq5, pderiv, eval4, vec4]; ring

private lemma smooth_6 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq6 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2
  simp [eq6, pderiv, eval4] at hf hg0 hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have hfac : p 0 ^ 2 * p 2 ^ 2 * (4 * p 0 * p 2 + 3) = 0 := by linear_combination -hg2
  rcases mul_eq_zero.mp hfac with hac | h43
  · rcases mul_eq_zero.mp hac with ha | hc
    · have ha0 : p 0 = 0 := pow_zero_imp ha
      rw [ha0] at hg0; exact one_ne_zero (by linear_combination -hg0)
    · have hc0 : p 2 = 0 := pow_zero_imp hc
      rw [hc0] at hg0; exact one_ne_zero (by linear_combination -hg0)
  · have h2a : p 0 * (p 0 ^ 2 * p 2 ^ 4 - 1) = 0 := by
      linear_combination -p 0 * hg0 + 2 * hf - 2 * p 1 * hb
    have h3a : p 0 * (p 0 * p 2 ^ 3 + 2) = 0 := by
      linear_combination p 0 * hg0 - 3 * hf + 3 * p 1 * hb
    have ha_ne : p 0 ≠ 0 := by
      intro ha0; rw [ha0] at hg0; exact one_ne_zero (by linear_combination -hg0)
    have he1 : p 0 ^ 2 * p 2 ^ 4 - 1 = 0 := (mul_eq_zero.mp h2a).resolve_left ha_ne
    have he2 : p 0 * p 2 ^ 3 + 2 = 0 := (mul_eq_zero.mp h3a).resolve_left ha_ne
    exact h2 (by linear_combination 4 * he1 - 4 * p 0 * p 2 * he2 + 2 * h43)

private lemma smooth_7 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq7 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq7, pderiv, eval4, vec4]; ring

private lemma smooth_8 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq8 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2
  simp [eq8, pderiv, eval4] at hf hg0 hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have hfac : p 2 ^ 2 * (4 * p 0 ^ 3 * p 2 + 1) = 0 := by linear_combination -hg0
  rcases mul_eq_zero.mp hfac with hc | h41
  · have hc0 : p 2 = 0 := pow_zero_imp hc
    rw [hc0] at hg2; exact one_ne_zero (by linear_combination -hg2)
  · have hc_ne : p 2 ≠ 0 := by
      intro hc0; rw [hc0] at hg2; exact one_ne_zero (by linear_combination -hg2)
    have h2c : p 2 * (p 0 * p 2 + 2) = 0 := by
      linear_combination p 2 * hg2 - 3 * hf + 3 * p 1 * hb
    have hac : p 0 * p 2 + 2 = 0 := (mul_eq_zero.mp h2c).resolve_left hc_ne
    have hfe : p 2 * (1 + p 0 * p 2 + p 0 ^ 4 * p 2 ^ 2) = 0 := by
      linear_combination -hf + p 1 * hb
    have he : 1 + p 0 * p 2 + p 0 ^ 4 * p 2 ^ 2 = 0 := (mul_eq_zero.mp hfe).resolve_left hc_ne
    exact h2 (by linear_combination -4 * he + 3 * hac + p 0 * p 2 * h41)

private lemma smooth_9 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq9 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq9, pderiv, eval4, vec4]; ring

private lemma smooth_10 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq10 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2
  simp [eq10, pderiv, eval4] at hf hg0 hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have h51 : 5 * p 0 * p 2 - 1 = 0 := by
    linear_combination 4 * p 0 ^ 2 * hg0 - (5 * p 0 * p 2 - 1) * hg2
  have h31 : 3 * p 0 * p 2 + 1 = 0 := by
    linear_combination -4 * p 0 * hf + 4 * p 0 * p 1 * hb + (p 0 * p 2 - 1) * hg2
  have h8 : (2 : K) * (2 * 2) = 0 := by linear_combination 5 * h31 - 3 * h51
  exact h2 ((mul_eq_zero.mp h8).resolve_right (mul_ne_zero h2 h2))

private lemma smooth_11 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq11 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq11, pderiv, eval4, vec4]; ring

private lemma smooth_12 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq12 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1
  simp [eq12, pderiv, eval4] at hf hg0 hg1
  have hb : p 1 = 0 := hg1.resolve_left h2
  have ha : p 0 = 0 := by
    have hmul : (2 : K) * p 0 = 0 := by linear_combination p 0 * hg0 - 3 * hf + 3 * p 1 * hb
    exact (mul_eq_zero.mp hmul).resolve_left h2
  rw [ha] at hg0
  exact one_ne_zero (by linear_combination -hg0)

private lemma smooth_13 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq13 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq13, pderiv, eval4, vec4]; ring

private lemma smooth_14 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq14 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg1 := hg 1; have hg2 := hg 2
  simp [eq14, pderiv, eval4] at hf hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have hc : p 2 = 0 := by
    have hmul : (2 : K) * p 2 = 0 := by linear_combination p 2 * hg2 - 3 * hf + 3 * p 1 * hb
    exact (mul_eq_zero.mp hmul).resolve_left h2
  rw [hc] at hg2
  exact one_ne_zero (by linear_combination -hg2)

private lemma smooth_15 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq15 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq15, pderiv, eval4, vec4]; ring

private lemma smooth_16 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq16 := by
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1; have hg2 := hg 2
  simp [eq16, pderiv, eval4] at hf hg0 hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have h41 : 4 * p 0 * p 2 - 1 = 0 := by
    linear_combination 3 * p 2 ^ 2 * hg2 - (4 * p 0 * p 2 - 1) * hg0
  have h21 : 2 * p 0 * p 2 + 1 = 0 := by
    linear_combination -3 * p 2 * hf + 3 * p 2 * p 1 * hb - (1 - p 0 * p 2) * hg0
  exact h3 (by linear_combination 2 * h21 - h41)

private lemma smooth_17 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq17 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq17, pderiv, eval4, vec4]; ring

private lemma smooth_18 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq18 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg0 := hg 0; have hg1 := hg 1
  simp [eq18, pderiv, eval4] at hf hg0 hg1
  have hb : p 1 = 0 := hg1.resolve_left h2
  have ha : p 0 = 0 := by linear_combination p 0 * hg0 - 2 * hf + 2 * p 1 * hb
  rw [ha] at hg0
  exact one_ne_zero (by linear_combination -hg0)

private lemma smooth_19 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq19 := by
  have _ := h3
  intro p hs
  refine smooth_of_linear_two h2 p hs (fun a b c d => ?_)
  simp [eq19, pderiv, eval4, vec4]; ring

private lemma smooth_20 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq20 := by
  have _ := h2; have _ := h3
  intro p ⟨hf, hg⟩
  have hg2 := hg 2; have hg3 := hg 3
  simp [eq20, pderiv, eval4] at hf hg2 hg3
  rw [hg3] at hf; exact one_ne_zero (by linear_combination hf)

private lemma smooth_21 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq21 := by
  have _ := h2; have _ := h3
  intro p ⟨_, hg⟩
  have hg3 := hg 3
  simp [eq21, pderiv, eval4] at hg3

private lemma smooth_22 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsSmoothHypersurface K eq22 := by
  have _ := h3
  intro p ⟨hf, hg⟩
  have hg1 := hg 1; have hg2 := hg 2
  simp [eq22, pderiv, eval4] at hf hg1 hg2
  have hb : p 1 = 0 := hg1.resolve_left h2
  have hc : p 2 = 0 := by linear_combination p 2 * hg2 - 2 * hf + 2 * p 1 * hb
  rw [hc] at hg2
  exact one_ne_zero (by linear_combination -hg2)

private lemma chart_ok_0 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[0]'(by decide)) p j = eval4 (map0 j) p) ∧
    IsSmoothHypersurface K eq0 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map0 j) p) = eval4 exc0 p * eval4 eq0 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map0 p = eval4 exc0 p ∨ jacobianDet4 map0 p = - eval4 exc0 p) := by
  refine ⟨?_, smooth_0 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map0, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map0, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map0, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map0, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map0, mkMap, exc0, eq0, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map0, mkMap, exc0, pderiv, eval4]; ring

private lemma chart_ok_1 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[1]'(by decide)) p j = eval4 (map1 j) p) ∧
    IsSmoothHypersurface K eq1 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map1 j) p) = eval4 exc1 p * eval4 eq1 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map1 p = eval4 exc1 p ∨ jacobianDet4 map1 p = - eval4 exc1 p) := by
  refine ⟨?_, smooth_1 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map1, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map1, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map1, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map1, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map1, mkMap, exc1, eq1, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map1, mkMap, exc1, pderiv, eval4]; ring

private lemma chart_ok_2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[2]'(by decide)) p j = eval4 (map2 j) p) ∧
    IsSmoothHypersurface K eq2 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map2 j) p) = eval4 exc2 p * eval4 eq2 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map2 p = eval4 exc2 p ∨ jacobianDet4 map2 p = - eval4 exc2 p) := by
  refine ⟨?_, smooth_2 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map2, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map2, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map2, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map2, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map2, mkMap, exc2, eq2, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map2, mkMap, exc2, pderiv, eval4]; ring

private lemma chart_ok_3 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[3]'(by decide)) p j = eval4 (map3 j) p) ∧
    IsSmoothHypersurface K eq3 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map3 j) p) = eval4 exc3 p * eval4 eq3 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map3 p = eval4 exc3 p ∨ jacobianDet4 map3 p = - eval4 exc3 p) := by
  refine ⟨?_, smooth_3 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map3, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map3, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map3, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map3, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map3, mkMap, exc3, eq3, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map3, mkMap, exc3, pderiv, eval4]; ring

private lemma chart_ok_4 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[4]'(by decide)) p j = eval4 (map4 j) p) ∧
    IsSmoothHypersurface K eq4 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map4 j) p) = eval4 exc4 p * eval4 eq4 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map4 p = eval4 exc4 p ∨ jacobianDet4 map4 p = - eval4 exc4 p) := by
  refine ⟨?_, smooth_4 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map4, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map4, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map4, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map4, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map4, mkMap, exc4, eq4, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map4, mkMap, exc4, pderiv, eval4]; ring

private lemma chart_ok_5 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[5]'(by decide)) p j = eval4 (map5 j) p) ∧
    IsSmoothHypersurface K eq5 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map5 j) p) = eval4 exc5 p * eval4 eq5 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map5 p = eval4 exc5 p ∨ jacobianDet4 map5 p = - eval4 exc5 p) := by
  refine ⟨?_, smooth_5 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map5, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map5, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map5, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map5, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map5, mkMap, exc5, eq5, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map5, mkMap, exc5, pderiv, eval4]; ring

private lemma chart_ok_6 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[6]'(by decide)) p j = eval4 (map6 j) p) ∧
    IsSmoothHypersurface K eq6 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map6 j) p) = eval4 exc6 p * eval4 eq6 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map6 p = eval4 exc6 p ∨ jacobianDet4 map6 p = - eval4 exc6 p) := by
  refine ⟨?_, smooth_6 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map6, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map6, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map6, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map6, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map6, mkMap, exc6, eq6, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map6, mkMap, exc6, pderiv, eval4]; ring

private lemma chart_ok_7 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[7]'(by decide)) p j = eval4 (map7 j) p) ∧
    IsSmoothHypersurface K eq7 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map7 j) p) = eval4 exc7 p * eval4 eq7 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map7 p = eval4 exc7 p ∨ jacobianDet4 map7 p = - eval4 exc7 p) := by
  refine ⟨?_, smooth_7 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map7, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map7, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map7, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map7, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map7, mkMap, exc7, eq7, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map7, mkMap, exc7, pderiv, eval4]; ring

private lemma chart_ok_8 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[8]'(by decide)) p j = eval4 (map8 j) p) ∧
    IsSmoothHypersurface K eq8 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map8 j) p) = eval4 exc8 p * eval4 eq8 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map8 p = eval4 exc8 p ∨ jacobianDet4 map8 p = - eval4 exc8 p) := by
  refine ⟨?_, smooth_8 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map8, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map8, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map8, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map8, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map8, mkMap, exc8, eq8, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map8, mkMap, exc8, pderiv, eval4]; ring

private lemma chart_ok_9 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[9]'(by decide)) p j = eval4 (map9 j) p) ∧
    IsSmoothHypersurface K eq9 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map9 j) p) = eval4 exc9 p * eval4 eq9 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map9 p = eval4 exc9 p ∨ jacobianDet4 map9 p = - eval4 exc9 p) := by
  refine ⟨?_, smooth_9 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map9, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map9, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map9, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map9, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map9, mkMap, exc9, eq9, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map9, mkMap, exc9, pderiv, eval4]; ring

private lemma chart_ok_10 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[10]'(by decide)) p j = eval4 (map10 j) p) ∧
    IsSmoothHypersurface K eq10 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map10 j) p) = eval4 exc10 p * eval4 eq10 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map10 p = eval4 exc10 p ∨ jacobianDet4 map10 p = - eval4 exc10 p) := by
  refine ⟨?_, smooth_10 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map10, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map10, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map10, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map10, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map10, mkMap, exc10, eq10, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map10, mkMap, exc10, pderiv, eval4]; ring

private lemma chart_ok_11 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[11]'(by decide)) p j = eval4 (map11 j) p) ∧
    IsSmoothHypersurface K eq11 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map11 j) p) = eval4 exc11 p * eval4 eq11 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map11 p = eval4 exc11 p ∨ jacobianDet4 map11 p = - eval4 exc11 p) := by
  refine ⟨?_, smooth_11 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map11, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map11, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map11, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map11, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map11, mkMap, exc11, eq11, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map11, mkMap, exc11, pderiv, eval4]; ring

private lemma chart_ok_12 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[12]'(by decide)) p j = eval4 (map12 j) p) ∧
    IsSmoothHypersurface K eq12 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map12 j) p) = eval4 exc12 p * eval4 eq12 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map12 p = eval4 exc12 p ∨ jacobianDet4 map12 p = - eval4 exc12 p) := by
  refine ⟨?_, smooth_12 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map12, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map12, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map12, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map12, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map12, mkMap, exc12, eq12, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map12, mkMap, exc12, pderiv, eval4]; ring

private lemma chart_ok_13 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[13]'(by decide)) p j = eval4 (map13 j) p) ∧
    IsSmoothHypersurface K eq13 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map13 j) p) = eval4 exc13 p * eval4 eq13 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map13 p = eval4 exc13 p ∨ jacobianDet4 map13 p = - eval4 exc13 p) := by
  refine ⟨?_, smooth_13 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map13, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map13, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map13, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map13, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map13, mkMap, exc13, eq13, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map13, mkMap, exc13, pderiv, eval4]; ring

private lemma chart_ok_14 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[14]'(by decide)) p j = eval4 (map14 j) p) ∧
    IsSmoothHypersurface K eq14 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map14 j) p) = eval4 exc14 p * eval4 eq14 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map14 p = eval4 exc14 p ∨ jacobianDet4 map14 p = - eval4 exc14 p) := by
  refine ⟨?_, smooth_14 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map14, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map14, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map14, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map14, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map14, mkMap, exc14, eq14, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map14, mkMap, exc14, pderiv, eval4]; ring

private lemma chart_ok_15 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[15]'(by decide)) p j = eval4 (map15 j) p) ∧
    IsSmoothHypersurface K eq15 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map15 j) p) = eval4 exc15 p * eval4 eq15 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map15 p = eval4 exc15 p ∨ jacobianDet4 map15 p = - eval4 exc15 p) := by
  refine ⟨?_, smooth_15 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map15, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map15, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map15, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map15, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map15, mkMap, exc15, eq15, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map15, mkMap, exc15, pderiv, eval4]; ring

private lemma chart_ok_16 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[16]'(by decide)) p j = eval4 (map16 j) p) ∧
    IsSmoothHypersurface K eq16 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map16 j) p) = eval4 exc16 p * eval4 eq16 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map16 p = eval4 exc16 p ∨ jacobianDet4 map16 p = - eval4 exc16 p) := by
  refine ⟨?_, smooth_16 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map16, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map16, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map16, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map16, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map16, mkMap, exc16, eq16, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map16, mkMap, exc16, pderiv, eval4]; ring

private lemma chart_ok_17 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[17]'(by decide)) p j = eval4 (map17 j) p) ∧
    IsSmoothHypersurface K eq17 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map17 j) p) = eval4 exc17 p * eval4 eq17 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map17 p = eval4 exc17 p ∨ jacobianDet4 map17 p = - eval4 exc17 p) := by
  refine ⟨?_, smooth_17 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map17, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map17, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map17, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map17, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map17, mkMap, exc17, eq17, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map17, mkMap, exc17, pderiv, eval4]; ring

private lemma chart_ok_18 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[18]'(by decide)) p j = eval4 (map18 j) p) ∧
    IsSmoothHypersurface K eq18 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map18 j) p) = eval4 exc18 p * eval4 eq18 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map18 p = eval4 exc18 p ∨ jacobianDet4 map18 p = - eval4 exc18 p) := by
  refine ⟨?_, smooth_18 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map18, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map18, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map18, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map18, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map18, mkMap, exc18, eq18, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map18, mkMap, exc18, pderiv, eval4]; ring

private lemma chart_ok_19 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[19]'(by decide)) p j = eval4 (map19 j) p) ∧
    IsSmoothHypersurface K eq19 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map19 j) p) = eval4 exc19 p * eval4 eq19 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map19 p = eval4 exc19 p ∨ jacobianDet4 map19 p = - eval4 exc19 p) := by
  refine ⟨?_, smooth_19 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map19, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map19, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map19, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map19, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map19, mkMap, exc19, eq19, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map19, mkMap, exc19, pderiv, eval4]; ring

private lemma chart_ok_20 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[20]'(by decide)) p j = eval4 (map20 j) p) ∧
    IsSmoothHypersurface K eq20 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map20 j) p) = eval4 exc20 p * eval4 eq20 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map20 p = eval4 exc20 p ∨ jacobianDet4 map20 p = - eval4 exc20 p) := by
  refine ⟨?_, smooth_20 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map20, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map20, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map20, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map20, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map20, mkMap, exc20, eq20, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map20, mkMap, exc20, pderiv, eval4]; ring

private lemma chart_ok_21 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[21]'(by decide)) p j = eval4 (map21 j) p) ∧
    IsSmoothHypersurface K eq21 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map21 j) p) = eval4 exc21 p * eval4 eq21 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map21 p = eval4 exc21 p ∨ jacobianDet4 map21 p = - eval4 exc21 p) := by
  refine ⟨?_, smooth_21 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map21, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map21, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map21, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map21, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map21, mkMap, exc21, eq21, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map21, mkMap, exc21, pderiv, eval4]; ring

private lemma chart_ok_22 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain (resTree.leaves[22]'(by decide)) p j = eval4 (map22 j) p) ∧
    IsSmoothHypersurface K eq22 ∧
    (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map22 j) p) = eval4 exc22 p * eval4 eq22 p) ∧
    (∀ (p : Fin 4 → K), jacobianDet4 map22 p = eval4 exc22 p ∨ jacobianDet4 map22 p = - eval4 exc22 p) := by
  refine ⟨?_, smooth_22 K h2 h3, ?_, ?_⟩
  · intro p j
    match j with
    | ⟨0, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map22, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨1, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map22, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨2, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map22, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring
    | ⟨3, _⟩ => simp [resTree, BlowupTree.leaves, threeOthers, evalBlowupChain, evalElemBlowup, elemBlowupMap, map22, mkMap, eval4, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  · intro p; simp [weierstrassPoly, map22, mkMap, exc22, eq22, eval4]; ring
  · intro p; left; simp [jacobianDet4, det4, det3, map22, mkMap, exc22, pderiv, eval4]; ring

lemma all_charts_ok (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ (i : Nat) (hi : i < resTree.leaves.length) (hc : i < resCharts.length),
      let ch := resTree.leaves[i]'hi
      let (eq, map, exc) := resCharts[i]'hc
      (∀ (p : Fin 4 → K) (j : Fin 4), evalBlowupChain ch p j = eval4 (map j) p) ∧
      IsSmoothHypersurface K eq ∧
      (∀ (p : Fin 4 → K), eval4 weierstrassPoly (fun j => eval4 (map j) p) = eval4 exc p * eval4 eq p) ∧
      (∀ (p : Fin 4 → K), jacobianDet4 map p = eval4 exc p ∨ jacobianDet4 map p = - eval4 exc p) := by
  intro i hi hc
  have hi23 : i < 23 := hi
  match i, hi23 with
  | 0, _ => exact chart_ok_0 K h2 h3
  | 1, _ => exact chart_ok_1 K h2 h3
  | 2, _ => exact chart_ok_2 K h2 h3
  | 3, _ => exact chart_ok_3 K h2 h3
  | 4, _ => exact chart_ok_4 K h2 h3
  | 5, _ => exact chart_ok_5 K h2 h3
  | 6, _ => exact chart_ok_6 K h2 h3
  | 7, _ => exact chart_ok_7 K h2 h3
  | 8, _ => exact chart_ok_8 K h2 h3
  | 9, _ => exact chart_ok_9 K h2 h3
  | 10, _ => exact chart_ok_10 K h2 h3
  | 11, _ => exact chart_ok_11 K h2 h3
  | 12, _ => exact chart_ok_12 K h2 h3
  | 13, _ => exact chart_ok_13 K h2 h3
  | 14, _ => exact chart_ok_14 K h2 h3
  | 15, _ => exact chart_ok_15 K h2 h3
  | 16, _ => exact chart_ok_16 K h2 h3
  | 17, _ => exact chart_ok_17 K h2 h3
  | 18, _ => exact chart_ok_18 K h2 h3
  | 19, _ => exact chart_ok_19 K h2 h3
  | 20, _ => exact chart_ok_20 K h2 h3
  | 21, _ => exact chart_ok_21 K h2 h3
  | 22, _ => exact chart_ok_22 K h2 h3
  | _ + 23, h => omega

lemma birational_smooth (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ p : Fin 4 → K, eval4 weierstrassPoly p = 0 →
      ¬ (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) →
      ∃ (i : Nat) (hc : i < resCharts.length) (t : Fin 4 → K),
        let (eq, map, exc) := resCharts[i]'hc
        eval4 eq t = 0 ∧ (∀ j, eval4 (map j) t = p j) ∧ eval4 exc t ≠ 0 := by
  intro p hp hns
  by_cases hx : p 0 ≠ 0
  · let t := vec4 (p 0) (p 1 / p 0) (p 2 / p 0) (p 3)
    have hmap : ∀ j, eval4 (map0 j) t = p j := by
      intro j; match j with
      | ⟨0, _⟩ => simp [t, map0, mkMap, eval4, vec4]
      | ⟨1, _⟩ => simp [t, map0, mkMap, eval4, vec4, mul_div_cancel₀ _ hx]
      | ⟨2, _⟩ => simp [t, map0, mkMap, eval4, vec4, mul_div_cancel₀ _ hx]
      | ⟨3, _⟩ => simp [t, map0, mkMap, eval4, vec4]
    have hexc : eval4 exc0 t ≠ 0 := by
      simp [t, exc0, eval4, vec4]; exact hx
    refine ⟨0, by decide, t, ?_, hmap, hexc⟩
    have hst := (chart_ok_0 K h2 h3).2.2.1 t
    have hfun : (fun j => eval4 (map0 j) t) = p := funext hmap
    rw [hfun, hp] at hst
    exact (mul_eq_zero.mp hst.symm).resolve_left hexc
  · have hx0 : p 0 = 0 := Classical.byContradiction (fun h => hx h)
    by_cases hy : p 1 ≠ 0
    · let t := vec4 (p 0 / p 1) (p 1) (p 2 / p 1) (p 3)
      have hmap : ∀ j, eval4 (map1 j) t = p j := by
        intro j; match j with
        | ⟨0, _⟩ => simp [t, map1, mkMap, eval4, vec4, div_mul_cancel₀ _ hy]
        | ⟨1, _⟩ => simp [t, map1, mkMap, eval4, vec4]
        | ⟨2, _⟩ => simp [t, map1, mkMap, eval4, vec4, mul_div_cancel₀ _ hy]
        | ⟨3, _⟩ => simp [t, map1, mkMap, eval4, vec4]
      have hexc : eval4 exc1 t ≠ 0 := by
        simp [t, exc1, eval4, vec4]; exact hy
      refine ⟨1, by decide, t, ?_, hmap, hexc⟩
      have hst := (chart_ok_1 K h2 h3).2.2.1 t
      have hfun : (fun j => eval4 (map1 j) t) = p := funext hmap
      rw [hfun, hp] at hst
      exact (mul_eq_zero.mp hst.symm).resolve_left hexc
    · have hy0 : p 1 = 0 := Classical.byContradiction (fun h => hy h)
      have hu : p 2 ≠ 0 := fun hu0 => hns ⟨hx0, hy0, hu0⟩
      let t := vec4 0 0 (p 2) (p 3 / p 2)
      have hmap : ∀ j, eval4 (map21 j) t = p j := by
        intro j; match j with
        | ⟨0, _⟩ => simp [t, map21, mkMap, eval4, vec4, hx0]
        | ⟨1, _⟩ => simp [t, map21, mkMap, eval4, vec4, hy0]
        | ⟨2, _⟩ => simp [t, map21, mkMap, eval4, vec4]
        | ⟨3, _⟩ => simp [t, map21, mkMap, eval4, vec4, mul_div_cancel₀ _ hu]
      have hexc : eval4 exc21 t ≠ 0 := by
        simp [t, exc21, eval4, vec4]; exact hu
      refine ⟨21, by decide, t, ?_, hmap, hexc⟩
      have hst := (chart_ok_21 K h2 h3).2.2.1 t
      have hfun : (fun j => eval4 (map21 j) t) = p := funext hmap
      rw [hfun, hp] at hst
      exact (mul_eq_zero.mp hst.symm).resolve_left hexc

lemma surjective_all (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∀ p : Fin 4 → K, eval4 weierstrassPoly p = 0 →
      ∃ (i : Nat) (hc : i < resCharts.length) (t : Fin 4 → K),
        let (eq, map, _exc) := resCharts[i]'hc
        eval4 eq t = 0 ∧ (∀ j, eval4 (map j) t = p j) := by
  intro p hp
  by_cases hsing : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0
  · rcases hsing with ⟨hx, hy, hu⟩
    refine ⟨0, by decide, vec4 0 0 0 (p 3), ?_, ?_⟩
    · simp [eq0, eval4, vec4]
    · intro j; match j with
      | ⟨0, _⟩ => simp [map0, mkMap, eval4, vec4, hx]
      | ⟨1, _⟩ => simp [map0, mkMap, eval4, vec4, hy]
      | ⟨2, _⟩ => simp [map0, mkMap, eval4, vec4, hu]
      | ⟨3, _⟩ => simp [map0, mkMap, eval4, vec4]
  · rcases birational_smooth K h2 h3 p hp hsing with ⟨i, hc, t, heq, hmap, _⟩
    exact ⟨i, hc, t, heq, hmap⟩

end OMA.P_mo_506423

theorem OMA.solution : type_of% @OMA.S_mo_506423.main :=
  ⟨OMA.P_mo_506423.sing_locus,
   OMA.P_mo_506423.resTree,
   OMA.P_mo_506423.resCharts,
   by decide,
   fun K _ h2 h3 =>
     ⟨OMA.P_mo_506423.all_charts_ok K h2 h3,
      OMA.P_mo_506423.birational_smooth K h2 h3,
      OMA.P_mo_506423.surjective_all K h2 h3⟩⟩
