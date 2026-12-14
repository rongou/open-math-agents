import OMAStatements.S_mo_314544
import Mathlib

open OMA.S_mo_314544

namespace OMA.P_mo_314544

variable {K : Type} [Field K]

lemma hm (g h : U3 K) : g * h = ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩ := rfl
lemma hi (g : U3 K) : g⁻¹ = ⟨-g.x, -g.y, -g.z + g.x * g.y⟩ := rfl
lemma ho : (1 : U3 K) = ⟨0, 0, 0⟩ := rfl
lemma le (a : Heis3 K) : logU3 (expU3 a) = a := by
  cases a; simp [logU3, expU3]
lemma el (g : U3 K) : expU3 (logU3 g) = g := by
  cases g; simp [logU3, expU3]
lemma bch (h : (2 : K) ≠ 0) (a b : Heis3 K) :
    expU3 a * expU3 b = expU3 (heisAdd (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b))) := by
  simp only [hm, expU3, heisAdd, heisSmul, heisBr, mul_zero, add_zero, U3.mk.injEq, true_and]
  field_simp
  <;> ring
lemma comm (a b : Heis3 K) : expU3 a * expU3 b * (expU3 a)⁻¹ * (expU3 b)⁻¹ = expU3 (heisBr a b) := by
  simp only [hm, hi, expU3, heisBr, U3.mk.injEq, mul_zero, zero_mul, add_zero]
  ring_nf
  <;> simp
lemma pexp (a : Heis3 K) (c : K) : malcevPow (expU3 a) c = expU3 (heisSmul c a) := by
  simp [malcevPow, le]
lemma addExp (h : (2 : K) ≠ 0) (a b : Heis3 K) : expU3 (heisAdd a b) = expU3 a * expU3 b * expU3 (heisSmul (-(2 : K)⁻¹) (heisBr a b)) := by
  simp only [hm, expU3, heisAdd, heisSmul, heisBr, mul_zero, add_zero, U3.mk.injEq, true_and]
  field_simp
  <;> ring
lemma powers (h : (2 : K) ≠ 0) (g : U3 K) (c d : K) :
    malcevPow g (c + d) = malcevPow g c * malcevPow g d ∧ malcevPow (malcevPow g c) d = malcevPow g (c * d) := by
  constructor
  · simp only [malcevPow, hm, expU3, heisSmul, U3.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    field_simp
    <;> ring
  · change malcevPow (expU3 (heisSmul c (logU3 g))) d = expU3 (heisSmul (c*d) (logU3 g))
    rw [pexp]
    congr 1
    simp only [heisSmul, Heis3.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
lemma characterize (h : (2 : K) ≠ 0) (φ : U3 K → U3 K) :
    (IsMalcevHom φ ↔ IsLieHom (fun a => logU3 (φ (expU3 a)))) ∧
    (IsMalcevHom φ → ∀ g, InAugFil2 g → InAugFil2 (φ g)) := by
  constructor
  · constructor
    · intro hp
      let F : U3 K →* U3 K := {
        toFun := φ
        map_mul' := hp.1
        map_one' := by
          have hh := hp.1 (1 : U3 K) 1
          simp only [one_mul] at hh
          exact mul_left_cancel (show φ 1 * φ 1 = φ 1 * 1 by simpa using hh.symm) }
      have H (a : Heis3 K) : φ (expU3 a) = expU3 (logU3 (φ (expU3 a))) := (el _).symm
      have S (c : K) (a : Heis3 K) : logU3 (φ (expU3 (heisSmul c a))) = heisSmul c (logU3 (φ (expU3 a))) := by
        rw [← pexp, hp.2, malcevPow, le]
      have B (a b : Heis3 K) : logU3 (φ (expU3 (heisBr a b))) = heisBr (logU3 (φ (expU3 a))) (logU3 (φ (expU3 b))) := by
        rw [← comm]
        change logU3 (F (_ * _ * _⁻¹ * _⁻¹)) = _
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        change logU3 (φ (expU3 a) * φ (expU3 b) * (φ (expU3 a))⁻¹ * (φ (expU3 b))⁻¹) = _
        conv_lhs => rw [H a, H b]
        rw [comm, le]
      refine ⟨?_, S, B⟩
      intro a b
      change logU3 (φ (expU3 (heisAdd a b))) = _
      rw [addExp h, hp.1, hp.1, H a, H b]
      have hs := congrArg expU3 (S (-(2 : K)⁻¹) (heisBr a b))
      rw [el, B] at hs
      rw [hs, ← addExp h, le]
    · intro hp
      have E (g : U3 K) : φ g = expU3 (logU3 (φ g)) := (el _).symm
      constructor
      · intro g j
        obtain ⟨a, ha⟩ : ∃ a, expU3 a = g := ⟨logU3 g, el g⟩
        subst g
        obtain ⟨b, hb⟩ : ∃ b, expU3 b = j := ⟨logU3 j, el j⟩
        subst j
        rw [bch h]
        have hh := hp.1 (heisAdd a b) (heisSmul (2 : K)⁻¹ (heisBr a b))
        change logU3 (φ (expU3 _)) = _ at hh
        apply congrArg expU3 at hh
        simpa only [Function.comp_apply, el, hp.1, hp.2.1, hp.2.2, ← bch h] using hh
      · intro g c
        obtain ⟨a, ha⟩ : ∃ a, expU3 a = g := ⟨logU3 g, el g⟩
        subst g
        rw [pexp]
        have hh := congrArg expU3 (hp.2.1 c a)
        simpa only [el, malcevPow] using hh
  · intro hp g hg
    let F : U3 K →* U3 K := {
      toFun := φ
      map_mul' := hp.1
      map_one' := by
        have hh := hp.1 (1 : U3 K) 1
        simp only [one_mul] at hh
        exact mul_left_cancel (show φ 1 * φ 1 = φ 1 * 1 by simpa using hh.symm) }
    obtain ⟨a, b, z⟩ := g
    obtain ⟨ha, hb⟩ := hg
    change a = 0 at ha
    change b = 0 at hb
    subst a; subst b
    have H : expU3 (heisBr (⟨1, 0, 0⟩ : Heis3 K) ⟨0, z, 0⟩) = (⟨0, 0, z⟩ : U3 K) := by simp [heisBr, expU3]
    rw [← H, ← comm]
    change InAugFil2 (F (_ * _ * _⁻¹ * _⁻¹))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [InAugFil2, hm, hi]

lemma cj (u v : QSqrt2) : conjQSqrt2 (u + v) = conjQSqrt2 u + conjQSqrt2 v := by
  change QSqrt2.mk (u.re + v.re) (-(u.im + v.im)) = QSqrt2.mk (u.re + v.re) (-u.im + -v.im)
  congr 1
  ring
lemma cm (u v : QSqrt2) : conjQSqrt2 (u * v) = conjQSqrt2 u * conjQSqrt2 v := by
  change QSqrt2.mk (u.re * v.re + 2 * u.im * v.im) (-(u.re * v.im + u.im * v.re)) = QSqrt2.mk (u.re * v.re + 2 * (-u.im) * (-v.im)) (u.re * (-v.im) + (-u.im) * v.re)
  congr 1 <;> ring

end OMA.P_mo_314544

open OMA.P_mo_314544

theorem OMA.solution : type_of% @OMA.S_mo_314544.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K inst h
    exact ⟨le, el, bch h, comm, fun g => by
      constructor
      · simp [malcevPow, heisSmul, expU3, ho]
      · simpa [malcevPow, heisSmul] using el g, powers h⟩
  · intro K inst h φ
    exact characterize h φ
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro g j; simp [hm, conjU3, cj, cm]
    · intro g; cases g; simp [conjU3, conjQSqrt2]
    · intro g hg; obtain ⟨hx, hy⟩ := hg; exact ⟨by change conjQSqrt2 g.x = 0; rw [hx]; rfl, by change conjQSqrt2 g.y = 0; rw [hy]; rfl⟩
    · intro hp
      have hh := congrArg (fun g : U3 QSqrt2 => g.x.im) (hp.2 ⟨1, 0, 0⟩ ⟨0, 1⟩)
      change -(0 * 0 + 1 * 1 : ℚ) = 0 * 0 + 1 * 1 at hh
      norm_num at hh
  · intro K inst
    refine ⟨fun f g => rfl, fun c f => rfl, ⟨fun n => if n = 0 then 0 else 1, ?_, ?_⟩⟩
    · intro n hn; have : n = 0 := by omega
      simp [this]
    · intro hh
      have hh' := hh 0 (by decide)
      simp [shiftLeft] at hh'
