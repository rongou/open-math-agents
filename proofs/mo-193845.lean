import OMAStatements.S_mo_193845
import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Data.Set.Finite.Basic

open OMA.S_mo_193845

namespace OMA.P_mo_193845

theorem comm_one {G : Type} [Group G] {a b : G} : comm a b = 1 ↔ Commute a b := by
  exact commutatorElement_eq_one_iff_commute

theorem y_relators (G : Type) [Group G] (x y a b c d τ σ : G) :
    SatisfiesYRelators x y a b c d τ σ ↔
      (x = 1 ∧ y = 1 ∧ τ = 1 ∧ σ = 1 ∧
        a * b = b * a ∧ a * c = c * a ∧ a * d = d * a ∧
        b * c = c * b ∧ b * d = d * b ∧ c * d = d * c) := by
  constructor
  · rintro ⟨h₁, h₂, hac, had, hbc, hbd, ht, hs, rfl, rfl⟩
    let U := comm a b
    let V := comm c d
    have ha : Commute a V :=
      (((comm_one.mp hac).mul_right (comm_one.mp had)).mul_right
        (comm_one.mp hac).inv_right).mul_right (comm_one.mp had).inv_right
    have hb : Commute b V :=
      (((comm_one.mp hbc).mul_right (comm_one.mp hbd)).mul_right
        (comm_one.mp hbc).inv_right).mul_right (comm_one.mp hbd).inv_right
    have huv : Commute U V :=
      (((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left)
    have hxU : x * U = V := by simpa [U, V, mul_inv_eq_one] using ht
    have hyU : y * U = U * U := by simpa [U, mul_inv_eq_one] using hs
    have hy : y = U := mul_right_cancel hyU
    have hxe : x = V * U⁻¹ := eq_mul_inv_iff_mul_eq.mpr hxU
    have hxy : Commute x y := by
      rw [hxe, hy]
      exact huv.symm.mul_left (Commute.refl U).inv_left
    have hx : x = (y * y)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc
        x * (y * y) = x * x * y * x⁻¹ * y := by
          rw [mul_assoc (x * x) y x⁻¹, hxy.inv_left.symm.eq]
          group
        _ = 1 := h₁
    have hy1 : y = 1 := by
      rw [hx] at h₂
      have e : (y * y)⁻¹ * y * y * y * y * (y * y)⁻¹ * y⁻¹ = y⁻¹ := by group
      simpa only [e, inv_eq_one] using h₂
    have hx1 : x = 1 := by simp [hx, hy1]
    have hU : U = 1 := hy.symm.trans hy1
    have hV : V = 1 := by simpa [hx1, hU] using hxU.symm
    exact ⟨hx1, hy1, rfl, rfl, comm_one.mp hU, comm_one.mp hac, comm_one.mp had,
      comm_one.mp hbc, comm_one.mp hbd, comm_one.mp hV⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hab, hac, had, hbc, hbd, hcd⟩
    simp [SatisfiesYRelators, comm_one.mpr hab, comm_one.mpr hac, comm_one.mpr had,
      comm_one.mpr hbc, comm_one.mpr hbd, comm_one.mpr hcd]

theorem orbit (G : Type) [Group G] (h : G) (hi : HasInfiniteOrder h)
    (f : G → Int) (hf : FinSupported f) (hs : ∀ g, f (g * h⁻¹) = f g) (g : G) :
    f g = 0 := by
  classical
  by_contra hn
  obtain ⟨l, hl⟩ := hf
  have hp : Function.Injective (fun n : Nat => h ^ n) := by
    apply injective_pow_iff_not_isOfFinOrder.mpr
    intro hfin
    obtain ⟨n, hpos, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hi n hpos he
  have hfwd (a : G) : f (a * h) = f a := by simpa [mul_assoc] using (hs (a * h)).symm
  have horb (n : Nat) : f (g * h ^ n) = f g := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ, ← mul_assoc, hfwd] using ih
  have hinf : ({a | a ∈ l} : Set G).Infinite :=
    Set.infinite_of_injective_forall_mem (fun _ _ e => hp (mul_left_cancel e))
      (fun n => hl _ (by rw [horb]; exact hn))
  exact hinf (by simpa using l.toFinset.finite_toSet)

end OMA.P_mo_193845

open OMA.P_mo_193845

theorem OMA.solution : type_of% @OMA.S_mo_193845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro w
      refine ⟨![2 * w 1 - 3 * w 0, 2 * w 0 - w 1], ?_⟩
      funext i
      fin_cases i <;> simp [expSumP] <;> omega
    · intro c d h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [expSumP] at h0 h1
      funext i
      fin_cases i
      · change c 0 = d 0
        omega
      · change c 1 = d 1
        omega
  · intro G _ x y a b c d τ σ
    refine ⟨y_relators G x y a b c d τ σ, ?_⟩
    constructor
    · rintro ⟨h, ha, hb, hc, hd⟩
      obtain ⟨hx, hy, ht, hs, _⟩ := (y_relators G x y a b c d τ σ).mp h
      exact ⟨hx, hy, ha, hb, hc, hd, ht, hs⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp [SatisfiesZRelators, SatisfiesYRelators, OMA.S_mo_193845.comm]
  · refine ⟨orbit, ?_⟩
    intro M _ a b h₁ h₂
    have hb : b = 0 := calc
      b = (a + (b + b)) + (a + (b + b)) - ((a + a) + (b + b + b)) := by abel
      _ = 0 := by simp [h₁, h₂]
    exact ⟨by simpa [hb] using h₁, hb⟩
  · refine ⟨?_, ?_, fun v h => ⟨h 6, h 7⟩, ?_, ?_, ?_, ?_⟩
    · intro u w h
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
      · exact congrFun h 4
      · exact congrFun h 5
    · intro v
      constructor
      · intro h
        have h0 := h 0
        have h1 := h 1
        have h6 := h 6
        have h7 := h 7
        refine ⟨fun i => v (Fin.castLE (by decide) i), ?_⟩
        funext i
        fin_cases i <;> first | rfl | (simp [kerYParam, bdY, Fin.castLE] at *; omega)
      · rintro ⟨u, rfl⟩ i
        fin_cases i <;> simp [bdY, kerYParam]
    · intro w
      refine ⟨![0, 0, 0, 0, 0, 0, w 0, w 1, w 6, w 7, w 2, w 3, w 4, w 5], ?_⟩
      funext i
      fin_cases i <;> simp [bdZ]
    · intro u w h
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
      · exact congrFun h 4
      · exact congrFun h 5
    · intro v
      constructor
      · intro h
        have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        have h3 := h 3
        have h4 := h 4
        have h5 := h 5
        have h6 := h 6
        have h7 := h 7
        refine ⟨fun i => v (Fin.castLE (by decide) i), ?_⟩
        funext i
        fin_cases i <;> first | rfl | (simp [kerZParam, bdZ, Fin.castLE] at *; omega)
      · rintro ⟨u, rfl⟩ i
        fin_cases i <;> simp [bdZ, kerZParam]
    · refine ⟨kerZParam (fun _ => 1), ?_, ?_⟩
      · intro i
        fin_cases i <;> decide
      · intro h
        have e := congrFun h 0
        change (1 : Int) = 0 at e
        contradiction
  · constructor
    · intro P H P' H' _ _ _ h h' g k hh hk h0 hn hg a
      apply hk
      rw [hn, hg, hh, h0]
    · intro m n bd hlin r a w hr hw
      refine ⟨fun j => (if j = r then 1 else 0) - 2 * w j, ?_, ?_⟩
      · intro i
        rw [hlin, hr, hw]
        split <;> decide
      · change (if r = r then (1 : Int) else 0) - 2 * w r ≠ 0
        rw [if_pos rfl]
        intro hz
        omega
