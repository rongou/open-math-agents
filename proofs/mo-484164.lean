import OMAStatements.S_mo_484164
import Mathlib

open OMA.S_mo_484164
noncomputable section

private def mon (i : ℤ × ℤ) : Laurent ℂ := AddMonoidAlgebra.single i 1

private def a : ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))

private lemma ev (u : ℂˣ × ℂˣ) (i : ℤ × ℤ) : evaluate u (mon i) = (u.1 : ℂ)^i.1 * (u.2 : ℂ)^i.2 := by simp [evaluate, mon, AddMonoidAlgebra.lift_single]

private lemma pinj : Function.Injective (point (K := ℂ)) := by
  intro u v h
  have aux (i : ℤ × ℤ) : evaluate u (mon i) = evaluate v (mon i) := by
    have hm : mon i - algebraMap ℂ _ (evaluate u (mon i)) ∈ point u := by simp [mon, a, Laurent, evaluate, point, orbit, fullOrbit, FiniteFixedOrbits, h] at *
    rw [h] at hm
    change evaluate v _ = 0 at hm
    rw [map_sub, AlgHom.commutes] at hm
    norm_num [Laurent, evaluate, point, orbit, fullOrbit, FiniteFixedOrbits, mon, a] at *
    grind
  exact Prod.ext (Units.ext (by simpa [ev] using aux (1,0))) (Units.ext (by simpa [ev] using aux (0,1)))

private lemma indep (m n : ℤ) (h : (a.1 : ℂ)^m * (a.2 : ℂ)^n = 1) : m = 0 ∧ n = 0 := by
  change (2:ℂ)^m * 3^n = 1 at h
  have q : (2:ℚ)^m * 3^n = 1 := by apply Rat.cast_injective (α := ℂ); push_cast; exact h
  constructor
  · have e := congrArg (padicValRat 2) q
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.zpow, padicValRat.zpow] at e
    have h₂ : padicValRat 2 2 = 1 := padicValRat.self (p := 2) (by decide)
    have h₃ : padicValRat 2 3 = 0 := by norm_num [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 3 by decide)]
    simp [h₂,h₃] at e
    exact e
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have e := congrArg (padicValRat 3) q
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.zpow, padicValRat.zpow] at e
    have h₃ : padicValRat 3 3 = 1 := padicValRat.self (p := 3) (by decide)
    have h₂ : padicValRat 3 2 = 0 := by norm_num [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd (show ¬3 ∣ 2 by decide)]
    simp [h₂,h₃] at e
    exact e

theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  classical
  constructor
  · intro K _ _ u v
    apply Set.Subset.antisymm <;> rintro _ ⟨b,rfl⟩
    · exact ⟨b*u*v⁻¹, by simp [mul_assoc]⟩
    · exact ⟨b*v*u⁻¹, by simp [mul_assoc]⟩
  intro H
  let f := mon (1,0) - mon (0,0)
  have hc : 1 < f.coeff.support.card := by
    apply Finset.one_lt_card.mpr
    exact ⟨(1,0), by simp [f,mon,Finsupp.mem_support_iff], (0,0), by simp [f,mon,Finsupp.mem_support_iff], by decide⟩
  have hf := H ℂ a indep f f hc hc
  let F := fun t : ℂˣ => orbit a (1,t)
  have hs : (Set.range F).Finite := hf.subset (by
    rintro _ ⟨t,rfl⟩
    have hm : point (1,t) ∈ F t := ⟨0,by simp⟩
    have hz : f ∈ point (1,t) := by change evaluate _ _ = 0; simp [f,ev]
    refine ⟨?_, (1,t), rfl, ⟨_,hm,hz⟩, ⟨_,hm,hz⟩⟩
    rintro _ ⟨i,rfl⟩
    apply RingHom.ker_isMaximal_of_surjective
    exact fun z => ⟨algebraMap ℂ _ z, (evaluate _).commutes z⟩)
  letI : Infinite ℂˣ := Infinite.of_injective (fun n : ℕ => Units.mk0 ((n:ℂ)+1) (by exact_mod_cast Nat.succ_ne_zero n)) (by intro i j e; have h := congrArg Units.val e; change (i:ℂ)+1 = j+1 at h; exact_mod_cast add_right_cancel h)
  apply Set.infinite_range_of_injective (f := F) _ hs
  intro s t e
  have hm : point (1,s) ∈ F s := ⟨0,by simp⟩
  rw [e] at hm
  obtain ⟨i,hi⟩ := hm
  have he := pinj hi
  have hi0 := (indep i 0 (by simpa using congrArg (fun x : ℂˣ × ℂˣ => (x.1 : ℂ)) he)).1
  subst i
  simpa using (congrArg Prod.snd he).symm

end
