import OMAStatements.S_oeis_a236332

namespace OMA.P_a236332

open Finset

private def pair {A : Type*} [DecidableEq A] [Neg A] (x : A) : Finset A := {x, -x}

private theorem pair_eq {A : Type*} [DecidableEq A] [InvolutiveNeg A] {x y : A} :
    pair x = pair y ↔ x ∈ pair y := by
  constructor
  · rintro h
    rw [← h]
    simp [pair]
  · simp only [pair, mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · rfl
    · simpa only [neg_neg] using pair_comm _ _

private def differences {k : ℕ} (t : Fin 4 → ZMod (k + 1)) : Fin 3 → ZMod (k + 1) :=
  fun i => t i.succ - t 0

private theorem differences_surjective (k : ℕ) : Function.Surjective (differences (k := k)) := by
  intro d
  refine ⟨Fin.cases 0 d, ?_⟩
  funext i
  simp [differences]

private def orbit (k : ℕ) (t : Fin 4 → ZMod (k + 1)) : Finset (Fin 4 → ZMod (k + 1)) :=
  univ.image fun p : Bool × ZMod (k + 1) => fun i => if p.1 then p.2 - t i else p.2 + t i

private theorem mem_orbit {k : ℕ} (t u : Fin 4 → ZMod (k + 1)) :
    u ∈ orbit k t ↔ differences u ∈ pair (differences t) := by
  simp only [orbit, mem_image, mem_univ, true_and, Prod.exists, Bool.exists_bool,
    Bool.false_eq_true, if_false, if_true, pair, mem_insert, mem_singleton]
  constructor
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · left; funext i; simp only [differences]; ring
    · right; funext i; simp only [differences, Pi.neg_apply]; ring
  · rintro (h | h)
    · left
      refine ⟨u 0 - t 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · ring
      · have hi := congrFun h i
        simp only [differences] at hi
        linear_combination -hi
    · right
      refine ⟨u 0 + t 0, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · ring
      · have hi := congrFun h i
        simp only [differences, Pi.neg_apply] at hi
        linear_combination -hi

/-- After removing the common translation, a reflection negates all three differences. -/
private theorem orbit_count (k : ℕ) : S_oeis_a236332.a (k + 1) =
    (univ.image (pair (A := Fin 3 → ZMod (k + 1)))).card := by
  have project (t : Fin 4 → ZMod (k + 1)) : (orbit k t).image differences = pair (differences t) := by
    ext d
    simp only [mem_image, mem_orbit]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro h
      obtain ⟨u, rfl⟩ := differences_surjective k d
      exact ⟨u, h, rfl⟩
  have himage : ((univ.image (orbit k)).image (Finset.image differences)) =
      univ.image (pair (A := Fin 3 → ZMod (k + 1))) := by
    rw [image_image, show Finset.image differences ∘ orbit k = pair ∘ differences from funext project,
      ← image_image, image_univ_of_surjective (differences_surjective k)]
  change (univ.image (orbit k)).card = _
  rw [← himage]
  symm
  apply card_image_of_injOn
  intro o ho p hp h
  obtain ⟨t, -, rfl⟩ := mem_image.mp ho
  obtain ⟨u, -, rfl⟩ := mem_image.mp hp
  rw [project, project] at h
  ext v
  simp only [mem_orbit, h]

/-- A negation pair contributes one orbit, with singleton pairs counted as fixed points. -/
private theorem pair_count (A : Type*) [Fintype A] [DecidableEq A] [InvolutiveNeg A] :
    Fintype.card A + ((univ : Finset A).filter fun x => -x = x).card =
      2 * (univ.image (pair (A := A))).card := by
  rw [← card_univ, card_eq_sum_card_image pair univ,
    card_eq_sum_card_fiberwise (f := pair) (t := univ.image pair)
      (fun x _ => mem_image_of_mem pair (mem_univ x)), ← sum_add_distrib, mul_comm 2]
  apply sum_const_nat
  intro p hp
  obtain ⟨x, -, rfl⟩ := mem_image.mp hp
  have hpair : (univ.filter fun y => pair y = pair x) = pair x := by
    ext y
    simp [pair_eq]
  have hfixed : ((univ.filter fun y => -y = y).filter fun y => pair y = pair x) =
      (pair x).filter fun y => -y = y := by
    ext y
    simp [pair_eq, and_comm]
  rw [hpair, hfixed]
  by_cases hx : -x = x
  · simp [pair, hx, filter_singleton]
  · have hne : x ≠ -x := Ne.symm hx
    simp [pair, hx, hne, filter_insert, filter_singleton, card_pair hne]

private theorem fixed_count (n : ℕ) [NeZero n] :
    ((univ : Finset (ZMod n)).filter fun x => -x = x).card = if Even n then 2 else 1 := by
  have hmem (x : ZMod n) : x ∈ (univ.filter fun y => -y = y) ↔ x = 0 ∨ 2 * x.val = n := by
    simpa using ZMod.neg_eq_self_iff x
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have hp : 0 < m := by have := NeZero.ne n; omega
    have hv : (m : ZMod n).val = m := ZMod.val_cast_of_lt (by omega)
    have hf : (univ : Finset (ZMod n)).filter (fun x => -x = x) = {0, (m : ZMod n)} := by
      ext x
      have hx : x = (m : ZMod n) ↔ x.val = m := by
        constructor
        · rintro rfl
          exact hv
        · exact fun h => ZMod.val_injective n (h.trans hv.symm)
      simp only [hmem, mem_insert, mem_singleton, hx, show 2 * x.val = n ↔ x.val = m by omega]
    rw [hf, card_pair]
    intro h
    have := congrArg ZMod.val h
    simp [hv] at this
    omega
  · have hf : (univ : Finset (ZMod n)).filter (fun x => -x = x) = {0} := by
      ext x
      simp only [hmem, mem_singleton, or_iff_left_iff_imp]
      exact fun hx => (he ⟨x.val, by omega⟩).elim
    simp [hf]

private theorem fixed_triples (n : ℕ) [NeZero n] :
    ((univ : Finset (Fin 3 → ZMod n)).filter fun d => -d = d).card =
      (if Even n then 2 else 1) ^ 3 := by
  have hs : ((univ : Finset (Fin 3 → ZMod n)).filter fun d => -d = d) =
      Fintype.piFinset (fun _ => (univ : Finset (ZMod n)).filter fun x => -x = x) := by
    ext d
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hs, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, fixed_count]

end OMA.P_a236332

open OMA.P_a236332 in
theorem OMA.solution : type_of% @OMA.S_oeis_a236332.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change (S_oeis_a236332.a (k + 1) : ℤ) = (9 + 7 * (-1) ^ (k + 1) + 2 * ((k + 1 : ℕ) : ℤ) ^ 3) / 4
  have h := pair_count (Fin 3 → ZMod (k + 1))
  rw [← orbit_count, fixed_triples, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
  rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
  · have he : Even (k + 1) := ⟨m, by omega⟩
    have hp : (-1 : ℤ) ^ (k + 1) = 1 := by rw [hm, pow_mul]; norm_num
    rw [if_pos he] at h
    rw [hp]
    have hz : ((k + 1 : ℕ) : ℤ) ^ 3 + 8 = 2 * (S_oeis_a236332.a (k + 1) : ℤ) := by exact_mod_cast h
    omega
  · have he : ¬ Even (k + 1) := by rintro ⟨j, hj⟩; omega
    have hp : (-1 : ℤ) ^ (k + 1) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
    rw [if_neg he] at h
    rw [hp]
    have hz : ((k + 1 : ℕ) : ℤ) ^ 3 + 1 = 2 * (S_oeis_a236332.a (k + 1) : ℤ) := by exact_mod_cast h
    omega
