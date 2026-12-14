import OMAStatements.S_oeis_a385525

namespace OMA.S_oeis_a385525

open scoped BigOperators

private def fourthMoment {d : ℕ} (u : Vector d) : ℕ := ∑ j, (u j).natAbs ^ 4

private theorem fourthMoment_eq_of_congruent {d : ℕ} {u v : Vector d}
    (h : Congruent u v) : fourthMoment u = fourthMoment v := by
  obtain ⟨p, hp⟩ := h
  unfold fourthMoment
  simp_rw [hp]
  exact Equiv.sum_comp p (fun j => (v j).natAbs ^ 4)

private theorem hasWalk_of_data {d m side : ℕ} (W : Fin m → Vector d)
    (hm : 0 < m) (hs : 0 < side)
    (hnz : ∀ i j, W i j ≠ 0)
    (hgcd : ∀ i, Finset.univ.gcd (fun j => (W i j).natAbs) = 1)
    (hnorm : ∀ i, ∑ j, (W i j)^2 = (side : ℤ)^2)
    (hclosed : ∀ j, ∑ i, W i j = 0)
    (hdist : ∀ i j, i ≠ j → fourthMoment (W i) ≠ fourthMoment (W j)) :
    HasWalk d m side := by
  refine ⟨hm, hs, W, fun i => ⟨hnz i, hgcd i, hnorm i⟩, hclosed, ?_⟩
  intro i j hij hc
  exact hdist i j hij (fourthMoment_eq_of_congruent hc)

private def signatures : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, budget, _ => if budget = 0 then [[]] else []
  | d + 1, budget, lower =>
    (List.range (Nat.sqrt budget + 1)).flatMap fun a =>
      if lower ≤ a ∧ a ^ 2 ≤ budget then (signatures d (budget - a ^ 2) a).map (a :: ·)
      else []

private theorem mem_signatures (l : List ℕ) (lower : ℕ)
    (hsort : l.Pairwise (· ≤ ·)) (hlower : ∀ a ∈ l, lower ≤ a) :
    l ∈ signatures l.length (l.map (· ^ 2)).sum lower := by
  induction l generalizing lower with
  | nil => simp [signatures]
  | cons a l ih =>
    have hle : a ^ 2 ≤ a ^ 2 + (l.map (· ^ 2)).sum := Nat.le_add_right _ _
    have hp : a < Nat.sqrt (a ^ 2 + (l.map (· ^ 2)).sum) + 1 :=
      Nat.lt_succ_of_le (Nat.le_sqrt'.2 hle)
    simp only [List.length_cons, List.map_cons, List.sum_cons, signatures, List.mem_flatMap]
    refine ⟨a, List.mem_range.mpr hp, ?_⟩
    rw [if_pos ⟨hlower a (by simp), hle⟩, Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨l, ih a (List.pairwise_cons.mp hsort).2 (List.pairwise_cons.mp hsort).1, rfl⟩

private theorem foldGcd_dvd_entry {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    l.foldr Nat.gcd 0 ∣ a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.gcd_dvd_left ..
    · exact (Nat.gcd_dvd_right ..).trans (ih ha)

private def absTuple {d : ℕ} (u : Vector d) : Fin d → ℕ := fun j => (u j).natAbs

private def signature {d : ℕ} (u : Vector d) : List ℕ :=
  List.ofFn (absTuple u ∘ Tuple.sort (absTuple u))

private theorem congruent_of_signature_eq {d : ℕ} {u v : Vector d}
    (h : signature u = signature v) : Congruent u v := by
  have h' : absTuple u ∘ Tuple.sort (absTuple u) = absTuple v ∘ Tuple.sort (absTuple v) :=
    List.ofFn_injective h
  refine ⟨(Tuple.sort (absTuple u)).symm.trans (Tuple.sort (absTuple v)), fun j => ?_⟩
  have hh := congrFun h' ((Tuple.sort (absTuple u)).symm j)
  simpa [absTuple, Function.comp_def] using hh

private def primitiveSignatures (d side : ℕ) : Finset (List ℕ) :=
  ((signatures d (side ^ 2) 1).filter fun l => l.foldr Nat.gcd 0 == 1).toFinset

private theorem signature_mem {d side : ℕ} {u : Vector d}
    (hnz : ∀ j, u j ≠ 0) (hgcd : Finset.univ.gcd (fun j => (u j).natAbs) = 1)
    (hsq : ∑ j, (u j)^2 = (side : ℤ)^2) : signature u ∈ primitiveSignatures d side := by
  let a := absTuple u
  let σ := Tuple.sort a
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hsorted : (signature u).Pairwise (· ≤ ·) := by
    rw [signature, List.pairwise_ofFn]
    intro i j hij
    exact hmono (le_of_lt hij)
  have hpos : ∀ t ∈ signature u, 1 ≤ t := by
    intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    change 1 ≤ (u _).natAbs
    exact Nat.one_le_iff_ne_zero.2 (by simpa using hnz (σ j))
  have hlen : (signature u).length = d := List.length_ofFn
  have hsum : ((signature u).map (· ^ 2)).sum = side ^ 2 := by
    simp only [signature, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Equiv.sum_comp (Tuple.sort (absTuple u)) (fun j => absTuple u j ^ 2)]
    exact_mod_cast (show (∑ j, ((u j).natAbs : ℤ) ^ 2) = (side : ℤ) ^ 2 by
      simpa [Int.natCast_natAbs, sq_abs] using hsq)
  have hmem := mem_signatures (signature u) 1 hsorted hpos
  rw [hlen, hsum] at hmem
  have hdiv : (signature u).foldr Nat.gcd 0 ∣ Finset.univ.gcd (fun j => (u j).natAbs) := by
    apply Finset.dvd_gcd
    intro j _
    apply foldGcd_dvd_entry
    exact List.mem_ofFn.mpr ⟨σ.symm j, by simp [σ, a, absTuple]⟩
  have hone : (signature u).foldr Nat.gcd 0 = 1 := Nat.dvd_one.mp (hgcd ▸ hdiv)
  simp [primitiveSignatures, hmem, hone]

private theorem card_le_signatures {d m side : ℕ} (h : HasWalk d m side) :
    m ≤ (primitiveSignatures d side).card := by
  obtain ⟨_, _, W, hw, _, hdistinct⟩ := h
  let f : Fin m → (primitiveSignatures d side) := fun i =>
    ⟨signature (W i), signature_mem (hw i).1 (hw i).2.1 (hw i).2.2⟩
  have hinj : Function.Injective f := by
    intro i j hEq
    by_contra hne
    exact hdistinct i j hne (congruent_of_signature_eq (congrArg Subtype.val hEq))
  simpa using Fintype.card_le_of_injective f hinj


private def witnessLength (d : ℕ) : ℕ :=
  ([84, 52, 32, 18, 24, 24, 24, 24, 24, 18, 24, 24, 24, 24, 24, 24, 24, 24, 30, 24, 30, 30, 24, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 36, 30, 36, 36, 30, 36, 36, 36, 36, 36] : List ℕ)[d - 3]?.getD 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem short_length_upper : ∀ d : Fin 49, witnessLength d.val ≤ 84 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem primitiveSignatures_small : ∀ (d : Fin 49) (side : Fin 17),
    3 ≤ d.val → d.val ≤ side.val ^ 2 → 5 * side.val < witnessLength d.val →
    (primitiveSignatures d.val side.val).card < 5 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem finiteWitness (d : ℕ) (hd : 3 ≤ d) (hD : d ≤ 48) :
    ∃ m s, (m = 3 ∨ m = 4) ∧ HasWalk d m s ∧ m * s = witnessLength d := by
  interval_cases d
  · refine ⟨4, 21, Or.inr rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![16, 11, 8],
         ![-13, 4, 16],
         ![-8, -19, -4],
         ![5, 4, -20]] : Fin 4 → Vector 3)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨4, 13, Or.inr rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![8, 8, 5, 4],
         ![-9, -6, 6, 4],
         ![-7, -4, -10, 2],
         ![8, 2, -1, -10]] : Fin 4 → Vector 4)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨4, 8, Or.inr rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![7, 3, 2, 1, 1],
         ![1, 5, 1, 6, -1],
         ![-3, -3, -1, -6, 3],
         ![-5, -5, -2, -1, -3]] : Fin 4 → Vector 5)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 6, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 4, 4],
         ![-3, -3, -2, -2, -3, 1],
         ![2, 2, 1, 1, -1, -5]] : Fin 3 → Vector 6)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![2, 2, 2, 3, 3, 3, 5],
         ![-4, 3, 3, -4, -2, -1, -3],
         ![2, -5, -5, 1, -1, -2, -2]] : Fin 3 → Vector 7)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 3, 5, 5],
         ![-6, -2, 1, 1, 1, 1, -4, -2],
         ![5, 1, -2, -2, -2, -4, -1, -3]] : Fin 3 → Vector 8)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 2, 2, 2, 3, 3, 4, 4],
         ![-3, 1, -4, -3, 1, -1, 3, -3, -3],
         ![2, -2, 2, 1, -3, -2, -6, -1, -1]] : Fin 3 → Vector 9)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 2, 2, 3, 3, 3, 5],
         ![-5, -2, -2, -2, -1, -1, -2, 1, 2, -4],
         ![4, 1, 1, 1, -1, -1, -1, -4, -5, -1]] : Fin 3 → Vector 10)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 5],
         ![-4, 1, -1, -1, -1, 1, 1, 1, 2, -1, -6],
         ![3, -2, -1, -1, -1, -3, -3, -3, -4, -2, 1]] : Fin 3 → Vector 11)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 6, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2],
         ![-4, -2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1],
         ![3, 1, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1]] : Fin 3 → Vector 12)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 4, 4],
         ![1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 2, -5, -5],
         ![-2, -2, -2, -2, -1, -1, -1, -3, -3, -3, -4, 1, 1]] : Fin 3 → Vector 13)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 6],
         ![-3, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 2, -4],
         ![2, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -6, -2]] : Fin 3 → Vector 14)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-2, 3, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 2, -6, -1],
         ![1, -4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, -4, 3, -2]] : Fin 3 → Vector 15)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4],
         ![-4, -4, 1, 1, 1, 1, 1, 1, -4, -1, -1, -1, -1, -1, -2, -1],
         ![3, 3, -2, -2, -2, -2, -2, -2, 2, -1, -1, -1, -1, -1, -2, -3]] : Fin 3 → Vector 16)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3],
         ![-2, 1, 1, 1, 1, 1, 1, 1, -4, -3, -1, -1, 1, -4, -2, -2, 1],
         ![1, -2, -2, -2, -2, -2, -2, -2, 2, 1, -1, -1, -3, 1, -1, -1, -4]] : Fin 3 → Vector 17)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 5],
         ![-3, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, -1, -1, -4, -2, -3],
         ![2, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -3, -3, -1, -1, 1, -1, -2]] : Fin 3 → Vector 18)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 4],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -1, 2, -2, -1, -1, 1],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -4, -1, -2, -2, -5]] : Fin 3 → Vector 19)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, -3, -1, -1, -1, -4, -4, -2, -1],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -3, 1, -1, -1, -1, 1, 1, -1, -2]] : Fin 3 → Vector 20)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4],
         ![-4, -3, 1, 1, 1, 1, 1, 1, 1, 1, 1, -5, 2, 2, -2, -2, -2, -2, -2, -3, -2],
         ![3, 2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 3, -4, -4, -1, -1, -1, -1, -1, -1, -2]] : Fin 3 → Vector 21)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
         ![-2, -2, -2, -2, 1, 1, 1, 1, -3, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 2],
         ![1, 1, 1, 1, -2, -2, -2, -2, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -4, -4]] : Fin 3 → Vector 22)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5],
         ![-5, 2, 2, 2, 2, 2, -4, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -4],
         ![4, -3, -3, -3, -3, -3, 2, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, -3, -2, -1]] : Fin 3 → Vector 23)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 4, 4, 4, 4],
         ![-3, -3, -3, -3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, -1, -1, -5, -3, -2, -2],
         ![2, 2, 2, 2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -3, -3, -2, -2, 1, -1, -2, -2]] : Fin 3 → Vector 24)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 8, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4],
         ![-2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -3, -3, -1, -1, -1, -1, -1, -2],
         ![1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, -1, -1, -1, -1, -1, -2]] : Fin 3 → Vector 25)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -6, -1, -1, -1, -1, -1, -1, 1, 2, -2, -2, -2, -2, -5],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 4, -1, -1, -1, -1, -1, -1, -3, -4, -1, -1, -1, -1, 1]] : Fin 3 → Vector 26)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 6],
         ![-4, -4, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -3, -2, -2, -2, -2, -2],
         ![3, 3, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, -1, -1, -1, -1, -4]] : Fin 3 → Vector 27)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 4, 4, 5],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -3, -3, -3, -7],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, 2]] : Fin 3 → Vector 28)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4],
         ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -4, -6],
         ![-2, -2, -2, -2, -3, -3, -3, -3, -3, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 2]] : Fin 3 → Vector 29)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-2, -2, 2, 2, 2, 2, 2, 2, 2, 2, -3, -3, -3, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![1, 1, -3, -3, -3, -3, -3, -3, -3, -3, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2, -2]] : Fin 3 → Vector 30)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 6],
         ![-2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -3, -3, -1, -1, 2, -2, -2, -5],
         ![1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, -1, -1, -4, -1, -1, -1]] : Fin 3 → Vector 31)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 7],
         ![-4, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -6],
         ![3, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1]] : Fin 3 → Vector 32)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-4, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 2, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 1, 1],
         ![3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -3, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -4, -4, -4]] : Fin 3 → Vector 33)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 4],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2, -4, -7]] : Fin 3 → Vector 34)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 3, -4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 2, 2, -1],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -4, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, -4, -4, -2]] : Fin 3 → Vector 35)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-4, -3, -3, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1],
         ![3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, -4, -4]] : Fin 3 → Vector 36)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
         ![-2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, -4, -3, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -5, 2, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]] : Fin 3 → Vector 37)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
         ![-3, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -4],
         ![2, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -5, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3, 1]] : Fin 3 → Vector 38)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
         ![-4, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 5, -1, 1, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -6, -1, -3, -4, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2]] : Fin 3 → Vector 39)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
         ![-5, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![4, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -3, -3, -3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]] : Fin 3 → Vector 40)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 4],
         ![-2, -2, -2, -2, -2, -2, -2, 2, 2, 2, 2, 2, 3, 3, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -7, 1, -2],
         ![1, 1, 1, 1, 1, 1, 1, -3, -3, -3, -3, -3, -4, -4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 4, -4, -2]] : Fin 3 → Vector 41)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
         ![-5, -5, -2, -2, 1, 1, 1, 7, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![4, 4, 1, 1, -2, -2, -2, -8, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]] : Fin 3 → Vector 42)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 10, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, -1, -1, -1],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -4, -2, -2, -2]] : Fin 3 → Vector 43)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-3, -3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -5, -5],
         ![2, 2, -2, -2, -2, -2, -2, -2, -2, -2, -3, -3, -5, -5, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 2, 2]] : Fin 3 → Vector 44)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 10],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -8]] : Fin 3 → Vector 45)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 5, 5],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -1, 1, -4, -2, -1],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 1, -2, -5, -1, -3, -4]] : Fin 3 → Vector 46)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 2, 3, 3, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 4, -2, -2],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -4, -4, -5, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -6, -1, -1]] : Fin 3 → Vector 47)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine ⟨3, 12, Or.inl rfl, ?_, rfl⟩
    refine hasWalk_of_data (![
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4],
         ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, -4, -4, -4, -4, -4, -4, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -3, -3, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -3]] : Fin 3 → Vector 48)
      (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def seed : Fin 4 → Vector 11 :=
  ![![1,1,1,1,1,1,1,1,2,2,5],
    ![1,2,2,2,2,2,2,2,2,2,-2],
    ![1,-4,-2,-2,-2,-2,-2,-1,-1,-1,-1],
    ![-3,1,-1,-1,-1,-1,-1,-2,-3,-3,-2]]

private theorem seed_nz : ∀ i j, seed i j ≠ 0 := by decide +kernel
private theorem seed_one : ∀ i, ∃ j, (seed i j).natAbs = 1 := by decide +kernel
private theorem seed_square : ∀ i, (∑ j, (seed i j)^2) = (41 : ℤ) := by decide +kernel
private theorem seed_sum : ∀ j, (∑ i, seed i j) = 0 := by decide +kernel
private theorem seed_distinct : ∀ i j, i ≠ j → fourthMoment (seed i) ≠ fourthMoment (seed j) := by
  decide +kernel

private def padSign (i : Fin 4) : ℤ := ![1, 1, -1, -1] i

private theorem padSign_eq : ∀ i, padSign i = 1 ∨ padSign i = -1 := by decide +kernel
private theorem padSign_sum : (∑ i, padSign i) = 0 := by decide +kernel

private theorem pad_mul_ne_zero (k : ℤ) (hk : k ≠ 0) (i : Fin 4) : k * padSign i ≠ 0 := by
  rcases padSign_eq i with h | h <;> simp [h, hk]

private theorem pad_square (k : ℤ) (i : Fin 4) : (k * padSign i)^2 = k^2 := by
  rcases padSign_eq i with h | h <;> simp [h]

private theorem pad_abs (k : ℤ) (i : Fin 4) : (k * padSign i).natAbs = k.natAbs := by
  rcases padSign_eq i with h | h <;> simp [h]

private def padRows (a b c : ℕ) (i : Fin 4) : Vector (11 + (a + (b + c))) :=
  Fin.addCases (seed i) (Fin.addCases (fun _ : Fin a => 2 * padSign i)
    (Fin.addCases (fun _ : Fin b => 3 * padSign i) (fun _ : Fin c => 1 * padSign i)))

private theorem pad_moment (a b c : ℕ) (i : Fin 4) :
    fourthMoment (padRows a b c i) = fourthMoment (seed i) + (16*a + 81*b + c) := by
  unfold fourthMoment padRows
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, pad_abs]
  simp
  omega

private theorem pad_hasWalk (a b c side : ℕ) (hsq : side^2 = 41 + 4*a + 9*b + c) :
    HasWalk (11 + (a + (b + c))) 4 side := by
  have hpos : 0 < side := by
    by_contra! h
    have hzero : side = 0 := by omega
    subst side
    simp at hsq
    omega
  apply hasWalk_of_data (padRows a b c) (by decide) hpos
  · intro i j
    refine Fin.addCases (fun l => ?_) (fun j => ?_) j
    · simpa [padRows] using seed_nz i l
    · refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
      · simpa [padRows] using pad_mul_ne_zero 2 (by decide) i
      · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
        · simpa [padRows] using pad_mul_ne_zero 3 (by decide) i
        · simpa [padRows] using pad_mul_ne_zero 1 (by decide) i
  · intro i
    obtain ⟨j, hj⟩ := seed_one i
    apply Nat.dvd_one.mp
    simpa [padRows, hj] using (Finset.gcd_dvd (s := Finset.univ)
      (f := fun j => (padRows a b c i j).natAbs) (Finset.mem_univ (j.castAdd (a + (b + c)))))
  · intro i
    have hsq' : (side : ℤ)^2 = 41 + 4*(a : ℤ) + 9*(b : ℤ) + (c : ℤ) := by
      exact_mod_cast hsq
    rw [hsq']
    simp only [padRows, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, pad_square, seed_square]
    simp
    ring
  · intro j
    refine Fin.addCases (fun l => ?_) (fun j => ?_) j
    · simpa [padRows] using seed_sum l
    · refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
      · simp only [padRows, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, padSign_sum, mul_zero]
      · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
        · simp only [padRows, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, padSign_sum, mul_zero]
        · simp only [padRows, Fin.addCases_right, ← Finset.mul_sum, padSign_sum, mul_zero]
  · intro i j hij hEq
    rw [pad_moment, pad_moment] at hEq
    exact seed_distinct i j hij (Nat.add_right_cancel hEq)

end OMA.S_oeis_a385525

namespace A385525Arithmetic

lemma exists_side (d : ℕ) (hd : 49 ≤ d) :
    ∃ s : ℕ, d + 44 ≤ s ^ 2 ∧ 4 * s ^ 2 ≤ 9 * d := by
  let k := Nat.sqrt (d + 43)
  have hk : k ^ 2 ≤ d + 43 := Nat.sqrt_le' _
  have hs : d + 43 < (k + 1) ^ 2 := by
    simpa only [k, pow_two] using Nat.lt_succ_sqrt (d + 43)
  refine ⟨k + 1, by omega, ?_⟩
  by_cases h : k < 10
  · have h_le : k + 1 ≤ 10 := by omega
    have h_sq := Nat.mul_le_mul h_le h_le
    nlinarith
  · have h_le : 10 ≤ k := by omega
    have h_sq : 10 * k ≤ k * k := Nat.mul_le_mul_right k h_le
    nlinarith

lemma exists_excess (n : ℕ) (hn : 14 ≤ n) :
    ∃ a b : ℕ, n = 3 * a + 8 * b := by
  by_cases h₀ : n % 3 = 0
  · refine ⟨n / 3, 0, ?_⟩
    omega
  by_cases h₁ : n % 3 = 1
  · refine ⟨(n - 16) / 3, 2, ?_⟩
    omega
  · refine ⟨(n - 8) / 3, 1, ?_⟩
    omega

end A385525Arithmetic

namespace OMA.A385525Bounds

open OMA.S_oeis_a385525
open scoped BigOperators

private theorem one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have hpos := abs_pos.mpr hx
  have hle : |(1 : ℤ)| ≤ |x| := by
    simp only [abs_one]
    omega
  simpa using (sq_le_sq.mpr hle)

/-- Every coordinate contributes at least one to the squared step length. -/
theorem dim_le_sq {d m side : ℕ} (h : HasWalk d m side) : d ≤ side ^ 2 := by
  obtain ⟨hm, _, edges, hedges, _, _⟩ := h
  let i : Fin m := ⟨0, hm⟩
  have hle : (∑ _j : Fin d, (1 : ℤ)) ≤ ∑ j : Fin d, (edges i j) ^ 2 :=
    Finset.sum_le_sum fun j _ => one_le_sq_of_ne_zero ((hedges i).1 j)
  rw [(hedges i).2.2] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
  exact_mod_cast hle

private theorem five_coords {v : Fin 5 → ℤ} (hnz : ∀ i, v i ≠ 0)
    (hzero : ∑ i, v i = 0) : 8 ≤ ∑ i, (v i)^2 := by
  have hlarge : ∃ i, 4 ≤ (v i)^2 := by
    by_contra! small
    have hodd (i : Fin 5) : v i % 2 = 1 := by
      have hsq : (v i) ^ 2 < (2 : ℤ) ^ 2 := by simpa using small i
      have hbound := abs_lt_of_sq_lt_sq' hsq (by decide)
      have hni := hnz i
      omega
    have hsum : v 0 + v 1 + v 2 + v 3 + v 4 = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_four] at hzero
      change v 0 + (v 1 + v 2 + v 3 + v 4) = 0 at hzero
      simpa only [add_assoc] using hzero
    have h₀ := hodd 0
    have h₁ := hodd 1
    have h₂ := hodd 2
    have h₃ := hodd 3
    have h₄ := hodd 4
    omega
  obtain ⟨i, hi⟩ := hlarge
  have hrest : (∑ _j ∈ (Finset.univ.erase i), (1 : ℤ)) ≤
      ∑ j ∈ (Finset.univ.erase i), (v j)^2 :=
    Finset.sum_le_sum fun j _ => one_le_sq_of_ne_zero (hnz j)
  have hrest' : (4 : ℤ) ≤ ∑ j ∈ (Finset.univ.erase i), (v j)^2 := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using hrest
  rw [← Finset.sum_erase_add _ (fun j => (v j)^2) (Finset.mem_univ i)]
  omega

/-- In a five-step closed walk, the five nonzero entries in each coordinate
cannot all be of absolute value one. -/
theorem five_sq_bound {d side : ℕ} (h : HasWalk d 5 side) : 8 * d ≤ 5 * side ^ 2 := by
  obtain ⟨_, _, edges, hedges, hzero, _⟩ := h
  have hle : (∑ _j : Fin d, (8 : ℤ)) ≤ ∑ j : Fin d, ∑ i : Fin 5, (edges i j)^2 :=
    Finset.sum_le_sum fun j _ => five_coords (fun i => (hedges i).1 j) (hzero j)
  rw [Finset.sum_comm] at hle
  have hlength (i : Fin 5) : (∑ j : Fin d, (edges i j)^2) = (side : ℤ)^2 := (hedges i).2.2
  simp only [hlength, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hle' : (8 : ℤ) * d ≤ 5 * (side : ℤ)^2 := by
    simpa [mul_comm (d : ℤ) (8 : ℤ)] using hle
  exact_mod_cast hle'

/-- A one-step walk cannot close when there is a coordinate. -/
theorem not_one {d side : ℕ} (hd : 3 ≤ d) : ¬ HasWalk d 1 side := by
  rintro ⟨_, _, edges, hedges, hzero, _⟩
  let j : Fin d := ⟨0, by omega⟩
  have hz : edges 0 j = 0 := by simpa [Fin.sum_univ_one] using hzero j
  exact (hedges 0).1 j hz

/-- Two steps of a closed walk are negatives and so are congruent. -/
theorem not_two {d side : ℕ} : ¬ HasWalk d 2 side := by
  rintro ⟨_, _, edges, _, hzero, hnc⟩
  apply hnc (0 : Fin 2) (1 : Fin 2) (by decide)
  refine ⟨Equiv.refl _, ?_⟩
  intro j
  change (edges 0 j).natAbs = (edges 1 j).natAbs
  have hz : edges 0 j + edges 1 j = 0 := by simpa [Fin.sum_univ_two] using hzero j
  have hn : edges 0 j = -edges 1 j := by omega
  rw [hn, Int.natAbs_neg]

end OMA.A385525Bounds


namespace A385525Assembly

open OMA.S_oeis_a385525 OMA.A385525Bounds

theorem three_le_steps {d m s : ℕ} (hd : 3 ≤ d) (hw : HasWalk d m s) : 3 ≤ m := by
  have hpos := hw.1
  by_contra! h
  have hc : m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl
  · exact not_one hd hw
  · exact not_two hw

theorem six_squared_bound {d m side : ℕ} (hm : 5 ≤ m) (hw : HasWalk d m side) :
    36 * d ≤ (m * side) ^ 2 := by
  obtain rfl | hm' := eq_or_lt_of_le hm
  · have h5 := five_sq_bound hw
    rw [mul_pow]
    omega
  · rw [mul_pow]
    have hm6 : 6 ≤ m := by omega
    have hm2 : 36 ≤ m ^ 2 := pow_le_pow_left' hm6 2
    exact Nat.mul_le_mul hm2 (dim_le_sq hw)

theorem minimum_of_candidate {d m s : ℕ} (hd : 3 ≤ d) (hsmall : m = 3 ∨ m = 4)
    (hw : HasWalk d m s)
    (hlarge : ∀ a b : ℕ, 5 ≤ a → HasWalk d a b → m * s ≤ a * b) :
    ∃ a b : ℕ, (a = 3 ∨ a = 4) ∧ HasWalk d a b ∧
      IsLeast {L : ℕ | ∃ x y : ℕ, HasWalk d x y ∧ L = x * y} (a * b) := by
  let lengths : Set ℕ := {L | ∃ a b : ℕ, HasWalk d a b ∧ L = a * b}
  have hmem : m * s ∈ lengths := ⟨m, s, hw, rfl⟩
  have hne : lengths.Nonempty := ⟨m * s, hmem⟩
  obtain ⟨a, b, hab, heq⟩ : sInf lengths ∈ lengths := Nat.sInf_mem hne
  have ha := three_le_steps hd hab
  by_cases hf : a = 3 ∨ a = 4
  · refine ⟨a, b, hf, hab, ⟨⟨a, b, hab, rfl⟩, ?_⟩⟩
    intro L hL
    rw [← heq]
    exact Nat.sInf_le hL
  · have hlarge' : 5 ≤ a := by omega
    refine ⟨m, s, hsmall, hw, ⟨hmem, fun L hL => ?_⟩⟩
    calc
      m * s ≤ a * b := hlarge a b hlarge' hab
      _ = sInf lengths := heq.symm
      _ ≤ L := Nat.sInf_le hL

end A385525Assembly

namespace OMA.S_oeis_a385525

private theorem finite_length_lower {d m side : ℕ} (hd : 3 ≤ d) (hD : d ≤ 48)
    (hm : 5 ≤ m) (hw : HasWalk d m side) : witnessLength d ≤ m * side := by
  by_contra! hlt
  have ht : 5 * side < witnessLength d := (Nat.mul_le_mul_right side hm).trans_lt hlt
  let d' : Fin 49 := ⟨d, by omega⟩
  have hu : witnessLength d ≤ 84 := short_length_upper d'
  let s' : Fin 17 := ⟨side, by omega⟩
  have hdim := OMA.A385525Bounds.dim_le_sq hw
  have hfew : (primitiveSignatures d side).card < 5 := primitiveSignatures_small d' s' hd hdim ht
  have hmany := card_le_signatures hw
  omega

private theorem largeWitness (d : ℕ) (hd : 49 ≤ d) :
    ∃ side, HasWalk d 4 side ∧ 4 * side ^ 2 ≤ 9 * d := by
  obtain ⟨side, hs, hhi⟩ := A385525Arithmetic.exists_side d hd
  obtain ⟨a, b, hab⟩ := A385525Arithmetic.exists_excess (side^2 - d - 30) (by omega)
  let c := d - 11 - a - b
  have hdim : d = 11 + (a + (b + c)) := by dsimp [c]; omega
  have hnorm : side^2 = 41 + 4*a + 9*b + c := by dsimp [c]; omega
  refine ⟨side, ?_, hhi⟩
  rw [hdim]
  exact pad_hasWalk a b c side hnorm

/-- An optimal closed walk with equal-length, primitive, pairwise noncongruent
steps exists with three or four steps in every dimension at least three. -/
private theorem solved :
    ∀ d : ℕ, 3 ≤ d → ∃ m side : ℕ, (m = 3 ∨ m = 4) ∧
      HasWalk d m side ∧
      IsLeast {L : ℕ | ∃ a b : ℕ, HasWalk d a b ∧ L = a * b} (m * side) := by
  intro d hd
  by_cases hs : d ≤ 48
  · obtain ⟨m, side, hm, hw, hlen⟩ := finiteWitness d hd hs
    refine A385525Assembly.minimum_of_candidate hd hm hw ?_
    intro a b ha hab
    rw [hlen]
    exact finite_length_lower hd hs ha hab
  · obtain ⟨side, hw, hbound⟩ := largeWitness d (by omega)
    refine A385525Assembly.minimum_of_candidate hd (Or.inr rfl) hw ?_
    intro a b ha hab
    have hlong := A385525Assembly.six_squared_bound ha hab
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).1
    nlinarith only [hbound, hlong]

end OMA.S_oeis_a385525

theorem OMA.solution : type_of% @OMA.S_oeis_a385525.main :=
  OMA.S_oeis_a385525.solved
