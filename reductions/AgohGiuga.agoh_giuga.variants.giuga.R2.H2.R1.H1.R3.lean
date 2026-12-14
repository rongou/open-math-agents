import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1

/-! Remove the least prime factor congruent to four modulo five. The remaining
factorization gives a unique completion and an integer test in two residue
classes. A second such prime in the cofactor forces a multiplier above
`5 * 7^62`. Neither infinite class is asserted to be empty. -/

-- uses note #85202

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R3

open Finset
open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1

private theorem distinguished_prime {number : ℕ} (nonzero : number ≠ 0) (sqf : Squarefree number)
    (five : 5 ∈ number.primeFactors) (count : number.primeFactors.card % 4 = 2)
    (large : 66 ≤ number.primeFactors.card) (cofactor : (number / 5) % 20 = 1)
    (avoid : ∀ prime ∈ number.primeFactors, prime % 5 ≠ 1) :
    (number.primeFactors.filter (fun factor => factor % 5 = 4)).card % 2 = 1 ∧
    ∃ prime ∈ number.primeFactors, prime % 5 = 4 ∧
      ∀ other ∈ number.primeFactors, other % 5 = 4 → prime ≤ other := by
  let tail := number.primeFactors.erase 5
  let options := number.primeFactors.filter (fun prime => prime % 5 = 4)
  have oddOptions : options.card % 2 = 1 := by
    have oddCount : tail.card % 2 = 1 := by
      dsimp only [tail]; rw [card_erase_of_mem five]; omega
    have product : (∏ prime ∈ tail, prime) * 5 = number :=
      (prod_erase_mul number.primeFactors id five).trans (prod_primeFactors_of_sqf sqf nonzero)
    have productMod : (∏ prime ∈ tail, (prime : ZMod 5)) = 1 := by
      rw [← Nat.cast_prod]; apply ZMod.val_injective
      rw [ZMod.val_natCast]; change (∏ prime ∈ tail, prime) % 5 = 1
      omega
    have units : ∀ unit : ZMod 5, unit.val ≠ 0 → unit.val ≠ 1 → unit ^ 2 = (if unit.val = 4 then 1 else -1) := by decide
    have squares : ∀ prime ∈ tail, (prime : ZMod 5)^2 = (if prime % 5 = 4 then 1 else -1) := by
      intro prime mem
      obtain ⟨neFive,original⟩ := mem_erase.mp mem
      have notZero : prime % 5 ≠ 0 := by
        intro bad
        have equal := (Nat.dvd_prime_two_le (Nat.prime_of_mem_primeFactors original) (by decide : 2 ≤ 5)).mp
          (Nat.dvd_of_mod_eq_zero bad)
        exact neFive equal.symm
      simpa only [ZMod.val_natCast] using units (prime : ZMod 5)
        (by simpa only [ZMod.val_natCast] using notZero) (by simpa only [ZMod.val_natCast] using avoid prime original)
    let rest := tail.filter (fun factor => factor % 5 ≠ 4)
    have signature : (1 : ZMod 5)^2 = (-1)^rest.card := calc
      (1 : ZMod 5)^2 = (∏ prime ∈ tail, (prime : ZMod 5))^2 := by rw [productMod]
      _ = ∏ prime ∈ tail, (prime : ZMod 5)^2 := (prod_pow ..).symm
      _ = ∏ prime ∈ tail, (if prime % 5 = 4 then 1 else -1) := prod_congr rfl squares
      _ = (-1)^rest.card := by rw [prod_ite]; simp [rest]
    have evenRest : rest.card % 2 = 0 := by
      by_contra bad
      have oddRest : Odd rest.card := Nat.odd_iff.mpr (by omega)
      exact (by decide : (1 : ZMod 5)^2 ≠ -1) (signature.trans oddRest.neg_one_pow)
    have unchanged : tail.filter (fun factor => factor % 5 = 4) = options := by
      ext factor; simp only [tail,options,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by intro eq; subst factor; norm_num at h,h.1⟩,h.2⟩⟩
    have partition := card_filter_add_card_filter_not (s := tail) (fun factor => factor % 5 = 4)
    change (tail.filter (fun factor => factor % 5 = 4)).card + rest.card = tail.card at partition
    rw [unchanged] at partition; omega
  have nonempty : options.Nonempty := card_pos.mp (by omega)
  have member := mem_filter.mp (options.min'_mem nonempty)
  exact ⟨oddOptions,options.min' nonempty,member.1,member.2,fun other mem four =>
    options.min'_le other (mem_filter.mpr ⟨mem,four⟩)⟩

private theorem residue_table : ∀ residue multiplier : Fin 100,
    residue.val % 5 = 4 → residue.val % 2 = 1 →
    (residue.val * (1 + multiplier.val * residue.val * (residue.val - 1))) % 100 = 5 →
    (multiplier.val % 5 = 2 ∧ residue.val = (52 * multiplier.val + 5) % 100) ∨
    (multiplier.val % 10 = 7 ∧ residue.val = (52 * multiplier.val + 55) % 100) := by decide +kernel

private theorem residue_classes {prime multiplier : ℕ} (four : prime % 5 = 4) (odd : prime % 2 = 1)
    (whole : (prime * (1 + multiplier * prime * (prime - 1))) % 100 = 5) :
    (multiplier % 5 = 2 ∧ prime % 100 = (52 * multiplier + 5) % 100) ∨
    (multiplier % 10 = 7 ∧ prime % 100 = (52 * multiplier + 55) % 100) := by
  have primeMod : Nat.ModEq 100 (prime % 100) prime := by simp [Nat.ModEq]
  have multMod : Nat.ModEq 100 (multiplier % 100) multiplier := by simp [Nat.ModEq]
  have predMod : Nat.ModEq 100 (prime % 100 - 1) (prime - 1) := by unfold Nat.ModEq; omega
  have folded := primeMod.mul ((Nat.ModEq.refl 1).add ((multMod.mul primeMod).mul predMod))
  have result := residue_table ⟨prime % 100,Nat.mod_lt _ (by decide)⟩
    ⟨multiplier % 100,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
    (Eq.trans folded whole)
  dsimp only at result
  rcases result with ⟨modFive,affine⟩ | ⟨modTen,affine⟩
  · exact Or.inl ⟨by omega,affine.trans (((Nat.ModEq.refl 52).mul multMod).add (Nat.ModEq.refl 5))⟩
  · exact Or.inr ⟨by omega,affine.trans (((Nat.ModEq.refl 52).mul multMod).add (Nat.ModEq.refl 55))⟩

theorem recover_removed_prime {core total prime : ℕ} (nontrivial : 1 < core)
    (identity : core + prime * total = prime * core + 1) :
    0 < core - total ∧ prime = (core - 1) / (core - total) := by
  have less : total < core := by
    by_contra! bound
    have := Nat.mul_le_mul_left prime bound
    omega
  have split : core - total + total = core := by omega
  have distributed := congrArg (prime * ·) split
  rw [Nat.mul_add] at distributed
  have numerator : core - 1 = prime * (core - total) := by omega
  exact ⟨by omega,(Nat.div_eq_of_eq_mul_left (by omega) numerator).symm⟩

private theorem integer_test {prime multiplier core : ℕ} (positive : 0 < prime)
    (coreValue : core = 1 + multiplier * prime * (prime - 1))
    (identity : core + prime * (∑ factor ∈ core.primeFactors, core / factor) = prime * core + 1) :
    (∑ factor ∈ core.primeFactors, core / factor) = 1 + multiplier * (prime - 1)^2 := by
  let pred := prime - 1
  have successor : prime = pred + 1 := by dsimp only [pred]; omega
  have tested : core + prime * (1 + multiplier * (prime - 1)^2) = prime * core + 1 := by
    rw [coreValue]
    change (1 + multiplier * prime * pred) + prime * (1 + multiplier * pred ^ 2) = prime * (1 + multiplier * prime * pred) + 1
    rw [successor]; ring
  exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel (identity.trans tested.symm))

private theorem repeated_class_cost {core prime multiplier : ℕ} (sqf : Squarefree core) (positive : 0 < core)
    (primeSize : 1 < prime) (multPos : 0 < multiplier) (five : 5 ∈ core.primeFactors)
    (coreValue : core = 1 + multiplier * prime * (prime - 1)) (count : 65 ≤ core.primeFactors.card)
    (least : ∀ factor ∈ core.primeFactors, 5 ≤ factor ∧ (factor % 5 = 4 → prime ≤ factor))
    (evenCount : (core.primeFactors.filter (fun factor => factor % 5 = 4)).card % 2 = 0) :
    (core.primeFactors.filter (fun factor => factor % 5 = 4)) = ∅ ∨ 5 * 7^62 < multiplier := by
  let marked := core.primeFactors.filter (fun factor => factor % 5 = 4)
  by_cases empty : marked = ∅
  · exact Or.inl empty
  right
  have nonempty := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  change marked.card % 2 = 0 at evenCount
  obtain ⟨first,firstMem,second,secondMem,different⟩ := one_lt_card.mp (show 1 < marked.card by omega)
  obtain ⟨firstOrig,firstFour⟩ := mem_filter.mp firstMem
  obtain ⟨secondOrig,secondFour⟩ := mem_filter.mp secondMem
  let cut := (core.primeFactors.erase first).erase second
  have secondLeft : second ∈ core.primeFactors.erase first := mem_erase.mpr ⟨different.symm,secondOrig⟩
  have fiveLeft : 5 ∈ cut := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,five⟩⟩
  have remaining : 62 ≤ (cut.erase 5).card := by
    rw [card_erase_of_mem fiveLeft]; dsimp only [cut]; rw [card_erase_of_mem secondLeft,card_erase_of_mem firstOrig]; omega
  have bound : 7^62 ≤ ∏ factor ∈ cut.erase 5, factor := calc
    7^62 ≤ 7^(cut.erase 5).card := Nat.pow_le_pow_right (by decide) remaining
    _ = ∏ _factor ∈ cut.erase 5, 7 := (prod_const _).symm
    _ ≤ ∏ factor ∈ cut.erase 5, factor := by
      apply prod_le_prod'; intro factor mem
      have orig := (mem_erase.mp (mem_erase.mp (mem_erase.mp mem).2).2).2
      have other := (mem_erase.mp mem).1
      have large := (least factor orig).1
      have notSix : factor ≠ 6 := by
        intro eq; have pp := Nat.prime_of_mem_primeFactors orig; rw [eq] at pp; exact (by decide : ¬ Nat.Prime 6) pp
      omega
  have full : ((∏ factor ∈ cut.erase 5, factor) * 5 * second * first) = core := by
    rw [prod_erase_mul cut (fun factor => factor) fiveLeft]
    dsimp only [cut]
    rw [prod_erase_mul _ (fun factor => factor) secondLeft,prod_erase_mul _ (fun factor => factor) firstOrig]
    exact prod_primeFactors_of_sqf sqf (Nat.ne_of_gt positive)
  have scaled : 5 * 7^62 * prime * prime ≤ core := calc
    _ = 7^62 * 5 * prime * prime := by ring
    _ ≤ (∏ factor ∈ cut.erase 5, factor) * 5 * second * first := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_right 5 bound) ((least second secondOrig).2 secondFour))
      ((least first firstOrig).2 firstFour)
    _ = core := full
  have grow : 1 < multiplier * prime := lt_of_lt_of_le primeSize (by
    simpa only [one_mul] using Nat.mul_le_mul_right prime (show 1 ≤ multiplier by omega))
  have expansion : multiplier * prime * prime = multiplier * prime * (prime - 1) + multiplier * prime := calc
    _ = multiplier * prime * ((prime - 1) + 1) := congrArg (multiplier * prime * ·) (by omega)
    _ = _ := by ring
  have strict : core < multiplier * prime * prime := by omega
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt scaled strict))

def H1 : Prop := ∀ prime multiplier : ℕ, prime.Prime → multiplier % 5 = 2 →
  prime % 100 = (52 * multiplier + 5) % 100 →
  let core := 1 + multiplier * prime * (prime - 1)
  let factors := insert prime core.primeFactors
  Squarefree core → 5 ∈ core.primeFactors → 65 ≤ core.primeFactors.card → core.primeFactors.card % 4 = 1 →
  (core.primeFactors.filter (fun factor => factor % 5 = 4) = ∅ ∨ 5 * 7^62 < multiplier) →
  4 ∣ (factors.filter (fun factor => factor % 4 = 3)).card →
  (factors.filter (fun factor => factor % 4 = 1)).card % 4 = 2 →
  (∀ factor ∈ core.primeFactors, 5 ≤ factor ∧ factor % 5 ≠ 1 ∧ (factor % 5 = 4 → prime ≤ factor) ∧
    factor * (factor - 1) ∣ prime * (core / factor) - 1) →
  (∀ factor ∈ factors, ∀ other ∈ factors, ¬ factor ∣ other - 1) →
  (∑ factor ∈ core.primeFactors, core / factor) ≠ 1 + multiplier * (prime - 1)^2

def H2 : Prop := ∀ prime multiplier : ℕ, prime.Prime → multiplier % 10 = 7 →
  prime % 100 = (52 * multiplier + 55) % 100 →
  let core := 1 + multiplier * prime * (prime - 1)
  let factors := insert prime core.primeFactors
  Squarefree core → 5 ∈ core.primeFactors → 65 ≤ core.primeFactors.card → core.primeFactors.card % 4 = 1 →
  (core.primeFactors.filter (fun factor => factor % 5 = 4) = ∅ ∨ 5 * 7^62 < multiplier) →
  4 ∣ (factors.filter (fun factor => factor % 4 = 3)).card →
  (factors.filter (fun factor => factor % 4 = 1)).card % 4 = 2 →
  (∀ factor ∈ core.primeFactors, 5 ≤ factor ∧ factor % 5 ≠ 1 ∧ (factor % 5 = 4 → prime ≤ factor) ∧
    factor * (factor - 1) ∣ prime * (core / factor) - 1) →
  (∀ factor ∈ factors, ∀ other ∈ factors, ¬ factor ∣ other - 1) →
  (∑ factor ∈ core.primeFactors, core / factor) ≠ 1 + multiplier * (prime - 1)^2

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1.H1 := by
  intro first second number _ sqf _ _ five _ count large _ threes ones respects strong normal unitSum
  have nonzero : number ≠ 0 := by intro zero; subst number; simp at large
  have fiveMem : 5 ∈ number.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nonzero⟩
  have fivePos : 0 < number / 5 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) five) (by decide)
  obtain ⟨fiveMultiple,fiveEq⟩ := strong 5 fiveMem
  change number / 5 - 1 = 20 * fiveMultiple at fiveEq
  have fiveCofactor : number / 5 % 20 = 1 := by omega
  have hundred : number % 100 = 5 := by have := Nat.div_mul_cancel five; omega
  obtain ⟨oddMarked,prime,member,four,least⟩ := distinguished_prime nonzero sqf fiveMem count large fiveCofactor
    (fun factor mem => (respects factor mem).2)
  have isPrime := Nat.prime_of_mem_primeFactors member
  have divides := Nat.dvd_of_mem_primeFactors member
  let core := number / prime
  have corePos : 0 < core := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides) isPrime.pos
  have decomposition : number = prime * core := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel divides).symm
  obtain ⟨multiplier,multiple⟩ := strong prime member
  have coreValue : core = 1 + multiplier * prime * (prime - 1) := calc
    core = 1 + (core - 1) := by omega
    _ = 1 + multiplier * prime * (prime - 1) := by change core - 1 = prime * (prime - 1) * multiplier at multiple; rw [multiple]; ring
  have congruence : (prime * (1 + multiplier * prime * (prime - 1))) % 100 = 5 := by
    rw [← coreValue,← decomposition,hundred]
  have parity := Nat.odd_iff.mp (isPrime.odd_of_ne_two (by omega))
  have classes := residue_classes four parity congruence
  have absent : prime ∉ core.primeFactors := by
    intro here
    have includes := Nat.dvd_of_mem_primeFactors here
    rw [coreValue] at includes
    have product : prime ∣ multiplier * prime * (prime - 1) := ⟨multiplier*(prime-1),by ring⟩
    exact isPrime.not_dvd_one ((Nat.dvd_add_iff_left product).mpr includes)
  have factors : number.primeFactors = insert prime core.primeFactors := by
    rw [decomposition,Nat.primeFactors_mul isPrime.ne_zero (Nat.ne_of_gt corePos),isPrime.primeFactors,singleton_union]
  have inclusion {factor : ℕ} (mem : factor ∈ core.primeFactors) : factor ∈ number.primeFactors := by
    rw [factors]; exact mem_insert_of_mem mem
  have term (factor : ℕ) (mem : factor ∈ core.primeFactors) : number / factor = prime * (core / factor) := by
    rw [decomposition,Nat.mul_div_assoc prime (Nat.dvd_of_mem_primeFactors mem)]
  have sumEq : (∑ factor ∈ core.primeFactors, number / factor) = prime * ∑ factor ∈ core.primeFactors, core / factor := by
    rw [mul_sum]; exact sum_congr rfl term
  have integral := sum_div_eq_add_one nonzero unitSum
  rw [factors,sum_insert absent,sumEq] at integral
  change core + prime * (∑ factor ∈ core.primeFactors, core / factor) = number + 1 at integral
  rw [decomposition] at integral
  have tested := integer_test isPrime.pos coreValue integral
  have squareCore : Squarefree core := sqf.squarefree_of_dvd ⟨prime,by rw [decomposition,Nat.mul_comm]⟩
  rw [factors,mem_insert] at fiveMem
  have fiveCore : 5 ∈ core.primeFactors := fiveMem.resolve_left (by omega)
  rw [factors,card_insert_of_notMem absent] at count large
  have notMarked : prime ∉ core.primeFactors.filter (fun factor => factor % 5 = 4) := fun h => absent (mem_filter.mp h).1
  rw [factors,filter_insert,if_pos four,card_insert_of_notMem notMarked] at oddMarked
  have multPos : 0 < multiplier := by rcases classes with h | h <;> have := h.1 <;> omega
  have cost := repeated_class_cost squareCore corePos isPrime.one_lt multPos fiveCore coreValue (by omega)
    (fun factor mem => ⟨(respects factor (inclusion mem)).1,least factor (inclusion mem)⟩) (by omega)
  rw [factors] at threes ones normal
  have data : ∀ factor ∈ core.primeFactors, 5 ≤ factor ∧ factor % 5 ≠ 1 ∧
      (factor % 5 = 4 → prime ≤ factor) ∧ factor * (factor - 1) ∣ prime * (core / factor) - 1 := by
    intro factor mem
    have orig := inclusion mem
    exact ⟨(respects factor orig).1,(respects factor orig).2,least factor orig,term factor mem ▸ strong factor orig⟩
  rcases classes with ⟨modFive,affine⟩ | ⟨modTen,affine⟩
  · have exclude := first prime multiplier isPrime modFive affine
    dsimp only at exclude; rw [← coreValue] at exclude
    exact exclude squareCore fiveCore (by omega) (by omega) cost threes ones data normal tested
  · have exclude := second prime multiplier isPrime modTen affine
    dsimp only at exclude; rw [← coreValue] at exclude
    exact exclude squareCore fiveCore (by omega) (by omega) cost threes ones data normal tested

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R3
