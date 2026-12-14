import OMAStatements.S_oeis_a263647

-- Credit: @ordinarybob

namespace OMA.R_oeis_a263647_R1

open OMA.S_oeis_a263647

private theorem smooth_injective {left right : ℕ × ℕ}
    (eq : 2^left.1 * 3^left.2 = 2^right.1 * 3^right.2) : left = right := by
  have counts (a b : ℕ) : (2^a * 3^b).factorization 2 = a ∧ (2^a * 3^b).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow, Nat.factorization_pow,
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  apply Prod.ext
  · exact (counts _ _).1.symm.trans ((congrArg (fun num : ℕ => num.factorization 2) eq).trans (counts _ _).1)
  · exact (counts _ _).2.symm.trans ((congrArg (fun num : ℕ => num.factorization 3) eq).trans (counts _ _).2)

private theorem root_of_divisor {base power divisor : ℕ} (pos : 0 < base)
    (div : divisor ∣ base^power-1) : (base : ZMod divisor)^power = 1 := by
  have modEq : base^power ≡ 1 [MOD divisor] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pos)).mpr div).symm
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr modEq

theorem common_prime_rectangle {power divisor width height : ℕ} (positive : 0 < power) (prime : divisor.Prime)
    (two : divisor ∣ 2^power-1) (three : divisor ∣ 3^power-1) (area : power < (width+1)*(height+1)) :
    divisor ≤ 2^width * 3^height := by
  classical
  let _ : Fact divisor.Prime := ⟨prime⟩
  by_contra notSmall
  let box := (Finset.range (width+1)).product (Finset.range (height+1))
  let smooth := fun pair : ℕ × ℕ => 2^pair.1 * 3^pair.2
  let residue := fun pair : ℕ × ℕ => (smooth pair : ZMod divisor)
  have small {pair} (mem : pair ∈ box) : smooth pair < divisor := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp mem
    have x : pair.1 ≤ width := Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁)
    have y : pair.2 ≤ height := Nat.lt_succ_iff.mp (Finset.mem_range.mp h₂)
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) x) (Nat.pow_le_pow_right (by decide) y)).trans_lt
      (Nat.lt_of_not_ge notSmall)
  have inj : Set.InjOn residue box := by
    intro a ha b hb eq
    have modEq := (ZMod.natCast_eq_natCast_iff (smooth a) (smooth b) divisor).mp eq
    change smooth a % divisor = smooth b % divisor at modEq
    rw [Nat.mod_eq_of_lt (small ha), Nat.mod_eq_of_lt (small hb)] at modEq
    exact smooth_injective modEq
  have twoRoot : (2 : ZMod divisor)^power = 1 := root_of_divisor (by decide : 0 < 2) two
  have threeRoot : (3 : ZMod divisor)^power = 1 := root_of_divisor (by decide : 0 < 3) three
  have nested (x : ZMod divisor) (root : x^power = 1) (index : ℕ) : (x^index)^power = 1 := by
    rw [← pow_mul, Nat.mul_comm index power, pow_mul, root, one_pow]
  have sub : box.image residue ⊆ Polynomial.nthRootsFinset power (1 : ZMod divisor) := by
    intro value member
    obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp member
    apply (Polynomial.mem_nthRootsFinset positive _).mpr
    simp only [residue, smooth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
      nested 2 twoRoot, nested 3 threeRoot, one_mul]
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at count
  have rootCap : (Polynomial.nthRootsFinset power (1 : ZMod divisor)).card ≤ power := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have boxSize : box.card = (width+1)*(height+1) := by simp [box]
  omega

theorem common_prime_sqrt {power divisor : ℕ} (positive : 0 < power) (prime : divisor.Prime)
    (two : divisor ∣ 2^power-1) (three : divisor ∣ 3^power-1) : divisor ≤ 6^(Nat.sqrt power) := by
  simpa only [← mul_pow, show (2:ℕ)*3=6 by decide] using common_prime_rectangle positive prime two three (Nat.lt_succ_sqrt power)

theorem prime_index_order {power divisor : ℕ} (indexPrime : power.Prime) (prime : divisor.Prime)
    (two : divisor ∣ 2^power-1) : power ∣ divisor-1 := by
  let _ : Fact divisor.Prime := ⟨prime⟩
  have root : (2 : ZMod divisor)^power = 1 := root_of_divisor (by decide : 0 < 2) two
  have nonzero : (2 : ZMod divisor) ≠ 0 := by
    intro eq
    simp [eq, indexPrime.ne_zero] at root
  have notOne : (2 : ZMod divisor) ≠ 1 := by
    intro eq
    have modEq : 2 ≡ 1 [MOD divisor] := (ZMod.natCast_eq_natCast_iff 2 1 divisor).mp (by simpa using eq)
    have oneDiv : divisor ∣ 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp modEq.symm
    exact prime.ne_one (Nat.dvd_one.mp oneDiv)
  have order := (Nat.dvd_prime indexPrime).mp (orderOf_dvd_of_pow_eq_one root)
  rcases order with one | exactPower
  · exact (notOne (orderOf_eq_one_iff.mp one)).elim
  · rw [← exactPower]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)

theorem linear_sieve (scale threshold : ℕ) :
    ∃ power : ℕ, power.Prime ∧ threshold < power ∧
      ∀ divisor : ℕ, divisor.Prime → divisor ∣ 2^power-1 → scale*power+1 < divisor := by
  obtain ⟨power, primePower, above, progression⟩ := Nat.exists_prime_gt_modEq_one threshold
    (Nat.factorial_ne_zero (scale+1))
  refine ⟨power, primePower, above, ?_⟩
  intro divisor prime divides
  by_contra cheap
  obtain ⟨multiple, hm⟩ := prime_index_order primePower prime divides
  have divisorTwo := prime.two_le
  have exactForm : divisor = power * multiple + 1 := by omega
  have limit : multiple ≤ scale := Nat.le_of_mul_le_mul_right
    (show multiple*power ≤ scale*power by rw [Nat.mul_comm multiple power]; omega) primePower.pos
  have positive : 0 < multiple := by
    by_contra bad
    have hz : multiple = 0 := by omega
    simp [hz] at exactForm
    omega
  have little := progression.of_dvd (Nat.dvd_factorial (by omega : 0 < multiple+1) (by omega : multiple+1 ≤ scale+1))
  have eqMod : divisor ≡ (multiple+1) [MOD multiple+1] := by
    rw [exactForm]
    simpa only [one_mul] using (little.mul_right multiple).add_right 1
  have divSmall : multiple+1 ∣ divisor := Nat.modEq_zero_iff_dvd.mp (eqMod.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have bigger : multiple+1 < divisor := by
    have prod := Nat.mul_le_mul_right multiple primePower.two_le
    omega
  have alternatives := (Nat.dvd_prime prime).mp divSmall
  omega

private theorem obstruction {power : ℕ} (bad : ¬ Nat.Coprime (2^power-1) (3^power-1)) :
    ∃ divisor : ℕ, divisor.Prime ∧ divisor ∣ 2^power-1 ∧ divisor ∣ 3^power-1 := by
  obtain ⟨divisor, prime, common⟩ := Nat.exists_prime_and_dvd bad
  exact ⟨divisor, prime, common.trans (Nat.gcd_dvd_left _ _), common.trans (Nat.gcd_dvd_right _ _)⟩

set_option maxRecDepth 8192 in
theorem mersenne_index {power : ℕ} (mersenne : (2^power-1).Prime) : power ∈ a263647Set := by
  by_cases small : power < 16
  · have finiteCheck : ∀ n ∈ Finset.range 16, (2^n-1).Prime → n ∈ a263647Set := by
      unfold a263647Set; decide +kernel
    exact finiteCheck power (Finset.mem_range.mpr small) mersenne
  refine ⟨by omega, ?_⟩
  by_contra bad
  obtain ⟨divisor, prime, two, three⟩ := obstruction bad
  have equal := ((Nat.dvd_prime mersenne).mp two).resolve_left prime.ne_one
  have cap := common_prime_sqrt (show 0 < power by omega) prime two three
  have four : 4 ≤ power.sqrt := Nat.le_sqrt.mpr (by omega)
  have square := Nat.sqrt_le power
  have fourfold := Nat.mul_le_mul_left power.sqrt four
  have room : 3 * power.sqrt + 2 ≤ power := by omega
  have upper : 6^power.sqrt ≤ 2^(3*power.sqrt) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) room
  rw [pow_add] at lower
  have pos : 0 < 2^(3*power.sqrt) := by positivity
  omega

private theorem exponent_division {base smaller larger : ℕ} (pos : 0 < base) (div : smaller ∣ larger) :
    base^smaller-1 ∣ base^larger-1 := by
  obtain ⟨multiplier, rfl⟩ := div
  have first : 1 ≡ base^smaller [MOD base^smaller-1] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pos)).mpr dvd_rfl
  have next := first.pow multiplier
  rw [one_pow, ← pow_mul] at next
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ pos)).mp next

theorem divisor_closed {smaller larger : ℕ} (positive : 0 < smaller) (div : smaller ∣ larger)
    (good : larger ∈ a263647Set) : smaller ∈ a263647Set :=
  ⟨positive, good.2.of_dvd (exponent_division (by decide) div) (exponent_division (by decide) div)⟩

theorem prime_or_tower : a263647Set.Infinite ↔
    {power : ℕ | power.Prime ∧ power ∈ a263647Set}.Infinite ∨
      ∃ prime : ℕ, prime.Prime ∧ ∀ index : ℕ, prime^index ∈ a263647Set := by
  classical
  constructor
  · intro infinite
    by_cases many : {power : ℕ | power.Prime ∧ power ∈ a263647Set}.Infinite
    · exact Or.inl many
    right
    by_contra noTower
    have finite : {power : ℕ | power.Prime ∧ power ∈ a263647Set}.Finite := by simpa using many
    let support := finite.toFinset
    have char {p : ℕ} : p ∈ support ↔ p.Prime ∧ p ∈ a263647Set := finite.mem_toFinset
    have cutoffs : ∀ p : ℕ, ∃ index : ℕ, p ∈ support → p^index ∉ a263647Set := by
      intro p
      by_cases inside : p ∈ support
      · have missing : ¬ ∀ index : ℕ, p^index ∈ a263647Set := fun all => noTower ⟨p, (char.mp inside).1, all⟩
        obtain ⟨index, bad⟩ := Classical.not_forall.mp missing
        exact ⟨index, fun _ => bad⟩
      · exact ⟨0, fun found => (inside found).elim⟩
    choose cutoff absent using cutoffs
    let bound := ∏ p ∈ support, p^(cutoff p)
    apply infinite
    apply (Set.finite_Iic bound).subset
    intro num good
    have pos : 0 < num := good.1
    have sub : num.primeFactors ⊆ support := by
      intro p member
      obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp member
      exact char.mpr ⟨prime, divisor_closed prime.pos div good⟩
    have low : ∀ p ∈ num.primeFactors, num.factorization p ≤ cutoff p := by
      intro p member
      have prime := (Nat.mem_primeFactors.mp member).1
      by_contra larger
      have divides := (prime.pow_dvd_iff_le_factorization pos.ne').mpr (show cutoff p ≤ num.factorization p by omega)
      exact absent p (sub member) (divisor_closed (pow_pos prime.pos _) divides good)
    calc
      num = ∏ p ∈ num.primeFactors, p^(num.factorization p) := Nat.prod_primeFactors_pow_factorization pos.ne'
      _ ≤ ∏ p ∈ num.primeFactors, p^(cutoff p) := Finset.prod_le_prod' fun p member =>
        Nat.pow_le_pow_right (Nat.mem_primeFactors.mp member).1.pos (low p member)
      _ ≤ bound := Finset.prod_le_prod_of_subset_of_one_le' sub fun p member _ =>
        Nat.one_le_pow _ _ (char.mp member).1.pos
  · rintro (many | ⟨prime, hp, tower⟩)
    · exact many.mono fun _ member => member.2
    · apply Set.infinite_of_forall_exists_gt
      intro threshold
      exact ⟨prime^threshold, tower threshold, Nat.lt_pow_self hp.one_lt⟩

def H1 : Prop := ∀ threshold : ℕ, ∃ power : ℕ, power.Prime ∧ threshold < power ∧
  ∀ divisor : ℕ, divisor.Prime → power ∣ divisor-1 → divisor ≤ power^2 →
    ¬ (divisor ∣ 2^power-1 ∧ divisor ∣ 3^power-1)

def H2 : Prop := ∃ threshold : ℕ, ∀ power : ℕ, power.Prime → threshold < power →
  ∀ divisor : ℕ, divisor.Prime → power ∣ divisor-1 → power^2 < divisor → divisor ≤ 6^power.sqrt →
    ¬ (divisor ∣ 2^power-1 ∧ divisor ∣ 3^power-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263647.main := by
  intro smallRange largeRange
  obtain ⟨cutoff, large⟩ := largeRange
  apply Set.infinite_of_forall_exists_gt
  intro threshold
  obtain ⟨power, primePower, bigger, small⟩ := smallRange (max cutoff threshold)
  have hc := (le_max_left cutoff threshold).trans_lt bigger
  have ht := (le_max_right cutoff threshold).trans_lt bigger
  refine ⟨power, ⟨primePower.pos, ?_⟩, ht⟩
  by_contra bad
  obtain ⟨divisor, prime, two, three⟩ := obstruction bad
  have order := prime_index_order primePower prime two
  by_cases tiny : divisor ≤ power^2
  · exact small divisor prime order tiny ⟨two, three⟩
  · exact large power primePower hc divisor prime order (Nat.lt_of_not_ge tiny)
      (common_prime_sqrt primePower.pos prime two three) ⟨two, three⟩

end OMA.R_oeis_a263647_R1
