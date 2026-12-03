import OMAStatements.S_mo_282159

namespace OMA.R_mo_282159_R1

def H1 : Prop := ∃ (offset : ℕ) (walk : ℕ → ℕ), 0 < walk 1 ∧
  (∀ index : ℕ, 0 < index → walk (index + 1) =
    walk index + walk index * (walk index + offset) / index) ∧
  ∀ index divisor : ℕ, 0 < index → Odd divisor → divisor ∣ index →
    divisor ∣ walk index * (walk index + offset)

def H2 : Prop := ∀ (offset : ℕ) (walk : ℕ → ℕ) (index exponent : ℕ),
  0 < walk 1 → 0 < index →
  (∀ earlier : ℕ, 0 < earlier → earlier < index →
    earlier * walk (earlier + 1) = walk earlier * (walk earlier + earlier + offset)) →
  (∀ level : ℕ, 2 ^ level ∣ offset → 2 ^ level < index) →
  2 ^ exponent ∣ index → 2 ^ exponent ∣ walk index * (walk index + offset)

private theorem cancel_short (level index increment : ℕ) (positive : 0 < index)
    (short : index < 2 ^ level) (multiple : 2 ^ level * 2 ^ level ∣ index * increment) :
    2 ^ level ∣ increment := by
  by_cases zero : increment = 0
  · simp [zero]
  have low : ¬ 2 ^ level ∣ index := fun h => (Nat.not_le_of_lt short) (Nat.le_of_dvd positive h)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization positive.ne'] at low
  rw [← pow_add, Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero positive.ne' zero),
    Nat.factorization_mul positive.ne' zero, Finsupp.add_apply] at multiple
  rw [Nat.prime_two.pow_dvd_iff_le_factorization zero]
  omega

theorem dyadic_block (walk : ℕ → ℕ) (offset horizon level : ℕ)
    (history : ∀ index : ℕ, 0 < index → index < horizon →
      index * walk (index + 1) = walk index * (walk index + index + offset))
    (offset_dvd : 2 ^ level ∣ offset) :
    ∀ index : ℕ, index ≤ horizon → index ≤ 2 ^ level → 2 ^ level < 2 * index →
      2 ^ level ∣ walk index := by
  induction level with
  | zero => simp
  | succ level ih =>
    let threshold := 2 ^ level
    have hp : 0 < threshold := pow_pos (by decide) _
    change threshold * 2 ∣ offset at offset_dvd
    intro index at_horizon at_top past_mid
    change index ≤ threshold * 2 at at_top
    change threshold * 2 < 2 * index at past_mid
    change threshold * 2 ∣ walk index
    have before : threshold < index := by omega
    have at_mid : threshold ∣ walk threshold :=
      ih ((dvd_mul_right threshold 2).trans offset_dvd) threshold (by omega) le_rfl (by omega)
    obtain ⟨quot, hquot⟩ := at_mid
    obtain ⟨shift, hshift⟩ := offset_dvd
    obtain ⟨half, hhalf⟩ := Nat.two_dvd_mul_add_one quot
    have initial : threshold * 2 ∣ walk (threshold + 1) := by
      refine ⟨half + quot * shift, Nat.eq_of_mul_eq_mul_left hp ?_⟩
      calc threshold * walk (threshold + 1) = walk threshold * (walk threshold + threshold + offset) :=
             history threshold hp (by omega)
        _ = threshold * (threshold * (quot * (quot + 1) + 2 * quot * shift)) := by rw [hquot, hshift]; ring
        _ = threshold * (threshold * 2 * (half + quot * shift)) := by rw [hhalf]; ring
    have spread : ∀ pos : ℕ, threshold + 1 ≤ pos → pos ≤ index → threshold * 2 ∣ walk pos := by
      intro pos hpos
      induction pos, hpos using Nat.le_induction with
      | base => exact fun _ => initial
      | succ pos hpos ihpos =>
        intro allowed
        have current := ihpos (by omega)
        have step := history pos (by omega) (by omega)
        have split : walk pos * (walk pos + pos + offset) =
            walk pos * (walk pos + offset) + pos * walk pos := by ring
        rw [split] at step
        have increasing : walk pos ≤ walk (pos + 1) := by
          by_contra! reverse
          have lt := Nat.mul_lt_mul_of_pos_left reverse (by omega : 0 < pos)
          omega
        have diff : pos * (walk (pos + 1) - walk pos) = walk pos * (walk pos + offset) := by
          rw [Nat.mul_sub, step, Nat.add_sub_cancel]
        have many : (threshold * 2) * (threshold * 2) ∣ pos * (walk (pos + 1) - walk pos) := by
          rw [diff]
          exact Nat.mul_dvd_mul current (dvd_add current ⟨shift, hshift⟩)
        have delta := cancel_short (level + 1) pos (walk (pos + 1) - walk pos) (by omega)
          (by change pos < threshold * 2; omega) many
        rw [pow_succ] at delta
        have total : threshold * 2 ∣ (walk (pos + 1) - walk pos) + walk pos := Nat.dvd_add delta current
        rwa [Nat.sub_add_cancel increasing] at total
    exact spread index (by omega) le_rfl

theorem covered_dyadic_divisor (walk : ℕ → ℕ) (offset index exponent bound : ℕ)
    (positive : 0 < index) (history : ∀ earlier : ℕ, 0 < earlier → earlier < index →
      earlier * walk (earlier + 1) = walk earlier * (walk earlier + earlier + offset))
    (within : index ≤ 2 ^ bound) (aligned : 2 ^ bound ∣ offset)
    (divides : 2 ^ exponent ∣ index) : 2 ^ exponent ∣ walk index := by
  let level := Nat.clog 2 index
  have high : index ≤ 2 ^ level := Nat.le_pow_clog (by decide) index
  have level_le : level ≤ bound := Nat.clog_le_of_le_pow within
  have lower : 2 ^ level < 2 * index := by
    cases eqn : level with
    | zero => simp; omega
    | succ prev =>
      have hprev : prev < Nat.clog 2 index := by change prev < level; omega
      have smaller := Nat.pow_lt_of_lt_clog hprev
      rw [pow_succ]
      omega
  have blocks := dyadic_block walk offset index level history ((pow_dvd_pow 2 level_le).trans aligned)
    index le_rfl high lower
  have exponent_le : exponent ≤ level := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd positive divides).trans high)
  exact (pow_dvd_pow 2 exponent_le).trans blocks

theorem main : H1 → H2 → type_of% @OMA.S_mo_282159.main := by
  rintro ⟨offset, walk, start, advance, odds⟩ twos
  have exact_step : ∀ index : ℕ, 0 < index → index * walk (index + 1) =
      walk index * (walk index + index + offset) := by
    intro index
    induction index using Nat.strong_induction_on with
    | h index ih =>
      intro positive
      have history := fun earlier (hpos : 0 < earlier) (hlt : earlier < index) => ih earlier hlt hpos
      obtain ⟨exponent, oddPart, odd, decomposition⟩ := Nat.exists_eq_two_pow_mul_odd positive.ne'
      have d2 : 2 ^ exponent ∣ index := ⟨oddPart, decomposition⟩
      have dodd : oddPart ∣ index := ⟨2 ^ exponent, by rw [decomposition, mul_comm]⟩
      have two_constraint : 2 ^ exponent ∣ walk index * (walk index + offset) := by
        by_cases outside : ∀ level : ℕ, 2 ^ level ∣ offset → 2 ^ level < index
        · exact twos offset walk index exponent start positive history outside d2
        · push Not at outside
          obtain ⟨bound, aligned, within⟩ := outside
          exact dvd_mul_of_dvd_left (covered_dyadic_divisor walk offset index exponent bound
            positive history within aligned d2) _
      have divides : index ∣ walk index * (walk index + offset) := by
        have parts := (odd.coprime_two_left.pow_left _).mul_dvd_of_dvd_of_dvd two_constraint
          (odds index oddPart positive odd dodd)
        rwa [← decomposition] at parts
      rw [advance index positive, Nat.mul_add, Nat.mul_div_cancel' divides]
      ring
  have positive : ∀ index : ℕ, 1 ≤ index → 0 < walk index := by
    intro index base
    induction index, base using Nat.le_induction with
    | base => exact start
    | succ index base ih => rw [advance index (by omega)]; exact Nat.add_pos_left ih _
  refine ⟨(offset : ℤ), fun n => (walk n : ℤ), ?_, ?_⟩
  · apply strictMonoOn_of_lt_succ Set.ordConnected_Ici
    intro index _ member _
    have hi : 1 ≤ index := member
    have hw := positive index hi
    have law := exact_step index (by omega)
    have greater : index * walk index < index * walk (index + 1) := by
      rw [law]
      nlinarith [show 0 < walk index * (walk index + offset) by positivity]
    have strict := lt_of_mul_lt_mul_left' greater
    change (walk index : ℤ) < (walk (index + 1) : ℤ)
    exact_mod_cast strict
  · intro index hi
    constructor
    · change 0 < (walk index : ℤ)
      exact_mod_cast positive index hi
    · change (index : ℤ) * (walk (index + 1) : ℤ) = (walk index : ℤ) * ((walk index : ℤ) + index + offset)
      exact_mod_cast exact_step index (by omega)

end OMA.R_mo_282159_R1
