import OMAStatements.S_oeis_a319045
import Mathlib

/-!
Exact independent reduction of A319045.
Credit: David Wasserman's conditional Dickson implication is recorded in
https://oeis.org/A319045. The explicit CRT certificate here was generated
independently by a finite prime-valuation assignment.
-/

namespace OMA.R_oeis_a319045_R1
open OMA.S_oeis_a319045

private theorem affine_large_prime_no_obstruction (a b : Fin 39 → ℕ)
    (p : ℕ) (hp : p.Prime) (hbig : 39 < p) (ha : ∀ i, ¬ p ∣ a i) :
    ∃ t : ℕ, ∀ i, ¬ p ∣ a i*t+b i := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let bad : Finset (ZMod p) :=
    Finset.univ.image (fun i : Fin 39 => -(b i : ZMod p) / (a i : ZMod p))
  have hcard : bad.card ≤ 39 := by
    simpa only [bad, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 39))) (f :=
        fun i : Fin 39 => -(b i : ZMod p) / (a i : ZMod p)))
  have hub : ((Finset.univ : Finset (ZMod p)).card) = p := by
    rw [Finset.card_univ, ZMod.card]
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset (ZMod p)).card by omega)
  refine ⟨x.val, ?_⟩
  intro i hi
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hi
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hz
  have hai : (a i : ZMod p) ≠ 0 := fun hz' => ha i ((ZMod.natCast_eq_zero_iff _ p).mp hz')
  apply hx
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  symm
  apply (eq_div_iff hai).2
  linear_combination hz

/-- Dickson's prime-tuples assertion restricted to families of 39 forms. -/
def H1 : Prop := ∀ a b : Fin 39 → ℕ, (∀ i, 0 < a i) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i*t+b i) →
  ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ ∀ i, (a i*t+b i).Prime

/-- Explicit finite CRT certificate for the 39 affine residual forms. -/
def H2 : Prop :=
  let c : ℕ := 5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767
  let m : ℕ := 7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250
  let d : Fin 39 → ℕ := ![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323]
  Odd c ∧ Even m ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ≤ 39 → p ∣ m) ∧
    ∀ i : Fin 39, 0 < d i ∧ d i ∣ m ∧ d i ∣ (c+2*i.val) ∧
      Nat.Coprime m ((c+2*i.val)/(d i)) ∧ (d i).divisors.card = 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319045.main := by
  intro dickson hc
  let c : ℕ := 5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767
  let m : ℕ := 7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250
  let d : Fin 39 → ℕ := ![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323]
  change Odd c ∧ Even m ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ≤ 39 → p ∣ m) ∧
    (∀ i : Fin 39, 0 < d i ∧ d i ∣ m ∧ d i ∣ (c+2*i.val) ∧
      Nat.Coprime m ((c+2*i.val)/(d i)) ∧ (d i).divisors.card = 6) at hc
  obtain ⟨hoc,hem,hm,hsmall,hrow⟩ := hc
  let a (i : Fin 39) := m/d i
  let b (i : Fin 39) := (c+2*i.val)/d i
  have af (i : Fin 39) : a i*d i = m := Nat.div_mul_cancel (hrow i).2.1
  have bf (i : Fin 39) : b i*d i = c+2*i.val := Nat.div_mul_cancel (hrow i).2.2.1
  have aPos (i : Fin 39) : 0 < a i := by
    by_contra h
    have e : a i = 0 := by omega
    have f := af i
    rw [e,zero_mul] at f
    omega
  have localOK (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ i, ¬ p ∣ a i*t+b i := by
    by_cases hpm : p ∣ m
    · refine ⟨0, fun i => ?_⟩
      rw [mul_zero,zero_add]
      intro hpb
      have hpc : Nat.Coprime p (b i) := ((hrow i).2.2.2.1).of_dvd_left hpm
      exact (hp.coprime_iff_not_dvd.mp hpc) hpb
    · apply affine_large_prime_no_obstruction a b p hp
      · by_contra h
        exact hpm (hsmall p hp (by omega))
      · intro i hd
        apply hpm
        rw [← af i]
        exact dvd_mul_of_dvd_left hd _
  obtain ⟨t,ht,hprime⟩ := dickson a b aPos localOK ((Finset.univ : Finset (Fin 39)).sup d + 1)
  refine ⟨m*t+c, (hem.mul_right t).add_odd hoc, ?_⟩
  intro j hj
  let i : Fin 39 := ⟨j,hj⟩
  have hi : i.val = j := rfl
  let q := a i*t+b i
  have hq : q.Prime := hprime i
  have hdt : d i < t := by
    have hle : d i ≤ (Finset.univ : Finset (Fin 39)).sup d :=
      Finset.le_sup (Finset.mem_univ i)
    omega
  have hqd : d i < q := by
    have hle := Nat.mul_le_mul_right t (show 1 ≤ a i from aPos i)
    rw [one_mul] at hle
    dsimp [q]
    omega
  have hcop : (d i).Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun hh => (not_le_of_gt hqd) (Nat.le_of_dvd (hrow i).1 hh))).symm
  have hEq : m*t+c+2*j = d i*q := by
    have he : d i*(a i*t+b i) = (a i*d i)*t + b i*d i := by ring
    rw [af,bf,hi] at he
    simpa only [q, Nat.add_assoc] using he.symm
  have hTwo : q.divisors.card = 2 := by
    rw [hq.divisors, Finset.card_insert_of_notMem]
    · simp
    · simpa [eq_comm] using hq.ne_one
  rw [hEq,hcop.card_divisors_mul,(hrow i).2.2.2.2,hTwo]

end OMA.R_oeis_a319045_R1
