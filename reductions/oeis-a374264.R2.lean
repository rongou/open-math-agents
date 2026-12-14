import OMAStatements.S_oeis_a374264

/-! Write F(b) for the value at b of the binary word of a prime p, and w for
its number of ones. Every prime divisor l of w forces F(l+1) to be composite.
Consequently a prime run ending at n needs a word of weight at least n,
and a composite weight must be at least n squared. Once p>n, no prime below
n can divide F(n+1): its residue class has already been tested at an earlier
base. At prime n the endpoint obstruction n itself is exactly n dividing w.
The lengths 2,3,4,5 are verified directly. -/

namespace OMA.R_oeis_a374264_R2
open OMA.S_oeis_a374264

/-- Prime lengths admit a terminating factor equal to the length, detectable by the bit count. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n.Prime → ∃ p : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    (n ∣ (Nat.digits 2 p).sum ∨ ∃ l : ℕ, l.Prime ∧ n < l ∧
       l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1))

/-- At composite lengths every terminating prime divisor is strictly larger than the length. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ¬ n.Prime → ∃ p l : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    l.Prime ∧ n < l ∧ l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1)

private theorem mono_val (p : ℕ) {b c : ℕ} (h : b ≤ c) :
    baseVal p b ≤ baseVal p c := Nat.ofDigits_monotone _ h

private theorem input_le_val (p b : ℕ) (h : 2 ≤ b) : p ≤ baseVal p b := by
  simpa only [baseVal,Nat.ofDigits_digits] using mono_val p h

private theorem base_le_val {p b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) : b ≤ baseVal p b := by
  have ht := Nat.ofDigits_monotone (Nat.digits 2 (p/2)) hb
  rw [Nat.ofDigits_digits] at ht
  change b ≤ Nat.ofDigits b (Nat.digits 2 p)
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < p), Nat.ofDigits_cons]
  have pos : 1 ≤ Nat.ofDigits b (Nat.digits 2 (p/2)) := by omega
  nlinarith [Nat.zero_le (p%2)]

private theorem weight_divides {p l : ℕ} (hl : 1 < l) :
    l ∣ baseVal p (l+1) ↔ l ∣ (Nat.digits 2 p).sum := by
  simp only [baseVal,Nat.dvd_iff_mod_eq_zero]
  rw [Nat.ofDigits_mod]
  have he : (l+1)%l=1 := by simp [Nat.mod_eq_of_lt hl]
  rw [he,Nat.ofDigits_one]

private theorem zero_bits (ds : List ℕ) (hz : ds.sum = 0) : Nat.ofDigits 2 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    simp only [List.sum_cons] at hz
    rw [Nat.ofDigits_cons,ih (by omega),show a=0 by omega]

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ≤ (Nat.digits 2 p).sum ∧ (Nat.digits 2 p).sum < p := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have ho : p % 2 = 1 := by omega
  have hhalf : 0 < p/2 := by have := hp.two_le; omega
  have upper := Nat.digit_sum_le 2 (p/2)
  have lower : (Nat.digits 2 (p/2)).sum ≠ 0 := by
    intro hz
    have hh := zero_bits _ hz
    rw [Nat.ofDigits_digits] at hh
    omega
  rw [Nat.digits_def' (by decide : 1<2) hp.pos,List.sum_cons,ho]
  omega

/-- The bit-weight restriction applies to every admissible binary prime word. -/
theorem weight_barrier {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (run : ∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) :
    n ≤ (Nat.digits 2 p).sum.minFac ∧ n < p ∧
      (¬ (Nat.digits 2 p).sum.Prime → n^2 ≤ (Nat.digits 2 p).sum) := by
  let w := (Nat.digits 2 p).sum
  obtain ⟨lo,hi⟩ := weight_bounds hp hp2
  change 2 ≤ w at lo
  change w < p at hi
  have pr := Nat.minFac_prime (by omega : w ≠ 1)
  have hd := (weight_divides (p:=p) pr.one_lt).2 (Nat.minFac_dvd w)
  have hbound : n ≤ w.minFac := by
    by_contra! h
    have hit := run (w.minFac+1) (by have := pr.two_le; omega) (by omega)
    have eql := ((Nat.dvd_prime hit).mp hd).resolve_left pr.ne_one
    have big := base_le_val hp.two_le (by have := pr.two_le; omega : 2 ≤ w.minFac+1)
    omega
  have hw := Nat.minFac_le (by omega : 0<w)
  refine ⟨hbound,by omega,?_⟩
  intro hc
  have sq := Nat.minFac_sq_le_self (by omega : 0<w) hc
  exact (Nat.pow_le_pow_left hbound 2).trans sq

/-- Every prime dividing the next value after a run must be at least n. -/
theorem terminal_factor {p n l : ℕ} (hn : 2 ≤ n) (hp : n < p) (hl : l.Prime)
    (run : ∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime)
    (dvd : l ∣ baseVal p (n+1)) : n ≤ l := by
  by_contra! hlt
  let b := 2+((n-1)%l)
  have lpos := hl.pos
  have b2 : 2 ≤ b := by dsimp [b]; omega
  have bn : b ≤ n := by dsimp [b]; have := Nat.mod_lt (n-1) lpos; omega
  have eq : b ≡ n+1 [MOD l] := by
    simpa only [b,show 2+(n-1)=n+1 by omega] using (Nat.mod_modEq (n-1) l).add_left 2
  have ve : baseVal p b % l = baseVal p (n+1) % l := by
    unfold baseVal
    rw [Nat.ofDigits_mod b, Nat.ofDigits_mod (n+1)]
    rw [show b%l=(n+1)%l from eq]
  have hd : l ∣ baseVal p b := Nat.dvd_of_mod_eq_zero (ve.trans (Nat.mod_eq_zero_of_dvd dvd))
  have ee := ((Nat.dvd_prime (run b b2 bn)).mp hd).resolve_left hl.ne_one
  have size := input_le_val p b b2
  omega

private theorem realize {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (run : ∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime)
    (stop : ¬ (baseVal p (n+1)).Prime) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  unfold A374167
  rw [Nat.add_sub_cancel, Nat.nth_count hp]
  let S : Set ℕ := {b | 2 ≤ b ∧ ¬ (baseVal p b).Prime}
  have inside : n+1 ∈ S := ⟨by omega,stop⟩
  have eq : sInf S = n+1 := by
    apply le_antisymm (Nat.sInf_le inside) (le_csInf ⟨_,inside⟩ ?_)
    rintro b ⟨hb,hf⟩
    by_contra! hh
    exact hf (run b hb (by omega))
  change sInf S - 1 = n
  omega

private theorem small {n : ℕ} (hn : 2 ≤ n) (hi : n ≤ 5) :
    ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  interval_cases n
  · apply realize (p:=3) (by decide) (by norm_num)
    · intro b h1 h2
      interval_cases b
      · rw [show baseVal 3 2 = 3 by decide +kernel]; norm_num
    · rw [show baseVal 3 (2+1) = 4 by decide +kernel]; norm_num
  · apply realize (p:=2) (by decide) (by norm_num)
    · intro b h1 h2
      interval_cases b
      · rw [show baseVal 2 2 = 2 by decide +kernel]; norm_num
      · rw [show baseVal 2 3 = 3 by decide +kernel]; norm_num
    · rw [show baseVal 2 (3+1) = 4 by decide +kernel]; norm_num
  · apply realize (p:=47) (by decide) (by norm_num)
    · intro b h1 h2
      interval_cases b
      · rw [show baseVal 47 2 = 47 by decide +kernel]; norm_num
      · rw [show baseVal 47 3 = 283 by decide +kernel]; norm_num
      · rw [show baseVal 47 4 = 1109 by decide +kernel]; norm_num
    · rw [show baseVal 47 (4+1) = 3281 by decide +kernel]; norm_num
  · apply realize (p:=151) (by decide) (by norm_num)
    · intro b h1 h2
      interval_cases b
      · rw [show baseVal 151 2 = 151 by decide +kernel]; norm_num
      · rw [show baseVal 151 3 = 2281 by decide +kernel]; norm_num
      · rw [show baseVal 151 4 = 16661 by decide +kernel]; norm_num
      · rw [show baseVal 151 5 = 78781 by decide +kernel]; norm_num
    · rw [show baseVal 151 (5+1) = 281275 by decide +kernel]; norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374264.main := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 5
  · exact small hn hs
  by_cases prime : n.Prime
  · obtain ⟨p,hp,hpn,run,stop⟩ := h1 n (by omega) prime
    apply realize hn hp run
    intro bad
    rcases stop with hw | ⟨l,hl,_,lt,hd⟩
    · have hdiv := (weight_divides (p:=p) prime.one_lt).2 hw
      have eq := ((Nat.dvd_prime bad).mp hdiv).resolve_left prime.ne_one
      have size := input_le_val p (n+1) (by omega)
      omega
    · have eq := ((Nat.dvd_prime bad).mp hd).resolve_left hl.ne_one
      omega
  · obtain ⟨p,l,hp,_,run,hl,_,lt,hd⟩ := h2 n (by omega) prime
    apply realize hn hp run
    intro bad
    have eq := ((Nat.dvd_prime bad).mp hd).resolve_left hl.ne_one
    omega
end OMA.R_oeis_a374264_R2
