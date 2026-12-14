import OMAStatements.S_oeis_a265756
import Mathlib

/-!
A decimal block containing all ten digits provides enough candidates to bound the
greedy sequence linearly. This bound and injectivity imply that the sequence
escapes the multiples of a sufficiently large power of three infinitely often.

For any target, we construct arbitrarily large predecessors divisible by a high
power of three. Lifting the exponent shows that, from a term of low 3-adic
valuation, the quotient by such a predecessor contains the block.
The greedy rule first forces a predecessor to appear and then forces the target.
-/

namespace OMA.P_oeis_a265756
open OMA.S_oeis_a265756

private abbrev block : ℕ := 1234056789
private abbrev base : ℕ := 10 ^ 10
private abbrev growth : ℕ := 20 * (block + 1)

private lemma digit_at_fraction (a b k h : ℕ) (hh : h ≤ k) :
    quotientDigit a b ((h : ℤ) - k) = ((a * 10 ^ k / b) / 10 ^ h) % 10 := by
  rw [Nat.div_div_eq_div_mul, ← pow_sub_mul_pow 10 hh,
    ← mul_assoc,
    Nat.mul_div_mul_right _ _ (pow_pos (by decide : 0 < 10) _)]
  by_cases he : h = k
  · subst h
    simp [quotientDigit]
  · have hn : ¬ 0 ≤ (h : ℤ) - k := by omega
    have heq : (-((h : ℤ) - k)).toNat = k - h := by omega
    rw [quotientDigit, if_neg hn, heq]

private lemma digit_at_integer (a b k h : ℕ) :
    quotientDigit a b (↑(k + h)) = ((a / (b * 10 ^ k)) / 10 ^ h) % 10 := by
  rw [quotientDigit, if_pos (by positivity), Int.toNat_natCast, Nat.div_div_eq_div_mul,
    pow_add, mul_assoc]

private lemma all_digits_of_block {a b : ℕ} {position : ℕ → ℤ}
    (hmono : Monotone position) {q : ℕ} (hq : q % base = block)
    (hdigit : ∀ h < 10, quotientDigit a b (position h) = (q / 10 ^ h) % 10) :
    ∀ d < 10, HasDigit a b d := by
  have hdigit' (h : ℕ) (hh : h < 10) :
      quotientDigit a b (position h) = (block / 10 ^ h) % 10 := by
    rw [hdigit h hh, ← hq]
    have h10 : (10 ^ h * 10 : ℕ) ∣ base := by
      rw [← pow_succ]
      exact pow_dvd_pow _ (by omega)
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ h10]
  intro d hd
  have hfind : ∀ digit : Fin 10, ∃ pos : Fin 10, (block / 10 ^ pos.val) % 10 = digit.val := by
    decide
  obtain ⟨h, he⟩ := hfind ⟨d, hd⟩
  exact ⟨position h, (hdigit' h h.isLt).trans he,
    ⟨position 0, hmono (Nat.zero_le _), by rw [hdigit' 0 (by decide)]; decide⟩,
    ⟨position 9, hmono (by omega), by rw [hdigit' 9 (by decide)]; decide⟩⟩

private lemma all_digits_fraction {a b k : ℕ} (hk : 9 ≤ k)
    (hq : a * 10 ^ k / b % base = block) : ∀ d < 10, HasDigit a b d := by
  apply all_digits_of_block (position := fun h => (h : ℤ) - k) (by
    intro x y h
    dsimp
    omega) hq
  intro h hh
  exact digit_at_fraction a b k h (by omega)

private lemma all_digits_integer {a b k : ℕ}
    (hq : a / (b * 10 ^ k) % base = block) : ∀ d < 10, HasDigit a b d := by
  exact all_digits_of_block (position := fun h => ↑(k + h)) (by
    intro x y h
    dsimp
    omega) hq (fun h _ => digit_at_integer a b k h)

private lemma scale_ten {u : ℕ} (hu : 0 < u) (target : ℕ) :
    ∃ k : ℕ, target ≤ u * 10 ^ k ∧ (k = 0 ∨ u * 10 ^ k < 10 * target) := by
  have hex : ∃ k : ℕ, target ≤ u * 10 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt target (by decide : 1 < (10 : ℕ))
    exact ⟨k, hk.le.trans (Nat.le_mul_of_pos_left _ hu)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize hf : Nat.find hex = k
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hlt : u * 10 ^ k < target := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
      rw [pow_succ, ← mul_assoc]
      omega

private lemma digit_lt {m d : ℕ} (hd : d ∈ Nat.digits 10 m) : d < 10 :=
  Nat.digits_lt_base (by decide) hd

private lemma all_digits_make_choice {a : ℕ → ℕ} {i b : ℕ}
    (hb : 0 < b) (hf : ∀ j ≤ i, b ≠ a j)
    (hd : ∀ d < 10, HasDigit (a i) b d) :
    b ∈ nextChoices a i := by
  refine ⟨hb, hf, ?_⟩
  intro d h
  rcases List.mem_append.mp h with h | h <;> exact hd _ (digit_lt h)

private lemma bounded_choice (a : ℕ → ℕ) (i : ℕ) (ha : 0 < a i)
    (hb : a i ≤ growth * (i + 1)) :
    ∃ b ∈ nextChoices a i, b ≤ growth * (i + 2) := by
  let target := block * (block + 1) * (i + 2)
  obtain ⟨k, hlow, hhigh⟩ := scale_ten (u := a i * 10 ^ 9) (by positivity) target
  let x := a i * 10 ^ 9 * 10 ^ k
  let lo := x / (block + 1) + 1
  have hx : target ≤ x := hlow
  have hxlt : x < lo * (block + 1) := by
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  have hxle : block * (lo + i + 1) ≤ x := by
    have h := Nat.div_mul_le_self x (block + 1)
    change block * (block + 1) * (i + 2) ≤ x at hx
    simp only [lo]
    norm_num [block] at h hx ⊢
    omega
  let f (j : Fin (i + 2)) := lo + j.val
  have hinj : Function.Injective f := by
    intro j j' h
    apply Fin.ext
    exact Nat.add_left_cancel h
  have hsome : ∃ j : Fin (i + 2), ∀ t ≤ i, f j ≠ a t := by
    let used := (Finset.range (i + 1)).image a
    by_contra! h
    have hsub : Finset.univ.image f ⊆ used := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨t, ht, he⟩ := h j
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), he.symm⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.range (i + 1)) (f := a))
    simp [Finset.card_image_of_injective _ hinj] at hc
  obtain ⟨j, hj⟩ := hsome
  let b := f j
  have hbpos : 0 < b := by
    change 0 < lo + j.val
    exact (Nat.succ_pos _).trans_le (Nat.le_add_right _ _)
  have hdiv : x / b = block := by
    have h1 : b * block ≤ x := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by dsimp [b, f]; have := j.isLt; omega)).trans hxle
    have h2 : x < b * (block + 1) := hxlt.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have l := (Nat.le_div_iff_mul_le hbpos).mpr (by simpa [mul_comm] using h1)
    have u := (Nat.div_lt_iff_lt_mul hbpos).mpr (by simpa [mul_comm] using h2)
    omega
  have hd : ∀ d < 10, HasDigit (a i) b d := by
    apply all_digits_fraction (k := 9 + k) (by omega)
    rw [pow_add, ← mul_assoc]
    change x / b % base = block
    rw [hdiv]
    decide
  refine ⟨b, all_digits_make_choice hbpos hj hd, ?_⟩
  have hl := (Nat.le_div_iff_mul_le hbpos).mp hdiv.ge
  rcases hhigh with hk | h
  · have hl' : block * b ≤ a i * 10 ^ 9 := by simpa [x, hk] using hl
    norm_num [block] at hl'
    have hstep : b ≤ a i := by omega
    exact hstep.trans (hb.trans (Nat.mul_le_mul_left _ (by omega)))
  · change x < 10 * (block * (block + 1) * (i + 2)) at h
    norm_num [block, growth] at h hl ⊢
    omega

private noncomputable def greedy : ℕ → ℕ
  | 0 => 1
  | i + 1 => sInf (nextChoices (fun j => if _h : j < i + 1 then greedy j else 0) i)
termination_by i => i

private lemma greedy_zero : greedy 0 = 1 := by rw [greedy]

private lemma greedy_succ (i : ℕ) : greedy (i + 1) = sInf (nextChoices greedy i) := by
  conv_lhs => rw [greedy]
  congr 1
  ext b
  simp only [nextChoices, Set.mem_ofPred_eq, dif_pos (Nat.lt_succ_self i)]
  constructor <;> rintro ⟨hp, hf, hd⟩ <;>
    exact ⟨hp, fun j hj => by
      simpa only [dif_pos (Nat.lt_succ_of_le hj)] using hf j hj, hd⟩

private lemma least_choice (i : ℕ) (h : (nextChoices greedy i).Nonempty) :
    IsLeast (nextChoices greedy i) (greedy (i + 1)) := by
  rw [greedy_succ]
  exact ⟨Nat.sInf_mem h, fun _ hb => Nat.sInf_le hb⟩

private lemma greedy_bound (i : ℕ) : 0 < greedy i ∧ greedy i ≤ growth * (i + 1) := by
  induction i with
  | zero => rw [greedy_zero]; decide
  | succ i ih =>
      obtain ⟨b, hb, hb'⟩ := bounded_choice greedy i ih.1 ih.2
      have h := least_choice i ⟨b, hb⟩
      exact ⟨h.1.1, (h.2 hb).trans hb'⟩

private lemma greedy_least (i : ℕ) : IsLeast (nextChoices greedy i) (greedy (i + 1)) := by
  obtain ⟨b, hb, _⟩ := bounded_choice greedy i (greedy_bound i).1 (greedy_bound i).2
  exact least_choice i ⟨b, hb⟩

private lemma greedy_inj : Function.Injective greedy := by
  have h (i j : ℕ) (hj : i < j) : greedy j ≠ greedy i := by
    cases j with
    | zero => omega
    | succ j => exact (greedy_least j).1.2.1 i (by omega)
  intro i j hij
  rcases lt_trichotomy i j with hj | rfl | hj
  · exact (h i j hj hij.symm).elim
  · rfl
  · exact (h j i hj hij).elim

private lemma greedy_escapes (m : ℕ) : ∃ N : ℕ, ∀ i > N, m < greedy i := by
  have hfin : (greedy ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage greedy_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨N, fun i hi => lt_of_not_ge fun h => (not_le_of_gt hi) (hN h)⟩

private lemma greedy_nonmultiples {M : ℕ} (hM : 2 * growth < M) (N : ℕ) :
    ∃ i ≥ N, ¬ M ∣ greedy i := by
  by_contra! h
  have hquot (j : Fin (N + 2)) : greedy (N + j.val) / M < N + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hh := greedy_bound (N + j.val)
    calc
      greedy (N + j.val) ≤ growth * (N + j.val + 1) := hh.2
      _ ≤ growth * (2 * (N + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (N + 1) * (2 * growth) := by ring
      _ < (N + 1) * M := Nat.mul_lt_mul_of_pos_left hM (by omega)
  let f (j : Fin (N + 2)) : Fin (N + 1) := ⟨greedy (N + j.val) / M, hquot j⟩
  have hf : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val he
    change greedy (N + i.val) / M = greedy (N + j.val) / M at hv
    have hden (t : ℕ) := Nat.div_mul_cancel (h (N + t) (Nat.le_add_right _ _))
    apply Fin.ext
    have he' := greedy_inj (show greedy (N + i.val) = greedy (N + j.val) by
      rw [← hden i.val, ← hden j.val, hv])
    omega
  simpa using Fintype.card_le_of_injective f hf

private abbrev cofactorBound : ℕ := 1000 * (block + 1)

private lemma select_cofactor {m u : ℕ} (hm : 0 < m) (hu : m ≤ u) :
    ∃ t, 0 < t ∧ t ≤ cofactorBound ∧ t % 30 = 1 ∧
      ∀ d < 10, HasDigit (u * t) m d := by
  obtain ⟨k, hk, hb⟩ := scale_ten hm (100 * u)
  let scale := m * 10 ^ k
  have hscale : 100 * u ≤ scale := hk
  have hupos : 0 < u := hm.trans_le hu
  have hspos : 0 < scale := by dsimp [scale]; positivity
  have hslt : scale < 1000 * u := by
    rcases hb with rfl | h
    · simp only [pow_zero, mul_one] at hk ⊢
      omega
    · dsimp [scale]
      calc
        m * 10 ^ k < 10 * (100 * u) := h
        _ = 1000 * u := by ring
  let q := block * scale / (30 * u)
  let t := 30 * (q + 1) + 1
  have hqu : q * (30 * u) ≤ block * scale := Nat.div_mul_le_self _ _
  have hql : block * scale < (q + 1) * (30 * u) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hL : block * scale ≤ u * t := by dsimp [t]; nlinarith
  have hU : u * t < (block + 1) * scale := by dsimp [t]; nlinarith
  have ht : t ≤ cofactorBound := by
    apply Nat.le_of_not_gt
    intro ht
    have h1 := Nat.mul_lt_mul_of_pos_left ht hupos
    have h2 := Nat.mul_lt_mul_of_pos_left hslt (show 0 < block + 1 by decide)
    dsimp [cofactorBound] at h1
    nlinarith
  refine ⟨t, by dsimp [t]; omega, ht, by dsimp [t]; omega, ?_⟩
  apply all_digits_integer (k := k)
  change u * t / scale % base = block
  have hdiv : u * t / scale = block := by
    have h1 := (Nat.le_div_iff_mul_le hspos).mpr hL
    have h2 := (Nat.div_lt_iff_lt_mul hspos).mpr hU
    omega
  rw [hdiv]
  decide

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The powers visit every residue in the indicated congruence class. -/
private lemma orbit_slots {a U t L : ℕ}
    (ha : a ≠ 0) (hU : 1 < U) (h3 : 3 ∣ U - 1) (hn3 : ¬ 3 ∣ U)
    (ht : 0 < t) (ht3 : (3 : ℕ).Coprime t) (htU : t ∣ U - 1)
    (hL : padicValNat 3 a + padicValNat 3 (U - 1) ≤ L) :
    let v := padicValNat 3 a + padicValNat 3 (U - 1)
    let stride := 3 ^ v * t
    let slots := 3 ^ (L - v)
    ∀ q < slots, ∃ i : ℕ, (a * U ^ i) % (3 ^ L * t) = stride * q + a % stride := by
  let v := padicValNat 3 a + padicValNat 3 (U - 1)
  let stride := 3 ^ v * t
  let slots := 3 ^ (L - v)
  let modulus := 3 ^ L * t
  have hstride : 0 < stride := by dsimp [stride]; positivity
  have hmod : 0 < modulus := by dsimp [modulus]; positivity
  have hfactor : modulus = stride * slots := by
    dsimp [modulus, stride, slots]
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hL]
  have hsub : U - 1 ≠ 0 := by omega
  have hd3 : 3 ^ v ∣ a * (U - 1) := by
    rw [padicValNat_dvd_iff_le (mul_ne_zero ha hsub), padicValNat.mul ha hsub]
  have hd : stride ∣ a * (U - 1) :=
    (ht3.pow_left _).mul_dvd_of_dvd_of_dvd hd3 (dvd_mul_of_dvd_right htU _)
  have hstep : a * U ≡ a [MOD stride] := by
    apply Nat.ModEq.symm
    apply Nat.modEq_of_dvd' (Nat.le_mul_of_pos_right _ (by omega))
    simpa only [Nat.mul_sub_left_distrib, mul_one] using hd
  let rem (i : ℕ) := (a * U ^ i) % modulus
  have hrem (i : ℕ) : rem i % stride = a % stride := by
    have hi : a * U ^ i ≡ a [MOD stride] := by
      induction i with
      | zero => simp only [pow_zero, mul_one]; rfl
      | succ i ih =>
        rw [pow_succ, ← mul_assoc]
        exact (ih.mul_right _).trans hstep
    exact (Nat.ModEq.of_dvd (show stride ∣ modulus from ⟨slots, hfactor⟩)
      (Nat.mod_modEq _ _)).trans hi
  have hquot (i : ℕ) : rem i / stride < slots := by
    rw [Nat.div_lt_iff_lt_mul hstride, mul_comm, ← hfactor]
    exact Nat.mod_lt _ hmod
  let f (i : Fin slots) : Fin slots := ⟨rem i.val / stride, hquot i.val⟩
  have hprevent (i j : Fin slots) (hij : i.val < j.val) (he : f i = f j) : False := by
    have hfe : rem i.val / stride = rem j.val / stride := congrArg Fin.val he
    have hre : rem i.val = rem j.val := by
      rw [← Nat.div_add_mod (rem i.val) stride, ← Nat.div_add_mod (rem j.val) stride,
        hrem, hrem, hfe]
    have hcon : a * U ^ i.val ≡ a * U ^ j.val [MOD 3 ^ L] :=
      Nat.ModEq.of_dvd (dvd_mul_right _ _) hre
    have hcop : (3 ^ L : ℕ).Coprime (U ^ i.val) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hn3).pow_left _).pow_right _
    have hrewrite : a * U ^ j.val = (a * U ^ (j.val - i.val)) * U ^ i.val := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    rw [hrewrite] at hcon
    have hcon' : a ≡ a * U ^ (j.val - i.val) [MOD 3 ^ L] :=
      Nat.ModEq.cancel_right_of_coprime hcop hcon
    have hz : j.val - i.val ≠ 0 := by omega
    have hpow : 1 < U ^ (j.val - i.val) := one_lt_pow₀ hU hz
    have hsub' : U ^ (j.val - i.val) - 1 ≠ 0 := by omega
    have hd' : 3 ^ L ∣ a * (U ^ (j.val - i.val) - 1) := by
      simpa only [Nat.mul_sub_left_distrib, mul_one] using hcon'.dvd'
    have hv := (padicValNat_dvd_iff_le (mul_ne_zero ha hsub')).mp hd'
    have hlift : padicValNat 3 (U ^ (j.val - i.val) - 1) =
        padicValNat 3 (U - 1) + padicValNat 3 (j.val - i.val) := by
      simpa only [one_pow] using padicValNat.pow_sub_pow (p := 3) (y := 1)
        (by decide : Odd 3) hU h3 hn3 hz
    rw [padicValNat.mul ha hsub', hlift] at hv
    have hdvd : slots ∣ j.val - i.val := (padicValNat_dvd_iff_le hz).mpr (by
      change L - v ≤ padicValNat 3 (j.val - i.val)
      dsimp [v]
      omega)
    have hle := Nat.le_of_dvd (by omega : 0 < j.val - i.val) hdvd
    have hj := j.isLt
    omega
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (hprevent i j hlt hij).elim
    · exact Fin.ext he
    · exact (hprevent j i hgt hij.symm).elim
  change ∀ q < slots, ∃ i : ℕ, (a * U ^ i) % modulus = stride * q + a % stride
  intro q hq
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨q, hq⟩
  have hq' : rem i.val / stride = q := congrArg Fin.val hi
  exact ⟨i.val, by
    change rem i.val = _
    rw [← Nat.div_add_mod (rem i.val) stride, hq', hrem, mul_comm]⟩

/-- A sufficiently fine arithmetic progression meets the decimal block interval. -/
private lemma find_block_on_grid {M S r : ℕ} (hM : 0 < M) (hr : r < M)
    (hS : 2 * base ≤ S) :
    ∃ q < S, ((M * q + r) * base) / (M * S) = block := by
  let q := block * S / base + 1
  have hqlo : block * S < q * base := by
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  have hqhi : q * base ≤ block * S + base := by
    simpa [q, Nat.add_mul] using Nat.add_le_add_right (Nat.div_mul_le_self (block * S) base) base
  have hMblock := Nat.mul_lt_mul_of_pos_left hqlo hM
  have hMhi := Nat.mul_le_mul_left M hqhi
  have hrbase := Nat.mul_lt_mul_of_pos_right hr (show 0 < base by decide)
  have hquant := Nat.mul_le_mul_left M hS
  have hlo : block * (M * S) ≤ (M * q + r) * base := by
    norm_num [block, base] at hMblock ⊢
    nlinarith
  have hhi : (M * q + r) * base < (block + 1) * (M * S) := by
    norm_num [block, base] at hMhi hrbase hquant ⊢
    nlinarith
  have hqS : q < S := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left (M * base) h
    have h2 := Nat.mul_le_mul_left (M * S) (show block + 1 ≤ base by decide)
    norm_num [base, block] at h1 h2 hhi
    nlinarith
  have hMS : 0 < M * S := Nat.mul_pos hM (by
    exact (show 0 < 2 * base by decide).trans_le hS)
  have h1 := (Nat.le_div_iff_mul_le hMS).mpr hlo
  have h2 := (Nat.div_lt_iff_lt_mul hMS).mpr hhi
  exact ⟨q, hqS, by omega⟩

private lemma final_block_mod (x n : ℕ) (hn : 0 < n) :
    (x * base / n) % base = (x % n * base / n) % base := by
  nth_rw 1 [← Nat.mod_add_div x n]
  rw [Nat.add_mul, show n * (x / n) * base = n * (base * (x / n)) by ring,
    Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left]

private lemma all_digits_from_orbit {a t L : ℕ}
    (ha : a ≠ 0) (ht : 0 < t) (hc : t % 30 = 1)
    (hsize : padicValNat 3 a + padicValNat 3 (10 ^ t.totient - 1) + 22 ≤ L) :
    ∀ d < 10, HasDigit a (3 ^ L * t) d := by
  let U := (10 : ℕ) ^ t.totient
  let v := padicValNat 3 a + padicValNat 3 (U - 1)
  let stride := 3 ^ v * t
  let slots := 3 ^ (L - v)
  have hsize' : v + 22 ≤ L := hsize
  have hL : v ≤ L := by omega
  have ht30 : t ≡ 1 [MOD 30] := by simpa [Nat.ModEq] using hc
  have ht3 : (3 : ℕ).Coprime t := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    have h := ht30.of_dvd (show 3 ∣ 30 by decide)
    have h' : t % 3 = 1 := by simpa [Nat.ModEq] using h
    omega)
  have ht10 : (10 : ℕ).Coprime t := by
    have h := ht30.of_dvd (show 10 ∣ 30 by decide)
    have h' : t % 10 = 1 := by simpa [Nat.ModEq] using h
    rw [Nat.Coprime, Nat.gcd_rec, h']
    decide
  have hU : 1 < U := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr ht).ne'
  have hU3 : U ≡ 1 [MOD 3] := by
    simpa [U] using (show 10 ≡ 1 [MOD 3] by decide).pow t.totient
  have hn3 : ¬3 ∣ U := by
    have h' : U % 3 = 1 := by simpa [Nat.ModEq] using hU3
    omega
  have htdvd : t ∣ U - 1 := (Nat.ModEq.pow_totient ht10).symm.dvd'
  have hslots : 2 * base ≤ slots := (show 2 * base ≤ 3 ^ 22 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 22 ≤ L - v))
  have hstride : 0 < stride := by dsimp [stride]; positivity
  have hfactor : 3 ^ L * t = stride * slots := by
    dsimp [stride, slots]
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hL]
  obtain ⟨q, hq, hword⟩ := find_block_on_grid hstride (Nat.mod_lt a hstride) hslots
  obtain ⟨i, hi⟩ := orbit_slots ha hU hU3.symm.dvd' hn3 ht ht3 htdvd hL q hq
  apply all_digits_fraction (k := t.totient * i + 10) (by omega)
  rw [pow_add, pow_mul, ← mul_assoc]
  change (a * U ^ i * base / (3 ^ L * t)) % base = block
  rw [final_block_mod _ _ (by positivity)]
  change ((a * U ^ i) % (3 ^ L * t) * base / (3 ^ L * t)) % base = block
  rw [hi]
  change ((stride * q + a % stride) * base / (3 ^ L * t)) % base = block
  rw [hfactor, hword]
  decide

/-- Bounded cofactors let us choose the power of three before adjusting the decimal prefix. -/
private lemma arbitrarily_large_predecessor (m k B : ℕ) (hm : 0 < m) :
    ∃ c > B, (∀ d < 10, HasDigit c m d) ∧
      ∀ a > 0, ¬3 ^ k ∣ a → ∀ d < 10, HasDigit a c d := by
  let v (t : ℕ) := padicValNat 3 (10 ^ t.totient - 1)
  let V := (Finset.Icc 1 cofactorBound).sup v
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max m B) (by decide : 1 < (3 : ℕ))
  let L := J + k + V + 22
  have hlarge : max m B < (3 : ℕ) ^ L :=
    hJ.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega))
  obtain ⟨t, ht, htB, htc, htm⟩ :=
    select_cofactor hm ((le_max_left _ _).trans hlarge.le)
  have hv : v t ≤ V := Finset.le_sup (f := v) (Finset.mem_Icc.mpr ⟨ht, htB⟩)
  have hcB : B < 3 ^ L * t :=
    ((le_max_right _ _).trans_lt hlarge).trans_le (Nat.le_mul_of_pos_right _ ht)
  refine ⟨3 ^ L * t, hcB, htm, ?_⟩
  intro a ha hna
  have hva : padicValNat 3 a < k :=
    lt_of_not_ge (fun h => hna ((padicValNat_dvd_iff_le ha.ne').mpr h))
  apply all_digits_from_orbit ha.ne' ht htc
  change padicValNat 3 a + v t + 22 ≤ L
  dsimp only [L]
  omega

private lemma greedy_surjects (m : ℕ) (hm : 0 < m) : ∃ i, greedy i = m := by
  by_contra! hmiss
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * growth) (by decide : 1 < (3 : ℕ))
  obtain ⟨N, hN⟩ := greedy_escapes m
  obtain ⟨c, hc, hcm, hca⟩ := arbitrarily_large_predecessor m k (growth * (N + 1)) hm
  have hcpos : 0 < c := Nat.zero_le _ |>.trans_lt hc
  have hoccurs : ∃ j, greedy j = c := by
    by_contra! hmissing
    obtain ⟨I, hI⟩ := greedy_escapes c
    obtain ⟨i, hi, hd⟩ := greedy_nonmultiples hk I
    have hchoice : c ∈ nextChoices greedy i :=
      all_digits_make_choice hcpos (fun j _ => (hmissing j).symm)
        (hca (greedy i) (greedy_bound i).1 hd)
    exact (not_le_of_gt (hI (i + 1) (by omega))) ((greedy_least i).2 hchoice)
  obtain ⟨j, hj⟩ := hoccurs
  have hlate : N < j := by
    by_contra! h
    exact (not_le_of_gt hc) (hj ▸ (greedy_bound j).2.trans
      (Nat.mul_le_mul_left _ (by omega)))
  have hchoice : m ∈ nextChoices greedy j :=
    all_digits_make_choice hm (fun i _ => (hmiss i).symm) (by rw [hj]; exact hcm)
  exact (not_le_of_gt (hN (j + 1) (by omega))) ((greedy_least j).2 hchoice)

end OMA.P_oeis_a265756

open OMA.P_oeis_a265756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265756.main := by
  exact ⟨greedy, greedy_zero, greedy_least, greedy_surjects⟩
