import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
-- Credit: @ruben-deev
-- Candidate factors from FactorDB. Lucas certificate verifier adapted from PR 77537.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)


private theorem prime_254827 : Nat.Prime 254827 := by
  apply prime_of_cert _ 3 [2, 3, 3, 3, 3, 11, 11, 13] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_3119 : Nat.Prime 3119 := by
  apply prime_of_cert _ 7 [2, 1559] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num1
  · norm_num1

private theorem prime_24953 : Nat.Prime 24953 := by
  apply prime_of_cert _ 3 [2, 2, 2, 3119] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_3119

private theorem prime_5725366039 : Nat.Prime 5725366039 := by
  apply prime_of_cert _ 6 [2, 3, 3, 3, 7, 607, 24953] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_24953

private theorem prime_108446386876384130907659 : Nat.Prime 108446386876384130907659 := by
  apply prime_of_cert _ 2 [2, 13, 1409, 2029, 254827, 5725366039] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_254827
  · exact prime_5725366039

private theorem prime_222098200322834700098885633 : Nat.Prime 222098200322834700098885633 := by
  apply prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 108446386876384130907659] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_108446386876384130907659

private theorem prime_9349 : Nat.Prime 9349 := by
  apply prime_of_cert _ 2 [2, 2, 3, 19, 41] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_20431 : Nat.Prime 20431 := by
  apply prime_of_cert _ 3 [2, 3, 3, 5, 227] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_1910094191 : Nat.Prime 1910094191 := by
  apply prime_of_cert _ 11 [2, 5, 9349, 20431] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime_9349
  · exact prime_20431

private theorem prime_126066216607 : Nat.Prime 126066216607 := by
  apply prime_of_cert _ 3 [2, 3, 11, 1910094191] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1910094191

private theorem prime_15884343292483 : Nat.Prime 15884343292483 := by
  apply prime_of_cert _ 2 [2, 3, 3, 7, 126066216607] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_126066216607

private theorem prime_125960554963956072449 : Nat.Prime 125960554963956072449 := by
  apply prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 15884343292483] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_15884343292483

private theorem prime_21737 : Nat.Prime 21737 := by
  apply prime_of_cert _ 6 [2, 2, 2, 11, 13, 19] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_3041 : Nat.Prime 3041 := by
  apply prime_of_cert _ 3 [2, 2, 2, 2, 2, 5, 19] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_49891 : Nat.Prime 49891 := by
  apply prime_of_cert _ 2 [2, 3, 5, 1663] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_3863 : Nat.Prime 3863 := by
  apply prime_of_cert _ 5 [2, 1931] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num1
  · norm_num1

private theorem prime_115891 : Nat.Prime 115891 := by
  apply prime_of_cert _ 3 [2, 3, 5, 3863] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_3863

private theorem prime_695347 : Nat.Prime 695347 := by
  apply prime_of_cert _ 2 [2, 3, 115891] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime_115891

private theorem prime_5274851268762851 : Nat.Prime 5274851268762851 := by
  apply prime_of_cert _ 2 [2, 5, 5, 3041, 49891, 695347] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_3041
  · exact prime_49891
  · exact prime_695347

private theorem prime_1738237141161127077554921 : Nat.Prime 1738237141161127077554921 := by
  apply prime_of_cert _ 3 [2, 2, 2, 5, 379, 21737, 5274851268762851] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_21737
  · exact prime_5274851268762851

private theorem prime_20858845693933524930659053 : Nat.Prime 20858845693933524930659053 := by
  apply prime_of_cert _ 2 [2, 2, 3, 1738237141161127077554921] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1738237141161127077554921

private theorem prime_1367005311397627489855671697409 : Nat.Prime 1367005311397627489855671697409 := by
  apply prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 20858845693933524930659053] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_20858845693933524930659053

private theorem exclude_layer {e d p : ℕ} (hr : p.Prime) (hp : p ≠ 2) (h3 : p % 3 = 2)
    (hw : p ∣ 5^d+1) (hd : 0 < d)
    (allowed : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^e → p%3=1) :
    e % (2*d) ≠ d := by
  intro he
  have h := Nat.div_add_mod e (2*d)
  rw [he] at h
  have eqn : e = d*(2*(e/(2*d))+1) := by calc
    e = 2*d*(e/(2*d))+d := h.symm
    _ = _ := by ring
  have ho : Odd (2*(e/(2*d))+1) := ⟨_, rfl⟩
  have hh := ho.nat_add_dvd_pow_add_pow (5^d) 1
  have hdiv : 5^d+1 ∣ 5^e+1 := by rw [eqn,pow_mul]; simpa using hh
  have := allowed p hr hp (by simpa [Nat.add_comm] using hw.trans hdiv)
  omega

private theorem twice_dvd {x m : ℕ} (h : m ∣ x) (hm : x % (2*m) ≠ m) :
    2*m ∣ x := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, by rw [ht]; ring⟩
  · exfalso
    apply hm
    have hpos : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      subst m
      simp at hm
    rw [ht, show m*(2*t+1) = m + (2*m)*t by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem prime_39714817 : Nat.Prime 39714817 := by
  apply prime_of_cert _ 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_786433 : Nat.Prime 786433 := by
  apply prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_14155777 : Nat.Prime 14155777 := by
  apply prime_of_cert _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_7340033 : Nat.Prime 7340033 := by
  apply prime_of_cert _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_152819 : Nat.Prime 152819 := by
  apply prime_of_cert _ 2 [2, 109, 701] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_305639 : Nat.Prime 305639 := by
  apply prime_of_cert _ 11 [2, 152819] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num1
  · exact prime_152819

private theorem prime_73353361 : Nat.Prime 73353361 := by
  apply prime_of_cert _ 17 [2, 2, 2, 2, 3, 5, 305639] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_305639

private theorem prime_1338698838251 : Nat.Prime 1338698838251 := by
  apply prime_of_cert _ 2 [2, 5, 5, 5, 73, 73353361] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_73353361

private theorem prime_34806169794527 : Nat.Prime 34806169794527 := by
  apply prime_of_cert _ 5 [2, 13, 1338698838251] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · exact prime_1338698838251

private theorem prime_729938285969318871041 : Nat.Prime 729938285969318871041 := by
  apply prime_of_cert _ 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 34806169794527] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_34806169794527

private theorem prime_32077 : Nat.Prime 32077 := by
  apply prime_of_cert _ 2 [2, 2, 3, 3, 3, 3, 3, 3, 11] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_4259 : Nat.Prime 4259 := by
  apply prime_of_cert _ 2 [2, 2129] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num1
  · norm_num1

private theorem prime_1639391317 : Nat.Prime 1639391317 := by
  apply prime_of_cert _ 2 [2, 2, 3, 32077, 4259] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_32077
  · exact prime_4259

private theorem prime_19988838858438475777 : Nat.Prime 19988838858438475777 := by
  apply prime_of_cert _ 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 19, 1639391317] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · exact prime_1639391317

private theorem prime_69431 : Nat.Prime 69431 := by
  apply prime_of_cert _ 13 [2, 5, 53, 131] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_138863 : Nat.Prime 138863 := by
  apply prime_of_cert _ 5 [2, 69431] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num1
  · exact prime_69431

private theorem prime_35747 : Nat.Prime 35747 := by
  apply prime_of_cert _ 2 [2, 61, 293] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1

private theorem prime_73009 : Nat.Prime 73009 := by
  apply prime_of_cert _ 7 [2, 2, 2, 2, 3, 3, 3, 13, 13] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1
  · norm_num1

theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1


private theorem force22 {n : ℕ} (hn : n ≠ 0)
    (prodEq : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p%3=1)
    (hbig : 65536 ∣ n.factorization 5) : 4194304 ∣ n.factorization 5 := by
  have unit {p : ℕ} (hm : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [← prodEq]
    exact Finset.dvd_prod_of_mem _ hm
  have simple {p : ℕ} (hpr : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hnot : ¬ p^2 ∣ n := fun h => h5 ((hs p).mp ⟨hpr,h2,h⟩)
    have hb := mt (hpr.pow_dvd_iff_le_factorization hn).mpr hnot
    omega
  have step {p : ℕ} (pr : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hd : p ∣ n) :
      1+p ∣ 2*n := by
    have h := unit (Nat.mem_primeFactors.mpr ⟨pr, hd, hn⟩)
    rwa [simple pr h2 h5 hd, pow_one] at h
  have strip {m : ℕ} (hc : m.Coprime 2) (h : m ∣ 2*n) : m ∣ n := hc.dvd_of_dvd_mul_left h
  have five := (hs 5).mpr rfl
  have hd5 : 5 ∣ n := (by decide : 5 ∣ 5^2).trans five.2.2
  have seed {p d : ℕ} (hodd : p.Coprime 2) (h : p ∣ 5^d+1)
      (hv : n.factorization 5 % (2*d) = d) : p ∣ n := by
    apply strip hodd
    have hpow := unit (Nat.mem_primeFactors.mpr ⟨five.1,hd5,hn⟩)
    exact (h.trans (layer hv)).trans (by simpa only [Nat.add_comm 1] using hpow)
  have residue16 : 39714817 ∣ 5^65536+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x16 : n.factorization 5 % 131072 ≠ 65536 := by
    intro h
    have h0 := seed (by decide : Nat.Coprime 39714817 2) residue16 h
    have h1 := step prime_39714817 (by decide) (by decide) h0
    have ha := strip (by decide : Nat.Coprime 11 2) ((by decide : 11 ∣ 1+39714817).trans h1)
    have hb := strip (by decide : Nat.Coprime 138863 2) ((by decide : 138863 ∣ 1+39714817).trans h1)
    have sub : ({11,138863} : Finset ℕ) ⊆ n.primeFactors := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide,ha,hn⟩
      · exact Nat.mem_primeFactors.mpr ⟨prime_138863,hb,hn⟩
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
    rw [prodEq] at hprod
    simp only [Finset.prod_insert (by decide : 11 ∉ ({138863} : Finset ℕ)), Finset.prod_singleton,
      simple (p:=11) (by decide) (by decide) (by decide) ha,
      simple prime_138863 (by decide) (by decide) hb, pow_one] at hprod
    have sq := strip (by decide : Nat.Coprime 9 2) ((by decide : 9 ∣ (1+11)*(1+138863)).trans hprod)
    exact (by decide : (3:ℕ) ≠ 5) ((hs 3).mp ⟨by decide,by decide,sq⟩)
  have residue17 : 786433 ∣ 5^131072+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x17 : n.factorization 5 % 262144 ≠ 131072 := by
    intro h
    have h0 := seed (by decide : Nat.Coprime 786433 2) residue17 h
    have h1 := step prime_786433 (by decide) (by decide) h0
    have h2 := strip (by decide : Nat.Coprime 35747 2) ((by decide : 35747 ∣ 1+786433).trans h1)
    have h3 := step prime_35747 (by decide) (by decide) h2
    have sq := strip (by decide : Nat.Coprime 9 2) ((by decide : 9 ∣ 1+35747).trans h3)
    exact (by decide : (3:ℕ) ≠ 5) ((hs 3).mp ⟨by decide,by decide,sq⟩)
  have residue18 : 14155777 ∣ 5^262144+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x18 : n.factorization 5 % 524288 ≠ 262144 := by
    intro h
    have h0 := seed (by decide : Nat.Coprime 14155777 2) residue18 h
    have h1 := step prime_14155777 (by decide) (by decide) h0
    have sq := strip (by decide : Nat.Coprime 169 2) ((by decide : 169 ∣ 1+14155777).trans h1)
    exact (by decide : (13:ℕ) ≠ 5) ((hs 13).mp ⟨by decide,by decide,sq⟩)
  have residue19 : 7340033 ∣ 5^524288+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x19 := exclude_layer (e:=n.factorization 5) (d:=524288) prime_7340033 (by decide) (by decide) residue19 (by decide) hp
  have residue20 : 729938285969318871041 ∣ 5^1048576+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x20 := exclude_layer (e:=n.factorization 5) (d:=1048576) prime_729938285969318871041 (by decide) (by decide) residue20 (by decide) hp
  have residue21 : 19988838858438475777 ∣ 5^2097152+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    reduce_mod_char
  have x21 : n.factorization 5 % 4194304 ≠ 2097152 := by
    intro h
    have h0 := seed (by decide : Nat.Coprime 19988838858438475777 2) residue21 h
    have h1 := step prime_19988838858438475777 (by decide) (by decide) h0
    have h2 := strip (by decide : Nat.Coprime 73009 2) ((by decide : 73009 ∣ 1+19988838858438475777).trans h1)
    have h3 := step prime_73009 (by decide) (by decide) h2
    have sq := strip (by decide : Nat.Coprime 49 2) ((by decide : 49 ∣ 1+73009).trans h3)
    exact (by decide : (7:ℕ) ≠ 5) ((hs 7).mp ⟨by decide,by decide,sq⟩)
  exact twice_dvd (twice_dvd (twice_dvd (twice_dvd (twice_dvd (twice_dvd hbig x16) x17) x18) x19) x20) x21

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    4194304 ∣ n.factorization 5 → (padicValNat 2 n % 2097152 = 1048576 ∨ padicValNat 2 n % 33554432 = 16777216) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    4194304 ∣ n.factorization 5 → 8589934592 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs _ _ _ _ ha hp he h11 h13 h15 h4 _ _
  have x10 := exclude_layer (e:=n.factorization 5) (d:=1024) prime_222098200322834700098885633 (by decide) (by decide) (by decide +kernel) (by decide) hp
  have x12 := exclude_layer (e:=n.factorization 5) (d:=4096) prime_125960554963956072449 (by decide) (by decide) (by decide +kernel) (by decide) hp
  have x14 := exclude_layer (e:=n.factorization 5) (d:=16384) prime_1367005311397627489855671697409 (by decide) (by decide) (by decide +kernel) (by decide) hp
  have hbig : 65536 ∣ n.factorization 5 := twice_dvd (twice_dvd (twice_dvd (twice_dvd (twice_dvd (twice_dvd he x10) h11) x12) h13) x14) h15
  have hstrong := force22 hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) hs hp hbig
  by_cases low : padicValNat 2 n % 2097152 = 1048576 ∨ padicValNat 2 n % 33554432 = 16777216
  · exact (hA n hn hs hp hstrong low).trans (le_max_left _ _)
  · apply (le_max_right A B).trans'
    apply hB n hn hs hp hstrong
    have a2 : 8 ∣ padicValNat 2 n := twice_dvd h4 (ha 2 (by decide))
    have a3 : 16 ∣ padicValNat 2 n := twice_dvd a2 (ha 3 (by decide))
    have a4 : 32 ∣ padicValNat 2 n := twice_dvd a3 (ha 4 (by decide))
    have a5 : 64 ∣ padicValNat 2 n := twice_dvd a4 (ha 5 (by decide))
    have a6 : 128 ∣ padicValNat 2 n := twice_dvd a5 (ha 6 (by decide))
    have a7 : 256 ∣ padicValNat 2 n := twice_dvd a6 (ha 7 (by decide))
    have a8 : 512 ∣ padicValNat 2 n := twice_dvd a7 (ha 8 (by decide))
    have a9 : 1024 ∣ padicValNat 2 n := twice_dvd a8 (ha 9 (by decide))
    have a10 : 2048 ∣ padicValNat 2 n := twice_dvd a9 (ha 10 (by decide))
    have a11 : 4096 ∣ padicValNat 2 n := twice_dvd a10 (ha 11 (by decide))
    have a12 : 8192 ∣ padicValNat 2 n := twice_dvd a11 (ha 12 (by decide))
    have a13 : 16384 ∣ padicValNat 2 n := twice_dvd a12 (ha 13 (by decide))
    have a14 : 32768 ∣ padicValNat 2 n := twice_dvd a13 (ha 14 (by decide))
    have a15 : 65536 ∣ padicValNat 2 n := twice_dvd a14 (ha 15 (by decide))
    have a16 : 131072 ∣ padicValNat 2 n := twice_dvd a15 (ha 16 (by decide))
    have a17 : 262144 ∣ padicValNat 2 n := twice_dvd a16 (ha 17 (by decide))
    have a18 : 524288 ∣ padicValNat 2 n := twice_dvd a17 (ha 18 (by decide))
    have a19 : 1048576 ∣ padicValNat 2 n := twice_dvd a18 (ha 19 (by decide))
    have a20 : 2097152 ∣ padicValNat 2 n := twice_dvd a19 (fun eq => low (Or.inl eq))
    have a21 : 4194304 ∣ padicValNat 2 n := twice_dvd a20 (ha 21 (by decide))
    have a22 : 8388608 ∣ padicValNat 2 n := twice_dvd a21 (ha 22 (by decide))
    have a23 : 16777216 ∣ padicValNat 2 n := twice_dvd a22 (ha 23 (by decide))
    have a24 : 33554432 ∣ padicValNat 2 n := twice_dvd a23 (fun eq => low (Or.inr eq))
    have a25 : 67108864 ∣ padicValNat 2 n := twice_dvd a24 (ha 25 (by decide))
    have a26 : 134217728 ∣ padicValNat 2 n := twice_dvd a25 (ha 26 (by decide))
    have a27 : 268435456 ∣ padicValNat 2 n := twice_dvd a26 (ha 27 (by decide))
    have a28 : 536870912 ∣ padicValNat 2 n := twice_dvd a27 (ha 28 (by decide))
    have a29 : 1073741824 ∣ padicValNat 2 n := twice_dvd a28 (ha 29 (by decide))
    have a30 : 2147483648 ∣ padicValNat 2 n := twice_dvd a29 (ha 30 (by decide))
    have a31 : 4294967296 ∣ padicValNat 2 n := twice_dvd a30 (ha 31 (by decide))
    have a32 : 8589934592 ∣ padicValNat 2 n := twice_dvd a31 (ha 32 (by decide))
    exact a32

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
