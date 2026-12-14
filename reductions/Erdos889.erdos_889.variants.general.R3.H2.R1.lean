import OMAReductions.R_Erdos889_erdos_889_variants_general_R3
import Mathlib
import Mathlib.NumberTheory.Chebyshev

/-!
# Many double-prime witnesses after any fixed cutoff in Erdős 889
Credit: @ordinarybob. The polynomial estimates and smooth-hit bounds are adapted
from Cameron Lyons's merged lower-case v₁ proof, commit 913937b3213. The shift
comparison is due to the authors of general.R1 and its checked H2 (@JamesSlash).

The new counting argument permits an arbitrary prescribed set of up to B^58
forbidden offsets in the interval [0,B^64], including zero. The primes whose
first hits are discarded divide one of the excluded endpoints. Each endpoint
has at most 3B distinct factors. Consequently there are at least B^58 distinct
positive offsets that furnish two different new primes, for every n in
[2^B,2^(2B)), B=2^t, t sufficiently large. This settles the original
quantifiers for every fixed cutoff and M ≤ 2.

For higher M the two residual hypotheses test the next multiple of a product
of M distinct primes at starts with too few prime factors of their own. They
separate squarefree starts from those divisible by a prime square. The test
is equivalent to the unshifted witness condition at each such start.
-/
namespace OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1

open Finset Nat Polynomial
set_option maxHeartbeats 4500000 in
theorem exclude_avoiding : ∀ (t n : ℕ) (ht : 1000000 ≤ t) (hhuge : 1000000 * (t + 1) ^ 5 ≤ 2 ^ t)
    (hlo : 2 ^ (2 ^ t) ≤ n) (hhi : n < 2 ^ (2 * 2 ^ t))
    (W : Finset ℕ) (hzero : 0 ∈ W) (hWP : ∀ i ∈ W, i ≤ (2^t)^64) (hsize : W.card ≤ (2^t)^58) (hwin : ∀ k : ℕ, 1 ≤ k → k ≤ (2^t)^64 → k ∉ W → ((n + k).primeFactors.filter fun q => k < q).card ≤ 1), False := by
  classical
  let strip (s : ℕ) (f : ℤ[X]) (i : ℕ) : ℤ[X] :=
    Nat.rec f (fun j g => X * g.derivative - C ((s : ℤ) + j) * g) i
  have strip_zero (s : ℕ) (f : ℤ[X]) : strip s f 0 = f := rfl
  have strip_succ (s : ℕ) (f : ℤ[X]) (i : ℕ) : strip s f (i+1) =
      X * (strip s f i).derivative - C ((s : ℤ) + i) * strip s f i := rfl
  have strip_coeff (s j : ℕ) (f : ℤ[X]) (i : ℕ) :
      (strip s f i).coeff j = f.coeff j * ∏ l ∈ range i, ((j : ℤ) - (s + l)) := by
    induction i with
    | zero => simp [strip_zero]
    | succ i ih =>
      simp only [strip_succ, coeff_sub, coeff_C_mul, prod_range_succ]
      have h (g : ℤ[X]) : (X * g.derivative).coeff j = j * g.coeff j := by
        cases j with
        | zero => simp
        | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      rw [h, ih]; ring
  
  have strip_dvd (s i b : ℕ) (g f : ℤ[X]) (h : g ^ (b + i) ∣ f) :
      g ^ b ∣ strip s f i := by
    induction i generalizing b with
    | zero => simpa [strip_zero] using h
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih (b + 1) (by rwa [show b + 1 + i = b + (i + 1) by omega])
      rw [strip_succ, hw, derivative_mul, derivative_pow_succ]
      refine dvd_sub (dvd_mul_of_dvd_right (dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _)
  
  have binomial_tail (N b u h : ℕ) (hb : b ≤ N) :
      ∑ j ∈ Ico b (N + 1), h ^ j * u ^ (N - j) * N.choose j ≤ N ^ b * h ^ b * (h + u) ^ (N - b) := by
    rw [add_pow, mul_sum, sum_Ico_eq_sum_range, show N + 1 - b = N - b + 1 by omega]
    refine sum_le_sum fun j _ => ?_
    have hc : N.choose (b + j) ≤ N ^ b * (N - b).choose j := calc
      _ ≤ N.choose (b + j) * (b + j).choose b := Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ = _ := by rw [Nat.choose_mul (by omega : b ≤ b + j), Nat.add_sub_cancel_left]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    rw [pow_add]
    calc _ ≤ (h ^ b * h ^ j) * u ^ (N - (b + j)) * (N ^ b * (N - b).choose j) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [Nat.sub_sub]; simp only [Nat.cast_id]; ring
  
  have nearby_power_approx (a d u h : ℕ) (ha : d + 1 ≤ a) (hu : 0 < u) (hh : 0 < h) :
      ∃ U V E : ℤ,
        ((u + h : ℕ) : ℤ) ^ a * V - (u : ℤ) ^ a * U = E ∧
        (u : ℤ) ^ (a - d - 1) ≤ E ∧
        E ≤ ((a + d : ℕ) : ℤ) ^ (d + (2 * d + 1)) * (h : ℤ) ^ (2 * d + 1) * ((u + h : ℕ) : ℤ) ^ (a - d - 1) ∧
        |V| ≤ (((a + d) * (u + h) : ℕ) : ℤ) ^ d := by
    let N := a + d; let b := 2 * d + 1; let v := u + h
    have hb : b ≤ N := by dsimp [N, b]; omega
    let f := strip (d + 1) ((X + C (u : ℤ)) ^ N) d
    let w (j : ℕ) := ∏ l ∈ range d, ((j : ℤ) - ((d + 1 : ℕ) + (l : ℤ)))
    let T (j : ℕ) := (h : ℤ) ^ j * (u : ℤ) ^ (N - j) * (N.choose j : ℤ) * w j
    have hf (j : ℕ) : f.coeff j * (h : ℤ) ^ j = T j := by
      simp only [f, strip_coeff, coeff_X_add_C_pow, w, T]; ring
    have hdeg : f.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      simp only [f, strip_coeff, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, zero_mul]
    obtain ⟨g, hg⟩ := strip_dvd (d + 1) d a (X + C (u : ℤ)) ((X + C (u : ℤ)) ^ N) (dvd_refl _)
    let V := g.eval (h : ℤ)
    have hs : (v : ℤ) ^ a * V = ∑ j ∈ range (N + 1), T j := by
      calc _ = f.eval (h : ℤ) := by simp [f, hg, V, v, add_comm]
        _ = _ := by rw [eval_eq_sum_range' (by omega : f.natDegree < N + 1)]; simp_rw [hf]
    obtain ⟨U, hU⟩ : (u : ℤ) ^ a ∣ ∑ j ∈ range b, T j := dvd_sum fun j hj => by
      have hj' := mem_range.mp hj
      by_cases hjd : j ≤ d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (pow_dvd_pow _ (by dsimp [N]; omega)) _) _) _
      · have hz : w j = 0 := prod_eq_zero (i := j - (d + 1)) (mem_range.mpr (by dsimp [b] at hj'; omega))
          (by exact_mod_cast (show (j : ℤ) - ((d + 1 : ℕ) + (↑(j - (d + 1)) : ℤ)) = 0 by omega))
        simp [T, hz]
    let E := ∑ j ∈ Ico b (N + 1), T j
    have hsplit := sum_range_add_sum_Ico T (by omega : b ≤ N + 1)
    have hw (j : ℕ) (hj : j ≤ N) : |w j| ≤ (N : ℤ) ^ d := by
      dsimp only [w]; rw [abs_prod]
      have hh₁ : ∀ l ∈ range d, |(j : ℤ) - ((d + 1 : ℕ) + (l : ℤ))| ≤ N := fun l hl => by
        have := mem_range.mp hl; dsimp [b] at hb; exact abs_le.mpr ⟨by omega, by omega⟩
      simpa using prod_le_prod (fun _ _ => abs_nonneg _) hh₁
    have hwT (j : ℕ) (hj : j ≤ N) : |T j| ≤ (N : ℤ) ^ d * ((h : ℤ) ^ j * (u : ℤ) ^ (N - j) * N.choose j) := by
      simp only [T, abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _)]
      rw [mul_comm ((N : ℤ) ^ d)]
      exact mul_le_mul_of_nonneg_left (hw j hj) (by positivity)
    have htail₀ (j : ℕ) (hj : b ≤ j) (hj' : j ≤ N) : (u : ℤ) ^ (N - j) ≤ T j := by
      have hc : (1 : ℤ) ≤ N.choose j := by exact_mod_cast Nat.choose_pos hj'
      have hh' : (1 : ℤ) ≤ (h : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast hh)
      have hwp : 1 ≤ w j := Finset.one_le_prod fun l hl => by have := mem_range.mp hl; dsimp [b] at hj; omega
      dsimp [T]; calc _ = 1 * (u : ℤ) ^ (N - j) * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    refine ⟨U, V, E, by change (v : ℤ) ^ a * V - (u : ℤ) ^ a * U = E; dsimp [E]; omega, ?_, ?_, ?_⟩
    · have hsingle := single_le_sum (f := T)
        (fun i hi => (by positivity : 0 ≤ (u : ℤ) ^ (N - i)).trans
          (htail₀ i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)))
        (mem_Ico.mpr ⟨le_rfl, show b < N + 1 by omega⟩)
      simpa [N, b, show a + d - (2 * d + 1) = a - d - 1 by omega] using (htail₀ b le_rfl hb).trans hsingle
    · calc E ≤ ∑ j ∈ Ico b (N + 1), (N : ℤ) ^ d * ((h : ℤ) ^ j * (u : ℤ) ^ (N - j) * N.choose j) :=
            sum_le_sum fun j hj => (le_abs_self _).trans (hwT _ (by have := (mem_Ico.mp hj).2; omega))
        _ = _ := (mul_sum ..).symm
        _ ≤ (N : ℤ) ^ d * ((N : ℤ) ^ b * (h : ℤ) ^ b * ((h + u : ℕ) : ℤ) ^ (N - b)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast binomial_tail N b u h hb) (by positivity)
        _ = _ := by rw [show N - b = a - d - 1 by dsimp [N, b]; omega, Nat.add_comm h u, pow_add]; dsimp [N, b]; ring
    · have hsum : |(v : ℤ) ^ a * V| ≤ (N : ℤ) ^ d * (v : ℤ) ^ N := by
        rw [hs]
        calc _ ≤ _ := abs_sum_le_sum_abs _ _
          _ ≤ _ := sum_le_sum fun j hj => hwT j (by have := mem_range.mp hj; omega)
          _ = _ := by rw [← mul_sum]; congr 1; simp [v, Nat.cast_add, add_comm (u : ℤ), add_pow]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v : ℤ) ^ a)] at hsum
      have H : (v : ℤ) ^ a * |V| ≤ (v : ℤ) ^ a * ((N : ℤ) * v) ^ d := by
        convert hsum using 1; dsimp [N]; rw [pow_add, mul_pow]; ring
      exact le_of_mul_le_mul_left H (by dsimp [v]; positivity)
  
  have short_power_gap (B d a u h c e : ℕ)
      (hB : 2 ≤ B) (ha : 10 * (d + 1) ≤ a) (hN : a + d ≤ B ^ 2)
      (hu : B ^ 32 ≤ u) (hv : u + h ≤ B ^ 64) (hh : 0 < h) (hsmall : h ≤ B ^ 4)
      (hc : 0 < c) (he : 0 < e) (hc' : c ≤ B ^ d) (he' : e ≤ B ^ d) :
      ¬ |(c * u ^ a : ℕ) - ((e * (u + h) ^ a : ℕ) : ℤ)| ≤ (B : ℤ) ^ 64 := by
    intro hclose
    let v := u + h; let N := a + d; let b := 2 * d + 1; let r := a - d - 1
    have h4 : 4 ≤ B ^ 2 := by nlinarith
    have hbig : 4 * c * e * N ^ (d + b) * h ^ b < v ^ (d + 1) := calc
      _ ≤ B ^ 2 * B ^ d * B ^ d * (B ^ 2) ^ (d + b) * (B ^ 4) ^ b := by gcongr
      _ = B ^ (2 + d + d + 2 * (d + b) + 4 * b) := by simp only [pow_add, pow_mul]
      _ < (B ^ 32) ^ (d + 1) := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by omega) (by dsimp [b]; omega)
      _ ≤ _ := Nat.pow_le_pow_left (by dsimp [v]; omega) _
    have hlow : 4 * c * (N * v) ^ d * B ^ 64 < u ^ r := calc
      _ ≤ B ^ 2 * B ^ d * (B ^ 2 * B ^ 64) ^ d * B ^ 64 := by gcongr
      _ = B ^ (2 + d + (2 + 64) * d + 64) := by simp only [pow_add, pow_mul]
      _ < (B ^ 32) ^ r := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by omega) (by dsimp [r]; omega)
      _ ≤ _ := Nat.pow_le_pow_left hu _
    have hupos : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < B) _) hu
    obtain ⟨U, V, E, hid, hEₗ, hEᵤ, hV⟩ := nearby_power_approx a d u h (by omega) hupos hh
    change (v : ℤ) ^ a * V - (u : ℤ) ^ a * U = E at hid
    change (u : ℤ) ^ r ≤ E at hEₗ
    change E ≤ (N : ℤ) ^ (d + b) * (h : ℤ) ^ b * (v : ℤ) ^ r at hEᵤ
    push_cast at hV hclose
    change |V| ≤ ((N : ℤ) * v) ^ d at hV
    change |(c : ℤ) * (u : ℤ) ^ a - (e : ℤ) * (v : ℤ) ^ a| ≤ (B : ℤ) ^ 64 at hclose
    have hl : 4 * (c : ℤ) * |V| * (B : ℤ) ^ 64 < (u : ℤ) ^ r :=
      lt_of_le_of_lt (by gcongr) (by exact_mod_cast hlow : (4 : ℤ) * c * ((N : ℤ) * v) ^ d * (B : ℤ) ^ 64 < (u : ℤ) ^ r)
    have hbE : 4 * (c : ℤ) * e * E < (v : ℤ) ^ a := calc
      _ ≤ 4 * (c : ℤ) * e * ((N : ℤ) ^ (d + b) * (h : ℤ) ^ b * (v : ℤ) ^ r) := by gcongr
      _ = (4 * (c : ℤ) * e * (N : ℤ) ^ (d + b) * (h : ℤ) ^ b) * (v : ℤ) ^ r := by ring
      _ < (v : ℤ) ^ (d + 1) * (v : ℤ) ^ r := mul_lt_mul_of_pos_right (by exact_mod_cast hbig) (by dsimp [v]; positivity)
      _ = _ := by rw [← pow_add]; congr 1; dsimp [r]; omega
    have hur : (u : ℤ) ^ r ≤ (u : ℤ) ^ a := pow_le_pow_right₀ (by exact_mod_cast hupos) (by dsimp [r]; omega)
    let x : ℤ := c * (u : ℤ) ^ a; let y : ℤ := e * (v : ℤ) ^ a
    let M : ℤ := (c : ℤ) * e * E; let err : ℤ := (c : ℤ) * V * (x - y)
    have hx : (u : ℤ) ^ a ≤ x := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hc)
    have hy : (v : ℤ) ^ a ≤ y := le_mul_of_one_le_left (by positivity) (by exact_mod_cast he)
    have hM : E ≤ M := le_mul_of_one_le_left (le_trans (by positivity) hEₗ)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc) (by exact_mod_cast he))
    have herr : |err| ≤ (c : ℤ) * |V| * (B : ℤ) ^ 64 := by
      dsimp [err]; simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
      exact mul_le_mul_of_nonneg_left hclose (by positivity)
    have hdist : (B : ℤ) ^ 64 < x := by
      have hnv : 0 < (N * v) ^ d := pow_pos (Nat.mul_pos (by dsimp [N]; omega) (by dsimp [v]; omega)) _
      have hh' : B ^ 64 < u ^ r := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hlow
      exact (by exact_mod_cast hh' : (B : ℤ) ^ 64 < (u : ℤ) ^ r).trans_le (hur.trans hx)
    change |x - y| ≤ _ at hclose
    have hid' : x * (c * V - e * U) = M + err := by dsimp [M, err, x, y]; rw [← hid]; ring
    have hstrict : 0 < M + err ∧ M + err < x := by
      have := neg_abs_le err; have := le_abs_self err; have := abs_le.mp hclose
      have hm4 : 4 * M < (v : ℤ) ^ a := by dsimp [M]; linarith only [hbE]
      have he4 : 4 * ((c : ℤ) * |V| * (B : ℤ) ^ 64) < (u : ℤ) ^ r := by linarith only [hl]
      constructor <;> omega
    have hz : 1 ≤ (c : ℤ) * V - e * U := by
      by_contra! H
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (show (c : ℤ) * V - e * U ≤ 0 by omega)
      omega
    have := le_mul_of_one_le_right (show 0 ≤ x by omega) hz
    omega
  
  let giants (P x : ℕ) := P.primesLE.filter fun q => P < q ^ x.factorization q
  have giants_eq (P x : ℕ) : giants P x = P.primesLE.filter (fun q => P < q ^ x.factorization q) := rfl
  let smallExp (P x q : ℕ) := if q ^ x.factorization q ≤ P then x.factorization q else 0
  let residue (P x : ℕ) := ∏ q ∈ P.primesLE, q ^ smallExp P x q
  
  have residue_pos (P x : ℕ) : 0 < residue P x :=
    prod_pos fun _ hq => pow_pos (Nat.mem_primesLE.mp hq).2.pos _
  
  have split_residue {P x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors ⊆ P.primesLE) :
      residue P x * (∏ q ∈ giants P x, q ^ x.factorization q) = x := by
    have hd : residue P x = ∏ q ∈ P.primesLE with ¬ P < q ^ x.factorization q, q ^ x.factorization q := by
      simp [residue, smallExp, prod_filter]
    rw [hd, mul_comm, giants_eq, prod_filter_mul_prod_filter_not,
      ← prod_subset hs fun q _ hq => by have : x.factorization q = 0 := Finsupp.notMem_support_iff.mp hq; simp [this]]
    exact Nat.prod_factorization_pow_eq_self hx
  
  have residual_product {P n : ℕ} (hP : P ≠ 0) (S : Finset ℕ) (hS : S ⊆ Ioc n (n + P)) :
      ∏ x ∈ S, residue P x ≤ P.factorial ^ 2 := by
    have hcount {m : ℕ} (hm : 0 < m) (hmP : m ≤ P) : ((Ioc n (n + P)).filter fun x => m ∣ x).card ≤ 2 * (P / m) := by
      have hsub : (Ioc 0 n).filter (fun x => m ∣ x) ⊆ (Ioc 0 (n + P)).filter (fun x => m ∣ x) :=
        fun x hx => by simp only [mem_filter, mem_Ioc] at hx ⊢; omega
      have he : (Ioc n (n + P)).filter (fun x => m ∣ x) =
          ((Ioc 0 (n + P)).filter fun x => m ∣ x) \ ((Ioc 0 n).filter fun x => m ∣ x) := by
        ext x; simp only [mem_filter, mem_Ioc, mem_sdiff]; omega
      rw [he, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div, Nat.add_div hm]
      have := Nat.div_pos hmP hm; split <;> omega
    simp only [residue, prod_comm (s := S) (t := P.primesLE), Finset.prod_pow_eq_pow_sum]
    calc _ ≤ ∏ q ∈ P.primesLE, q ^ (2 * P.factorial.factorization q) := by
          refine prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => Nat.pow_le_pow_right (Nat.mem_primesLE.mp hq).2.pos ?_
          have hqp := (Nat.mem_primesLE.mp hq).2; let L := Nat.log q P
          have he (x : ℕ) : smallExp P x q ≤ L := by
            dsimp [smallExp]; split; exact Nat.le_log_of_pow_le hqp.one_lt ‹_›; omega
          have hex (x : ℕ) : smallExp P x q = ∑ i ∈ Ico 1 (L + 1), if i ≤ smallExp P x q then 1 else 0 := by
            rw [sum_boole, show (Ico 1 (L + 1)).filter (fun i => i ≤ smallExp P x q) = Ico 1 (smallExp P x q + 1) by
              ext i; simp only [mem_filter, mem_Ico]; have := he x; omega]
            simp [Nat.card_Ico]
          rw [sum_congr rfl fun x _ => hex x, sum_comm, Nat.factorization_factorial hqp (Nat.lt_succ_self L), mul_sum]
          refine sum_le_sum fun i hi => ?_
          rw [sum_boole]
          refine (card_le_card fun x hx => ?_).trans (hcount (pow_pos hqp.pos _)
            ((Nat.pow_le_pow_right hqp.pos (by have := (mem_Ico.mp hi).2; omega : i ≤ L)).trans (Nat.pow_log_le_self _ hP)))
          obtain ⟨hxS, hle⟩ := mem_filter.mp hx; have hxI := mem_Ioc.mp (hS hxS)
          exact mem_filter.mpr ⟨hS hxS, (hqp.pow_dvd_iff_le_factorization (by omega)).mpr (by dsimp [smallExp] at hle; split at hle <;> omega)⟩
      _ = _ := by
          simp only [Nat.mul_comm 2, pow_mul, prod_pow]; congr 1
          have hsub : P.factorial.primeFactors ⊆ P.primesLE := fun q hq => by
            obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
            exact Nat.mem_primesLE.mpr ⟨hqp.dvd_factorial.mp hqd, hqp⟩
          rw [← prod_subset hsub fun q _ hq => by have : P.factorial.factorization q = 0 := Finsupp.notMem_support_iff.mp hq; simp [this]]
          exact Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  
  let smoothHits (n P : ℕ) := (Ioc n (n + P)).filter fun x => x.primeFactors ⊆ P.primesLE
  
  have disjoint_giants {P n x y : ℕ} (hx : x ∈ Ioc n (n + P)) (hy : y ∈ Ioc n (n + P))
      (hne : x ≠ y) : Disjoint (giants P x) (giants P y) := by
    rw [disjoint_left]; intro q hqx hqy
    have hq := (Nat.mem_primesLE.mp (mem_filter.mp hqx).1).2
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp hx; obtain ⟨hy₁, hy₂⟩ := mem_Ioc.mp hy
    let m := min (x.factorization q) (y.factorization q)
    have hxD : q ^ m ∣ x := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left ..)
    have hyD : q ^ m ∣ y := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right ..)
    have hlarge : P < q ^ m := by
      dsimp [m]; rcases le_total (x.factorization q) (y.factorization q) with he | he
      · simpa [min_eq_left he] using (mem_filter.mp hqx).2
      · simpa [min_eq_right he] using (mem_filter.mp hqy).2
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub hyD hxD); omega
    · have := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub hxD hyD); omega
  
  have singles_bound {B t d n : ℕ} (hB : 2 ≤ B) (hBt : B = 2 ^ t)
      (hlo : 2 ^ B ≤ n) (hhi : n + B ^ 64 < 2 ^ (3 * B)) (hN : 3 * B + d ≤ B ^ 2)
      (hexp : d + 64 * t * (10 * (d + 1)) < B) (T : Finset ℕ) (hT : T ⊆ smoothHits n (B ^ 64))
      (hres : ∀ x ∈ T, residue (B ^ 64) x ≤ 2 ^ d) (hone : ∀ x ∈ T, (giants (B ^ 64) x).card = 1) :
      T.card ≤ B ^ 32 + (B ^ 60 + 1) * (3 * B + 1) := by
    classical
    let P := B ^ 64; let q (x : ℕ) := (giants P x).sup id
    let a (x : ℕ) := x.factorization (q x); let c := residue P
    have hxI {x} (hx : x ∈ T) := (mem_filter.mp (hT hx)).1
    have hsing {x} (hx : x ∈ T) : giants P x = {q x} := by
      obtain ⟨r, hr⟩ := card_eq_one.mp (hone x hx); dsimp [q, P]; simp [hr]
    have qmem {x} (hx : x ∈ T) : q x ∈ giants P x := by rw [hsing hx]; exact mem_singleton_self _
    have hrepr {x} (hx : x ∈ T) : c x * q x ^ a x = x := by
      have hlo' := (mem_Ioc.mp (hxI hx)).1
      have H := split_residue (by omega : x ≠ 0) (mem_filter.mp (hT hx)).2
      rwa [hsing hx, prod_singleton] at H
    have qbound {x} (hx : x ∈ T) := Nat.mem_primesLE.mp (mem_filter.mp (qmem hx)).1
    have hqa {x} (hx : x ∈ T) : a x ≤ 3 * B := by
      have hle : 2 ^ a x ≤ x := (Nat.pow_le_pow_left (qbound hx).2.two_le _).trans
        ((Nat.le_mul_of_pos_left _ (residue_pos P x)).trans_eq (hrepr hx))
      have := (mem_Ioc.mp (hxI hx)).2; by_contra! H
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 * B ≤ a x); omega
    have hqa' {x} (hx : x ∈ T) : 10 * (d + 1) ≤ a x := by
      by_contra! h
      have hP : P = 2 ^ (64 * t) := by dsimp [P]; rw [hBt, ← pow_mul]; congr 1; omega
      have hle : x ≤ 2 ^ (d + 64 * t * (10 * (d + 1))) := calc
        _ = c x * q x ^ a x := (hrepr hx).symm
        _ ≤ 2 ^ d * P ^ (10 * (d + 1)) := Nat.mul_le_mul (hres x hx)
            ((Nat.pow_le_pow_left (qbound hx).1 _).trans (Nat.pow_le_pow_right (by dsimp [P]; positivity) h.le))
        _ = _ := by rw [hP, pow_add, ← pow_mul]
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp; have := (mem_Ioc.mp (hxI hx)).1; omega
    have hinj {x y} (hx : x ∈ T) (hy : y ∈ T) (heq : q x = q y) : x = y := by
      by_contra h
      exact (disjoint_left.mp (disjoint_giants (hxI hx) (hxI hy) h) (qmem hx)) (heq ▸ qmem hy)
    let S := T.filter fun x => q x < B ^ 32
    have hsm : S.card ≤ B ^ 32 := by
      rw [← card_range (B ^ 32)]
      exact card_le_card_of_injOn q (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
        fun x hx y hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
    let R := T \ S; let H := B ^ 4; let key (x : ℕ) := (q x / H, a x)
    have hR {x} (hx : x ∈ R) : x ∈ T ∧ B ^ 32 ≤ q x := by
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx; exact ⟨hx, by simpa [S, hx] using hn⟩
    have hcoll {x y} (hxR : x ∈ R) (hyR : y ∈ R) (hkey : key x = key y) : ¬ q x < q y := fun hlt => by
      obtain ⟨hx, hqx⟩ := hR hxR; obtain ⟨hy, _⟩ := hR hyR
      have hj : q x / H = q y / H := congrArg Prod.fst hkey
      have he : a x = a y := congrArg Prod.snd hkey
      let h := q y - q x
      have hadd : q x + h = q y := by dsimp [h]; omega
      have hh : h ≤ H := by
        have h₁ := Nat.mod_add_div (q x) H; have h₂ := Nat.mod_add_div (q y) H; rw [hj] at h₁
        have := Nat.mod_lt (q y) (show 0 < H by dsimp [H]; positivity); dsimp [h]; omega
      have hgap := short_power_gap B d (a x) (q x) h (c x) (c y) hB (hqa' hx)
        (by have := hqa hx; omega) hqx (hadd ▸ (qbound hy).1) (by dsimp [h]; omega) hh
        (residue_pos _ _) (residue_pos _ _) ((hres x hx).trans (Nat.pow_le_pow_left hB _))
        ((hres y hy).trans (Nat.pow_le_pow_left hB _))
      rw [hadd, hrepr hx, he, hrepr hy] at hgap
      have hxi := mem_Ioc.mp (hxI hx); have hyi := mem_Ioc.mp (hxI hy)
      have H₁ : (x : ℤ) ≤ n + (B : ℤ) ^ 64 := by exact_mod_cast hxi.2
      have H₂ : (y : ℤ) ≤ n + (B : ℤ) ^ 64 := by exact_mod_cast hyi.2
      exact hgap (abs_le.mpr ⟨by omega, by omega⟩)
    have hcard : R.card ≤ ((range (B ^ 60 + 1)) ×ˢ (range (3 * B + 1))).card :=
      card_le_card_of_injOn key
        (fun x hx => by
          have hdiv : q x / H ≤ B ^ 60 := (Nat.div_le_div_right (qbound (hR hx).1).1).trans
            (by dsimp [P, H]; rw [show B ^ 64 = B ^ 60 * B ^ 4 by ring, Nat.mul_div_cancel _ (by positivity)])
          exact mem_product.mpr ⟨mem_range.mpr (by dsimp [key]; omega), mem_range.mpr (Nat.lt_succ_of_le (hqa (hR hx).1))⟩)
        fun x hx y hy he => hinj (hR hx).1 (hR hy).1 (by have := hcoll hx hy he; have := hcoll hy hx he.symm; omega)
    rw [card_product, card_range, card_range] at hcard
    have ht : R.card = T.card - S.card := card_sdiff_of_subset (filter_subset ..)
    omega
  
  
  
  intro t n ht hhuge hlo hhi W hzero hWP hsize hwin

  classical
  let B := 2 ^ t; let L := 64 * t; let P := B ^ 64; let d := t ^ 3
  have hP : P = 2 ^ L := by dsimp [P, L, B]; rw [← pow_mul]; congr 1; omega
  have hB : 100 ≤ B := by change _ ≤ B at hhuge; nlinarith only [hhuge, show 1 ≤ (t + 1) ^ 5 from one_le_pow₀ (by omega)]
  have hx : d + 64 * t * (10 * (d + 1)) < B := lt_of_lt_of_le (by dsimp [d]; ring_nf; omega) hhuge
  have hLB : L + L < B := by dsimp [L, d] at *; nlinarith only [hx, ht, Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4)]
  have hsum : n + P < 2 ^ (3 * B) := by
    have hle : P ≤ 2 ^ (2 * B) := hP ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hle' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * B + 1 ≤ 3 * B)
    rw [pow_succ] at hle'; change n < 2 ^ (2 * B) at hhi; omega
  have hN : 3 * B + d ≤ B ^ 2 := by
    have := Nat.mul_le_mul_right B (show 4 ≤ B by omega); nlinarith only [this, hx, Nat.zero_le (64 * t * (10 * (d + 1)))]
  let S := smoothHits n P; let D := S.filter fun x => 2 ^ d < residue P x
  let G := S \ D; let T := G.filter fun x => (giants P x).card = 1
  have hSI : S ⊆ Ioc n (n + P) := filter_subset ..
  have hDS : D ⊆ S := filter_subset ..
  have hGS : G ⊆ S := sdiff_subset; have hTG : T ⊆ G := filter_subset ..
  have hres {x} (hx : x ∈ G) : residue P x ≤ 2 ^ d := by
    obtain ⟨hxS, hxD⟩ := mem_sdiff.mp hx; simpa [D, hxS] using hxD
  have htc := singles_bound (by omega : 2 ≤ B) (rfl : B = 2 ^ t) hlo hsum hN hx T
    (hTG.trans hGS) (fun _ hx => hres (hTG hx)) (fun _ hx => (mem_filter.mp hx).2)
  have hdcount : d * D.card ≤ 2 * L * P := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp <| calc
    2 ^ (d * D.card) = ∏ _x ∈ D, 2 ^ d := by simp [pow_mul]
    _ ≤ ∏ x ∈ D, residue P x := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ P.factorial ^ 2 := residual_product (by dsimp [P, B]; positivity) D (hDS.trans hSI)
    _ ≤ (P ^ P) ^ 2 := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = 2 ^ (2 * L * P) := by nth_rw 1 [hP]; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hpos {x} (hxG : x ∈ G) : 0 < (giants P x).card := by
    have hxS := hGS hxG; have hxI := mem_Ioc.mp (hSI hxS); by_contra! H
    have hr := split_residue (by omega : x ≠ 0) (mem_filter.mp hxS).2
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero H), prod_empty, mul_one] at hr
    have hm := hres hxG; rw [hr] at hm
    exact (not_lt_of_ge (hm.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ B)).trans hlo))) hxI.1
  have hgb : 2 * G.card ≤ P.primesLE.card + T.card := calc
    _ = ∑ _x ∈ G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ G, ((giants P x).card + if (giants P x).card = 1 then 1 else 0) :=
        sum_le_sum fun x hxG => by have := hpos hxG; split <;> omega
    _ = (∑ x ∈ G, (giants P x).card) + T.card := by rw [sum_add_distrib, sum_boole]; rfl
    _ ≤ _ := Nat.add_le_add_right (by
        rw [← card_biUnion fun x hx y hy hne => disjoint_giants (hSI (hGS hx)) (hSI (hGS hy)) hne]
        exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)) _
  have hn : n ≠ 0 := by have hpos : 0 < 2 ^ (2 ^ t) := pow_pos (by decide) _; omega
  change ∀ i ∈ W, i ≤ P at hWP
  change W.card ≤ B^58 at hsize
  change ∀ k : ℕ, 1 ≤ k → k ≤ P → k ∉ W → _ at hwin
  have hmass : ∀ i ∈ W, (n+i).primeFactors.card ≤ 3*B := by
    intro i hi
    have his := hWP i hi
    have nz : n+i ≠ 0 := by omega
    have hpow : 2^(n+i).primeFactors.card ≤ n+i := calc
      _ = ∏ _p ∈ (n+i).primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ (n+i).primeFactors, p := prod_le_prod (fun _ _ => by decide)
        fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ n+i := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
    exact (Nat.le_log_of_pow_le (by decide) hpow).trans (Nat.log_lt_of_lt_pow nz (by omega : n+i < 2^(3*B))).le
  let U := W.biUnion fun i => (n+i).primeFactors
  have hU : U.card ≤ 3*B^59 := calc
    _ ≤ ∑ i ∈ W, (n+i).primeFactors.card := card_biUnion_le
    _ ≤ ∑ _i ∈ W, 3*B := sum_le_sum hmass
    _ = W.card*(3*B) := by simp
    _ ≤ B^58*(3*B) := Nat.mul_le_mul_right _ hsize
    _ = 3*B^59 := by ring
  have hch : P.primesLE.card ≤ S.card + U.card := by
    let E := P.primesLE \ U
    let k (p : ℕ) := p - n % p
    have raw (p : ℕ) (hp : p ∈ E) :
        p.Prime ∧ p ≤ P ∧ 0 < k p ∧ k p < p ∧ p ∣ n+k p ∧ k p ∉ W := by
      obtain ⟨hm,hu⟩ := mem_sdiff.mp hp
      obtain ⟨hpP,pr⟩ := Nat.mem_primesLE.mp hm
      have dn : ¬ p ∣ n := by
        intro dv
        apply hu
        exact mem_biUnion.mpr ⟨0,hzero, by simpa using (Nat.mem_primeFactors.mpr ⟨pr,dv,hn⟩)⟩
      have pos := Nat.mod_lt n pr.pos
      have rem : n%p ≠ 0 := fun h => dn (Nat.dvd_of_mod_eq_zero h)
      have bounds : 0 < k p ∧ k p < p := by dsimp [k]; omega
      have dv : p ∣ n+k p := ⟨n/p+1, by
        rw [Nat.mul_add,Nat.mul_one]; dsimp [k]; have := Nat.mod_add_div n p; omega⟩
      refine ⟨pr,hpP,bounds.1,bounds.2,dv,?_⟩
      intro h
      exact hu (mem_biUnion.mpr ⟨k p,h,Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩⟩)
    have hhit (p : ℕ) (hp : p ∈ E) : n+k p ∈ S := by
      obtain ⟨pr,le,lo,hi,dv,skip⟩ := raw p hp
      have hc := hwin (k p) lo (by omega) skip
      have pm : p ∈ (n+k p).primeFactors.filter (k p < ·) :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,hi⟩
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,fun q hq => ?_⟩
      exact Nat.mem_primesLE.mpr ⟨by
        by_contra! big
        have eq := card_le_one.mp hc p pm q (mem_filter.mpr ⟨hq,by omega⟩)
        omega, (Nat.mem_primeFactors.mp hq).1⟩
    have hcard := card_le_card_of_injOn (s:=E) (t:=S) (fun p => n + k p)
      (fun p hp => hhit p hp) fun p hp q hq heq => by
        obtain ⟨pp,pl,po,ph,pd,ps⟩ := raw p hp
        obtain ⟨qp,ql,qo,qh,qd,qs⟩ := raw q hq
        change n+k p=n+k q at heq
        have eq : k p=k q := by omega
        rw [← eq] at qd qh
        exact card_le_one.mp (hwin (k p) po (by omega) ps) p
          (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩,ph⟩) q
          (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qd,by omega⟩,qh⟩)
    have sub : P.primesLE ⊆ E ∪ U := by
      intro p hp
      by_cases h : p ∈ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card sub).trans ((card_union_le E U).trans (Nat.add_le_add_right hcard _))


  have hgcard : G.card = S.card - D.card := card_sdiff_of_subset hDS
  have hpcount : P.primesLE.card ≤ 2 * D.card + (6 * B ^ 59 + B ^ 32 + (B ^ 60 + 1) * (3 * B + 1)) := by omega
  have hpl : P ≤ L * P.primesLE.card + (L + 1) := by
    have hP1 : 1 < P := hP ▸ Nat.one_lt_two_pow (by dsimp [L]; omega)
    have hl : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP1)
    have hc' := (div_le_iff₀ hl).mp (Chebyshev.pi_ge P)
    have hlog : Real.log (P : ℝ) = L * Real.log 2 := by rw [hP]; simp [Real.log_pow]
    have hlog' : Real.log (P + 1 : ℝ) ≤ Real.log (P : ℝ) + Real.log 2 := by
      rw [← Real.log_mul (by positivity : (P : ℝ) ≠ 0) (by norm_num)]
      have h1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1.le
      exact Real.log_le_log (by positivity) (by linarith)
    rw [hlog] at hlog' hc'; rw [← Nat.primesLE_card_eq_primeCounting] at hc'
    exact_mod_cast le_of_mul_le_mul_right (show (P : ℝ) * Real.log 2 ≤ ((L : ℝ) * P.primesLE.card + (L + 1)) * Real.log 2 by
      linarith only [hc', hlog']) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hbad : 4 * L * D.card ≤ P := by
    have hcoef : 2 * L * (4 * L) ≤ d := by
      dsimp [L, d]; have := Nat.mul_le_mul_right (t ^ 2) (show 32768 ≤ t by omega); nlinarith only [this]
    exact Nat.le_of_mul_le_mul_left ((by rw [← Nat.mul_assoc]; exact (Nat.mul_le_mul_right _ hcoef).trans hdcount))
      (by dsimp [L]; positivity)
  have h₁ : B ≤ B ^ 60 := by simpa using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 60)
  have h₂ : B ^ 32 ≤ B ^ 60 := Nat.pow_le_pow_right (by omega) (by decide)
  have h59 : B^59 ≤ B^60 := Nat.pow_le_pow_right (by omega) (by decide)
  have hrest : 6 * B ^ 59 + B ^ 32 + (B ^ 60 + 1) * (3 * B + 1) ≤ 15 * B ^ 61 := calc
    _ ≤ 6 * B ^ 60 + B ^ 60 + (B ^ 60 + B ^ 60) * (3 * B + B) := by gcongr <;> omega
    _ ≤ _ := by have := Nat.mul_le_mul_left (7 * B ^ 60) (show 1 ≤ B by omega); nlinarith only [this]
  have hnum : L * (6 * B ^ 59 + B ^ 32 + (B ^ 60 + 1) * (3 * B + 1)) + (L + 1) ≤ 17 * B ^ 62 := calc
    _ ≤ B * (15 * B ^ 61) + (B ^ 62 + B ^ 62) := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 62); simp only [pow_one] at hh; gcongr <;> omega
    _ = _ := by ring
  have hlast : 34 * B ^ 62 < P := by
    dsimp [P]; have := Nat.mul_lt_mul_of_pos_right (show 34 < B ^ 2 by nlinarith) (show 0 < B ^ 62 by positivity)
    nlinarith only [this]
  nlinarith only [hpl, hbad, hnum, hlast, Nat.mul_le_mul_left L hpcount]




open Finset Nat Filter

/-- The elementary prime-threshold identity, as in @JamesSlash's merged general.R1.H2. -/
theorem threshold (n k : ℕ) :
    Erdos889.v n k = ((n+k).primeFactors.filter (k < ·)).card := by
  unfold Erdos889.v
  congr 1
  apply filter_congr
  intro p hp
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  constructor
  · intro h
    by_contra! hle
    exact h (k-p) (mem_range.mpr (by omega))
      ((show n+k-p=n+(k-p) by omega) ▸ Nat.dvd_sub hdvd (dvd_refl p))
  · intro hlt i hi hdiv
    have hi' := mem_range.mp hi
    have hl := Nat.le_of_dvd (by omega : 0 < n+k-(n+i)) (Nat.dvd_sub hdvd hdiv)
    omega

/-- At least B^58 different offsets with two new prime divisors in the
first B^64 positive offsets, where 2^B ≤ n < 2^(2B) and B=2^t. -/
theorem many_double_offsets (n t : ℕ) (ht : 1000000 ≤ t)
    (hhuge : 1000000*(t+1)^5 ≤ 2^t)
    (hlo : 2^(2^t) ≤ n) (hhi : n < 2^(2*2^t)) :
    (2^t)^58 ≤ ((Icc 1 ((2^t)^64)).filter (fun k => 2 ≤ Erdos889.v n k)).card := by
  classical
  let T := (Icc 1 ((2^t)^64)).filter fun k => 2 ≤ Erdos889.v n k
  change (2^t)^58 ≤ T.card
  by_contra! small
  let W := insert 0 T
  have bound (k : ℕ) (hk : k ∈ W) : k ≤ (2^t)^64 := by
    rcases mem_insert.mp hk with rfl | h
    · omega
    · exact (mem_Icc.mp (mem_filter.mp h).1).2
  have size : W.card ≤ (2^t)^58 := by
    have a := card_insert_le 0 T
    change (insert 0 T).card ≤ _
    omega
  apply exclude_avoiding t n ht hhuge hlo hhi W (mem_insert_self ..) bound size
  intro k hk hp hW
  rw [← threshold]
  by_contra! hmany
  exact hW (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hp⟩,hmany⟩))

theorem parameter_window (s n : ℕ) (hs : 1000000 ≤ s) (H : 2^(2^s) ≤ n) :
    ∃ t ≥ s, (2^t)^58 ≤ ((Icc 1 ((2^t)^64)).filter (fun k => 2 ≤ Erdos889.v n k)).card := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))) H


  let l := Nat.log 2 n; let t := Nat.log 2 l
  have hl : 2 ^ s ≤ l := Nat.le_log_of_pow_le (by decide) H
  have ht : s ≤ t := Nat.le_log_of_pow_le (by decide) hl
  have hlo : 2 ^ (2 ^ t) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 (by have := pow_pos (by decide : 0 < 2) s; omega : l ≠ 0))).trans
      (Nat.pow_log_le_self _ hnpos.ne')
  have hhi : n < 2 ^ (2 * 2 ^ t) := by
    have hh : l < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
    rw [pow_succ] at hh
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : l + 1 ≤ 2 * 2 ^ t))
  have hhuge : 1000000 * (t + 1) ^ 5 ≤ 2 ^ t := by
    have aux (k : ℕ) : (128 + k + 1) ^ 6 ≤ 2 ^ (128 + k) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        calc _ ≤ (128 + k + 1) ^ 6 * 2 := by ring_nf; omega
          _ ≤ 2 ^ (128 + k) * 2 := Nat.mul_le_mul_right 2 ih
          _ = _ := by rw [← pow_succ]; rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 128 ≤ t by omega)
    calc _ ≤ (t + 1) * (t + 1) ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = (t + 1) ^ 6 := by ring
      _ ≤ _ := hk ▸ aux k
  exact ⟨t,ht,many_double_offsets n t (hs.trans ht) hhuge hlo hhi⟩

/-- Every fixed cutoff eventually has a witness with two new prime factors. -/
theorem double_after_cutoff (l : ℕ) : ∀ᶠ n in atTop, ∃ k ≥ l, 2 ≤ Erdos889.v n k := by
  classical
  let s := 1000000+l
  refine eventually_atTop.mpr ⟨2^(2^s),fun n H => ?_⟩
  obtain ⟨t,ht,hc⟩ := parameter_window s n (by dsimp [s]; omega) H
  have lit : l < (2^t)^58 := by
    have h₁ : t < 2^t := Nat.lt_two_pow_self
    have h₂ : 2^t ≤ (2^t)^58 := by simpa using Nat.pow_le_pow_right (by positivity : 0<2^t) (by decide : 1≤58)
    dsimp [s] at ht
    omega
  by_contra! no
  have sub : ((Icc 1 ((2^t)^64)).filter (fun k => 2 ≤ Erdos889.v n k)) ⊆ range l := by
    intro k hk
    apply mem_range.mpr
    by_contra! above
    have h := (mem_filter.mp hk).2
    exact (not_lt_of_ge h) (no k above)
  have cc := card_le_card sub
  rw [card_range] at cc
  omega


open Filter Finset Nat

/-- A certificate is the next strictly positive offset at which all primes
of S divide the endpoint. Every selected prime must exceed that offset. -/
theorem modular_iff (n m : ℕ) (hn : 0 < n) (few : n.primeFactors.card < m) :
    (∃ k : ℕ, m ≤ Erdos889.v n k) ↔
      ∃ S : Finset ℕ, S.card=m ∧ (∀ p ∈ S, p.Prime) ∧
        ∀ p ∈ S, (∏ q ∈ S, q) - n%(∏ q ∈ S, q) < p := by
  classical
  constructor
  · rintro ⟨k,h⟩
    rw [threshold] at h
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq h
    have inside : S ⊆ (n+k).primeFactors := sub.trans (filter_subset ..)
    have pr (p : ℕ) (hp : p ∈ S) := Nat.prime_of_mem_primeFactors (inside hp)
    let D := ∏ p ∈ S, p
    have dpos : 0 < D := prod_pos fun p hp => (pr p hp).pos
    have dd : D ∣ n+k := (prod_dvd_prod_of_subset S (n+k).primeFactors id inside).trans
      (Nat.prod_primeFactors_dvd _)
    have kp : 0 < k := by
      by_contra! sk
      have ek : k=0 := by omega
      subst k
      have cc := card_le_card inside
      simp only [Nat.add_zero] at cc
      omega
    have dist : D-n%D ≤ k := by
      by_contra! short
      have rem := Nat.mod_lt n dpos
      have xx : n%D+k<D := by omega
      have kk : k<D := by omega
      have zz := Nat.mod_eq_zero_of_dvd dd
      rw [Nat.add_mod,Nat.mod_eq_of_lt kk,Nat.mod_eq_of_lt xx] at zz
      omega
    exact ⟨S,sz,pr,fun p hp => dist.trans_lt (mem_filter.mp (sub hp)).2⟩
  · rintro ⟨S,sz,pr,short⟩
    let D := ∏ p ∈ S, p
    have dpos : 0 < D := prod_pos fun p hp => (pr p hp).pos
    let k := D-n%D
    have dd : D ∣ n+k := ⟨n/D+1,by
      dsimp [k]
      rw [Nat.mul_add,Nat.mul_one]
      have h := Nat.mod_add_div n D
      have d := Nat.mod_lt n dpos
      omega⟩
    refine ⟨k,?_⟩
    rw [threshold,← sz]
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr p hp,
      (dvd_prod_of_mem id hp).trans dd,by omega⟩,short p hp⟩

/-- A comparison established in the merged general.R1.H2 by @JamesSlash. -/
theorem shift_loss (l n k : ℕ) : Erdos889.v (n+l) k ≤ Erdos889.v n (l+k)+l := by
  rw [threshold,threshold,← Nat.add_assoc]
  let S := (n+l+k).primeFactors
  have sub : S.filter (k < ·) ⊆ S.filter (l+k < ·) ∪ Ioc k (l+k) := by
    intro p hp
    simp only [mem_filter] at hp
    simp only [mem_union,mem_filter,mem_Ioc]
    exact (lt_or_ge (l+k) p).imp (fun h => ⟨hp.1,h⟩) (fun h => ⟨hp.2,h⟩)
  simpa [Nat.card_Ioc] using (card_le_card sub).trans (card_union_le _ _)

/-- A squarefree start with fewer than m prime factors must be covered by
a nearby multiple of m distinct primes. Only m ≥ 3 remains. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → ∀ᶠ n in atTop, Squarefree n →
  n.primeFactors.card < m → ∃ S : Finset ℕ, S.card=m ∧ (∀ p ∈ S, p.Prime) ∧
    ∀ p ∈ S, (∏ q ∈ S, q) - n%(∏ q ∈ S, q) < p

/-- The complementary case has a repeated prime factor in the start. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → ∀ᶠ n in atTop, ¬ Squarefree n →
  n.primeFactors.card < m → ∃ S : Finset ℕ, S.card=m ∧ (∀ p ∈ S, p.Prime) ∧
    ∀ p ∈ S, (∏ q ∈ S, q) - n%(∏ q ∈ S, q) < p

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R3.H2 := by
  intro square nonsq l M
  by_cases small : M ≤ 2
  · filter_upwards [double_after_cutoff l] with n hn
    obtain ⟨k,hk,hv⟩ := hn
    exact ⟨k,hk,small.trans hv⟩
  · let m := M+l
    have hm : 3 ≤ m := by dsimp [m]; omega
    obtain ⟨A,hA⟩ := eventually_atTop.mp (square m hm)
    obtain ⟨B,hB⟩ := eventually_atTop.mp (nonsq m hm)
    refine eventually_atTop.mpr ⟨A+B+1,fun n hn => ?_⟩
    let x := n+l
    have pos : 0<x := by dsimp [x]; omega
    have w : ∃ k, m ≤ Erdos889.v x k := by
      by_cases few : x.primeFactors.card < m
      · apply (modular_iff x m pos few).2
        by_cases hSquare : Squarefree x
        · exact hA x (by dsimp [x]; omega) hSquare few
        · exact hB x (by dsimp [x]; omega) hSquare few
      · refine ⟨0,?_⟩
        rw [threshold,Nat.add_zero]
        have e : x.primeFactors.filter (0 < ·) = x.primeFactors :=
          filter_eq_self.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
        rw [e]
        omega
    obtain ⟨k,hk⟩ := w
    have loss := shift_loss l n k
    change M+l ≤ Erdos889.v (n+l) k at hk
    exact ⟨l+k,by omega,by omega⟩


end OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1
