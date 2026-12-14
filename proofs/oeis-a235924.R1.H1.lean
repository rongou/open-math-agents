import OMAReductions.R_oeis_a235924_R1

open OMA.S_oeis_a235924

-- The factorial test lets the kernel check primality without trial division up to each square root.
private def trialProduct : ℕ := 0x904d5c061b1d47d9283c3c8277b716f7b79960c245b165676e2b4241233dbde9a0e5bf81e03180ebcd6a28b531aa10767f613ba1a7c271d7efaf8d1f7c9aa7fa97691e47f494ea7b4b78580000000000000000000000000000000

private theorem trialProduct_eq : trialProduct = (129 : ℕ).factorial := by decide +kernel

private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 129 then decide n.Prime else n.gcd trialProduct == 1

private theorem fastPrime_spec {n : ℕ} (hn : n < 130 ^ 2) :
    fastPrime n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ 129
  · simp [fastPrime, hsmall]
  · rw [fastPrime, if_neg hsmall, beq_iff_eq, trialProduct_eq]
    change n.Coprime (129 : ℕ).factorial ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hroot : n.sqrt < 130 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd (129 : ℕ).factorial :=
        Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega))
      rw [show n.gcd (129 : ℕ).factorial = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)


-- Count primes below each required endpoint in segments.
private theorem extendCount {lo hi base total : ℕ} (hle : lo ≤ hi)
    (hhi : hi < 130 ^ 2) (hbase : Nat.count Nat.Prime lo = base)
    (htotal : base + Nat.count (fun k => fastPrime (lo + k) = true) (hi - lo) = total) :
    Nat.count Nat.Prime hi = total := by
  have hcount : Nat.count (fun k => (lo + k).Prime) (hi - lo) =
      Nat.count (fun k => fastPrime (lo + k) = true) (hi - lo) := by
    apply le_antisymm
    · exact Nat.count_mono_left (fun k hk => (fastPrime_spec (by omega)).2)
    · exact Nat.count_mono_left (fun k hk => (fastPrime_spec (by omega)).1)
  calc
    Nat.count Nat.Prime hi = Nat.count Nat.Prime (lo + (hi - lo)) := by
      rw [Nat.add_sub_of_le hle]
    _ = total := by rw [Nat.count_add, hbase, hcount, htotal]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow59 : Nat.count Nat.Prime 59 = 16 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow83 : Nat.count Nat.Prime 83 = 22 :=
  extendCount (by decide) (by decide) countBelow59 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow179 : Nat.count Nat.Prime 179 = 40 :=
  extendCount (by decide) (by decide) countBelow83 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow191 : Nat.count Nat.Prime 191 = 42 :=
  extendCount (by decide) (by decide) countBelow179 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow283 : Nat.count Nat.Prime 283 = 60 :=
  extendCount (by decide) (by decide) countBelow191 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow431 : Nat.count Nat.Prime 431 = 82 :=
  extendCount (by decide) (by decide) countBelow283 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow797 : Nat.count Nat.Prime 797 = 138 :=
  extendCount (by decide) (by decide) countBelow431 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow1087 : Nat.count Nat.Prime 1087 = 180 :=
  extendCount (by decide) (by decide) countBelow797 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow1409 : Nat.count Nat.Prime 1409 = 222 :=
  extendCount (by decide) (by decide) countBelow1087 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow1741 : Nat.count Nat.Prime 1741 = 270 :=
  extendCount (by decide) (by decide) countBelow1409 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow2063 : Nat.count Nat.Prime 2063 = 310 :=
  extendCount (by decide) (by decide) countBelow1741 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow2269 : Nat.count Nat.Prime 2269 = 336 :=
  extendCount (by decide) (by decide) countBelow2063 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow2351 : Nat.count Nat.Prime 2351 = 348 :=
  extendCount (by decide) (by decide) countBelow2269 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow3051 : Nat.count Nat.Prime 3051 = 437 :=
  extendCount (by decide) (by decide) countBelow2351 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow3751 : Nat.count Nat.Prime 3751 = 522 :=
  extendCount (by decide) (by decide) countBelow3051 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow4451 : Nat.count Nat.Prime 4451 = 604 :=
  extendCount (by decide) (by decide) countBelow3751 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow5151 : Nat.count Nat.Prime 5151 = 686 :=
  extendCount (by decide) (by decide) countBelow4451 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow5851 : Nat.count Nat.Prime 5851 = 768 :=
  extendCount (by decide) (by decide) countBelow5151 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow6551 : Nat.count Nat.Prime 6551 = 845 :=
  extendCount (by decide) (by decide) countBelow5851 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow7057 : Nat.count Nat.Prime 7057 = 906 :=
  extendCount (by decide) (by decide) countBelow6551 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow7757 : Nat.count Nat.Prime 7757 = 983 :=
  extendCount (by decide) (by decide) countBelow7057 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow8457 : Nat.count Nat.Prime 8457 = 1057 :=
  extendCount (by decide) (by decide) countBelow7757 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow9157 : Nat.count Nat.Prime 9157 = 1134 :=
  extendCount (by decide) (by decide) countBelow8457 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow9857 : Nat.count Nat.Prime 9857 = 1215 :=
  extendCount (by decide) (by decide) countBelow9157 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow10557 : Nat.count Nat.Prime 10557 = 1288 :=
  extendCount (by decide) (by decide) countBelow9857 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow11257 : Nat.count Nat.Prime 11257 = 1360 :=
  extendCount (by decide) (by decide) countBelow10557 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow11957 : Nat.count Nat.Prime 11957 = 1433 :=
  extendCount (by decide) (by decide) countBelow11257 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow12301 : Nat.count Nat.Prime 12301 = 1470 :=
  extendCount (by decide) (by decide) countBelow11957 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow13001 : Nat.count Nat.Prime 13001 = 1547 :=
  extendCount (by decide) (by decide) countBelow12301 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow13701 : Nat.count Nat.Prime 13701 = 1620 :=
  extendCount (by decide) (by decide) countBelow13001 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow14401 : Nat.count Nat.Prime 14401 = 1686 :=
  extendCount (by decide) (by decide) countBelow13701 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow14969 : Nat.count Nat.Prime 14969 = 1752 :=
  extendCount (by decide) (by decide) countBelow14401 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow15669 : Nat.count Nat.Prime 15669 = 1828 :=
  extendCount (by decide) (by decide) countBelow14969 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow16369 : Nat.count Nat.Prime 16369 = 1898 :=
  extendCount (by decide) (by decide) countBelow15669 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem countBelow16703 : Nat.count Nat.Prime 16703 = 1932 :=
  extendCount (by decide) (by decide) countBelow16369 (by decide +kernel)

private theorem indexedPrime (j v : ℕ) (hv : v.Prime)
    (hc : Nat.count Nat.Prime v = j - 1) : pr j = v := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hv

private abbrev PrimeCertificate (n : ℕ) : Prop :=
  n < 130 ^ 2 ∧ fastPrime n = true

private theorem primeOfCertificate {n : ℕ} (h : PrimeCertificate n) : n.Prime :=
  (fastPrime_spec h.1).mp h.2

private theorem primeChain (j v w : ℕ)
    (hv : Nat.count Nat.Prime v = j - 1)
    (hw : Nat.count Nat.Prime w = (v - j + 1) - 1)
    (h : PrimeCertificate j ∧ PrimeCertificate v ∧ PrimeCertificate w ∧
      PrimeCertificate (v - j + 1) ∧ PrimeCertificate (w - (v - j + 1) + 1)) :
    j.Prime ∧ (pr j - j + 1).Prime ∧
      (pr (pr j - j + 1) - (pr j - j + 1) + 1).Prime := by
  rw [indexedPrime j v (primeOfCertificate h.2.1) hv,
    indexedPrime (v - j + 1) w (primeOfCertificate h.2.2.1) hw]
  exact ⟨primeOfCertificate h.1, primeOfCertificate h.2.2.2.1, primeOfCertificate h.2.2.2.2⟩

private def starts : List ℕ := [17, 23, 41, 61, 83, 181, 271, 311, 337]

private theorem chainOfMem {j : ℕ} (h : j ∈ starts) :
    j.Prime ∧ (pr j - j + 1).Prime ∧
      (pr (pr j - j + 1) - (pr j - j + 1) + 1).Prime := by
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeChain 17 59 191 countBelow59 countBelow191 (by decide +kernel)
  · exact primeChain 23 83 283 countBelow83 countBelow283 (by decide +kernel)
  · exact primeChain 41 179 797 countBelow179 countBelow797 (by decide +kernel)
  · exact primeChain 61 283 1409 countBelow283 countBelow1409 (by decide +kernel)
  · exact primeChain 83 431 2351 countBelow431 countBelow2351 (by decide +kernel)
  · exact primeChain 181 1087 7057 countBelow1087 countBelow7057 (by decide +kernel)
  · exact primeChain 271 1741 12301 countBelow1741 countBelow12301 (by decide +kernel)
  · exact primeChain 311 2063 14969 countBelow2063 countBelow14969 (by decide +kernel)
  · exact primeChain 337 2269 16703 countBelow2269 countBelow16703 (by decide +kernel)

private def fastTotient (n : ℕ) : ℕ :=
  (n / ∏ r ∈ n.primeFactors, r) * ∏ r ∈ n.primeFactors, (r - 1)

private theorem fastTotient_eq (n : ℕ) : fastTotient n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

-- Entry i gives a witness k for n = 38 + i.
private def witnesses : Array ℕ := #[
  7, 13, 9, 13, 5, 25, 13, 8, 3, 4, 11, 6, 15, 16, 3, 4, 15, 6, 28, 21,
  15, 20, 15, 16, 5, 21, 28, 8, 38, 10, 5, 7, 28, 8, 16, 10, 9, 12, 14, 59,
  36, 5, 18, 5, 8, 6, 8, 15, 10, 15, 12, 3, 4, 10, 6, 15, 16, 58, 24, 4,
  20, 15, 16, 3, 4, 4, 6, 15, 16, 34, 24, 64, 20, 7, 7, 5, 24, 58, 8, 8,
  10, 5, 12, 9, 8, 18, 10, 3, 12, 3, 4, 34, 6, 5, 33, 60, 8, 16, 10, 7,
  12, 9, 35, 8, 13, 10, 14, 12, 68, 7, 18, 9, 21, 7, 17, 9, 14, 26, 52, 3,
  4, 48, 6, 27, 18, 7, 52, 9, 44, 5, 15, 16, 8, 42, 10, 20, 12, 7, 5, 9,
  32, 8, 32, 10, 14, 12, 32, 13, 18, 7, 40, 3, 4, 35, 6, 21, 14, 39, 48, 8,
  18, 10, 28, 3, 4, 35, 6, 43, 60, 17, 36, 13, 15, 16, 56, 7, 20, 9, 34, 7,
  24, 9, 14, 36, 26, 5, 14, 30, 8, 12, 18, 75, 12, 33, 24, 17, 78, 34, 50, 29,
  30, 15, 16, 34, 44, 72, 20, 17, 78, 28, 24, 39, 34, 17, 66, 15, 16, 45, 34, 12,
  20, 37, 32, 18, 24, 45, 48, 37, 32, 29, 30, 17, 48, 5, 92, 12, 8, 15, 10, 33,
  12, 21, 20, 27, 48, 94, 24, 17, 28, 17, 60, 29, 30, 57, 40, 6, 36, 15, 16, 63,
  13, 26, 20, 28, 32, 15, 16, 13, 21, 13, 20, 13, 30, 25, 24, 11, 66, 21, 48, 13,
  30, 33, 26, 15, 16, 98, 22, 21, 20, 15, 16, 5, 24, 15, 8, 7, 10, 9, 12, 330,
  24, 17, 14, 26, 30, 28, 18, 51, 30, 5, 114, 5, 8, 15, 10, 15, 12, 22, 20, 42,
  20, 35, 24, 249, 24, 39, 58, 29, 30, 358, 30, 45, 48, 47, 3, 4, 66, 15, 16, 13,
  108, 157, 20, 39, 60, 5, 24, 21, 8, 45, 10, 29, 12, 21, 28, 13, 44, 38, 26, 5,
  28, 33, 8, 21, 10, 169, 12, 15, 16, 19, 28, 43, 20, 5, 42, 35, 24, 17, 10, 39,
  12, 17, 30, 25, 42, 45, 38, 47, 84, 22, 67, 33, 52, 17, 66, 4, 32, 15, 16, 149,
  8, 43, 20, 23, 12, 21, 24, 13, 32, 11, 34, 29, 30, 13, 86, 21, 40, 149, 78, 13,
  26, 21, 28, 15, 48, 292, 26, 21, 28, 9, 36, 13, 26, 6, 28, 142, 36, 25, 18, 21,
  58, 370, 36, 13, 26, 33, 28, 3, 42, 25, 6, 15, 16, 3, 36, 7, 20, 5, 28, 201,
  8, 3, 10, 6, 12, 27, 18, 11, 44, 74, 109, 76, 42, 49, 50, 184, 38, 29, 66, 13,
  37, 170, 93, 5, 171, 188, 8, 21, 10, 5, 12, 4, 8, 6, 10, 315, 12, 226, 62, 14,
  41, 19, 36, 18, 105, 11, 58, 109, 42, 27, 86, 112, 316, 124, 25, 13, 22, 74, 430, 76,
  38, 13, 98, 21, 73, 177, 13, 168, 26, 21, 28, 133, 171, 44, 26, 100, 28, 3, 36, 3,
  4, 19, 6, 23, 36, 13, 69, 26, 73, 27, 42, 101, 125, 21, 39, 5, 55, 19, 8, 100,
  10, 66, 12, 19, 57, 27, 46, 52, 36, 92, 63, 27, 61, 224, 42, 3, 4, 34, 6, 23,
  165, 3, 4, 40, 6, 3, 4, 72, 6, 88, 5, 48, 54, 19, 53, 10, 284, 12, 54, 84,
  226, 27, 46, 60, 93, 13, 232, 89, 304, 150, 13, 110, 38, 21, 236, 3, 4, 196, 26, 201,
  28, 11, 214, 26, 38, 26, 242, 11, 36, 124, 65, 115, 22, 36, 42, 36, 41, 101, 22, 11,
  54, 42, 41, 518, 248, 189, 117, 106, 65, 306, 22, 150, 202, 19, 322, 79, 37, 11, 474, 125,
  202, 27, 268, 104, 37, 3, 4, 201, 6, 104, 75, 112, 38, 101, 61, 11, 57, 82, 29, 101,
  298, 152, 51, 82, 57, 192, 22, 73, 54, 88, 63, 186, 256, 74, 147, 19, 178, 3, 4, 68,
  6, 19, 25, 3, 4, 91, 6, 58, 35, 3, 4, 80, 6, 101, 38, 156, 61, 147, 27, 109,
  38, 44, 266, 140, 438, 52, 17, 50, 322, 11, 54, 83, 77, 102, 158, 3, 4, 109, 6, 156,
  22, 32, 172, 34, 402, 54, 230, 61, 93, 40, 196, 66, 322, 126, 99, 59, 320, 3, 4, 122,
  6, 19, 148, 77, 244, 16, 21, 123, 5, 27, 268, 11, 5, 10, 202, 8, 37, 10, 438, 12,
  38, 36, 22, 11, 202, 99, 220, 42, 128, 214, 504, 53, 276, 201, 22, 87, 54, 133, 178, 171,
  244, 81, 63, 62, 184, 189, 226, 101, 122, 154, 124, 108, 232, 74, 118, 76, 107, 114, 37, 125,
  160, 19, 236, 3, 4, 125, 6, 109, 218, 27, 170, 125, 250, 97, 218, 171, 222, 61, 57, 147,
  38, 186, 228, 119, 63, 41, 218, 41, 25, 69, 230, 129, 192, 77, 37, 69, 54, 76, 378, 55,
  104, 55, 104, 105, 5, 3, 4, 8, 6, 10, 112, 12, 92, 50, 57, 77, 266, 61, 13, 75,
  63, 75, 162, 110, 198, 57, 21, 162, 82, 3, 4, 26, 6, 28, 88, 3, 4, 63, 6, 53,
  106, 36, 25, 239, 76, 29, 100, 29, 74, 93, 33, 53, 156, 122, 110, 99, 110, 199, 64, 177,
  122, 44, 68, 93, 136, 108, 168, 50, 348, 99, 154, 114, 208, 405, 58, 131, 58, 131, 122, 162,
  104, 97, 108, 66, 37, 125, 414, 54, 112, 41, 96, 25, 106, 660, 124, 3, 4, 254, 6, 33,
  126, 37, 25,
]

private def witness (n : ℕ) : ℕ := witnesses[n - 38]?.getD 0

private abbrev ValidWitness (n k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ 3 ∣ fastTotient (n - k) ∧
    fastTotient k + fastTotient (n - k) / 3 + 1 ∈ starts

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedBlock (b : ℕ) (hb : b < 16) :
    ∀ i : Fin 64, 64 * b + (i : ℕ) < 963 →
      ValidWitness (38 + (64 * b + (i : ℕ))) (witness (38 + (64 * b + (i : ℕ)))) := by
  interval_cases b <;> decide +kernel

private theorem witness_valid (n : ℕ) (hn : 38 ≤ n) (hN : n ≤ 1000) :
    ValidWitness n (witness n) := by
  have hidx : 64 * ((n - 38) / 64) + (n - 38) % 64 = n - 38 := by omega
  have h := checkedBlock ((n - 38) / 64) (by omega)
    ⟨(n - 38) % 64, by omega⟩ (by change 64 * ((n - 38) / 64) + (n - 38) % 64 < 963; omega)
  simpa only [hidx, show 38 + (n - 38) = n by omega] using h

theorem OMA.solution : OMA.R_oeis_a235924_R1.H1 := by
  intro n hn hN
  have hfinite : {k : ℕ | P n k}.Finite :=
    (Set.finite_lt_nat n).subset (fun _ h => h.2.1)
  apply (Set.ncard_pos hfinite).2
  refine ⟨witness n, ?_⟩
  obtain ⟨hk, hkn, hdiv, hmem⟩ := witness_valid n (by omega) hN
  simp only [fastTotient_eq] at hdiv hmem
  have hchain := chainOfMem (show p n (witness n) ∈ starts from hmem)
  exact ⟨hk, hkn, hdiv, hchain⟩
