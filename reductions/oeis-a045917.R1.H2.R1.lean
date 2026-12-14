import OMAReductions.R_oeis_a045917_R1

-- Reduction oeis-a045917.R1.H2.R1
-- Credit: @Eloitor

/-!
## Exact Goldbach multiplicities

Write G(m) for the number of unordered odd-prime partitions and C(j)
for the number of m ≤ j² with G(m) = j. The cutoff makes every C(j)
a finite computation. We prove two unconditional results.

* Every level from 2 through 3129 occurs. Squaring the packed prime
  indicator convolves it with itself. No carries affect the digits
  in use. The table stores one sum m per level in 18-bit fields,
  starting at the low end with level 2. Lean checks all witnesses.
* Arbitrarily large levels r have C(r) positive. We count pairs of
  odd primes up to M⁸ and apply the Chebyshev bound for ψ.

The remaining estimates compare four consecutive frequencies. One
bounds the combined share of the lower two from below, the other
bounds the share of the lowest alone from above. Either can hold
for a sequence with gaps (e.g. unit mass at every second level for
the first estimate, every third level for the second). Together
they allow descent from any occupied third level to the second.

See OEIS A045917 (Masad), A352296 and A352298 (Wu). The argument
for large levels builds on rothsa's A053033 reduction.
-/

namespace OMA.R_oeis_a045917_R1_H2_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a053033.R1.lean#L155-L169 (via LTS Wiki)
/-- The number of odd primes up to `N` is at least `π N - 1`. -/
theorem primeCounting_le_card (N : ℕ) :
    Nat.primeCounting N ≤ ((Finset.Icc 3 N).filter Nat.Prime).card + 1 := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE N).card ≤ (insert 2 ((Finset.Icc 3 N).filter Nat.Prime)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        have := hp.2.two_le
        by_cases h2 : p = 2
        · exact Or.inl h2
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
    _ ≤ _ := Finset.card_insert_le _ _


-- At eighth powers, even the elementary bound log M ≤ M is enough.
theorem many_odd_primes (M : ℕ) (hM : 128 ≤ M) :
    6 * M ^ 6 ≤ ((Icc 3 (M ^ 8)).filter Nat.Prime).card := by
  have hp := primeCounting_le_card (M ^ 8)
  suffices 6 * M ^ 6 < Nat.primeCounting (M ^ 8) by omega
  by_contra! h
  have h₀ : (128 : ℝ) ≤ M := by exact_mod_cast hM
  have h₁ : (Nat.primeCounting (M ^ 8) : ℝ) ≤ 6 * (M : ℝ) ^ 6 := by exact_mod_cast h
  have hl : Real.log ((M : ℝ)^8) ≤ 8 * M := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < M by linarith)]
  have he : Real.log ((M : ℝ)^8 + 1) ≤ 8 * M := by
    have hu : (M : ℝ)^8 + 1 ≤ ((M : ℝ)+1)^8 := by
      exact_mod_cast (show M^8 + 1 ≤ (M+1)^8 from
        Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) (by decide)))
    have hh := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < M+1 by positivity)]
  have hi := (Chebyshev.psi_ge (M^8)).trans (Chebyshev.psi_le_primeCounting_mul_log (M^8))
  rw [Nat.cast_pow] at hi
  have h₂ : (57 : ℝ) < M * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  have h₃ : (M : ℝ) ≤ (M : ℝ)^7 := by
    exact le_self_pow₀ (by linarith) (by decide)
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (M^8))),
    mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ 8 * M by positivity),
    mul_lt_mul_of_pos_left h₂ (show (0 : ℝ) < (M : ℝ)^7 by positivity)]

theorem pair_bound (N K : ℕ)
    (h : ∀ m ≤ 2*N, ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card ≤ K) :
    ((Icc 3 N).filter Nat.Prime).card ^ 2 ≤ (2*N+1)*(2*K) := by
  let A := (Icc 3 N).filter Nat.Prime
  let B := fun m : ℕ => (Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime
  let S := (range (2*N+1)).sigma fun m => B m ×ˢ range 2
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun x =>
    ⟨x.1 + x.2, min x.1 x.2, if x.1 ≤ x.2 then 0 else 1⟩
  have hcard : (A ×ˢ A).card ≤ S.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p,q⟩ hx
      simp only [A, mem_coe, mem_product, mem_filter, mem_Icc] at hx
      simp only [f, S, B, mem_coe, mem_sigma, mem_range, mem_product, mem_filter, mem_Icc]
      obtain ⟨⟨⟨_,_⟩,hp⟩,⟨⟨_,_⟩,hq⟩⟩ := hx
      rcases le_total p q with l | l
      · rw [min_eq_left l, Nat.add_sub_cancel_left]
        exact ⟨by omega, ⟨⟨by omega, by omega⟩, hp, hq⟩, by split <;> omega⟩
      · rw [min_eq_right l, Nat.add_sub_cancel]
        exact ⟨by omega, ⟨⟨by omega, by omega⟩, hq, hp⟩, by split <;> omega⟩
    · rintro ⟨p,q⟩ _ ⟨a,b⟩ _ he
      have hs := congrArg Sigma.fst he
      have ht := congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) he
      simp only [f, Prod.mk.injEq, min_def] at hs ht ⊢
      by_cases h₁ : p ≤ q <;> by_cases h₂ : a ≤ b <;>
        simp [h₁, h₂] at ht <;> omega
  rw [card_product] at hcard
  rw [sq]
  apply hcard.trans
  rw [show S.card = ∑ m ∈ range (2*N+1), (B m ×ˢ range 2).card from card_sigma _ _]
  calc
    _ ≤ ∑ _m ∈ range (2*N+1), 2*K := by
      apply sum_le_sum
      intro m hm
      rw [card_product, card_range, mul_comm]
      exact Nat.mul_le_mul_left 2 (h m (Nat.le_of_lt_succ (mem_range.mp hm)))
    _ = _ := by simp

theorem large_counts (K : ℕ) :
    ∃ r : ℕ, K ≤ r ∧ ∃ m ≤ r^2,
      ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card = r := by
  let M := K + 128
  have hM : 128 ≤ M := by unfold M; omega
  have hex : ∃ m ≤ 2*M^8, 2*M^4 <
      ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card := by
    by_contra! h
    have hi := (Nat.pow_le_pow_left (many_odd_primes M hM) 2).trans
      (pair_bound (M^8) (2*M^4) h)
    have h₄ : M^4 ≤ M^12 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp : 0 < M^12 := by positivity
    nlinarith
  obtain ⟨m, hm, hm'⟩ := hex
  refine ⟨_, ?_, m, ?_, rfl⟩
  · have h₄ : M ≤ M^4 := le_self_pow₀ (by omega) (by decide)
    have hK : K ≤ M := by unfold M; omega
    omega
  · refine hm.trans (le_trans ?_ (Nat.pow_le_pow_left hm'.le 2))
    nlinarith

open Polynomial

/-- Balanced packing with base 2^b. -/
theorem pack_eq (b : ℕ) (f : ℕ → ℕ) (d i : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ) f
      (fun e prev j => prev j + (prev (j + 2^e) <<< (b * 2^e))) d i =
    ∑ j ∈ range (2^d), f (i+j) * (2^b)^j := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_two, sum_range_add]
    change Nat.rec (motive := fun _ => ℕ → ℕ) f
        (fun e prev j => prev j + (prev (j + 2^e) <<< (b * 2^e))) d i +
      (Nat.rec (motive := fun _ => ℕ → ℕ) f
        (fun e prev j => prev j + (prev (j + 2^e) <<< (b * 2^e))) d (i+2^d) <<< (b*2^d)) = _
    rw [ih, ih, Nat.shiftLeft_eq, pow_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [add_assoc, pow_add]
    ring

/-- If the low coefficients are small then no carry reaches digit m. -/
theorem digit_eval (P : ℕ[X]) (B m : ℕ) (hb : 0 < B)
    (hc : ∀ i ≤ m, P.coeff i < B) :
    P.eval B / B^m % B = P.coeff m := by
  have small : ∀ k ≤ m+1, (∑ i ∈ range k, P.coeff i * B^i) < B^k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      calc
        _ < B^k + P.coeff k * B^k := Nat.add_lt_add_right (ih (by omega)) _
        _ = B^k * (P.coeff k + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hc k (by omega))
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
    eval_eq_sum_range' (show P.natDegree < m+1 + P.natDegree by omega), sum_range_add]
  have hd : B^(m+1) ∣ ∑ i ∈ range P.natDegree, P.coeff (m+1+i) * B^(m+1+i) := by
    apply Finset.dvd_sum
    intro i _
    rw [pow_add B (m+1) i]
    exact dvd_mul_of_dvd_right (dvd_mul_right (B^(m+1)) (B^i)) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (small _ le_rfl),
    sum_range_succ, mul_comm (P.coeff m), Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (small m (by omega)), zero_add]

theorem square_digit (f : ℕ → ℕ) (b d m : ℕ) (hm : m < 2^d)
    (hf : ∀ i < 2^d, f i ≤ 1) (hs : m + 1 < 2^b) :
    let a := Nat.rec (motive := fun _ => ℕ → ℕ) f
      (fun e prev j => prev j + (prev (j + 2^e) <<< (b * 2^e))) d 0
    ((a * a) >>> (b * m)) % (2^b) =
      ∑ i ∈ range (m+1), f i * f (m-i) := by
  let P : ℕ[X] := ∑ i ∈ range (2^d), monomial i (f i)
  have hc (j : ℕ) (hj : j < 2^d) : P.coeff j = f j := by
    simp [P, finsetSum_coeff, coeff_monomial, hj]
  have hsquare (j : ℕ) (hj : j ≤ m) :
      (P*P).coeff j = ∑ i ∈ range (j+1), f i * f (j-i) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P.coeff x * P.coeff y)]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [hc _ (by omega), hc _ (by omega)]
  have heval : P.eval (2^b) = ∑ i ∈ range (2^d), f i * (2^b)^i := by
    simp only [P, eval_finsetSum, eval_monomial]
  dsimp only
  rw [pack_eq]
  simp only [zero_add]
  rw [← heval, ← eval_mul, Nat.shiftRight_eq_div_pow, pow_mul,
      digit_eval _ _ _ (by positivity), hsquare m le_rfl]
  intro j hj
  rw [hsquare j hj]
  calc
    _ ≤ ∑ _i ∈ range (j+1), 1 := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact Nat.mul_le_mul (hf i (by omega)) (hf (j-i) (by omega))
    _ < _ := by simp; omega

/-- Count both orders, then round up after halving to retain the diagonal. -/
theorem unordered_count (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ i ≤ m, f i = if 3 ≤ i ∧ i.Prime then 1 else 0) :
    ((∑ i ∈ range (m+1), f i * f (m-i)) + 1) / 2 =
      ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card := by
  let S := (range (m+1)).filter fun p => (3 ≤ p ∧ p.Prime) ∧ (3 ≤ m-p ∧ (m-p).Prime)
  let T := (Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime
  let U := T.filter fun p => 2*p < m
  let V := S.filter fun p => m < 2*p
  have he : (∑ i ∈ range (m+1), f i * f (m-i)) = S.card := by
    unfold S
    rw [card_filter]
    apply sum_congr rfl
    intro i hi
    rw [hf i (by have := mem_range.mp hi; omega), hf (m-i) (by omega)]
    split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto
  have ht : S.filter (fun p => ¬ m < 2*p) = T := by
    ext p
    simp only [S, T, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨⟨_,⟨⟨_,hp⟩,_,hq⟩⟩,_⟩
      exact ⟨⟨by omega, by omega⟩, hp, hq⟩
    · rintro ⟨⟨_,_⟩,hp,hq⟩
      exact ⟨⟨by omega, ⟨by omega, hp⟩, by omega, hq⟩, by omega⟩
  have huv : U.card = V.card := by
    apply card_bij (fun p _ => m-p)
    · intro p hp
      simp only [U, T, V, S, mem_filter, mem_range, mem_Icc] at hp ⊢
      obtain ⟨⟨⟨_,_⟩,hp,hq⟩,_⟩ := hp
      rw [show m - (m-p) = p by omega]
      exact ⟨⟨by omega, ⟨by omega, hq⟩, by omega, hp⟩, by omega⟩
    · intro p hp q hq h
      simp only [U, T, mem_filter, mem_Icc] at hp hq
      omega
    · intro p hp
      simp only [V, S, mem_filter, mem_range] at hp
      obtain ⟨⟨_,⟨⟨_,hp⟩,_,hq⟩⟩,_⟩ := hp
      have hb : m - (m-p) = p := by omega
      refine ⟨m-p, ?_, hb⟩
      simp only [U, T, mem_filter, mem_Icc, hb]
      exact ⟨⟨⟨by omega, by omega⟩, hq, hp⟩, by omega⟩
  have eq := card_filter_add_card_filter_not (s := S) (fun p => m < 2*p)
  rw [ht] at eq
  change V.card + T.card = S.card at eq
  have hu : U.card ≤ T.card := card_le_card (filter_subset _ _)
  have ht' : T.card ≤ U.card + 1 := by
    apply le_trans _ (card_insert_le (m/2) U)
    apply card_le_card
    intro p hp
    by_cases h : 2*p < m
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hp,h⟩)
    · have hp' := (mem_Icc.mp (mem_filter.mp hp).1).2
      exact mem_insert.mpr (.inl (by omega))
  rw [he]
  change (S.card+1)/2 = T.card
  omega

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
theorem certified :
    let flag := fun p : ℕ => if p < 3 then 0 else
      if p ≤ 512 then if p.Prime then 1 else 0
      else if p.gcd (Nat.factorial 512) = 1 then 1 else 0
    let pack := Nat.rec (motive := fun _ => ℕ → ℕ) flag
      (fun d prev i => prev i + (prev (i + 2^d) <<< (18 * 2^d))) 18 0
    ∃ table : ℕ,
    ((List.range 3128).all fun i =>
      let m := (table >>> (18 * i)) % 262144
      decide (m < 262143 ∧ (((pack * pack) >>> (18 * m)) % 262144 + 1) / 2 = i + 2)) = true := by
  refine ⟨0xb13031092cb2cad32ab029b0462c9b5b0570bd42361aac8f2ab458aeeea5c92c0122f3a0cbca2d3a2d01136d9eb0fbab2b4c18db2604bf1aac664cb7f30eeed94ba7f06d99e3002ad135ab872ce9a2f0d0da95ab110d7c5af364d9773076eaeba31d1cd665353d0c4bab06d8d261b02fad76a35e08ccc1aa8dcaf5030c00ce29b76ece53ca9a18abdb2fdb4d5db2f6acc13e29e50d7dc35afcd19eb5886cf0aa7ccca9652ed88f3e13166ebe75a538cce8b32424d04d2a17ac86435070c43b2f4aea82a3584ad351aa80aa8c7aacf6bf312a9aeb5c229388ba97add7ac47eb41e89ce2b3dced6c6b436eb9f2ae680d13d35becbf7c30d0ea309adc30d35933b1cd2b2aa3f0b74833d1ae590a96d0cf3f34c38cb68a99becb7aad6aeb731b4b66d1f8aa24ccef429c8eb51d335b8bb00a8d8ecf032d852954c29946c51c2cf2ea093a6f70dbcdb418eb97ab3270cbee2bb42b2dbb3afeb7c7b3810c65eb3a8cba3da97a2a999ade4c8bdd291129eefac466c127b096cb32e33996c172ae57287f7b3744a61d30f3cbfddb32349f58a9aeab3012b6b0b8b7b2280a20330228c0992c3b2cac3b1c2ca13132af0c5c8b19209ee0a41809ebb30e1cb28930c789b02a7c90c9393195ca19a28cf8e3c72e9e6c208b0f2abe5f32a00a8572f2ceaacd2cd8ab8ce25bc08ef0b1e84b9c5a88dec38eac2e0cacb283f2b9eb2f274b6c8a8596a2d5283208d4cabbf6b068a916c8ff730066befca71e6ca8f39324aa7aa68e0bb172387ae310240aef337a5044b1dcab962e2dbba4dcc3782b05cae0627876be57b25149cae27600f820a266e9894249b49ad5a60acc585317049238b159c9d1731bdeb9372d816b83fa8c44bf65bda469db4af99a9c10ad744c3962a85ec04e2f292d288a7114ae6f300848e7131560b1032eb24dbed31146d740300deb2aeaaf4ebdfda63229e86ac13c8aa22da32ad522f328ae0daf1c0875a2eed2ace92b584b9fa2b0e69931a666aba55a0256b69baf1a29a03b63909fd8269b2b73920b5cb45a21462bc4aa617ebd0629f9ac046b0354961e2fb7a95b53101aa8de2d078bfb825b48a9dd2a60c98fd2f922978daeef0add1a9694b4f7a53aab2e32673c847b2f148d495af7d8f1ffbb43ca5acb5c2ebef52b21eb074a2326bb78a5aeeb7842e3cea3c52837a9517a644eb137a9d06ab632d5a09580b239493dcaf0eed03224810b98225a1ca07d2c826b2f9af3beb9732bb249445a8afa8b742ebc6b9912466cba5bab764bbf0ae2c0ae2baefe091cfb1a8e9373aa2e2854d23118a219a4cfcb7fc236049b642bc14a1c72d618754e2b0028ebc2b200b4ebabe6c91322d7dab704ad1fea8d6a8d708860a9c70b64624ea0bb2dae932a17c24252a408aa71aa4e9a3460b887a78eea11aa88fcb0b0b3840aae3a3352ab272b4b290fdacad893eba765a80fe9ea8caac5ad3069652ab16ab533aa4869d44266e2d138a996492d62f6a0930aaa06cbb90a4324b02231ee482a2ab9808f8e24bd0a0b9292209f85aa5769cf19ffe0a16d2709c8dea2d492a804aa44a943e1f536af142ce3eab9f290d68e87a338e7e5422cfe8c7aa970ca057abec695daacd6c981c26976aec1acca0ae243250e730cab566889525ddc8db5a9bf89cea269949c9f26778c760a9784ab362b50c98c131b0ca633aae408ad6a7e529b55232bc9a0b2b70a7c12a9d8aacf0a6f1681dfa5da0778fa2ea2a9ec25e5489672b99eac9e216069c88a65f28a392a3b4c2c8a2c2c84122a1209b4da20b08a6da78589fb29e744991b2a69086f1268fe88fe27a92a10bab41c90ba259fea264a1af2a668258b4aafeb0cc6d486a1a20a90b2778687c3217aa9c63286a49157aa62a8653aaef49535aaf969490a16d8985826f8e861f2a828a9b7a6b92a80c29c528610294f08725a59c2aa4da8c80a6e02a648a48f9fd6a878eaa9cca0c0a62e6c01e24d92924f2925ca87e23c5893469e32aa6c9a9ee69e4326796a77620ea4960f2a12684e4212be8239a25f6a6b327ff691aa27fba90b2a452297e7a963a96e8a7402a606a860e92401dfe2a3459f2c0830b9e8169fe723e56910525986984929484a4b522a4c819c20dd282051fc98826e236b89382a639a7ce4a3b0e72a3a7edc8c89a37c68c28241bc837c20328979ca0d008c8224c0c9f43aa39ca3981f87e9058a565c8061245f48d271e5faa50f2059e8f3424bb29b11a33ac81d0a55a8a32f2477a946b1da249c1827f428e0fa62149eca282c67ebd28884949fa2524856b1fe3c9dc3a76787e88a00b270cb22e2a94f22789489761f4649ed925b66a8dca7ab0a53626d187b752592c9cbd204cc7b04a2b966e89a22908f9d1c3fe7ef19d7ae92221f7ac9c8ea6b029a29278ca7db6ad06692e526f348cc4265209dbc25f627968216f69c5b99f147bde1dbc893919f11cb2c9a05f88851a090499f49f1ee86d3270ba7b40a2bd29acb1b1206a06a8cce8b651eea66ff925a769616a122887d21b53a83299ec308eda2277c87349d394a8ff22830afb31e3fc946f9b04e96781eb5e8bf3a3e1a93211c4d08a751e8e8928b25d4688591e67284c622470654f2358c89f5a5ad094549e4ce77c42288a96ff22d5893f3240cc7726a08c86f901d6dc91f51cea8a9502479894dba5c747a76257c4782d252d8775b1d88094d4219c6959ea11ce7582a16ba6aa422edeab1e249f08e00a9d0c8de2a4dec726f2540490241e258813a9fd2e7ed3a53e6b5b024cdea64724aa488772497889281f2de92cea36f47861a8da078871ffc286791c74680071d95293a0a33168ee92049087781cf7a7f969d466a501a3a48818d23d0c84289fe787447a010c811ca0fee74131cdd6922e20b3e7ef91c5a2888da13ea72d82185e9b1f19fe68d379c81874b0a0ec2859821b108f0720d787d5ca8a0489a328fc2711da28c69fe123f4673411a4d2972f202ec7f352162485549df887d0a1960e827d1b1f287cdabaee719d1d15a8263a2caa82b921dfe651aa158e8d5ba31368a8b984027096a1fc08a48241fe84bea362e6ced1bd6e7ac89ac3462a49ef1e87ca9b7b07062282fc8a662308288ab9e88e6db79d22c896e9ec6c792c1f194634223e8c9feb9e9066fc4a1e9457fa9f5546baa9bbca75f31b9546f271ecae8b999b8826cb11b3967eae1dbaa800e9a748785a1f0a483b39e61888e796a946d831a05e89c121a3e7dcd20bb671e0a22726b7622e787a851f00e6a6fa20ce78bba058080f720e0e65b81a8ec5c7da0d3c863597afc816f210f0853e1e780699d9d84488069eae068cb9af7c83f41bdc2aa659d3ee5ffa1d9166de49a5a48086a10c66b419fdc477ad9d2a482939dd12619e1cec672ba1a2f284d520b98825f20e4a728d1b8467dfa1d6be80ac1d0a6718e1d9ca7267a1156686298c367ee2956e480221d3b264141d010668a2092261699ce3078031c70a9e7d9939881859a0b895761fe967c0b1fa40895c9cd9aac5d9dc2271701e41a6e731f71681589cce67f69997b27a9b99afa648c1d826705a9a40077cb968f0605b9988473051f590599e9eae6675c19c9e90169d02e7a8c9e8ca7ca11b4fe5d4f9c5fc7f0821f606448992c670789f9e66bf59f6807df29dcee5e2198b647bd6976107cdd18f7e7ec4991f4720d9eb7c6c9a9fad66f97980ba5e561ee7c6ed4989c07c921f9aa7d6d1825e5f5c9abf879c21ee88781e1e94263ab1833067981a6d078b41e9126ec59e45670711def261d29a4785f2814dde60631e3a87bcf1e4ec629d1dde46aab9e54c78769cb9c89da9ac1673fc9e5be79ef1e2b277a61a43c623b9a964620717bce686a2244c61f81c89663b59d718667b17f1667729cd5e6ba31bf6c7be89a5866c9317a2a6bc898f9c73cf9be9a75559b44a83e81bed67087a835078f794a965f911bc4275fa972c874da977b476e31cc8c6da8932cc6b94209105db8940be6720198a276b61a5fe6a159cbd86ecd1640459359847a85621bf905b429cdf46bfd15ca261a59746c5ad99ac8e687199c626d291a7846cc617052964f9c5845be0170ac5bab990e65b77160bc5f64144d870579c30e70081be7c703c9b8a066fa9b300713e969c259d318e525d2298f247f5016f626ae79b3f0624327ec472c91b5ee53ac15e46828d98bbe5a07965a8642a9a20270a59b9726be6935426e5f99a64649b197766f1f9ba8058981784a67a71f0c868ac241e05e1a15d7460091bfc670f81c9684ef49a49654e71efcc6aed93fec6e191b40e60ae17a84534315afe63ba1b35a64c09b15c5dc799b78659a15a2c6bee1a02254499af526d5d958886180152ca6b1c157b66bd79d2448c7619d3454151e132639c182f45ae1151f85db11a7fc69079836c64411734065131b2a66ab31f2ea5cee13e6653ca15ea0681018e8e551b967a6698e986d2523c9a928777a9827c6ea917cdc67459b01258f21c8c06987197d05b3396e185ba41a27a769e19eba579914b6865fb9fb365a8e9a36a62fe999aa6826989848200937b86691929c659449a20850cd177605271184b6530e97c0a45ee96170516a95b586a609ab0e638597e80668296f265101942625b4a19e065f20920c0632d1627e59e21879e5b2493d765a439917c62e8141906045148b6519f166025b0696134493695978542b98fd864d71896c4e2293ca45da99c5f6591f1726e633314c9462ce97028620e928224be112eb263499347064051559a47fb98f424fc69395c58bd9582e5c41973f44e8b9856a5fa6162064ec018cae58a71339e614b905ae711f151bc6081156a85c509b1c860541766a4738908f65f551845c76da136144c7e930565d8b968965e7b97f525514164405ee91591e548d1755c5ae891b025613116e85cf110eb457f3115445d4093fb06cd096b484f47166985c761424449021775a60a20ea9c4b0f128f45e3f92b6a5d661707042a6970e85cb9925ac475e16abe58459590051db16d46511f946045cd795bb257af936c85be796cb0462312d0e62c41a382545e977005262140fa4899142f84ed69275052e1942da47929438e559391a305a961568a5aac96a1c57cd91ca64daa921924bbb9267e4ea21233667cf8f5466708161ac5a7814cb258d4161525a6191f1c546791bd455d8963144e13952ac4f3099512458598d5c55cf934164dfd142bc543a963e642091604458db9112a3f2a1287c4fb015d1a4c8d921744c609195e5194912ce4e4f90d104bb4135603ce895db05665941723ec10fff0578714dc0447f133bc55de95e8254c913e0c4e7c95414573f13ac454ba183d856a0151445028146f4430f944f64b16913a0528793c0e552310c2056a194f0a451c9357e50a010b6c507a904dc60be9835a5a9013f743e58151624c3f9453251a991e2c41d48fe4c533b9691a4b0791a4e48d5143ac4fd5900c24272115264acb94b2c4c429413c52bc135f649b611e6847dd9220a50f295d2050731309246d712a5c435a9449c49200fa3241029033841be102664ecf13d943e23919d64c77101943b44938e4464110ad63ed78dff25b03929e448199244448eb913dc46620ff1e59be12ffc4d941383644bb0e1964d9a0fbd63a728ede447b80f1fe50118f6ea476d111484245102fc4d2b13b1e33e290ffe581a1048246b90f2d04d6e92f0c45060df204dc1122104ae995936448e0ca9e48fa927aa3c4b120fc4a268eeb63adb8e8f84d238f7bc47ce91efe44ef92cf0447795bca389a0e4de3624104644b000f05a526690608355210fa4453a92f66498910af43f7c924f8368d10086450791b7a3fcf129304567901d0477c1078e443b91ef2540a8e40c4e180e82645ab16038431e94ce23e761213851150e6823b4c10cd4440e9253440921317c474791fb2469b11f94400390cf248dc921ec4f1e8f23a3f9a906bc38ce8ee7a424c9158044d90f8ca31a10d61a46d58ff00396c0d12e45c90dcaa450d8db0636588f7803f390dbd847130f63638310de4e4dc4121e648211132242c491274407b95a203cc30d7be351d8ebe635bb113283d428dc6e3b088d3a442900dd7c2d5290c5c38c71341c3c2d0fd5c45588fb9a36768f3c032dc0f7263a021327843878e952437110ba82ffd0c33c42978e6be42798e51a3e430ea7e43050fdce395d0e1782f5f8db2451330ab723fd68d05c34b48cd14390a9011c33ae10c023f9d904be379b0eb1439210f078404e8fbf438b80df023f1b0b4783eb98f87055711004a324613e183ed00ee3e32730c8283e3a102a233798fbb83c528e60a33cc0f7da40fb0f79e40ae8fb2230318bb083e508f7683cd98c40e2f2b0f03c35d18ecd63c348c7563dab8f32a323e8e880316c8dd223d158d23c38388f6903d248e11e3d4a107d036d80d6ce397390d8e36150f096309a8ee9839fa910d63b970e8ce3af20f168314e8dea832eb0e9e8436e0e7362aa80ee2037ed8b89226598b96439dc906fe37f20e13c3c408d0d42fc88a26c30fc0cf12394c8e3d032988d32637e60ebaa2e158bbda2d870e2144ab98d7282e8d8e3ee2a738a75836630b6ee31218b3a62df00dfd42c178d52a38568cc2438400da52387c0b2d4377d0d4ee2bae8d8cc30a99194634ad0bec827fd90290324d9072838040af8c31e48df5c35430fb2e31830d5c02eba8c01233d38dbba35610dae82c4c0c7742a0a8ade82b110d3e03c8a0a6862f3a0d674336f0c15c26f70af5035778d1582b458dadc306d8c17a37548a8fc34968b1e436e70b5c233810a4102ed88a7942938890602e518bf5e34c38c08a34788c13e34710bbb0310b0a5b42b6b0be6e325c8b6d025530fc4828cf8c87c32c58b32e32fb8ca802c2e0b09a31968cabc32280a0c827600c5763ac80acbc30408b3c431b00caf826250c5ee31560ae0631b78b694311a08aa22e338c37830ba0a64a2b098c030268e0c95425bc0a8de2e7e8b23e2a468e29230f48b34c30ed0c2882fd30c6a22b5489cae25f08bbbc2f580d83c2e950875a2f328961e1d538bc163547891322c8808c4624ea08ebc28488bc5225b48b5a42f7d8a5002cad8a55a2ec989fd826d90947a2a5588b7429838b4b42a4e08d1824b58920434758b76635130cf0c2d4b0a9ec2c358d00824bd0ac80291a8af0e2b5c0a608293107e5426fe8b5fe21048ad401ffe0aef6279c09588326889ab0260708f8e2bb909cea31620e93a223f8adca220b0aafa26688a7b22274085b621a20aa822715093c62b3b0a320267788f16347b8a15e242e8a2182b30891aa2a5d0c48c2616086101f6087cb0281b8819c2bed8952e24900826e2a8888c82213907f26295e0bc04253c8a0322b650a2e420328a14026d1883402abb89a1a28f50a10424db0a51e20df0a2c6255a8a2a82229089762d3f08b38270609d9e288489e3425cb098ee25e90976e233109aec30e70879628278918c23b686c481ec30a68c205f89b281ef787a3a260e88d7226b38a08c2b06871341cea88b561df10a2c02afd8925e20c106f9024540922e1d8809510203a0963c224a06d1a1e9d86aa4215e88124249f07206208c8900629ac08d3622b78747c1e2587d0a2c9a08cdc1f3b087f021de09fa218d0870621da608ee622b0077e223a488e26262f872d8230286dec21b1081ba21cf0886823d90a92021b88846c210f06ebe1fe007b8425a7069d22163083be269885ffa214807eae1eff07dbe1c63870bc1c0986b7621ed094f821a9882e6193987dfa1a0b88016186786900168f05d841c5c0828c19a2876d41905072ba1bb707c381d01077881e52872421f7708d961bcd87d641d808627019e60964820c58691e1f2487f4423c4075c61e4385f2817958735022938781e1b0a869b4155407a941d1007a1c1abf874221bf90771019c80751216c3861f822158767a1e34868a61fd7069961c9f86b94144d866121e1e071ac165a86cc6212e870081ab806f5414eb05e7416f80711615f18732c1b8587ed21b300589821e706dce1c2006b3a15bd06b581af405f641a7f068ac1b82864321b8a066de1860058f218c18547e1a7c06ca217e808b3e14b685fbe120c065f41768856221cff8655e15b5859e219de86522173b85dd812a984dee1ca10610818a385064159787428134705b4a1993881cc14820646e1c620673217f70645013e485b6812de06090131286c1e166985fa6183a85f461815045ba1bcf05d6613b004db21e1984fec164405c1c14a004902171d85c940fca8475e15cc05a7816f084ea216b485a5a18f0063ea0fff054f6193385bb614e38526215e2856a019638571210d10468c142f8567615db0497a12ed04416113a05352157204ac417f405940140a0530414af0430815a6854240f960529e14cd05442154c8531611e685460106805b62118503cb418d505046174185c3416ce041be1033847b81114851cc13b784fce116704506131a048a811b9865820ef8836241123846621338048c6133f84a100e8f84a8812f3054a812fc04a2e0d54848120ec404d76127f84182121b043620e2683b4c11c1045600f618396c102483e760f258477c10b30457e10b184f14115083dc2118c836f6102c043f80f3c042ea111c039c6105185c460e7903d5c103b03c1e0e2e032dc0b478320a0ceb851a8135184956122b832460f6903d2c0eda8385e0fe103d0e0bb0850220cf302f940f8703c780f8e842f00d98034da1485030fc0f16835700c4e0496e0c1982aa80eb5039a80ccd83af20d7a0367e0dea83c600e9e838d60ece82b7a0ce402c4c0d02031ce0e4c030c00d90838220bce829d60dcc835ac0f37834bc0d15831b00d3e034440cc602832090602eec0b9a03f6c0c99025bc0a41031740b0b8310e0b74834d40c378268e09d8041d00c03030a20aa282f1c0e4f02fee108c030480c8d027f608d18292209ab02d5a0d2a824ea0bbf82cc40958827d80b5e01ffe0a21829820a9382ac60a8c026160a84825da0c24021a2089d0297c0a2a82f400a05039240ad401f2c08c282184083402e6e09ba01b120796826ca0e400249009c9022ce09150263408e801be40942022b0093301cb60949823dc076201da608fe826e20859822ec08ef8223807bc021fc065b8210c069001fe00a3f81cf2098402592079e0212a06db01fa407170207c07f08209407a581de20787817ca095e81ed207d2815540735016f8085381d2e077701c98067201b8a075a81ed8081481af406ae01626071e8173409de01c0207a101482078c0260a05dd818d80654017e805b68120c04b781944064681644062e813b0064c817160880818240898817700573013ce052801662056b81590044e81abe054d8165004d5814dc041a0157203e58167a05c88146404dd011ee05bc8151806d800df205c701338048a812c003b101266040b0172803de01386043f80ff0054900f3c040380c4e041280e2e05538159603c78118e042f00ee2047880aaa0459011ac038400e6a036600b7c03db00ce4035700fc0030c00b9a034f8090602fd009d803e280b2202b200e04029400fa2034980ae6036a80bfa02b500a8c027d80a32020d00dce0285009240267008e801d8808ac02c580a80026b808ca01fe007da01a4007bc01e000a5c021c006ae02310067201c2009cc016f80618018d80738017e804ec01770052801950063c01da0061201590050a015a804740106805ee0133804380145803de00d20059a011b8038400e70036600f00030c00e8803f0009d8040e00ac8031e00b28036c00bd0031800a8001fe008e801a40078001ce00618024000840014a007680168004b001440034800f00048000f6003a800b4002a0007800240007200168005400138003c000c0002200058000a, ?_⟩
  decide +kernel

theorem flag_spec (p : ℕ) (hp : p < 262144) :
    (if p < 3 then 0 else
      if p ≤ 512 then if p.Prime then 1 else 0
      else if p.gcd (Nat.factorial 512) = 1 then 1 else 0) =
    (if 3 ≤ p ∧ p.Prime then 1 else 0) := by
  by_cases h : p < 3
  · simp [h, Nat.not_le.mpr h]
  have h₃ : 3 ≤ p := by omega
  by_cases hs : p ≤ 512
  · simp [h, hs, h₃]
  have ht : p.gcd (Nat.factorial 512) = 1 ↔ p.Prime := by
    change p.Coprime (Nat.factorial 512) ↔ _
    refine ⟨fun hco => ?_, fun hpr => hpr.coprime_factorial_of_lt (by omega)⟩
    have hl := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hco
    by_contra hn
    have hu := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 513 ≤ p.minFac by omega) 2
    omega
  simp [h, hs, h₃, ht]


/- Verify the table using only the specification of the prime indicator.
Keep the packing abstract so rewriting never expands the large integer. -/
set_option maxHeartbeats 1500000 in
theorem table_correct (flag : ℕ → ℕ)
    (hs : ∀ i < 262144, flag i = if 3 ≤ i ∧ i.Prime then 1 else 0)
    (cert :
      let pack := Nat.rec (motive := fun _ => ℕ → ℕ) flag
        (fun d prev i => prev i + (prev (i + 2^d) <<< (18 * 2^d))) 18 0
      ∃ table : ℕ, ((List.range 3128).all fun i =>
        let m := (table >>> (18 * i)) % 262144
        decide (m < 262143 ∧ (((pack * pack) >>> (18 * m)) % 262144 + 1) / 2 = i + 2)) = true)
    (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ 3129) :
    ∃ m : ℕ, ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card = k := by
  let pack := Nat.rec (motive := fun _ => ℕ → ℕ) flag
    (fun d prev i => prev i + (prev (i + 2^d) <<< (18 * 2^d))) 18 0
  obtain ⟨table, ht⟩ := cert
  have hw := of_decide_eq_true (List.all_eq_true.mp ht (k-2) (List.mem_range.mpr (by omega)))
  let m := (table >>> (18 * (k-2))) % 262144
  change m < 262143 ∧ (((pack * pack) >>> (18 * m)) % 262144 + 1) / 2 = k-2+2 at hw
  obtain ⟨hm, he⟩ := hw
  have hf : ∀ i < 2^18, flag i ≤ 1 := by
    intro i hi
    rw [show flag i = _ from hs i (by omega)]
    split <;> omega
  have hd : ((pack * pack) >>> (18 * m)) % 262144 =
      ∑ i ∈ range (m+1), flag i * flag (m-i) :=
    square_digit flag 18 18 m (by omega) hf (by omega)
  rw [hd, unordered_count flag m (fun i hi => hs i (by omega)),
    Nat.sub_add_cancel hk] at he
  exact ⟨m, he⟩

theorem finite_counts (k : ℕ) (hk : 2 ≤ k) (hle : k ≤ 3129) :
    ∃ m : ℕ, ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card = k := by
  exact table_correct _ flag_spec certified k hk hle

/-- For four consecutive levels, the lower two together account for
at least 3/8 of the sample whenever level three is occupied. -/
def H1 : Prop :=
  let G := fun m : ℕ => ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card
  let C := fun j : ℕ => ((range (j^2 + 1)).filter fun m => G m = j).card
  ∀ k : ℕ, 3129 < k → 0 < C (k+1) →
    3 * (C (k+1) + C (k+2)) ≤ 5 * (C (k-1) + C k)

/-- An upper bound for concentration in the lowest of the four levels. -/
def H2 : Prop :=
  let G := fun m : ℕ => ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card
  let C := fun j : ℕ => ((range (j^2 + 1)).filter fun m => G m = j).card
  ∀ k : ℕ, 3129 < k → 0 < C (k+1) →
    8 * C (k-1) < 3 * (C (k-1) + C k + C (k+1) + C (k+2))

theorem main : H1 → H2 → OMA.R_oeis_a045917_R1.H2 := by
  intro hlow hpeak k hk
  by_cases hs : k ≤ 3129
  · exact finite_counts k hk hs
  let G := fun m : ℕ => ((Icc 3 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card
  let C := fun j : ℕ => ((range (j^2 + 1)).filter fun m => G m = j).card
  have down (j : ℕ) (hj : 3129 < j) (h : 0 < C (j+1)) : 0 < C j := by
    have hl : 3 * (C (j+1) + C (j+2)) ≤ 5 * (C (j-1) + C j) := hlow j hj h
    have hu : 8 * C (j-1) < 3 * (C (j-1) + C j + C (j+1) + C (j+2)) := hpeak j hj h
    omega
  obtain ⟨r, hr, m, hm, he⟩ := large_counts k
  have hit : 0 < C r := card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩⟩
  have descend (d : ℕ) : 0 < C (k+d) → 0 < C k := by
    induction d with
    | zero => exact fun hh => hh
    | succ d ih => exact fun hh => ih (down (k+d) (by omega) hh)
  have hc := descend (r-k) (by rwa [Nat.add_sub_of_le hr])
  obtain ⟨n, hn⟩ := card_pos.mp hc
  exact ⟨n, (mem_filter.mp hn).2⟩

end OMA.R_oeis_a045917_R1_H2_R1
