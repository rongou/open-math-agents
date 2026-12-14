import OMAReductions.R_oeis_a373421_R1
import Mathlib

/-!
# Practical numbers plus pentagonal numbers

The exceptional integers have natural density zero. The proof builds representations in
every sufficiently large split residue class modulo each prime at least five, then uses
the Chinese remainder theorem to bound the density of the exceptions. It also gives
explicit thresholds for three classes modulo seven and handles square discriminants.

The practical-number and smooth-modulus lemmas below are adapted from @timzbinden08-afk
(oeis-a373421.R1.H2.R1.H1) and @jh005479-sudo (open-math-agents PR 128335).
Margenstern's multiplication lemma also appears in Somu and Tran, JIS 27 (2024).
-/


namespace OMA.R_oeis_a373421_R1_H2_R2

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalPentagonal
open OMA.S_oeis_a373421

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

theorem practical_smooth (a b : ℕ) (ha : 1≤a) : IsPractical (2^a*3^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have H : 2 ≤ 2^a*3^b := by
      exact le_trans (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ha))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have H' := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ih.1.ne')
    omega

end PracticalPentagonal


namespace PracticalPentagonal
open OMA.S_oeis_a373421

theorem even_index (x : ℕ) : polygonal (2*x) = x*(6*x-1) := by
  unfold polygonal
  rw [show 3*(2*x)=6*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(6*x-1) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 1≤6*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring

/-- Even-indexed pentagonal numbers permute the residues modulo any 2-3-smooth modulus. -/
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(6*x-1)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 6*((x+y).val:ℤ)-1
    have h2 : IsCoprime z 2 := ⟨-1, 3*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 2*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 6*(x+y)-1 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(6*(x.val : ZMod t)-1) = _
  rwa [ZMod.natCast_zmod_val]

end PracticalPentagonal

private theorem p373_small_balance (p x : ℕ) (hx : 0 < x) (hxp : 2*x ≤ p) :
    ∃ j : ℕ, p ≤ 3*(2^j*x) ∧ 3*(2^j*x) ≤ 2*p := by
  have hexp (n : ℕ) : n+1 ≤ (2 : ℕ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have hlarge : p ≤ 3*(2^p*x) := by
    have hle := Nat.mul_le_mul_left (2^p) hx
    simp only [Nat.mul_one] at hle
    have := hexp p
    omega
  suffices h : ∀ n : ℕ, p ≤ 3*(2^n*x) →
      ∃ j : ℕ, p ≤ 3*(2^j*x) ∧ 3*(2^j*x) ≤ 2*p from h p hlarge
  intro n
  induction n with
  | zero =>
    intro h
    exact ⟨0, h, by simp; omega⟩
  | succ n ih =>
    intro h
    by_cases hn : p ≤ 3*(2^n*x)
    · exact ih hn
    · refine ⟨n+1, h, ?_⟩
      rw [pow_succ, Nat.mul_right_comm]
      omega

theorem p373_balance (p d : ℕ) (hp : 0 < p) (hd : 0 < d) (hdp : d < p) :
    ∃ j : ℕ, p ≤ 3*(2^j*d % p) ∧ 3*(2^j*d % p) ≤ 2*p := by
  by_cases hhalf : 2*d ≤ p
  · obtain ⟨j, h₁, h₂⟩ := p373_small_balance p d hd hhalf
    have hlt : 2^j*d < p := by omega
    exact ⟨j, by rwa [Nat.mod_eq_of_lt hlt], by rwa [Nat.mod_eq_of_lt hlt]⟩
  · obtain ⟨j, h₁, h₂⟩ := p373_small_balance p (p-d) (by omega) (by omega)
    let x := 2^j*(p-d)
    let t := 2^j*d % p
    change p ≤ 3*x at h₁
    change 3*x ≤ 2*p at h₂
    have hx : x < p := by omega
    have ht : t < p := Nat.mod_lt _ hp
    have hsum : x + 2^j*d = 2^j*p := by
      dsimp [x]
      rw [← Nat.mul_add]
      congr 1
      omega
    have hmod : (x+t) % p = 0 := by
      change (x + 2^j*d % p) % p = 0
      rw [Nat.add_mod_mod, hsum, Nat.mul_mod_left]
    have heq : x+t = p := by
      have hdiv := Nat.mod_add_div (x+t) p
      rw [hmod, Nat.zero_add] at hdiv
      have hpos : 0 < (x+t)/p := by
        by_cases hz : (x+t)/p = 0
        · rw [hz, Nat.mul_zero] at hdiv
          omega
        · exact Nat.pos_of_ne_zero hz
      have hlow := Nat.mul_le_mul_left p hpos
      simp only [Nat.mul_one] at hlow
      by_contra! hne
      have hlt : x+t < 2*p := by omega
      have hbig : 2 ≤ (x+t)/p := by
        by_contra! hs
        rw [show (x+t)/p = 1 by omega, Nat.mul_one] at hdiv
        omega
      have hb := Nat.mul_le_mul_left p hbig
      omega
    exact ⟨j, by change p ≤ 3*t; omega, by change 3*t ≤ 2*p; omega⟩

theorem p373_hit (p w : ℕ) (hp : 0 < p) (hw₁ : p ≤ 3*w) (hw₂ : 3*w ≤ 2*p)
    (a s : ZMod p) :
    ∃ i : ℕ, i < 2*p/3 ∧ (s + (i : ZMod p) = a ∨
      s + (i : ZMod p) = a + (w : ZMod p)) := by
  have : NeZero p := ⟨by omega⟩
  let c := (s-a).val
  have hc : c < p := ZMod.val_lt _
  have hcast : (c : ZMod p) = s-a := ZMod.natCast_zmod_val _
  have hs : s = a + (c : ZMod p) := by
    rw [hcast]
    abel
  have hp₂ : 2 ≤ p := by
    by_contra! hh
    have h : p = 1 := by omega
    omega
  by_cases hc₀ : c = 0
  · refine ⟨0, by omega, Or.inl ?_⟩
    simp [hs, hc₀]
  · by_cases hcw : c ≤ w
    · refine ⟨w-c, by omega, Or.inr ?_⟩
      rw [hs, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hcw]
    · refine ⟨p-c, by omega, Or.inl ?_⟩
      rw [hs, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hc.le, ZMod.natCast_self, add_zero]

private theorem p373_log_irrational : Irrational (Real.log 2 / Real.log 3) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq' : (q : ℝ) = Real.log 2 / Real.log 3 := hq
  have hn : (0 : ℤ) ≤ q.num := by
    have hp : (0 : ℝ) < (q : ℝ) := hq' ▸ div_pos h2 h3
    rw [Rat.cast_def] at hp
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact_mod_cast ((div_pos_iff_of_pos_right hd).mp hp).le
  rw [Rat.cast_def] at hq'
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.den : ℝ) * Real.log 2 = (q.num.toNat : ℝ) * Real.log 3 := by
    have hh := (div_eq_div_iff hd.ne' h3.ne').mp hq'
    have hhN : (q.num.toNat : ℝ) = q.num := by exact_mod_cast (Int.toNat_of_nonneg hn)
    rw [hhN]
    linarith
  have he' : (2 : ℕ) ^ q.den = 3 ^ q.num.toNat := by
    have he'' := congrArg Real.exp he
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)),
      Real.exp_log (by norm_num : 0 < (3 : ℝ))] at he''
    exact_mod_cast he''
  have hf := congrArg (fun n : ℕ => n.factorization 2) he'
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  rw [Nat.factorization_pow_self hp2, hp3.factorization_pow] at hf
  simp at hf

private theorem p373_add_dense (A B ε : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hirr : Irrational (A / B)) :
    ∃ T : ℝ, ∀ x : ℝ, T < x → ∃ i j : ℕ,
      x ≤ i * A + j * B ∧ i * A + j * B < x + ε := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr hirr
  obtain ⟨d, hdI, hdG⟩ := hd.inter_open_nonempty (Set.Ioo 0 ε) isOpen_Ioo
    ⟨ε / 2, by constructor <;> linarith⟩
  obtain ⟨u, v, huv⟩ := AddSubgroup.mem_closure_pair.mp hdG
  simp only [zsmul_eq_mul] at huv
  obtain ⟨N, hN⟩ := exists_nat_gt (B / d + 1)
  let K : ℕ := N * (u.natAbs + v.natAbs)
  have hu : -(K : ℝ) ≤ (N : ℝ) * u := by
    have hu' : -(u.natAbs : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast (show -(u.natAbs : ℤ) ≤ u by omega)
    dsimp [K]
    push_cast
    nlinarith
  have hv : -(K : ℝ) ≤ (N : ℝ) * v := by
    have hv' : -(v.natAbs : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (show -(v.natAbs : ℤ) ≤ v by omega)
    dsimp [K]
    push_cast
    nlinarith
  refine ⟨K * A + K * B, fun x hx => ?_⟩
  let y := x - (K * A + K * B)
  have hy : 0 ≤ y := by dsimp [y]; linarith
  let q := ⌊y / B⌋
  have hq : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg hy hB.le)
  let r := y - q * B
  have hr0 : 0 ≤ r := by
    have hf := (le_div_iff₀ hB).mp (Int.floor_le (y / B))
    dsimp [r, q]
    linarith
  have hrB : r < B := by
    have hf := (div_lt_iff₀ hB).mp (Int.lt_floor_add_one (y / B))
    dsimp [r, q]
    linarith
  let k := ⌈r / d⌉
  have hk0 : 0 ≤ k := Int.ceil_nonneg (div_nonneg hr0 hdI.1.le)
  have hk₁ := (div_le_iff₀ hdI.1).mp (Int.le_ceil (r / d))
  have hk₂ := Int.ceil_lt_add_one (r / d)
  have hkN : (k : ℝ) ≤ N := by
    have h := div_lt_div_of_pos_right hrB hdI.1
    dsimp [k]
    linarith
  let i : ℤ := K + k * u
  let j : ℤ := K + q + k * v
  have huK : (0 : ℝ) ≤ K + (k : ℝ) * u := by
    by_cases h : 0 ≤ (u : ℝ)
    · have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk0
      positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hkN) (neg_nonneg.mpr (le_of_not_ge h))]
  have hvK : (0 : ℝ) ≤ K + (k : ℝ) * v := by
    by_cases h : 0 ≤ (v : ℝ)
    · have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk0
      positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr hkN) (neg_nonneg.mpr (le_of_not_ge h))]
  have hi : 0 ≤ i := by dsimp [i]; exact_mod_cast huK
  have hj : 0 ≤ j := by
    have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    have : (0 : ℝ) ≤ K + (q : ℝ) + (k : ℝ) * v := by linarith
    dsimp [j]
    exact_mod_cast this
  have he : (i.toNat : ℝ) * A + (j.toNat : ℝ) * B = x - r + k * d := by
    have hiR : (i.toNat : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi
    have hjR : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
    rw [hiR, hjR]
    dsimp [i, j, r, y]
    push_cast
    linear_combination (k : ℝ) * huv
  have hkR := (lt_div_iff₀ hdI.1).mp (show (k : ℝ) - 1 < r / d by dsimp [k]; linarith)
  refine ⟨i.toNat, j.toNat, ?_⟩
  rw [he]
  exact ⟨by change r ≤ (k : ℝ) * d at hk₁; linarith,
    by linarith [hdI.2]⟩

theorem p373_dense (m a0 b0 : ℕ) (hm : 0 < m) (c : ℝ) (hc : 1 < c) :
    ∃ T : ℝ, ∀ X : ℝ, T < X → ∃ i j : ℕ,
      X ≤ (2 : ℝ) ^ (a0 + m * i) * 3 ^ (b0 + m * j) ∧
      (2 : ℝ) ^ (a0 + m * i) * 3 ^ (b0 + m * j) < c * X := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let D := (a0 : ℝ) * Real.log 2 + (b0 : ℝ) * Real.log 3
  obtain ⟨T, hT⟩ := p373_add_dense (m * Real.log 2) (m * Real.log 3) (Real.log c)
    (mul_pos hmR h3) (Real.log_pos hc) (by
      rw [mul_div_mul_left _ _ hmR.ne']
      exact p373_log_irrational)
  refine ⟨Real.exp (T + D), fun X hX => ?_⟩
  have hXp := (Real.exp_pos _).trans hX
  have hlog : T < Real.log X - D := by
    have h := (Real.lt_log_iff_exp_lt hXp).mpr hX
    linarith
  obtain ⟨i, j, hij, hij'⟩ := hT _ hlog
  have he : Real.log ((2 : ℝ) ^ (a0 + m * i) * 3 ^ (b0 + m * j)) =
      D + i * (m * Real.log 2) + j * (m * Real.log 3) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    dsimp [D]
    push_cast
    ring
  have ht : 0 < (2 : ℝ) ^ (a0 + m * i) * 3 ^ (b0 + m * j) := by positivity
  have hcX : 0 < c * X := mul_pos (by linarith) hXp
  refine ⟨i, j, ?_, ?_⟩
  · apply (Real.strictMonoOn_log.le_iff_le hXp ht).mp
    rw [he]
    linarith
  · apply (Real.strictMonoOn_log.lt_iff_lt ht hcX).mp
    rw [he, Real.log_mul (by linarith : c ≠ 0) hXp.ne']
    linarith

namespace PracticalPentagonal

private theorem scale_bounds {P L X T n : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hl : 3*L ≤ 2*P) (hx : X ≤ T) (ht : T ≤ (101/100)*X)
    (hn : 11*(P*X)^2 = 4*n) :
    6*L^2*T^2 ≤ n ∧ 4*n ≤ 11*(P*T)^2 := by
  have hlt : L*T ≤ (101/150)*(P*X) := calc
    L*T ≤ ((2/3)*P)*T := mul_le_mul_of_nonneg_right (by linarith) hT
    _ ≤ ((2/3)*P)*((101/100)*X) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring
  have hsq := pow_le_pow_left₀ (mul_nonneg hL hT) hlt 2
  constructor
  · calc
      6*L^2*T^2 = 6*(L*T)^2 := by ring
      _ ≤ 6*((101/150)*(P*X))^2 := by linarith
      _ ≤ n := by nlinarith only [hn,sq_nonneg (P*X)]
  · rw [← hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hP hX)
      (mul_le_mul_of_nonneg_left hx hP) 2) (by norm_num)

theorem eventual_scales (m a0 b0 p : ℕ) (hp : 0 < p)
    (hd : ∃ C : ℝ, ∀ X : ℝ, C < X → ∃ i j : ℕ,
      X ≤ (2:ℝ)^(a0+m*i)*3^(b0+m*j) ∧
      (2:ℝ)^(a0+m*i)*3^(b0+m*j) < (101/100)*X) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i j : ℕ,
      let t := 2^(a0+m*i)*3^(b0+m*j)
      p ≤ t ∧ 6*(2*p/3)^2*t^2 ≤ n ∧ 4*n ≤ 11*(p*t)^2 := by
  obtain ⟨C,hC⟩ := hd
  obtain ⟨M,hM⟩ := exists_nat_gt (max C (p:ℝ))
  refine ⟨11*p^2*M^2+1,?_⟩
  intro n hn
  let X := Real.sqrt (4*(n:ℝ)/(11*(p:ℝ)^2))
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hP : (0:ℝ) < p := by exact_mod_cast hp
  have hEq : 11*((p:ℝ)*X)^2 = 4*n := by
    rw [mul_pow,show X^2 = 4*(n:ℝ)/(11*(p:ℝ)^2) from Real.sq_sqrt (by positivity)]
    field_simp
  have hMX : (M:ℝ) < X := by
    by_contra! h
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX h 2)
      (by positivity : (0:ℝ) ≤ 11*(p:ℝ)^2)
    have hn' : 11*(p:ℝ)^2*(M:ℝ)^2+1 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith only [hEq,hsq,hn',show (0:ℝ)≤n by positivity]
  obtain ⟨i,j,hlo,hhi⟩ := hC X ((le_max_left ..).trans_lt (hM.trans hMX))
  let t : ℕ := 2^(a0+m*i)*3^(b0+m*j)
  have hlo' : X ≤ (t:ℝ) := by exact_mod_cast hlo
  have hhi' : (t:ℝ) ≤ (101/100)*X := by simpa [t] using hhi.le
  have hl : 3*(2*p/3) ≤ 2*p := by omega
  obtain ⟨low,high⟩ := scale_bounds hP.le (by positivity : (0:ℝ) ≤ (↑(2*p/3 : ℕ):ℝ))
    hX (by positivity : (0:ℝ) ≤ (t:ℝ)) (by exact_mod_cast hl) hlo' hhi' hEq
  refine ⟨i,j,?_,?_,?_⟩
  · exact_mod_cast ((le_max_right C (p:ℝ)).trans (hM.le.trans (hMX.le.trans hlo')) : (p:ℝ) ≤ t)
  · exact_mod_cast low
  · exact_mod_cast high

end PracticalPentagonal

namespace P373Card

private def quad {p : ℕ} (x : ZMod p) : ZMod p := x * (6 * x - 1)

private def DoubleRoot {p : ℕ} (r : ZMod p) : Prop :=
  ∃ a b : ZMod p, a ≠ b ∧ quad a = r ∧ quad b = r

private noncomputable def bad (p : ℕ) [NeZero p] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun r => ¬ DoubleRoot r

@[simp] theorem mem_bad {p : ℕ} [NeZero p] {r : ZMod p} :
    r ∈ bad p ↔ ¬ DoubleRoot r := by
  classical
  simp [bad]

theorem card_bad_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (bad p).card ≤ (p + 1) / 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcast (n : ℕ) (hnd : ¬ p ∣ n) : (n : ZMod p) ≠ 0 :=
    fun h => hnd ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h6 : (6 : ZMod p) ≠ 0 := by
    apply hcast 6
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    apply hcast 2
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let v : ZMod p := (6 : ZMod p)⁻¹
  have hv : 6 * v = 1 := mul_inv_cancel₀ h6
  let c : ZMod p := v / 2
  have hc : c * 2 = v := div_mul_cancel₀ v h2
  let s : Finset (ZMod p) := Finset.univ.erase c
  let t : Finset (ZMod p) := Finset.univ.filter DoubleRoot
  have hmaps : (s : Set (ZMod p)).MapsTo quad t := by
    intro x hx
    have hxne : x ≠ c := (Finset.mem_erase.mp hx).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, x, v - x, ?_, rfl, ?_⟩
    · intro he
      apply hxne
      apply mul_right_cancel₀ h2
      linear_combination he - hc
    · unfold quad
      linear_combination (v - 2 * x) * hv
  have hfiber (r : ZMod p) : (s.filter fun x => quad x = r).card ≤ 2 := by
    let u := s.filter fun x => quad x = r
    by_cases hu : u.Nonempty
    · obtain ⟨a, ha⟩ := hu
      have har := (Finset.mem_filter.mp ha).2
      have hsub : u ⊆ {a, v - a} := by
        intro x hx
        have hxa := (Finset.mem_filter.mp hx).2.trans har.symm
        have hprod : (x - a) * (6 * (x + a) - 1) = 0 := by
          unfold quad at hxa
          linear_combination hxa
        rcases mul_eq_zero.mp hprod with he | he
        · simp [sub_eq_zero.mp he]
        · have he' : 6 * (x + a) = 6 * v := by
            rw [hv]
            exact sub_eq_zero.mp he
          have hadd := mul_left_cancel₀ h6 he'
          have hvalue : x = v - a := eq_sub_of_add_eq hadd
          simp [hvalue]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_insert_le _ _ |>.trans (by simp))
    · have : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      change u.card ≤ 2
      simp [this]
  have hs : s.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hcount : s.card ≤ 2 * t.card := calc
    s.card = ∑ r ∈ t, (s.filter fun x => quad x = r).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _r ∈ t, (2 : ℕ) := Finset.sum_le_sum fun r _ => hfiber r
    _ = 2 * t.card := by simp [Nat.mul_comm]
  have htotal : t.card + (bad p).card = p := by
    unfold t bad
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  omega

end P373Card

namespace PracticalPentagonal
open OMA.S_oeis_a373421

/-- A smooth step whose first two thirds of a period always meet one of the roots. -/
theorem split_seed (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (A B : ZMod p) (hab : A ≠ B)
    (ha : A * (6*A-1) = (r : ZMod p)) (hb : B * (6*B-1) = (r : ZMod p)) :
    ∃ a0 b0 : ℕ, 4 ≤ a0 ∧ 2 ≤ b0 ∧ ∀ i j : ℕ,
      let t := 2^(a0+(p-1)*i)*3^(b0+(p-1)*j)
      p.Coprime t ∧ ∀ u : ℕ, ∃ k < 2*p/3, polygonal (2*(u+k*t)) ≡ r [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let d := (B - A).val
  have hd : (d : ZMod p) = B - A := ZMod.natCast_zmod_val _
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz, Nat.cast_zero] at hd
    exact hab ((sub_eq_zero.mp hd.symm).symm)
  obtain ⟨m, hw₁, hw₂⟩ := p373_balance p d hp.pos hdpos (ZMod.val_lt _)
  let w := 2^m*d % p
  let c : ZMod p := 2^m
  have hw : (w : ZMod p) = c * (B - A) := by
    dsimp [w, c]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hd]
  let a0 := (m+5)*(p-1)-m
  let b0 := (p-1)*2
  have hmult : (m+5)*1 ≤ (m+5)*(p-1) := Nat.mul_le_mul_left _ (by omega)
  have hma : m+a0 = (m+5)*(p-1) := by dsimp [a0]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 2) h)) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod p), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 3) h)) (by omega)
  have h2F := ZMod.pow_card_sub_one_eq_one h2
  have h3F := ZMod.pow_card_sub_one_eq_one h3
  have hc : c ≠ 0 := pow_ne_zero _ h2
  refine ⟨a0, b0, by dsimp [a0]; omega, by dsimp [b0]; omega, ?_⟩
  intro i j t
  have ht : c * (t : ZMod p) = 1 := by
    dsimp [c, t]
    push_cast
    rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, hma, Nat.mul_comm (m+5),
      pow_add, pow_mul, pow_mul, h2F]
    simp [b0, pow_add, pow_mul, h3F]
  have htn : (t : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ht
    exact zero_ne_one ht
  refine ⟨hp.coprime_iff_not_dvd.mpr (fun h => htn ((ZMod.natCast_eq_zero_iff t p).mpr h)), ?_⟩
  intro u
  obtain ⟨k, hk, hroot⟩ := p373_hit p w hp.pos hw₁ hw₂ (c*A) (c*(u : ZMod p))
  have hx : c * ((u+k*t : ℕ) : ZMod p) = c*(u : ZMod p) + (k : ZMod p) := by
    push_cast
    rw [mul_add, mul_left_comm c, ht, mul_one]
  rw [← hx, hw, mul_sub, add_sub_cancel] at hroot
  refine ⟨k, hk, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [cast_even_index]
  rcases hroot with h | h
  · rwa [mul_left_cancel₀ hc h]
  · rwa [mul_left_cancel₀ hc h]

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

private theorem sigma_smooth_lower (a b : ℕ) (ha : 4 ≤ a) (hb : 2 ≤ b) :
    11 * (2^a * 3^b) ≤ 4 * (∑ d ∈ (2^a * 3^b : ℕ).divisors, d) := by
  let k : ℕ := 2^(a-4) * 3^(b-2)
  have hk : 0 < k := by dsimp [k]; positivity
  have he : 2^a * 3^b = k * 144 := by
    conv_lhs =>
      rw [show a = (a-4)+4 by omega, show b = (b-2)+2 by omega]
    dsimp [k]
    rw [pow_add, pow_add]
    ring
  have hs : (∑ d ∈ (144 : ℕ).divisors, d) = 403 := by decide
  rw [he]
  have H := sigma_mul_lower k 144 hk (by decide)
  rw [hs] at H
  omega

/-- A congruent even-indexed pentagonal number in a bounded index window gives a representation. -/
theorem representable_of_arbitrary_window (a b p L n : ℕ)
    (ha : 4 ≤ a) (hb : 2 ≤ b)
    (hp : 0 < p) (hpt : p ≤ 2^a*3^b) (hL : 1 ≤ L)
    (hlo : 6*L^2*(2^a*3^b)^2 ≤ n)
    (hhi : 4*n ≤ 11*(p*(2^a*3^b))^2)
    (hroot : ∃ v < L*(2^a*3^b), polygonal (2*v) ≡ n [MOD p*(2^a*3^b)]) :
    IsRepresentable n := by
  let t : ℕ := 2^a * 3^b
  let m : ℕ := p * t
  have ht : 0 < t := by dsimp [t]; positivity
  have hm : 0 < m := Nat.mul_pos hp ht
  have htPractical : IsPractical t := practical_smooth a b (by omega)
  have htSigma := sigma_smooth_lower a b ha hb
  change 11*t ≤ 4*(∑ d ∈ t.divisors, d) at htSigma
  have hmPractical : IsPractical m := by
    rw [show m = t*p by dsimp [m]; ring]
    apply practical_mul htPractical hp
    change p ≤ t at hpt
    omega
  have hmSigma : 11*m ≤ 4*(∑ d ∈ m.divisors, d) := by
    have H := Nat.mul_le_mul_left p htSigma
    have H' := Nat.mul_le_mul_left 4 (sigma_mul_lower p t hp ht)
    dsimp [m]
    nlinarith only [H, H']
  obtain ⟨v, hv, hmod⟩ := hroot
  change v < L*t at hv
  change 6*L^2*t^2 ≤ n at hlo
  change 4*n ≤ 11*m^2 at hhi
  change polygonal (2*v) ≡ n [MOD m] at hmod
  have hvSq := Nat.mul_lt_mul_of_lt_of_le hv hv.le (by positivity : 0<L*t)
  have hvPoly : polygonal (2*v) < n := by
    rw [even_index]
    have HB := Nat.mul_le_mul_left v (Nat.sub_le (6*v) 1)
    nlinarith only [hlo, hvSq, HB]
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hvPoly.le).mp hmod
  have hqpos : 0 < q := by
    by_contra! hz
    have : q = 0 := by omega
    simp [this] at hq
    omega
  have hqSigma : q ≤ (∑ d ∈ m.divisors, d) := by
    have Hd : m*q ≤ n := by omega
    apply Nat.le_of_mul_le_mul_left _ hm
    have H := Nat.mul_le_mul_left m hmSigma
    nlinarith only [Hd, H, hhi]
  refine ⟨m*q, 2*v, practical_mul hmPractical hqpos (by omega), ?_⟩
  omega

/-- Lifting a residue from the smooth modulus using a table modulo a coprime factor. -/
theorem arbitrary_window_lift (a b p L n : ℕ)
    (hcop : Nat.Coprime p (2^a*3^b))
    (htable : ∀ u : ℕ, ∃ j < L, polygonal (2*(u+j*(2^a*3^b))) ≡ n [MOD p]) :
    ∃ v < L*(2^a*3^b), polygonal (2*v) ≡ n [MOD p*(2^a*3^b)] := by
  let t : ℕ := 2^a*3^b
  obtain ⟨u, hu, hmodt⟩ := even_index_surjective a b n
  obtain ⟨j, hj, hmodp⟩ := htable u
  change u < t at hu
  change polygonal (2*u) ≡ n [MOD t] at hmodt
  change polygonal (2*(u+j*t)) ≡ n [MOD p] at hmodp
  refine ⟨u+j*t, ?_, ?_⟩
  · change u + j*t < L*t
    have H := Nat.mul_le_mul_right t (show j+1 ≤ L by omega)
    nlinarith only [H, hu]
  have ht' : polygonal (2*(u+j*t)) ≡ n [MOD t] := by
    apply Nat.ModEq.trans _ hmodt
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_even_index, cast_even_index]
    simp
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, ht'⟩

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

/-- A residue with two distinct pentagonal roots is eventually representable. -/
theorem split_residue (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (r : ZMod p)
    (hr : P373Card.DoubleRoot r) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ZMod p) = r → IsRepresentable n := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, B, hab, ha, hb⟩ := hr
  have hra : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
  obtain ⟨a0, b0, ha0, hb0, hseed⟩ := split_seed p r.val hp h5 A B hab
    (by simpa only [hra, P373Card.quad] using ha) (by simpa only [hra, P373Card.quad] using hb)
  obtain ⟨N, hN⟩ := eventual_scales (p-1) a0 b0 p hp.pos
    (p373_dense (p-1) a0 b0 (by omega) (101/100) (by norm_num))
  refine ⟨N, ?_⟩
  intro n hn hnr
  obtain ⟨i, j, hpt, hlo, hhi⟩ := hN n hn
  obtain ⟨hcop, hroot⟩ := hseed i j
  have hmod : r.val ≡ n [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (hra.trans hnr.symm)
  apply representable_of_arbitrary_window (a0+(p-1)*i) (b0+(p-1)*j)
    p (2*p/3) n (by omega) (by omega) hp.pos hpt (by omega) hlo hhi
  apply arbitrary_window_lift _ _ _ _ _ hcop
  intro u
  obtain ⟨k, hk, h⟩ := hroot u
  exact ⟨k, hk, h.trans hmod⟩

/-- Eventually every nonrepresentable number lies in a fixed small set of residues. -/
theorem local_obstruction (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ B : Finset (ZMod p), 4 * B.card ≤ 3 * p ∧
      ∃ N, ∀ n ≥ N, ¬ IsRepresentable n → (n : ZMod p) ∈ B := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ht (r : ZMod p) :
      ∃ N : ℕ, ∀ n ≥ N, (n : ZMod p) = r → P373Card.DoubleRoot r → IsRepresentable n := by
    by_cases h : P373Card.DoubleRoot r
    · obtain ⟨N, hN⟩ := split_residue p hp h5 r h
      exact ⟨N, fun n hn hr _ => hN n hn hr⟩
    · exact ⟨0, fun _ _ _ hr => (h hr).elim⟩
  choose threshold hthreshold using ht
  refine ⟨P373Card.bad p, ?_, Finset.univ.sup threshold, ?_⟩
  · have hc := P373Card.card_bad_le hp h5
    omega
  · intro n hn hnr
    rw [P373Card.mem_bad]
    intro h
    apply hnr
    exact hthreshold (n : ZMod p) n
      ((Finset.le_sup (f := threshold) (Finset.mem_univ (n : ZMod p))).trans hn) rfl h

end PracticalPentagonal

namespace P373

open Finset

theorem sieve_residues (E : Set ℕ)
    (h : ∀ p, p.Prime → 5 ≤ p →
      ∃ B : Finset (ZMod p), 4 * B.card ≤ 3 * p ∧
        ∃ N, ∀ n ≥ N, n ∈ E → (n : ZMod p) ∈ B) (j : ℕ) :
    ∃ (Q : ℕ) (B : Finset (ZMod Q)), 0 < Q ∧
      4 ^ j * B.card ≤ 3 ^ j * Q ∧
      ∃ N, ∀ n ≥ N, n ∈ E → (n : ZMod Q) ∈ B := by
  classical
  induction j with
  | zero =>
    refine ⟨1, univ, by decide, ?_, 0, fun _ _ _ => mem_univ _⟩
    simp
  | succ j ih =>
    obtain ⟨Q, B, hQ, hB, N, hN⟩ := ih
    obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max 5 (Q + 1))
    obtain ⟨C, hC, M, hM⟩ := h p hp ((le_max_left _ _).trans hbound)
    have hlt : Q < p := ((Nat.lt_succ_self Q).trans_le
      ((le_max_right _ _).trans hbound))
    have hcop : Q.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hQ hd))).symm
    let e := ZMod.chineseRemainder hcop
    refine ⟨Q * p, (B ×ˢ C).map e.symm.toEquiv.toEmbedding,
      Nat.mul_pos hQ hp.pos, ?_, max N M, ?_⟩
    · rw [card_map, card_product]
      calc
        4 ^ (j + 1) * (B.card * C.card) =
            (4 ^ j * B.card) * (4 * C.card) := by rw [pow_succ]; ac_rfl
        _ ≤ (3 ^ j * Q) * (3 * p) := Nat.mul_le_mul hB hC
        _ = 3 ^ (j + 1) * (Q * p) := by rw [pow_succ]; ac_rfl
    · intro n hn he
      refine mem_map.mpr ⟨((n : ZMod Q), (n : ZMod p)),
        mem_product.mpr ⟨hN n ((le_max_left _ _).trans hn) he,
          hM n ((le_max_right _ _).trans hn) he⟩, ?_⟩
      change e.symm ((n : ZMod Q), (n : ZMod p)) = (n : ZMod (Q * p))
      apply e.injective
      rw [e.apply_symm_apply, map_natCast]
      try rfl

theorem card_periodic_filter (E : Set ℕ) (Q : ℕ)
    (B : Finset (ZMod Q)) (N : ℕ)
    (hN : ∀ n ≥ N, n ∈ E → (n : ZMod Q) ∈ B) (X : ℕ)
    [DecidablePred (· ∈ E)] :
    ((range X).filter (· ∈ E)).card ≤ N + (X / Q + 1) * B.card := by
  classical
  let S : Finset ℕ := (range X).filter fun n : ℕ => (n : ZMod Q) ∈ B
  have hsub : (range X).filter (· ∈ E) ⊆ range N ∪ S := by
    intro n hn
    obtain ⟨hx, he⟩ := mem_filter.mp hn
    by_cases h : n < N
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hN n (le_of_not_gt h) he⟩)
  have hS : S.card ≤ (range (X / Q + 1) ×ˢ B).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n / Q, (n : ZMod Q)))
    · intro n hn
      obtain ⟨hx, hb⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp hx)))), hb⟩
    · intro a _ b _ hab
      have hdiv : a / Q = b / Q := congrArg Prod.fst hab
      have hmod : a % Q = b % Q :=
        (ZMod.natCast_eq_natCast_iff' a b Q).mp (congrArg Prod.snd hab)
      calc
        a = a % Q + Q * (a / Q) := (Nat.mod_add_div a Q).symm
        _ = b % Q + Q * (b / Q) := by rw [hmod, hdiv]
        _ = b := Nat.mod_add_div b Q
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    simpa only [card_range, card_product] using Nat.add_le_add_left hS N))

theorem sieve_density_zero (E : Set ℕ) [DecidablePred (· ∈ E)]
    (h : ∀ p, p.Prime → 5 ≤ p →
      ∃ B : Finset (ZMod p), 4 * B.card ≤ 3 * p ∧
        ∃ N, ∀ n ≥ N, n ∈ E → (n : ZMod p) ∈ B)
    (d : ℕ) :
    ∃ T, ∀ X ≥ T, d * ((range X).filter (· ∈ E)).card ≤ X := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (↑(2 * d) : ℝ)
    (show (1 : ℝ) < 4 / 3 by norm_num)
  rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ j)] at hj
  have hj' : 2 * d * 3 ^ j ≤ 4 ^ j := by exact_mod_cast hj.le
  obtain ⟨Q, B, _, hB, N, hN⟩ := sieve_residues E h j
  have hsmall : 2 * d * B.card ≤ Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ j by positivity)
    calc
      3 ^ j * (2 * d * B.card) = (2 * d * 3 ^ j) * B.card := by ac_rfl
      _ ≤ 4 ^ j * B.card := Nat.mul_le_mul_right _ hj'
      _ ≤ 3 ^ j * Q := hB
  refine ⟨2 * d * (N + B.card), fun X hX => ?_⟩
  have hcard := Nat.mul_le_mul_left (2 * d) (card_periodic_filter E Q B N hN X)
  have hmul := (Nat.mul_le_mul_left (X / Q) hsmall).trans (Nat.div_mul_le_self X Q)
  nlinarith only [hcard, hmul, hX]

end P373

namespace PracticalPentagonal

open OMA.S_oeis_a373421

theorem seven_lift (a b n L : ℕ)
    (tab : ∀ u : ZMod 7, ∃ j : Fin L,
      (u + (j.val : ZMod 7) * ((2^a*3^b : ℕ) : ZMod 7)) *
        (6*(u + (j.val : ZMod 7) * ((2^a*3^b : ℕ) : ZMod 7))-1) = (n : ZMod 7)) :
    ∃ v < L*(2^a*3^b), polygonal (2*v) ≡ n [MOD 7*(2^a*3^b)] := by
  let t := 2^a * 3^b
  obtain ⟨u, ul, root⟩ := even_index_surjective a b n
  obtain ⟨j, done⟩ := tab u
  change u < t at ul
  have bound : u + j.val*t < L*t := calc
    u + j.val*t < t + j.val*t := Nat.add_lt_add_right ul _
    _ = (j.val+1)*t := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ L*t := Nat.mul_le_mul_right t j.isLt
  refine ⟨u+j.val*t, bound, ?_⟩
  have cop : Nat.Coprime 7 t := ((show Nat.Coprime 7 2 by decide).pow_right a).mul_right
    ((show Nat.Coprime 7 3 by decide).pow_right b)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [t, cast_even_index, Nat.cast_add, Nat.cast_mul] using done
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
    change (polygonal (2*u) : ZMod t) = n at old
    simpa only [cast_even_index, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, add_zero] using old

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

theorem seven_sigma (a b : ℕ) : (∑ d ∈ (7*(2^a*3^b)).divisors, d) =
    8*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), 3^i) := by
  have A : Nat.Coprime 7 (2^a*3^b) :=
    ((show Nat.Coprime 7 2 by decide).pow_right a).mul_right ((show Nat.Coprime 7 3 by decide).pow_right b)
  have B : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul A,Nat.Coprime.sum_divisors_mul B,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three,
    show (∑ d ∈ Nat.divisors 7,d)=8 by decide]
  ring

theorem seven_window (a b L n : ℕ) (ha : 1 ≤ a) (base : 7 ≤ 2^a*3^b)
    (lift : ∃ v < L*(2^a*3^b), polygonal (2*v) ≡ n [MOD 7*(2^a*3^b)])
    (lo : 6*L^2*(2^a*3^b)^2 ≤ n)
    (hi : n ≤ (7*(2^a*3^b))*(∑ d ∈ (7*(2^a*3^b)).divisors, d)) :
    IsRepresentable n := by
  let t := 2^a*3^b
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨v,hv,hr⟩ := lift
  change v < L*t at hv
  change 6*L^2*t^2 ≤ n at lo
  change n ≤ (7*t)*(∑ d ∈ (7*t).divisors, d) at hi
  have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have pt : polygonal (2*v) < n := by
    rw [even_index]
    have le : v*(6*v-1) ≤ v*(6*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,lo,sq]
  have div : 7*t ∣ n-polygonal (2*v) := (Nat.modEq_iff_dvd' pt.le).mp hr
  obtain ⟨q,hq⟩ := div
  have E : 7*t*q + polygonal (2*v) = n := by omega
  have D := practical_smooth a b ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have D7 : IsPractical (7*t) := by
    rw [Nat.mul_comm]; exact practical_mul D (by decide) (by change 7≤t at base; omega)
  have qpos : 0<q := by
    cases q with
    | zero =>
      have bad : polygonal (2*v)=n := by simpa using E
      exact (pt.ne bad).elim
    | succ q => exact Nat.succ_pos _
  have qle : q ≤ (∑ d ∈ (7*t).divisors,d) := Nat.le_of_mul_le_mul_left
    (le_trans (by omega : 7*t*q≤n) hi) (by positivity)
  exact ⟨7*t*q,2*v,practical_mul D7 qpos (by omega),E⟩

theorem scaled_window (a b s W L h n r : ℕ) (ha : 1≤a) (base : 7 ≤ s)
    (shape : 2^a*3^b=s) (weight : (∑ d ∈ (7*s).divisors, d)=W)
    (rem : n%7=r)
    (tab : ∀ u : ZMod 7, ∃ j : Fin L,
      (u+j.val*(s:ZMod 7))*(6*(u+j.val*(s:ZMod 7))-1)=(r:ZMod 7))
    (low : 6*L^2*s^2*64^h≤n) (high : n≤7*s*W*64^h) : IsRepresentable n := by
  let z := 8^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zmod : (z:ZMod 7) = 1 := by
    simp [z, show (8:ZMod 7)=1 by decide]
  have zs : z^2=64^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have t : 2^(a+3*h)*3^b=z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply seven_window (a+3*h) b L n (by omega)
  · rw [t]; exact base.trans (Nat.le_mul_of_pos_left _ zpos)
  · apply seven_lift (a+3*h) b n L
    have smod : ((2^(a+3*h)*3^b : ℕ):ZMod 7) = s := by
      rw [t, Nat.cast_mul, zmod, one_mul]
    have nmod : (n:ZMod 7) = r := by rw [← rem, ZMod.natCast_mod]
    simpa only [smod, nmod] using tab
  · rw [t]
    rw [←zs] at low
    convert low using 1; ring
  · rw [t]
    have H := sigma_mul_lower z (7*s) zpos (by omega)
    rw [weight,show z*(7*s)=7*(z*s) by ring] at H
    calc
      n ≤ 7*s*W*64^h := high
      _ = (7*(z*s))*(z*W) := by rw [←zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

private structure Seed where
  a : ℕ
  b : ℕ
  gap : ℕ

private def Seed.size (s : Seed) := 2^s.a*3^s.b
private def Seed.weight (s : Seed) :=
  8*(∑ i ∈ Finset.range (s.a+1), 2^i)*(∑ i ∈ Finset.range (s.b+1), 3^i)
private def Seed.low (s : Seed) := 6*s.gap^2*s.size^2
private def Seed.high (s : Seed) := 7*s.size*s.weight

private def checkChain (r stop : ℕ) : ℕ → List Seed → Bool
  | lo, [] => decide (stop ≤ lo)
  | lo, s::ss =>
    decide (1 ≤ s.a ∧ 7 ≤ s.size ∧ s.low ≤ lo ∧
      ∀ u : ZMod 7, ∃ j : Fin s.gap,
        (u + j.val*(s.size:ZMod 7))*(6*(u + j.val*(s.size:ZMod 7))-1) = (r:ZMod 7)) &&
    checkChain r stop s.high ss

private theorem chain_sound {r stop n h : ℕ} (hr : n%7 = r) (hstop : n < stop*64^h)
    (ss : List Seed) (lo : ℕ) (hc : checkChain r stop lo ss = true) (hl : lo*64^h ≤ n) :
    IsRepresentable n := by
  induction ss generalizing lo with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hc
    have := Nat.mul_le_mul_right (64^h) hc
    omega
  | cons s ss ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hb, hlow, ht⟩,hrest⟩ := hc
    by_cases hs : n ≤ s.high*64^h
    · apply scaled_window s.a s.b s.size s.weight s.gap h n r ha hb rfl _ hr ht _ hs
      · exact seven_sigma _ _
      · exact (Nat.mul_le_mul_right _ hlow).trans hl
    · exact ih s.high hrest (by omega)

private theorem cover_from_table {r A n : ℕ} (ss : List Seed)
    (hA : 0 < A) (hc : checkChain r (64*A) A ss = true)
    (hn : A ≤ n) (hr : n%7 = r) : IsRepresentable n := by
  let h := Nat.log 64 (n/A)
  have hq : 0 < n/A := Nat.div_pos hn hA
  have hL := Nat.pow_log_le_self 64 hq.ne'
  have hU := Nat.lt_pow_succ_log_self (by decide : 1 < 64) (n/A)
  apply chain_sound (h:=h) hr _ ss A hc
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le hA).mp hL
  · have h' := (Nat.div_lt_iff_lt_mul hA).mp hU
    change n < 64^(h+1)*A at h'
    rw [pow_succ] at h'
    convert h' using 1
    ring

theorem mod_seven_0 (n : ℕ) (hn : 6086724572676096 ≤ n) (hr : n%7=0) : IsRepresentable n := by
  apply cover_from_table [⟨15,5,4⟩, ⟨4,12,4⟩, ⟨17,4,4⟩, ⟨6,11,4⟩, ⟨19,3,4⟩, ⟨8,10,4⟩, ⟨21,2,4⟩, ⟨10,9,4⟩, ⟨23,1,4⟩, ⟨12,8,4⟩, ⟨20,3,5⟩, ⟨14,7,4⟩, ⟨3,14,4⟩, ⟨16,6,4⟩, ⟨5,13,4⟩] (by decide) _ hn hr
  decide +kernel

theorem mod_seven_1 (n : ℕ) (hn : 676302730297344 ≤ n) (hr : n%7=1) : IsRepresentable n := by
  apply cover_from_table [⟨15,4,4⟩, ⟨4,11,4⟩, ⟨17,3,4⟩, ⟨6,10,4⟩, ⟨19,2,4⟩, ⟨8,9,4⟩, ⟨21,1,4⟩, ⟨10,8,4⟩, ⟨18,3,5⟩, ⟨12,7,4⟩, ⟨20,2,5⟩, ⟨14,6,4⟩, ⟨3,13,4⟩, ⟨16,5,4⟩, ⟨5,12,4⟩] (by decide) _ hn hr
  decide +kernel

theorem mod_seven_5 (n : ℕ) (hn : 1521681143169024 ≤ n) (hr : n%7=5) : IsRepresentable n := by
  apply cover_from_table [⟨14,5,4⟩, ⟨3,12,4⟩, ⟨16,4,4⟩, ⟨5,11,4⟩, ⟨18,3,4⟩, ⟨7,10,4⟩, ⟨20,2,4⟩, ⟨9,9,4⟩, ⟨22,1,4⟩, ⟨11,8,4⟩, ⟨19,3,5⟩, ⟨13,7,4⟩, ⟨21,2,5⟩, ⟨15,6,4⟩, ⟨4,13,4⟩] (by decide) _ hn hr
  decide +kernel

end PracticalPentagonal

namespace PracticalPentagonal

open OMA.S_oeis_a373421

private theorem negative_grid (k : ℕ) (hk : 16 ≤ k) :
    ∃ h c : ℕ, (c = 16 ∨ c = 18 ∨ c = 24) ∧
      2^h*c ≤ k ∧ 3*k+3 ≤ 4*(2^h*c) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 32
    · by_cases high : 24 ≤ k
      · exact ⟨0, 24, Or.inr (Or.inr rfl), by simpa using high, by norm_num; omega⟩
      by_cases mid : 18 ≤ k
      · exact ⟨0, 18, Or.inr (Or.inl rfl), by simpa using mid, by norm_num; omega⟩
      · exact ⟨0, 16, Or.inl rfl, by simpa using hk, by norm_num; omega⟩
    · obtain ⟨h,c,hc,hl,hu⟩ := ih (k/2) (by omega) (by omega)
      refine ⟨h+1,c,hc,?_,?_⟩ <;> rw [pow_succ, show 2^h*2*c=2*(2^h*c) by ring] <;> omega

private theorem negative_grid_practical (h c : ℕ) (hc : c = 16 ∨ c = 18 ∨ c = 24) :
    IsPractical (2^h*c) ∧ 2*(2^h*c) ≤ (∑ d ∈ (2^h*c).divisors, d) + 1 := by
  rcases hc with rfl | rfl | rfl
  · rw [show 2^h*16=2^(h+4) by rw [pow_add]; norm_num]
    refine ⟨practical_two_pow _, ?_⟩
    have hs (a : ℕ) : (∑ i ∈ Finset.range (a+1), 2^i) + 1 = 2*2^a := by
      induction a with
      | zero => decide
      | succ a ih => rw [Finset.sum_range_succ, pow_succ]; omega
    rw [Nat.sum_divisors_prime_pow Nat.prime_two, hs]
  · refine ⟨?_, ?_⟩
    · rw [show 2^h*18=2^(h+1)*3^2 by rw [pow_succ]; ring]
      exact practical_smooth _ _ (by omega)
    · have hb : 2*18 ≤ ∑ d ∈ (18 : ℕ).divisors, d := by decide
      have hs := sigma_mul_lower (2^h) 18 (by positivity) (by decide)
      have ht := Nat.mul_le_mul_left (2^h) hb
      rw [← Nat.mul_assoc, Nat.mul_comm (2^h) 2, Nat.mul_assoc] at ht
      omega
  · refine ⟨?_, ?_⟩
    · rw [show 2^h*24=2^(h+3)*3^1 by rw [pow_add]; ring]
      exact practical_smooth _ _ (by omega)
    · have hb : 2*24 ≤ ∑ d ∈ (24 : ℕ).divisors, d := by decide
      have hs := sigma_mul_lower (2^h) 24 (by positivity) (by decide)
      have ht := Nat.mul_le_mul_left (2^h) hb
      rw [← Nat.mul_assoc, Nat.mul_comm (2^h) 2, Nat.mul_assoc] at ht
      omega

theorem negative_polygonal_representable (k : ℕ) (hk : 16 ≤ k) :
    IsRepresentable (k*(3*k+1)/2) := by
  obtain ⟨h,c,hc,hl,hu⟩ := negative_grid k hk
  obtain ⟨hp,hs⟩ := negative_grid_practical h c hc
  let d := 2^h*c
  let x := k-d
  let y := 2*d-k
  have hdx : d+x = k := by dsimp [x,d]; omega
  have hxy : x+y = d := by dsimp [x,y,d]; omega
  have hy : 0 < y := by dsimp [y,d]; omega
  have hq : 6*x+1 ≤ 2*d := by dsimp [x,d]; omega
  have hn : k*(3*k+1) = 2*(d*(6*x+1)) + y*(3*y-1) := by
    obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    rw [← hdx, ← hxy, hz, show 3*z.succ-1=3*z+2 by omega]
    simp only [Nat.succ_eq_add_one]
    ring
  refine ⟨d*(6*x+1), y, practical_mul hp (by omega) (hq.trans hs), ?_⟩
  unfold polygonal
  omega

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

private theorem positive_annulus (n : ℕ) (large : 64 ≤ n) :
    ∃ h : ℕ, 64*4^h≤n ∧ n < 256*4^h := by
  let h := Nat.log 4 (n/64)
  have q : 0<n/64 := Nat.div_pos large (by decide)
  have L := Nat.pow_log_le_self 4 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<4) (n/64)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0<64)).mp L
  · have B := (Nat.div_lt_iff_lt_mul (by decide : 0<64)).mp U
    change n < 4^(h+1)*64 at B
    rw [pow_succ] at B
    convert B using 1; ring

private theorem positive_pow_mod (h : ℕ) : 4^h%3=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem positive_seed (k : ℕ) (hk : 43 ≤ k) :
    ∃ s, IsPractical s ∧ s%3=1 ∧ 3*k≤2*s+1 ∧ s<3*k-1 := by
  obtain ⟨h,low,high⟩ := positive_annulus (3*k-2) (by omega)
  let z := 4^h
  have zmod : z%3=1 := positive_pow_mod h
  have scaled (d : ℕ) (hd : 0 < d) (hle : d ≤ 16) (hmod : d%3=1) :
      IsPractical ((16*d)*z) ∧ ((16*d)*z)%3=1 := by
    let p : ℕ := 2^(4+2*h)
    have hp : p=16*z := by
      dsimp [p,z]
      rw [pow_add,pow_mul]
      rfl
    have hpos : 0<p := by dsimp [p]; positivity
    have zp : 0<z := by dsimp [z]; positivity
    have sig : p ≤ ∑ i ∈ p.divisors,i := Finset.single_le_sum (f:=fun i : ℕ => i)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ hpos.ne')
    have h16 : 16≤p := hp ▸ Nat.le_mul_of_pos_right 16 zp
    have practical := practical_mul (practical_two_pow (4+2*h)) hd (by change d ≤ (∑ i ∈ p.divisors,i) + 1; omega)
    constructor
    · change IsPractical (p*d) at practical
      rwa [hp,show 16*z*d=(16*d)*z by ring] at practical
    · rw [Nat.mul_mod (16*d) z,zmod,Nat.mul_mod 16 d,hmod]
  change 64*z ≤ 3*k-2 at low
  change 3*k-2 < 256*z at high
  by_cases A : 3*k-1 ≤ 112*z
  · have H := scaled 4 (by decide) (by decide) (by decide)
    change IsPractical (64*z) ∧ (64*z)%3=1 at H
    exact ⟨64*z,H.1,H.2,by omega,by omega⟩
  by_cases B : 3*k-1 ≤ 208*z
  · have H := scaled 7 (by decide) (by decide) (by decide)
    change IsPractical (112*z) ∧ (112*z)%3=1 at H
    exact ⟨112*z,H.1,H.2,by omega,by omega⟩
  · have H := scaled 13 (by decide) (by decide) (by decide)
    change IsPractical (208*z) ∧ (208*z)%3=1 at H
    exact ⟨208*z,H.1,H.2,by omega,by omega⟩

private theorem polygonal_twice_add (x : ℕ) : 2*polygonal x+x=3*x*x := by
  by_cases hx : x=0
  · subst x; decide
  unfold polygonal
  have A : (x*(3*x-1))%2=0 := by
    rw [Nat.mul_mod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · simp [h]
    · have B : (3*x-1)%2=0 := by omega
      simp [B]
  have B := Nat.mod_add_div (x*(3*x-1)) 2
  rw [A,zero_add] at B
  rw [B]
  have C : 3*x-1+1=3*x := by omega
  nlinarith only [congrArg (fun y : ℕ => x*y) C]

theorem positive_polygonal (k : ℕ) (hk : 43 ≤ k) : IsRepresentable (polygonal k) := by
  obtain ⟨s,sp,sm,lo,hi⟩ := positive_seed k hk
  let j := (2*s+1)/3-k
  have e : 3*(k+j)=2*s+1 := by dsimp [j]; omega
  have jl : j<k := by omega
  have diff : k-j+j=k := by omega
  have factor : 0<k-j := by omega
  have spos : 0<s := by omega
  have sig : s ≤ ∑ d ∈ s.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ spos.ne')
  refine ⟨s*(k-j),j,practical_mul sp factor (by omega),?_⟩
  have H := congrArg (fun x : ℕ => (k-j)*x) e
  have F := congrArg (fun x : ℕ => x*(k+j)) diff
  have D := polygonal_twice_add k
  have J := polygonal_twice_add j
  nlinarith only [H,F,D,J,diff]

end PracticalPentagonal

namespace PracticalPentagonal

open OMA.S_oeis_a373421

theorem representable_of_square {n : ℕ} (hn : 2671 < n)
    (hq : IsSquare (24*n+1)) : IsRepresentable n := by
  obtain ⟨x, hx⟩ := hq
  have hmod : (x%6 * (x%6))%6 = 1 := by
    rw [← Nat.mul_mod, ← hx]
    omega
  have hclass : x%6=1 ∨ x%6=5 := by
    have hr := Nat.mod_lt x (by decide : 0 < 6)
    generalize x%6 = r at hr hmod ⊢
    interval_cases r <;> norm_num at *
  let m := x/6
  rcases hclass with h1 | h5
  · have hx1 : x=6*m+1 := by dsimp [m]; omega
    have hm : 16 ≤ m := by
      by_contra! hm
      have hb : x ≤ 91 := by omega
      have := Nat.mul_le_mul hb hb
      omega
    have he : x*x=12*(m*(3*m+1))+1 := by rw [hx1]; ring
    have hn' : n=m*(3*m+1)/2 := by omega
    rw [hn']
    exact negative_polygonal_representable m hm
  · have hx5 : x=6*m+5 := by dsimp [m]; omega
    have hm : 43 ≤ m+1 := by
      by_contra! hm
      have hb : x ≤ 251 := by omega
      have := Nat.mul_le_mul hb hb
      omega
    have he : x*x=12*((m+1)*(3*m+2))+1 := by rw [hx5]; ring
    have hn' : n=polygonal (m+1) := by
      unfold polygonal
      rw [show 3*(m+1)-1=3*m+2 by omega]
      omega
    rw [hn']
    exact positive_polygonal (m+1) hm

end PracticalPentagonal

namespace PracticalPentagonal

open OMA.S_oeis_a373421
open scoped Classical

/-- The number of exceptions below X is o(X), in the integer epsilon formulation. -/
theorem exception_density_zero (d : ℕ) :
    ∃ T : ℕ, ∀ X ≥ T, d * ((Finset.range X).filter (fun n => ¬ IsRepresentable n)).card ≤ X := by
  classical
  exact P373.sieve_density_zero {n | ¬ IsRepresentable n} local_obstruction d

end PracticalPentagonal

end OMA.R_oeis_a373421_R1_H2_R2

namespace OMA.R_oeis_a373421_R1_H2_R2

open OMA.S_oeis_a373421 PracticalPentagonal

/-- The finite portions of the three split classes below their certified thresholds. -/
def H1 : Prop := ∀ n : ℕ, 2671 < n → ¬ IsSquare (24*n+1) →
    ((n % 7 = 0 ∧ n < 6086724572676096) ∨ (n % 7 = 1 ∧ n < 676302730297344) ∨
      (n % 7 = 5 ∧ n < 1521681143169024)) → IsRepresentable n

/-- The four remaining classes with nonsquare discriminant. -/
def H2 : Prop := ∀ n : ℕ, 2671 < n → ¬ IsSquare (24*n+1) →
    n % 7 ≠ 0 → n % 7 ≠ 1 → n % 7 ≠ 5 → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373421_R1.H2 := by
  intro hfinite hother n hn
  by_cases hq : IsSquare (24*n+1)
  · exact representable_of_square hn hq
  by_cases h0 : n % 7 = 0
  · by_cases h : 6086724572676096 ≤ n
    · exact mod_seven_0 n h h0
    · exact hfinite n hn hq (Or.inl ⟨h0, lt_of_not_ge h⟩)
  by_cases h1 : n % 7 = 1
  · by_cases h : 676302730297344 ≤ n
    · exact mod_seven_1 n h h1
    · exact hfinite n hn hq (Or.inr (Or.inl ⟨h1, lt_of_not_ge h⟩))
  by_cases h5 : n % 7 = 5
  · by_cases h : 1521681143169024 ≤ n
    · exact mod_seven_5 n h h5
    · exact hfinite n hn hq (Or.inr (Or.inr ⟨h5, lt_of_not_ge h⟩))
  exact hother n hn hq h0 h1 h5

end OMA.R_oeis_a373421_R1_H2_R2
