import OMAStatements.S_oeis_a072753
import Mathlib

-- Reduction oeis-a072753.R1
-- Credit: @lastguru-net

/-!
# A072753 and the cutoff in the Goldbach implication

The step-six progression and the boundary issue are discussed in the
LeftToSolve notes by @joce (#949159, #949162), @csjune (#1561901)
and @perturbedmuffin (#1846693). We prove that the uniform hypothesis
leaves at most one possible exceptional half-sum, at K+1 or K+2.

Write a = sieveGap m, p = primeAt m, q = primeAt (m+1). Failure forces
a longest cover of the interior of a pair of progressions. Every class
needs a private point, so in particular the p-class must hit a composite
with no smaller sieving prime factor, paired with a prime at least q.
This gives a lower bound for the even number. At the next prime we can
use the two new slots on the two endpoints and extend the run at both
ends. The hypothesis at the start of the next block gives an upper bound.

Finally, 6a+7 is prime and the primality of 6a+5 determines which
boundary is possible. The two remaining arithmetic questions are
independent of K. The lemma later_blocks explains the tail hypothesis.
-/

namespace OMA.R_oeis_a072753_R1

open OMA.S_oeis_a072753

lemma pa_prime (j : ℕ) : (primeAt j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j - 1)

lemma pa_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : primeAt i < primeAt j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i - 1 < j - 1 by omega)

lemma pa_ge {j : ℕ} (hj : 3 ≤ j) : 5 ≤ primeAt j := by
  rw [← Nat.nth_prime_two_eq_five]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 2 ≤ j - 1 by omega)

lemma pa_index {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hps : p < primeAt (m+1)) : ∃ j ∈ Set.Icc 3 m, primeAt j = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lo : 2 ≤ Nat.count Nat.Prime p := by
    apply mono.le_iff_le.mp
    rwa [Nat.nth_prime_two_eq_five, Nat.nth_count hp]
  have hi : Nat.count Nat.Prime p < 3 + k := by
    apply mono.lt_iff_lt.mp
    rw [Nat.nth_count hp]
    exact hps
  exact ⟨Nat.count Nat.Prime p + 1, ⟨by omega, by omega⟩, Nat.nth_count hp⟩

/-- A composite candidate has a prime factor in the sieving range. -/
lemma composite_hit {m x : ℕ} (hm : 3 ≤ m) (hx : 2 ≤ x) (h2 : ¬ 2 ∣ x)
    (h3 : ¬ 3 ∣ x) (hle : x < primeAt (m+1)^2) (hc : ¬ x.Prime) :
    ∃ j ∈ Set.Icc 3 m, primeAt j ∣ x := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Nat.minFac_dvd x
  have lo : 5 ≤ x.minFac := by
    have hne2 : x.minFac ≠ 2 := fun h => h2 (h ▸ hd)
    have hne3 : x.minFac ≠ 3 := fun h => h3 (h ▸ hd)
    have := hp.mod_two_eq_one_iff_ne_two.mpr hne2
    have := hp.two_le
    omega
  have hi : x.minFac < primeAt (m+1) := by
    have hsq := Nat.minFac_sq_le_self (show 0 < x by omega) hc
    exact lt_of_not_ge fun h => (hle.not_ge ((Nat.pow_le_pow_left h 2).trans hsq))
  obtain ⟨j,hj,hp'⟩ := pa_index hm hp lo hi
  exact ⟨j,hj,hp'.symm ▸ hd⟩

/-- Apply CRT to the position just before a missed integer. Shifting the
result up by one places the missed integer in the first positive period. -/
lemma le_gap {m L : ℕ} (h : Coverable m L) : L ≤ sieveGap m := by
  refine le_csSup ?_ (show L ∈ {k : ℕ | Coverable m k} from h)
  let t := Finset.Icc 3 m
  refine ⟨∏ j ∈ t, primeAt j, ?_⟩
  rintro k ⟨c, d, hcd⟩
  let r := fun j =>
    if c j % primeAt j ≠ 1 ∧ d j % primeAt j ≠ 1 then 0
    else if c j % primeAt j ≠ 2 ∧ d j % primeAt j ≠ 2 then 1 else 2
  have hn : ∀ i ∈ t, primeAt i ≠ 0 := fun i _ => (pa_prime i).ne_zero
  have hp : Set.Pairwise (t : Set ℕ) (fun i j => (primeAt i).Coprime (primeAt j)) := by
    intro i hi j hj hne
    apply (Nat.coprime_primes (pa_prime i) (pa_prime j)).mpr
    have hi' := (Finset.mem_Icc.mp (show i ∈ t from hi)).1
    have hj' := (Finset.mem_Icc.mp (show j ∈ t from hj)).1
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (pa_mono (by omega) hij).ne
    · exact (pa_mono (by omega) hji).ne'
  let x := Nat.chineseRemainderOfFinset r primeAt t hn hp
  have hx : x.val < ∏ j ∈ t, primeAt j :=
    Nat.chineseRemainderOfFinset_lt_prod r primeAt hn hp
  by_contra! hbig
  obtain ⟨j, hj, hjcd⟩ := hcd (x.val + 1) ⟨by omega, by omega⟩
  have hxj := (x.property j (Finset.mem_Icc.mpr hj)).add_right 1
  have hsmall : r j + 1 < primeAt j := by
    have := pa_ge hj.1
    unfold r
    split_ifs <;> omega
  have hmiss : r j + 1 = c j % primeAt j ∨ r j + 1 = d j % primeAt j := by
    rw [← Nat.mod_eq_of_lt hsmall]
    exact hjcd.imp (fun hc => hxj.symm.trans hc) (fun hd => hxj.symm.trans hd)
  unfold r at hmiss
  split_ifs at hmiss <;> omega

/-- Each slot needs only pairwise congruence. An empty slot may use residue zero. -/
lemma two_slots {m L : ℕ} (A B : ℕ → ℕ → Prop)
    (ha : ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, ∀ k ∈ Set.Icc 1 L,
      A j i → A j k → i ≡ k [MOD primeAt j])
    (hb : ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, ∀ k ∈ Set.Icc 1 L,
      B j i → B j k → i ≡ k [MOD primeAt j])
    (hc : ∀ i ∈ Set.Icc 1 L, ∃ j ∈ Set.Icc 3 m, A j i ∨ B j i) :
    Coverable m L := by
  classical
  have rep (X : ℕ → ℕ → Prop)
      (hx : ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, ∀ k ∈ Set.Icc 1 L,
        X j i → X j k → i ≡ k [MOD primeAt j]) :
      ∃ c : ℕ → ℕ, ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, X j i → i ≡ c j [MOD primeAt j] := by
    have h : ∀ j : ℕ, ∃ u : ℕ, j ∈ Set.Icc 3 m →
        ∀ i ∈ Set.Icc 1 L, X j i → i ≡ u [MOD primeAt j] := by
      intro j
      by_cases hj : ∃ k ∈ Set.Icc 1 L, X j k
      · obtain ⟨k, hk, hX⟩ := hj
        exact ⟨k, fun hj i hi hiX => hx j hj i hi k hk hiX hX⟩
      · exact ⟨0, fun _ i hi hiX => (hj ⟨i, hi, hiX⟩).elim⟩
    choose c hc' using h
    exact ⟨c, hc'⟩
  obtain ⟨c, hca⟩ := rep A ha
  obtain ⟨d, hdb⟩ := rep B hb
  refine ⟨c, d, ?_⟩
  intro i hi
  obtain ⟨j, hj, h⟩ := hc i hi
  exact ⟨j, hj, h.imp (hca j hj i hi) (hdb j hj i hi)⟩

/-- If a slot had no private point, moving it to the next integer would
extend an already longest cover. -/
lemma slot_essential
    {m L : ℕ} (A B : ℕ → ℕ → Prop)
    (ha : ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, ∀ k ∈ Set.Icc 1 L,
      A j i → A j k → i ≡ k [MOD primeAt j])
    (hb : ∀ j ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 L, ∀ k ∈ Set.Icc 1 L,
      B j i → B j k → i ≡ k [MOD primeAt j])
    (hc : ∀ i ∈ Set.Icc 1 L, ∃ j ∈ Set.Icc 3 m, A j i ∨ B j i)
    (hl : L = sieveGap m) (j : ℕ) (hj : j ∈ Set.Icc 3 m) :
    ∃ i ∈ Set.Icc 1 L, A j i ∧ (∀ k ∈ Set.Icc 3 m, B k i → False) ∧
      (∀ k ∈ Set.Icc 3 m, A k i → k = j) := by
  by_contra hn
  let A' := fun k i => (k = j ∧ i = L+1) ∨ (k ≠ j ∧ i ∈ Set.Icc 1 L ∧ A k i)
  let B' := fun k i => i ∈ Set.Icc 1 L ∧ B k i
  have hext : Coverable m (L+1) := by
    apply two_slots A' B'
    · intro k hk i _ t _ hi ht
      rcases hi with ⟨hki, rfl⟩ | ⟨hki, hi, hAi⟩ <;>
        rcases ht with ⟨hkt, rfl⟩ | ⟨hkt, ht, hAt⟩
      · exact Nat.ModEq.refl _
      · exact (hkt hki).elim
      · exact (hki hkt).elim
      · exact ha k hk i hi t ht hAi hAt
    · intro k hk i _ t _ hi ht
      exact hb k hk i hi.1 t ht.1 hi.2 ht.2
    · intro i hi
      by_cases hit : i = L+1
      · exact ⟨j, hj, Or.inl (Or.inl ⟨rfl, hit⟩)⟩
      have hi' : i ∈ Set.Icc 1 L := ⟨hi.1, by have := hi.2; omega⟩
      by_contra hmiss
      have hB : ∀ k ∈ Set.Icc 3 m, B k i → False :=
        fun k hk hkB => hmiss ⟨k, hk, Or.inr ⟨hi', hkB⟩⟩
      have hA : ∀ k ∈ Set.Icc 3 m, A k i → k = j := by
        intro k hk hkA
        by_contra hne
        exact hmiss ⟨k, hk, Or.inl (Or.inr ⟨hne, hi', hkA⟩)⟩
      obtain ⟨k, hk, ha' | hb'⟩ := hc i hi'
      · exact hn ⟨i, hi', hA k hk ha' ▸ ha', hB, hA⟩
      · exact hB k hk hb'
  have := le_gap hext
  omega

lemma slot_mod {j i k : ℕ} (hj : 3 ≤ j) (c : ℤ)
    (hi : (primeAt j : ℤ) ∣ 6*(i:ℤ)+c) (hk : (primeAt j : ℤ) ∣ 6*(k:ℤ)+c) :
    i ≡ k [MOD primeAt j] := by
  have hp := Nat.prime_iff_prime_int.mp (pa_prime j)
  have hn : ¬ (primeAt j : ℤ) ∣ 6 := by
    intro h
    have hd : primeAt j ∣ 2 * 3 := by exact_mod_cast h
    have hl := pa_ge hj
    rcases (pa_prime j).dvd_mul.mp hd with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
  apply Nat.modEq_iff_dvd.mpr
  apply Or.resolve_left (hp.dvd_or_dvd (a := 6) _) hn
  rw [show 6 * ((k:ℤ) - i) = (6*k+c) - (6*i+c) by ring]
  exact dvd_sub hk hi

/-- Beyond each artificial endpoint the absolute values are coprime
to six and still small enough for an old sieving prime to hit. -/
lemma outer_hit {m x : ℕ} (hm : 3 ≤ m) (hx : 2 ≤ x) (h2 : ¬ 2 ∣ x)
    (h3 : ¬ 3 ∣ x) (hle : x ≤ primeAt m) :
    ∃ j ∈ Set.Icc 3 m, primeAt j ∣ x := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hd := Nat.minFac_dvd x
  have lo : 5 ≤ x.minFac := by
    have hne2 : x.minFac ≠ 2 := fun h => h2 (h ▸ hd)
    have hne3 : x.minFac ≠ 3 := fun h => h3 (h ▸ hd)
    have := hp.mod_two_eq_one_iff_ne_two.mpr hne2
    have := hp.two_le
    omega
  have hi := lt_of_le_of_lt ((Nat.le_of_dvd (by omega : 0 < x) hd).trans hle)
      (pa_mono (i := m) (j := m+1) (by omega) (by omega))
  obtain ⟨j,hj,hp'⟩ := pa_index hm hp lo hi
  exact ⟨j,hj,hp'.symm ▸ hd⟩

/-- Spend the two slots of the next prime at the endpoints. Extend both
ends further using the same two progressions for each old prime. -/
lemma extend_both {m a b : ℕ} (hm : 3 ≤ m) (hb : b = 0 ∨ b = 1)
    (hc : ∀ i ∈ Set.Icc 1 a, ∃ j ∈ Set.Icc 3 m,
      primeAt j ∣ 6*i+2*b-1 ∨ primeAt j ∣ 6*(a+1-i)+1) :
    a + 2 + 2*((primeAt m - 1)/6) ≤ sieveGap (m+1) := by
  let t := (primeAt m - 1)/6
  have hp := pa_ge hm
  have ht : 6*t+1 ≤ primeAt m := by unfold t; omega
  let c : ℤ := 2*(b:ℤ)-1-6*((t:ℤ)+1)
  let d : ℤ := -6*((a:ℤ)+t+2)-1
  let A := fun j k : ℕ => if j ≤ m then (primeAt j : ℤ) ∣ 6*(k:ℤ)+c else k = t+1
  let B := fun j k : ℕ => if j ≤ m then (primeAt j : ℤ) ∣ 6*(k:ℤ)+d else k = a+t+2
  apply le_gap
  apply two_slots A B
  · intro j hj i _ k _ hi hk
    unfold A at hi hk
    split_ifs at hi hk
    · exact slot_mod hj.1 c hi hk
    · rw [hi, hk]
  · intro j hj i _ k _ hi hk
    unfold B at hi hk
    split_ifs at hi hk
    · exact slot_mod hj.1 d hi hk
    · rw [hi, hk]
  intro k hk
  have hk1 := hk.1
  have hk2 : k ≤ a+2+2*t := hk.2
  have hj : m+1 ∈ Set.Icc 3 (m+1) := ⟨by omega, le_rfl⟩
  by_cases he : k = t+1
  · exact ⟨m+1, hj, Or.inl (by simp [A, he])⟩
  by_cases hf : k = a+t+2
  · exact ⟨m+1, hj, Or.inr (by simp [B, hf])⟩
  by_cases hl : k < t+1
  · let x := 6*(t+1-k)+1-2*b
    obtain ⟨j, hj', hd⟩ := outer_hit (x := x) hm (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
    refine ⟨j, ⟨hj'.1, hj'.2.trans (Nat.le_succ m)⟩, Or.inl ?_⟩
    unfold A
    rw [if_pos hj'.2, show 6*(k:ℤ)+c = -(x:ℤ) by unfold c x; omega, Int.dvd_neg]
    exact Int.natCast_dvd_natCast.mpr hd
  by_cases hr : a+t+2 < k
  · let x := 6*(k-(a+t+2))-1
    obtain ⟨j, hj', hd⟩ := outer_hit (x := x) hm (by unfold x; omega)
      (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
    refine ⟨j, ⟨hj'.1, hj'.2.trans (Nat.le_succ m)⟩, Or.inr ?_⟩
    unfold B
    rw [if_pos hj'.2, show 6*(k:ℤ)+d = (x:ℤ) by unfold d x; omega]
    exact Int.natCast_dvd_natCast.mpr hd
  let i := k-(t+1)
  have hi : i ∈ Set.Icc 1 a := ⟨by unfold i; omega, by unfold i; omega⟩
  obtain ⟨j, hj', ha | hb'⟩ := hc i hi
  · refine ⟨j, ⟨hj'.1, hj'.2.trans (Nat.le_succ m)⟩, Or.inl ?_⟩
    unfold A
    rw [if_pos hj'.2, show 6*(k:ℤ)+c = ((6*i+2*b-1:ℕ):ℤ) by unfold c i; omega]
    exact Int.natCast_dvd_natCast.mpr ha
  · refine ⟨j, ⟨hj'.1, hj'.2.trans (Nat.le_succ m)⟩, Or.inr ?_⟩
    unfold B
    rw [if_pos hj'.2, show 6*(k:ℤ)+d = -((6*(a+1-i)+1:ℕ):ℤ) by unfold d i; omega,
      Int.dvd_neg]
    exact Int.natCast_dvd_natCast.mpr hb'

/-- If the only sieving prime dividing x is the last one, then the cofactor
is either that same prime or at least the next prime. -/
lemma rough_product {m x : ℕ} (hm : 3 ≤ m) (hx : 2 ≤ x) (h2 : ¬ 2 ∣ x)
    (h3 : ¬ 3 ∣ x) (hc : ¬ x.Prime) (hd : primeAt m ∣ x)
    (hpriv : ∀ k ∈ Set.Icc 3 m, primeAt k ∣ x → k = m) :
    x = primeAt m ^ 2 ∨ primeAt m * primeAt (m+1) ≤ x := by
  obtain ⟨y, rfl⟩ := hd
  rcases le_or_gt (primeAt (m+1)) y with h | h
  · exact Or.inr (Nat.mul_le_mul_left _ h)
  left
  have hy : 2 ≤ y := by
    by_contra! hsmall
    interval_cases y
    · simp at hx
    · exact hc (by simpa using pa_prime m)
  have hp := Nat.minFac_prime (show y ≠ 1 by omega)
  have hd : y.minFac ∣ primeAt m * y := dvd_mul_of_dvd_right (Nat.minFac_dvd y) _
  have h5 : 5 ≤ y.minFac := by
    have hne2 : y.minFac ≠ 2 := fun e => h2 (e ▸ hd)
    have hne3 : y.minFac ≠ 3 := fun e => h3 (e ▸ hd)
    have := hp.mod_two_eq_one_iff_ne_two.mpr hne2
    have := hp.two_le
    omega
  obtain ⟨k, hk, he⟩ := pa_index hm hp h5 ((Nat.minFac_le (by omega : 0 < y)).trans_lt h)
  have hkm := hpriv k hk (he.symm ▸ hd)
  subst k
  by_cases hy' : y.Prime
  · rw [hy'.minFac_eq] at he
    rw [← he, sq]
  -- A composite cofactor would be at least the square of the last prime.
  -- Bertrand supplies an intervening prime, contradicting consecutiveness.
  have hsq := Nat.minFac_sq_le_self (show 0 < y by omega) hy'
  rw [← he, sq] at hsq
  have hm5 := pa_ge hm
  obtain ⟨q, hq, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt m) (by omega)
  have hqy : q ≤ y := hu.trans ((Nat.mul_le_mul_right _ (pa_prime m).two_le).trans hsq)
  obtain ⟨j, hj, hjq⟩ := pa_index hm hq (by omega) (hqy.trans_lt h)
  have hjm : j < m := lt_of_le_of_ne hj.2 (by rintro rfl; omega)
  exact False.elim (hl.not_ge (hjq ▸ (pa_mono (by have := hj.1; omega) hjm).le))

lemma prime_square_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p ^ 2 % 6 = 1 := by
  have h2 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [sq, Nat.mul_mod]
  rcases (show p % 6 = 1 ∨ p % 6 = 5 by omega) with h | h <;> rw [h]

/-- Neither endpoint of a longest run can pass a divisibility test:
otherwise the same two slots per prime cover one more position. -/
lemma endpoint_primes {m a b : ℕ} (hm : 3 ≤ m) (hb : b = 0 ∨ b = 1) (ha : a = sieveGap m)
    (hx : 6*(a+1)+2*b+1 < primeAt (m+1)^2)
    (hc : ∀ i ∈ Set.Icc 1 a, ∃ j ∈ Set.Icc 3 m,
      primeAt j ∣ 6*i+2*b-1 ∨ primeAt j ∣ 6*(a+1-i)+1) :
    (6*(a+1)+2*b-1).Prime ∧ (b=0 → (6*(a+1)+1).Prime) := by
  have no_extension (c d : ℤ)
      (h : ∀ i ∈ Set.Icc 1 (a+1), ∃ j ∈ Set.Icc 3 m,
        (primeAt j : ℤ) ∣ 6*(i:ℤ)+c ∨ (primeAt j : ℤ) ∣ 6*(i:ℤ)+d) : False := by
    have ext : Coverable m (a+1) :=
      two_slots (fun j i => (primeAt j : ℤ) ∣ 6*(i:ℤ)+c)
        (fun j i => (primeAt j : ℤ) ∣ 6*(i:ℤ)+d)
        (fun _ hj _ _ _ _ => slot_mod hj.1 c)
        (fun _ hj _ _ _ _ => slot_mod hj.1 d) h
    have := le_gap ext
    omega
  have shifted (i t : ℕ) (hi : i-t ∈ Set.Icc 1 a) :
      ∃ j ∈ Set.Icc 3 m, (primeAt j : ℤ) ∣ 6*(i:ℤ)+(2*(b:ℤ)-1-6*t) ∨
        (primeAt j : ℤ) ∣ 6*(i:ℤ)+(-(6*((a:ℤ)+1)+1)-6*t) := by
    obtain ⟨j,hj,h⟩ := hc (i-t) hi
    obtain ⟨hlo,hhi⟩ := hi
    refine ⟨j,hj,?_⟩
    rcases h with h | h
    · left
      rw [show 6*(i:ℤ)+(2*(b:ℤ)-1-6*t) = ((6*(i-t)+2*b-1 : ℕ) : ℤ) by omega]
      exact_mod_cast h
    · right
      rw [show 6*(i:ℤ)+(-(6*((a:ℤ)+1)+1)-6*t) =
        -((6*(a+1-(i-t))+1 : ℕ) : ℤ) by omega, dvd_neg]
      exact_mod_cast h
  constructor
  · by_contra hn
    obtain ⟨j,hj,hd⟩ := composite_hit hm (by omega) (by omega) (by omega) (by omega) hn
    apply no_extension (2*(b:ℤ)-1-6*(0:ℕ)) (-(6*((a:ℤ)+1)+1)-6*(0:ℕ))
    rintro i ⟨hlo,hhi⟩
    by_cases h : i = a+1
    · refine ⟨j,hj,Or.inl ?_⟩
      rw [show 6*(i:ℤ)+(2*(b:ℤ)-1-6*(0:ℕ)) = ((6*(a+1)+2*b-1 : ℕ) : ℤ) by omega]
      exact_mod_cast hd
    · exact shifted i 0 ⟨by omega,by omega⟩
  · intro _
    by_contra hn
    obtain ⟨j,hj,hd⟩ := composite_hit hm (by omega) (by omega) (by omega) (by omega) hn
    apply no_extension (2*(b:ℤ)-1-6*(1:ℕ)) (-(6*((a:ℤ)+1)+1)-6*(1:ℕ))
    rintro i ⟨hlo,hhi⟩
    by_cases h : i = 1
    · refine ⟨j,hj,Or.inr ?_⟩
      rw [show 6*(i:ℤ)+(-(6*((a:ℤ)+1)+1)-6*(1:ℕ)) =
        -((6*(a+1)+1 : ℕ) : ℤ) by omega, dvd_neg]
      exact_mod_cast hd
    · exact shifted i 1 ⟨by omega,by omega⟩

lemma hits_pair {N m x y : ℕ} (hs : SieveIndex N m) (h : x+y = 2*N)
    (hx : 2 ≤ x) (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x)
    (hy : 2 ≤ y) (k2 : ¬ 2 ∣ y) (k3 : ¬ 3 ∣ y)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    ∃ j ∈ Set.Icc 3 m, primeAt j ∣ x ∨ primeAt j ∣ y := by
  have := hs.2.2
  by_cases hp : x.Prime
  · obtain ⟨j,hj,hjy⟩ := composite_hit hs.1 hy k2 k3 (by omega)
      (fun hq => hf ⟨x,y,hp,hq,h⟩)
    exact ⟨j,hj,.inr hjy⟩
  obtain ⟨j,hj,hjx⟩ := composite_hit hs.1 hx h2 h3 (by omega) hp
  exact ⟨j,hj,.inl hjx⟩

lemma forward_slot {j L b : ℕ} (hj : j ∈ Set.Icc 3 L) (a : ℕ) :
    ∀ i ∈ Set.Icc 1 a, ∀ k ∈ Set.Icc 1 a,
    primeAt j ∣ 6*i+2*b-1 → primeAt j ∣ 6*k+2*b-1 → i ≡ k [MOD primeAt j] := by
  intro i hi k hk h1 h2
  have := hi.1
  have := hk.1
  apply slot_mod hj.1 (2*b-1)
  · rw [show 6*(i:ℤ)+(2*b-1) = ((6*i+2*b-1 : ℕ) : ℤ) by omega]
    exact_mod_cast h1
  · rw [show 6*(k:ℤ)+(2*b-1) = ((6*k+2*b-1 : ℕ) : ℤ) by omega]
    exact_mod_cast h2

lemma backward_slot {j L : ℕ} (hj : j ∈ Set.Icc 3 L) (a t : ℕ) (ht : 6*a ≤ t) :
    ∀ i ∈ Set.Icc 1 a, ∀ k ∈ Set.Icc 1 a,
    primeAt j ∣ t-6*i → primeAt j ∣ t-6*k → i ≡ k [MOD primeAt j] := by
  intro i hi k hk h1 h2
  have := hi.2
  have := hk.2
  apply slot_mod hj.1 (-(t:ℤ))
  · rw [show 6*(i:ℤ)+(-(t:ℤ)) = -((t-6*i : ℕ) : ℤ) by omega, dvd_neg]
    exact_mod_cast h1
  · rw [show 6*(k:ℤ)+(-(t:ℤ)) = -((t-6*k : ℕ) : ℤ) by omega, dvd_neg]
    exact_mod_cast h2

/-- The progression has room for a full extra index unless N is one of
the two integers immediately following the strict threshold. -/
lemma boundary {N m a : ℕ} (hs : SieveIndex N m) (ha : a = sieveGap m)
    (hlo : 3*a < N-2) (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    ∃ b : ℕ, (b = 0 ∨ b = 1) ∧ N = 3*(a+1)+b := by
  by_cases hn : N ≤ 3*a+4
  · exact ⟨N-3*(a+1),by omega,by omega⟩
  let b := if N%3 = 1 then 1 else 0
  let t := 2*N+1-2*b
  have ht : 6*(a+1)+5 ≤ t ∧ ¬ 3 ∣ t ∧ ¬ 2 ∣ t := by
    unfold t b
    split <;> omega
  have hcov : Coverable m (a+1) := by
    apply two_slots (fun j i => primeAt j ∣ 6*i+2*b-1)
      (fun j i => primeAt j ∣ t-6*i) (fun _ hj => forward_slot hj _)
      (fun _ hj => backward_slot hj _ _ (by omega))
    intro i hi
    obtain ⟨h1,h2⟩ := hi
    have hb : b = 0 ∨ b = 1 := by unfold b; split <;> simp
    have he : 6*i+2*b-1+(t-6*i) = 2*N := by unfold t at *; omega
    exact hits_pair hs he (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf
  have := le_gap hcov
  omega

lemma interior {N m a b : ℕ} (hs : SieveIndex N m)
    (hb : b = 0 ∨ b = 1) (he : N = 3*(a+1)+b)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    ∀ i ∈ Set.Icc 1 a, ∃ j ∈ Set.Icc 3 m,
      primeAt j ∣ 6*i+2*b-1 ∨ primeAt j ∣ 6*(a+1-i)+1 := by
  intro i hi
  obtain ⟨h1,h2⟩ := hi
  exact hits_pair hs (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hf

/-- Each sieving prime has a private composite on the first side.
The partner of that composite must itself be a prime above the sieve. -/
lemma private_pair {N m a b : ℕ} (hs : SieveIndex N m) (ha : a = sieveGap m)
    (hb : b = 0 ∨ b = 1) (he : N = 3*(a+1)+b)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N)
    (j : ℕ) (hj : j ∈ Set.Icc 3 m) :
    ∃ x y : ℕ, x+y = 2*N ∧ 2 ≤ x ∧ ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧
      (b = 0 → x % 6 = 5) ∧ ¬ x.Prime ∧ primeAt j ∣ x ∧
      (∀ k ∈ Set.Icc 3 m, primeAt k ∣ x → k = j) ∧ y.Prime ∧ primeAt (m+1) ≤ y := by
  have hc := interior hs hb he hf
  have hback : ∀ k ∈ Set.Icc 3 m, ∀ i ∈ Set.Icc 1 a, ∀ l ∈ Set.Icc 1 a,
      primeAt k ∣ 6*(a+1-i)+1 → primeAt k ∣ 6*(a+1-l)+1 → i ≡ l [MOD primeAt k] := by
    intro k hk i hi l hl
    have := hi.2
    have := hl.2
    rw [show 6*(a+1-i)+1 = 6*(a+1)+1-6*i by omega,
      show 6*(a+1-l)+1 = 6*(a+1)+1-6*l by omega]
    exact backward_slot hk a _ (by omega) i hi l hl
  obtain ⟨i,hi,hd,hy,hpriv⟩ :=
    slot_essential (fun k i => primeAt k ∣ 6*i+2*b-1) (fun k i => primeAt k ∣ 6*(a+1-i)+1)
      (fun _ hk => forward_slot hk _) hback hc ha j hj
  obtain ⟨hi1,hi2⟩ := hi
  have hp : (6*(a+1-i)+1).Prime := by
    by_contra hn
    have := hs.2.2
    obtain ⟨k,hk,h⟩ := composite_hit hs.1 (by omega) (by omega) (by omega) (by omega) hn
    exact hy k hk h
  have hlarge : primeAt (m+1) ≤ 6*(a+1-i)+1 := by
    by_contra! h
    obtain ⟨k,hk,heq⟩ := pa_index hs.1 hp (by omega) h
    exact hy k hk heq.dvd
  exact ⟨6*i+2*b-1,6*(a+1-i)+1,by omega,by omega,by omega,by omega,by omega,
    fun hx => hf ⟨_,_,hx,hp,by omega⟩,hd,hpriv,hp,hlarge⟩

lemma lower_window {N m a b : ℕ} (hs : SieveIndex N m) (ha : a = sieveGap m)
    (hb : b = 0 ∨ b = 1) (he : N = 3*(a+1)+b)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    primeAt m ^ 2 + primeAt (m+1) ≤ 2*N ∧
    (b=0 → primeAt m * primeAt (m+1) + primeAt (m+1) ≤ 2*N) ∧
    (∀ j ∈ Set.Icc 3 m, ¬ primeAt j ∣ 2*N) := by
  have hm := hs.1
  obtain ⟨x,y,hxy,hx,h2,h3,hx6,hc,hd,hpriv,_,hy⟩ :=
    private_pair hs ha hb he hf m ⟨hm, le_rfl⟩
  have hr := rough_product hm hx h2 h3 hc hd hpriv
  have hle : primeAt m ^ 2 ≤ primeAt m * primeAt (m+1) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (pa_mono (by omega) (by omega)).le
  have hsq := prime_square_six (pa_prime m) (pa_ge hm)
  refine ⟨by omega, by intro hb0; have := hx6 hb0; omega, ?_⟩
  intro j hj hjd
  obtain ⟨u,v,huv,_,_,_,_,_,hu,_,hpv,hv⟩ := private_pair hs ha hb he hf j hj
  rw [← huv] at hjd
  have hdiv := (Nat.dvd_add_right hu).mp hjd
  have := pa_ge hj.1
  have ht := pa_mono (i := j) (j := m+1) (by have := hj.1; omega) (by have := hj.2; omega)
  rcases (Nat.dvd_prime hpv).mp hdiv with h | h <;> omega

/-- Apply the uniform hypothesis at the first integer in each later block.
The square of a prime above three is 1 modulo six. -/
lemma future_gaps {K N m : ℕ}
    (h : ∀ n r : ℕ, K < n → SieveIndex n r → 3 * sieveGap r < n - 2)
    (hn : K < N) (hs : SieveIndex N m) :
    ∀ r > m, 6 * sieveGap r + 7 ≤ primeAt r ^ 2 := by
  intro r hr
  have hm := hs.1
  have hr3 : 3 ≤ r := by omega
  have hsq := prime_square_six (pa_prime r) (pa_ge hr3)
  have hlo : 2*N ≤ primeAt r ^ 2 := by
    refine le_trans hs.2.2 (Nat.pow_le_pow_left ?_ 2)
    rcases (show m+1 ≤ r by omega).eq_or_lt with he | ht
    · exact le_of_eq (congrArg primeAt he)
    · exact (pa_mono (by omega) ht).le
  have hhi : primeAt r ^ 2 < primeAt (r+1) ^ 2 :=
    Nat.pow_lt_pow_left (pa_mono (by omega) (by omega)) (by decide)
  have := h ((primeAt r ^ 2 + 1)/2) r (by omega) ⟨hr3,by omega,by omega⟩
  omega

/-- A counterexample at the boundary can only occur during the first
two integers after the cutoff, inside a block already begun at K. -/
lemma cutoff_location {K N m a b : ℕ}
    (h : ∀ n r : ℕ, K < n → SieveIndex n r → 3 * sieveGap r < n - 2)
    (_hn : K < N) (hs : SieveIndex N m) (ha : a = sieveGap m)
    (hb : b = 0 ∨ b = 1) (he : N = 3*(a+1)+b)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    N ≤ K+1+b ∧ primeAt m ^ 2 < 2*K := by
  have hw := (lower_window hs ha hb he hf).1
  have hm := hs.1
  have hp := pa_ge (j := m+1) (by omega)
  have hi := hs.2.2
  have hsmall : 3*a+2 ≤ K := by
    by_contra! hbig
    have := h (3*a+2) m hbig ⟨hm,by omega,by omega⟩
    omega
  have hsq := prime_square_six (pa_prime m) (pa_ge hm)
  omega

/-- In particular, increasing the given cutoff by two suffices without
any extra assumptions on gaps or on the location of K within its block. -/
theorem beyond_two (K : ℕ)
    (h : ∀ n r : ℕ, K < n → SieveIndex n r → 3 * sieveGap r < n - 2)
    (N m : ℕ) (hn : K+2 < N) (hs : SieveIndex N m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N := by
  by_contra hf
  obtain ⟨b,hb,he⟩ := boundary hs rfl (h N m (by omega) hs) hf
  have := (cutoff_location h (by omega : K < N) hs rfl hb he hf).1
  omega

lemma narrow {K N m a b : ℕ}
    (h : ∀ n r : ℕ, K < n → SieveIndex n r → 3 * sieveGap r < n - 2)
    (hn : K < N) (hs : SieveIndex N m) (ha : a = sieveGap m)
    (hb : b = 0 ∨ b = 1) (he : N = 3*(a+1)+b)
    (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N) :
    6*a+19+12*((primeAt m-1)/6) ≤ primeAt (m+1)^2 ∧
    (6*a+7).Prime ∧ ((6*a+5).Prime ↔ b = 0) := by
  have hc := interior hs hb he hf
  have hu := future_gaps h hn hs (m+1) (by omega)
  have hext := extend_both hs.1 hb hc
  obtain ⟨hl,hr⟩ := endpoint_primes hs.1 hb ha (by omega) hc
  refine ⟨by omega,?_,?_⟩
  · rcases hb with h0 | h1
    · rw [show 6*a+7 = 6*(a+1)+1 by omega]; exact hr h0
    · rwa [show 6*a+7 = 6*(a+1)+2*b-1 by omega]
  · constructor
    · intro hp
      by_contra hb0
      exact hf ⟨3,6*a+5,by decide,hp,by omega⟩
    · intro hb0
      rwa [show 6*a+5 = 6*(a+1)+2*b-1 by omega]

/-- Every possible failure in a fixed block has the same half-sum.
The prime test at 6a+5 determines which of the two boundaries can fail. -/
lemma unique_in_block {K N M m : ℕ}
    (h : ∀ n r : ℕ, K < n → SieveIndex n r → 3 * sieveGap r < n - 2)
    (hn : K < N) (hs : SieveIndex N m) (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N)
    (hn' : K < M) (hs' : SieveIndex M m) (hf' : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*M) :
    N = M := by
  obtain ⟨b,hb,he⟩ := boundary hs rfl (h N m hn hs) hf
  obtain ⟨c,hc,hd⟩ := boundary hs' rfl (h M m hn' hs') hf'
  have heq := (narrow h hn hs rfl hb he hf).2.2.symm.trans (narrow h hn' hs' rfl hc hd hf').2.2
  omega

/-- Under the sieve hypothesis the set of failing half-sums for a fixed
cutoff has at most one element, even across all prime blocks. -/
theorem unique_exception {K N M m r : ℕ}
    (h : ∀ n s : ℕ, K < n → SieveIndex n s → 3 * sieveGap s < n - 2)
    (hn : K < N) (hs : SieveIndex N m) (hf : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*N)
    (hn' : K < M) (hs' : SieveIndex M r) (hf' : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*M) :
    N = M := by
  have hm := hs.1
  have hr := hs'.1
  obtain ⟨b,hb,he⟩ := boundary hs rfl (h N m hn hs) hf
  obtain ⟨c,hc,hd⟩ := boundary hs' rfl (h M r hn' hs') hf'
  have h1 := (cutoff_location h hn hs rfl hb he hf).2
  have h2 := (cutoff_location h hn' hs' rfl hc hd hf').2
  have h3 := hs.2.2
  have h4 := hs'.2.2
  have hmono : ∀ i j : ℕ, 3 ≤ i → i < j → primeAt (i+1)^2 ≤ primeAt j^2 := by
    intro i j hi hij
    rcases (show i+1 ≤ j by omega).eq_or_lt with heq | hlt
    · rw [heq]
    · exact Nat.pow_le_pow_left (pa_mono (by omega) hlt).le _
  rcases lt_trichotomy m r with hlt | hmr | hgt
  · have := hmono m r hm hlt
    omega
  · subst r
    exact unique_in_block h hn hs hf hn' hs' hf'
  · have := hmono r m hr hgt
    omega

/-- At a proposed exception, the bound in this block together with the
prime-square tests is precisely the uniform hypothesis with cutoff N-1.
This verifies that testing all future blocks loses no information. -/
theorem later_blocks {N m : ℕ} (hs : SieveIndex N m) :
    (∀ n r : ℕ, N-1 < n → SieveIndex n r → 3 * sieveGap r < n-2) ↔
      3 * sieveGap m < N-2 ∧ ∀ r > m, 6 * sieveGap r + 7 ≤ primeAt r ^ 2 := by
  have hm := hs.1
  have hsq := hs.2.1
  have hn : N-1 < N := by omega
  constructor
  · intro h
    exact ⟨h N m hn hs, future_gaps h hn hs⟩
  rintro ⟨h,ht⟩ n r hle hr
  obtain ⟨hr3,hlo,hhi⟩ := hr
  rcases lt_trichotomy r m with hlt | he | hgt
  · have hpm : primeAt (r+1)^2 ≤ primeAt m^2 := by
      rcases (show r+1 ≤ m by omega).eq_or_lt with heq | hl
      · rw [heq]
      · exact Nat.pow_le_pow_left (pa_mono (by omega) hl).le _
    omega
  · subst r
    omega
  · have := ht r hgt
    omega

/-- The first possible half-sum is 3a+3. Here the even number lies
between twin primes and above the product of consecutive sieve primes. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let a := sieveGap m
    let x := 6*a+6
    let p := primeAt m
    let q := primeAt (m+1)
    (∀ r > m, 6 * sieveGap r + 7 ≤ primeAt r ^ 2) →
    p*q + q ≤ x →
    x + 13 + 12*((p-1)/6) ≤ q^2 →
    (∀ j ∈ Set.Icc 3 m, ¬ primeAt j ∣ x) →
    (6*a+5).Prime → (6*a+7).Prime →
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = x

/-- The other half-sum is 3a+4. Below the product threshold the
private composite must be the square of the last sieving prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let a := sieveGap m
    let x := 6*a+8
    let p := primeAt m
    let q := primeAt (m+1)
    (∀ r > m, 6 * sieveGap r + 7 ≤ primeAt r ^ 2) →
    p^2 + q ≤ x →
    (p*q + q ≤ x ∨ (x-p^2).Prime) →
    x + 11 + 12*((p-1)/6) ≤ q^2 →
    (∀ j ∈ Set.Icc 3 m, ¬ primeAt j ∣ x) →
    ¬ (6*a+5).Prime → (6*a+7).Prime →
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u+v = x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072753.main := by
  intro hfirst hsecond K h N m hn hs
  by_contra hf
  let a := sieveGap m
  obtain ⟨b,hb,he⟩ := boundary (a := a) hs rfl (h N m hn hs) hf
  obtain ⟨hlo,hprod,hfree⟩ := lower_window hs rfl hb he hf
  obtain ⟨hhi,hp7,hp5⟩ := narrow h hn hs rfl hb he hf
  have ht := future_gaps h hn hs
  rcases hb with h0 | h1
  · have hx : 6*a+6 = 2*N := by omega
    have hg := hfirst m hs.1 ht (by change _ ≤ 6*a+6; rw [hx]; exact hprod h0)
      (by change 6*a+6+13+_ ≤ _; omega)
      (by change ∀ j ∈ Set.Icc 3 m, ¬ primeAt j ∣ 6*a+6; rwa [hx]) (hp5.mpr h0) hp7
    apply hf
    rw [← hx]
    exact hg
  · have hx : 6*a+8 = 2*N := by omega
    have hd : primeAt m * primeAt (m+1) + primeAt (m+1) ≤ 2*N ∨ (2*N-primeAt m^2).Prime := by
      obtain ⟨x,y,hxy,hx',h2,h3,_,hc,hdiv,hpriv,hy,hlarge⟩ :=
        private_pair hs rfl (.inr h1) he hf m ⟨hs.1, le_rfl⟩
      rcases rough_product hs.1 hx' h2 h3 hc hdiv hpriv with hsq | hge
      · right
        rwa [show 2*N-primeAt m^2 = y by omega]
      · left
        omega
    rw [← hx] at hlo hd hfree
    have hg := hsecond m hs.1 ht hlo hd (by change 6*a+8+11+_ ≤ _; omega)
      hfree (fun hp => (by omega : b ≠ 0) (hp5.mp hp)) hp7
    apply hf
    rw [← hx]
    exact hg

end OMA.R_oeis_a072753_R1
