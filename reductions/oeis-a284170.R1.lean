import OMAStatements.S_oeis_a284170

namespace OMA.R_oeis_a284170_R1
open OMA.S_oeis_a284170

/-- Bound the rising endpoints before proper-factor steps, outside the fixed residue pair modulo 3. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → ∃ B : ℕ, ∀ n : ℕ,
  pairSeq p q n ≤ pairSeq p q (n+1) →
  pairSeq p q (n+2) ≠ pairSeq p q n + pairSeq p q (n+1) + 1 →
  ¬ (pairSeq p q n % 3 = 2 ∧ pairSeq p q (n+1) % 3 = 2) → pairSeq p q (n+1) ≤ B

/-- Bound the rising endpoints before proper-factor steps in the fixed residue pair modulo 3. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → ∃ B : ℕ, ∀ n : ℕ,
  pairSeq p q n ≤ pairSeq p q (n+1) →
  pairSeq p q (n+2) ≠ pairSeq p q n + pairSeq p q (n+1) + 1 →
  (pairSeq p q n % 3 = 2 ∧ pairSeq p q (n+1) % 3 = 2) → pairSeq p q (n+1) ≤ B


lemma prime_gpf {m : ℕ} (hm : 1 < m) : (gpf m).Prime := by
  obtain ⟨a, ha, e⟩ := Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hm)
  unfold gpf
  rw [← e]
  exact Nat.prime_of_mem_primeFactors ha

lemma prime_pairSeq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    (pairSeq p q n).Prime := by
  induction n using Nat.twoStepInduction with
  | zero => exact hp
  | one => exact hq
  | more n h k =>
    apply prime_gpf
    have := h.two_le
    omega

/-- From any prime term, a greatest-factor step must discard a nontrivial factor within
the next square-of-the-term transitions. -/
theorem forced_division {f : ℕ → ℕ} (hf : ∀ n, (f n).Prime) :
    ∃ n < (f 0)^2, f (n+2) ≠ f n + f (n+1) + 1 := by
  classical
  let p := f 0
  have hp : p.Prime := hf 0
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let T : ZMod p × ZMod p → ZMod p × ZMod p := fun z => (z.2, z.1 + z.2 + 1)
  have hT : Function.Injective T := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    simp_all
  let v : ℕ → ZMod p × ZMod p := fun i => (f i, f (i+1))
  let k := Function.minimalPeriod T (v 0)
  have hk : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts (hT.mem_periodicPts _)
  have hcard : k ≤ p^2 := by
    simpa [k, Fintype.card_prod, ZMod.card, pow_two] using
      (Function.minimalPeriod_le_card (f := T) (x := v 0))
  have hfix : T^[k] (v 0) = v 0 := Function.isPeriodicPt_minimalPeriod _ _
  have hk2 : 2 ≤ k := by
    by_contra! h
    have e : k = 1 := by omega
    rw [e, Function.iterate_one] at hfix
    obtain ⟨h1,h2⟩ := Prod.mk.inj hfix
    change (f 1 : ZMod p) = (p : ZMod p) at h1
    change (p : ZMod p) + (f 1 : ZMod p) + 1 = (f 1 : ZMod p) at h2
    simp at h2
  by_contra! raw
  change ∀ n < p^2, _ at raw
  have iter : ∀ i ≤ k, T^[i] (v 0) = v i := by
    intro i
    induction i with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      apply Prod.ext
      · rfl
      · change (f j : ZMod p) + (f (j+1) : ZMod p) + 1 = (f (j+2) : ZMod p)
        rw [raw j (by omega)]
        push_cast
        rfl
  have he := congrArg Prod.fst ((iter k le_rfl).symm.trans hfix)
  change (f k : ZMod p) = (p : ZMod p) at he
  have hd : p ∣ f k := (ZMod.natCast_eq_zero_iff (f k) p).mp (by simpa using he)
  have heq := ((Nat.dvd_prime (hf k)).mp hd).resolve_left hp.ne_one
  have grow : ∀ i, 2 ≤ i → i ≤ k → p < f i := by
    intro i
    induction i with
    | zero => omega
    | succ j ih =>
      intro hlo hhi
      obtain rfl | hj := eq_or_lt_of_le (show 1 ≤ j by omega)
      · rw [show (1+1 : ℕ) = 0+2 by rfl, raw 0 (by omega)]
        dsimp [p]
        omega
      · have h := ih (by omega) (by omega)
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        change p < f (a+1) at h
        rw [raw a (by omega)]
        omega
  exact (grow k hk2 le_rfl).ne heq

/-- Every starting position on a genuine trajectory has a later proper-factor step. -/
theorem next_proper_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (s : ℕ) :
    ∃ j < (pairSeq p q s)^2,
      pairSeq p q (s+j+2) ≠ pairSeq p q (s+j) + pairSeq p q (s+j+1) + 1 := by
  simpa [Nat.add_assoc] using
    (forced_division (f := fun i => pairSeq p q (s+i)) (fun i => prime_pairSeq hp hq _))

/-- For primes above 3 outside the fixed residue pair (2,2) mod 3, at most two
unreduced transitions are possible in succession. -/
theorem short_ordinary_run {f : ℕ → ℕ} (hf : ∀ n, (f n).Prime)
    (large : 3 < f 0 ∧ 3 < f 1) (ordinary : f 0 % 3 ≠ 2 ∨ f 1 % 3 ≠ 2) :
    ∃ n < 3, f (n+2) ≠ f n + f (n+1) + 1 := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  norm_num at h0 h1 h2
  have nz (i : ℕ) (hi : 3 < f i) : f i % 3 ≠ 0 := by
    intro hz
    have hd := (Nat.dvd_prime (hf i)).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have u := nz 0 large.1
  have v := nz 1 large.2
  have w := nz 2 (by omega)
  have x := nz 3 (by omega)
  have y := nz 4 (by omega)
  omega

lemma peak_bound {f : ℕ → ℕ} {B : ℕ}
    (hit : ∀ s, ∃ j, f (s+j+2) ≠ f (s+j) + f (s+j+1) + 1)
    (peak : ∀ n, f n ≤ f (n+1) → f (n+2) ≠ f n + f (n+1) + 1 → f (n+1) ≤ B) :
    ∀ n, f n ≤ max (f 0) B := by
  classical
  have rises (s : ℕ) (hs : f s ≤ f (s+1)) : f (s+1) ≤ B := by
    let j := Nat.find (hit s)
    have endrun : f (s+j+2) ≠ f (s+j) + f (s+j+1) + 1 := Nat.find_spec (hit s)
    have up : ∀ k ≤ j, f (s+k) ≤ f (s+k+1) ∧ f (s+1) ≤ f (s+k+1) := by
      intro k
      induction k with
      | zero => simp [hs]
      | succ k ih =>
        intro h
        have old := ih (by omega)
        have e : f (s+k+2) = f (s+k) + f (s+k+1) + 1 := by
          by_contra ne
          exact (Nat.find_min (hit s) (show k < j by omega)) ne
        change f (s+k+1) ≤ f (s+k+2) ∧ f (s+1) ≤ f (s+k+2)
        omega
    have last := up j le_rfl
    exact last.2.trans (peak (s+j) last.1 endrun)
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    by_cases h : f n ≤ f (n+1)
    · exact (rises n h).trans (le_max_right _ _)
    · exact (le_of_not_ge h).trans ih

lemma periodic_of_bounded {p q B : ℕ} (h : ∀ n, pairSeq p q n ≤ B) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, pairSeq p q (n+P) = pairSeq p q n := by
  classical
  let v (n : ℕ) : Fin (B+1) × Fin (B+1) :=
    (⟨pairSeq p q n, Nat.lt_succ_of_le (h n)⟩,
     ⟨pairSeq p q (n+1), Nat.lt_succ_of_le (h _)⟩)
  obtain ⟨a,b,e,ne⟩ : ∃ a b, v a = v b ∧ a ≠ b := by
    simpa [Function.Injective] using not_injective_infinite_finite v
  wlog hab : a < b generalizing a b
  · exact this b a e.symm ne.symm (by omega)
  have eqs : ∀ j, pairSeq p q (a+j) = pairSeq p q (b+j) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact congrArg (fun x => (x.1 : ℕ)) e
    | one => exact congrArg (fun x => (x.2 : ℕ)) e
    | more j h k =>
      change gpf (pairSeq p q (a+j) + pairSeq p q (a+j+1) + 1) =
        gpf (pairSeq p q (b+j) + pairSeq p q (b+j+1) + 1)
      rw [h, show pairSeq p q (a+j+1) = pairSeq p q (b+j+1) from k]
  refine ⟨a, b-a, by omega, fun n hn => ?_⟩
  convert (eqs (n-a)).symm using 2 <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284170.main := by
  intro ordinary exceptional i j _ _
  let p := Nat.nth Nat.Prime (i-1)
  let q := Nat.nth Nat.Prime (j-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  obtain ⟨A, ha⟩ := ordinary p q hp hq
  obtain ⟨B, hb⟩ := exceptional p q hp hq
  apply periodic_of_bounded
  apply peak_bound (B := max A B)
  · intro s
    obtain ⟨j, _, h⟩ := next_proper_factor hp hq s
    exact ⟨j, h⟩
  · intro n inc cut
    by_cases c : pairSeq p q n % 3 = 2 ∧ pairSeq p q (n+1) % 3 = 2
    · exact (hb n inc cut c).trans (le_max_right _ _)
    · exact (ha n inc cut c).trans (le_max_left _ _)

end OMA.R_oeis_a284170_R1
