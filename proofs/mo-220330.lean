import OMAStatements.S_mo_220330

-- Problem: mo-220330
-- Credit: @apullin

-- Sieve and number-field infrastructure adapted from OpenAI, Squarefree values of
-- quartics and power-free values of polynomials (2026), Apache-2.0.
-- https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PowerFree
-- https://www.apache.org/licenses/LICENSE-2.0

namespace CubicSquarefree

open Filter Asymptotics
open scoped Topology

def PowerFree (k : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ a

def rho (f : Polynomial ℤ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)).card

noncomputable def count (f : Polynomial ℤ) (k : ℕ) (X : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊X⌋₊).filter fun n : ℕ => PowerFree k (f.eval (n : ℤ))).card

def LocallyAdmissible (f : Polynomial ℤ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → rho f (p ^ k) < p ^ k

noncomputable def localFactor (f : Polynomial ℤ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  1 - (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k

noncomputable def densityConstant (f : Polynomial ℤ) (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, localFactor f k p

def DensityStatement (f : Polynomial ℤ) (k : ℕ) : Prop :=
  Multipliable (localFactor f k) ∧
  0 < densityConstant f k ∧
  (fun X : ℝ => (count f k X : ℝ) - densityConstant f k * X) =o[atTop]
    (fun X : ℝ => X)

open Polynomial

theorem resultant_derivative_ne_zero (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    f.resultant f.derivative ≠ 0 := by
  have h := Polynomial.resultant_ne_zero _ _ hf.separable
  rw [Polynomial.derivative_map,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.resultant_map_map] at h
  intro hz
  apply h
  rw [hz]
  rfl

theorem derivative_not_dvd_of_good (f : Polynomial ℤ) (hdeg : f.natDegree ≠ 0)
    {p : ℕ} (hp : ¬ (p : ℤ) ∣ f.resultant f.derivative) {a : ℤ}
    (ha : (p : ℤ) ∣ f.eval a) : ¬ (p : ℤ) ∣ f.derivative.eval a := by
  obtain ⟨u, v, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f
    f.derivative le_rfl le_rfl (Or.inl hdeg)
  have he := congrArg (Polynomial.eval a) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at he
  intro hd
  apply hp
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_left ha (u.eval a)) (dvd_mul_of_dvd_left hd (v.eval a))

theorem divided_difference_eval (f : Polynomial ℤ) (a : ℤ) :
    (f /ₘ (X - C a)).eval a = f.derivative.eval a := by
  have h := congrArg (Polynomial.eval a)
    (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] using h

theorem eval_sub_eq_mul_divided_difference (f : Polynomial ℤ) (a b : ℤ) :
    f.eval b - f.eval a = (b - a) * (f /ₘ (X - C a)).eval b := by
  have h := congrArg (Polynomial.eval b)
    (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f a)
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.modByMonic_X_sub_C_eq_C_eval] using h.symm

theorem prime_power_root_unique (f : Polynomial ℤ) {p k : ℕ} (hp : p.Prime)
    {a b : ℤ} (ha : (p : ℤ) ^ k ∣ f.eval a) (hb : (p : ℤ) ^ k ∣ f.eval b)
    (hab : (p : ℤ) ∣ b - a) (hd : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    (p : ℤ) ^ k ∣ b - a := by
  let q := f /ₘ (X - C a)
  have hq : ¬ (p : ℤ) ∣ q.eval b := by
    intro hqb
    have hdiff : (p : ℤ) ∣ q.eval b - q.eval a :=
      hab.trans (Polynomial.sub_dvd_eval_sub b a q)
    have hqa : (p : ℤ) ∣ q.eval a := by
      simpa only [sub_sub_cancel] using dvd_sub hqb hdiff
    exact hd (by simpa only [q, divided_difference_eval] using hqa)
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hcop : IsCoprime ((p : ℤ) ^ k) (q.eval b) :=
    (hp'.coprime_iff_not_dvd.mpr hq).pow_left
  apply hcop.dvd_of_dvd_mul_left
  rw [mul_comm, ← eval_sub_eq_mul_divided_difference]
  exact dvd_sub hb ha

theorem map_zmod_ne_zero_of_good (f : Polynomial ℤ) (hdeg : f.natDegree ≠ 0)
    {p : ℕ} (hp : ¬ (p : ℤ) ∣ f.resultant f.derivative) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hz
  have hd : f.derivative.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [← Polynomial.derivative_map, hz, Polynomial.derivative_zero]
  have he : (p : ℤ) ∣ f.eval 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (Polynomial.eval (0 : ZMod p)) hz
    simpa [Polynomial.eval_zero] using h
  apply derivative_not_dvd_of_good f hdeg hp he
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (Polynomial.eval (0 : ZMod p)) hd
  simpa [Polynomial.eval_zero] using h

theorem rho_prime_pow_le_degree (f : Polynomial ℤ) (hdeg : f.natDegree ≠ 0)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hgood : ¬ (p : ℤ) ∣ f.resultant f.derivative) :
    rho f (p ^ k) ≤ f.natDegree := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  have hF : F ≠ 0 := map_zmod_ne_zero_of_good f hdeg hgood
  let s := (Finset.range (p ^ k)).filter fun a : ℕ =>
    ((p ^ k : ℕ) : ℤ) ∣ f.eval (a : ℤ)
  have hmap : Set.MapsTo (fun a : ℕ => (a : ZMod p)) (↑s) (↑F.roots.toFinset) := by
    intro a ha
    obtain ⟨_, ha⟩ := Finset.mem_filter.mp ha
    have ha' : (p : ℤ) ∣ f.eval (a : ℤ) :=
      (dvd_pow_self (p : ℤ) hk).trans (by simpa only [Nat.cast_pow] using ha)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hF]
    change F.eval (a : ZMod p) = 0
    rw [show F = f.map (Int.castRingHom (ZMod p)) from rfl,
      Polynomial.eval_map, ← Int.cast_natCast a (R := ZMod p)]
    change f.eval₂ (Int.castRingHom (ZMod p))
      ((Int.castRingHom (ZMod p)) (a : ℤ)) = 0
    rw [Polynomial.eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval (a : ℤ)) p).mpr ha'
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod p)) (↑s) := by
    intro a ha b hb hab
    obtain ⟨ha_lt, ha_root⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb_lt, hb_root⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_range] at ha_lt hb_lt
    have hab' : (p : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (b : ℤ) p).mp
      simpa only [Int.cast_natCast] using hab
    have ha' : (p : ℤ) ∣ f.eval (a : ℤ) :=
      (dvd_pow_self (p : ℤ) hk).trans (by simpa only [Nat.cast_pow] using ha_root)
    have hlarge := prime_power_root_unique f hp
      (by simpa only [Nat.cast_pow] using ha_root)
      (by simpa only [Nat.cast_pow] using hb_root) hab'
      (derivative_not_dvd_of_good f hdeg hgood ha')
    have hmod : a ≡ b [MOD p ^ k] := by
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd]
      simpa only [Nat.cast_pow] using hlarge
    exact hmod.eq_of_lt_of_lt ha_lt hb_lt
  calc
    rho f (p ^ k) = s.card := rfl
    _ ≤ F.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmap hinj
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ F.natDegree := Polynomial.card_roots' _
    _ ≤ f.natDegree := Polynomial.natDegree_map_le

theorem finite_resultant_primes (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    {p : Nat.Primes | (p.val : ℤ) ∣ f.resultant f.derivative}.Finite := by
  have hn := resultant_derivative_ne_zero f hf
  have hbound : (Subtype.val ⁻¹' Set.Iic (f.resultant f.derivative).natAbs :
      Set Nat.Primes).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (Set.finite_Iic _)
  apply hbound.subset
  intro p hp
  change p.val ≤ (f.resultant f.derivative).natAbs
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hp

theorem summable_local_proportion (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : f.natDegree ≠ 0)
    {k : ℕ} (hk : 1 < k) :
    Summable (fun p : Nat.Primes => (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) := by
  have hs : Summable (fun p : Nat.Primes => (f.natDegree : ℝ) / (p.val : ℝ) ^ k) := by
    have hprime : Summable (fun p : Nat.Primes => (1 : ℝ) / (p.val : ℝ) ^ k) :=
      (Real.summable_one_div_nat_pow.mpr hk).comp_injective
        (i := fun p : Nat.Primes => p.val) Subtype.val_injective
    simpa only [mul_one_div] using hprime.mul_left (f.natDegree : ℝ)
  apply hs.of_norm_bounded_eventually
  filter_upwards [(finite_resultant_primes f hf).eventually_cofinite_notMem] with p hp
  have hr := rho_prime_pow_le_degree f hdeg (k := k) p.property (by omega) hp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)

theorem localFactor_pos (f : Polynomial ℤ) (k : ℕ)
    (h : LocallyAdmissible f k) (p : Nat.Primes) : 0 < localFactor f k p := by
  have hp : 0 < (p.val : ℝ) ^ k := pow_pos (by exact_mod_cast p.property.pos) _
  dsimp [localFactor]
  rw [sub_pos, div_lt_one hp]
  exact_mod_cast h p.val p.property

theorem densityConstant_converges_pos (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : f.natDegree ≠ 0)
    {k : ℕ} (hk : 1 < k) (hlocal : LocallyAdmissible f k) :
    Multipliable (localFactor f k) ∧ 0 < densityConstant f k := by
  have hs := (summable_local_proportion f hf hdeg hk).neg
  have hlog : Summable (fun p : Nat.Primes => Real.log (localFactor f k p)) := by
    simpa only [localFactor, sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable hs
  refine ⟨Real.multipliable_of_summable_log (localFactor_pos f k hlocal) hlog, ?_⟩
  unfold densityConstant
  rw [← Real.rexp_tsum_eq_tprod (localFactor_pos f k hlocal) hlog]
  exact Real.exp_pos _

open scoped BigOperators Count

theorem count_mul_periodic (P : ℕ → Prop) [DecidablePred P] (q : ℕ)
    (hP : Function.Periodic P q) (a : ℕ) :
    Nat.count P (q * a) = a * Nat.count P q := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Nat.count_add, ih]
    have hshift : (fun n => P (q * a + n)) = P := by
      funext n
      simpa [nsmul_eq_mul, mul_comm, add_comm] using hP.nsmul a n
    simp only [hshift]
    ring

theorem count_periodic_div_mod (P : ℕ → Prop) [DecidablePred P] (q N : ℕ)
    (hP : Function.Periodic P q) :
    Nat.count P N = (N / q) * Nat.count P q + Nat.count P (N % q) := by
  have hshift : (fun n => P (q * (N / q) + n)) = P := by
    funext n
    simpa [nsmul_eq_mul, mul_comm, add_comm] using hP.nsmul (N / q) n
  conv_lhs => rw [← Nat.div_add_mod N q]
  rw [Nat.count_add, count_mul_periodic P q hP]
  simp only [hshift]

theorem count_periodic_error (P : ℕ → Prop) [DecidablePred P] (q N : ℕ)
    (hq : 0 < q) (hP : Function.Periodic P q) :
    |(Nat.count P N : ℝ) - (Nat.count P q : ℝ) / q * N| ≤ q := by
  have hrem := Nat.count_le P (n := N % q)
  have hrlt := Nat.mod_lt N hq
  have hcnt := Nat.count_le P (n := q)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrem' : (Nat.count P (N % q) : ℝ) ≤ (N % q : ℕ) := by exact_mod_cast hrem
  have hrlt' : (N % q : ℕ) < (q : ℝ) := by exact_mod_cast hrlt
  have hcnt' : (Nat.count P q : ℝ) ≤ q := by exact_mod_cast hcnt
  have hvalue : (Nat.count P N : ℝ) - (Nat.count P q : ℝ) / q * N =
      Nat.count P (N % q) - (Nat.count P q : ℝ) / q * (N % q : ℕ) := by
    rw [count_periodic_div_mod P q N hP]
    push_cast
    have hN : (N : ℝ) = (q : ℝ) * (N / q : ℕ) + (N % q : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N q).symm
    field_simp
    nlinarith [congrArg (fun x : ℝ => (Nat.count P q : ℝ) * x) hN]
  rw [hvalue, abs_le]
  have hrnon : (0 : ℝ) ≤ (N % q : ℕ) := Nat.cast_nonneg _
  have hremnon : (0 : ℝ) ≤ Nat.count P (N % q) := Nat.cast_nonneg _
  have hprop : 0 ≤ (Nat.count P q : ℝ) / q := by positivity
  have hprop' : (Nat.count P q : ℝ) / q ≤ 1 := (div_le_one hq').mpr hcnt'
  have hmul : (Nat.count P q : ℝ) / q * (N % q : ℕ) ≤ (N % q : ℕ) := by
    nlinarith
  constructor <;> nlinarith [mul_nonneg hprop hrnon]

theorem count_residues (q : ℕ) [NeZero q] (P : ZMod q → Prop)
    [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod q)) q = Fintype.card {a : ZMod q // P a} := by
  classical
  rw [Nat.count_eq_card_fintype]
  apply Fintype.card_congr
  refine {
    toFun := fun n => ⟨(n.val : ZMod q), n.property.2⟩
    invFun := fun a => ⟨a.val.val, ZMod.val_lt a.val, by simpa using a.property⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro n
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt n.property.1
  · intro a
    apply Subtype.ext
    exact ZMod.natCast_zmod_val a.val

theorem count_crt {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hcoprime : Pairwise (fun i j => (m i).Coprime (m j)))
    (P : ∀ i, ZMod (m i) → Prop) [∀ i, DecidablePred (P i)] :
    Nat.count (fun n : ℕ => ∀ i, P i (n : ZMod (m i))) (∏ i, m i) =
      ∏ i, Nat.card {a : ZMod (m i) // P i a} := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨ne_of_gt (hm i)⟩
  let M := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos (fun i _ => hm i)
  let : NeZero M := ⟨ne_of_gt hM⟩
  let e := ZMod.prodEquivPi m hcoprime
  let Q : ZMod M → Prop := fun a => ∀ i, P i (e a i)
  have hQ : (fun n : ℕ => ∀ i, P i (n : ZMod (m i))) =
      (fun n : ℕ => Q (n : ZMod M)) := by
    funext n
    dsimp [Q]
    simp only [map_natCast, Pi.natCast_apply]
  simp only [hQ]
  rw [count_residues M Q]
  calc
    _ = Fintype.card {a : (∀ i, ZMod (m i)) // ∀ i, P i (a i)} := by
      apply Fintype.card_congr
      exact e.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
    _ = Fintype.card (∀ i, {a : ZMod (m i) // P i a}) :=
      Fintype.card_congr Equiv.subtypePiEquivPi
    _ = _ := by simp only [Fintype.card_pi, Nat.card_eq_fintype_card]

def AvoidPrimes (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) (n : ℕ) : Prop :=
  ∀ p ∈ s, ¬(p.val : ℤ) ^ k ∣ f.eval (n : ℤ)

instance (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) :
    DecidablePred (AvoidPrimes f k s) :=
  fun n => inferInstanceAs (Decidable (∀ p ∈ s, ¬(p.val : ℤ) ^ k ∣ f.eval (n : ℤ)))

theorem eval_zmod_eq_zero_iff (f : Polynomial ℤ) (q n : ℕ) :
    f.eval₂ (Int.castRingHom (ZMod q)) (n : ZMod q) = 0 ↔
      (q : ℤ) ∣ f.eval (n : ℤ) := by
  rw [← Int.cast_natCast n (R := ZMod q)]
  change f.eval₂ (Int.castRingHom (ZMod q))
    ((Int.castRingHom (ZMod q)) (n : ℤ)) = 0 ↔ _
  rw [Polynomial.eval₂_at_apply]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem rho_le (f : Polynomial ℤ) (q : ℕ) : rho f q ≤ q :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)

theorem card_good_residues (f : Polynomial ℤ) (q : ℕ) [NeZero q] :
    Fintype.card {a : ZMod q // f.eval₂ (Int.castRingHom (ZMod q)) a ≠ 0} =
      q - rho f q := by
  classical
  rw [Fintype.card_subtype_compl, ZMod.card, ← count_residues]
  simp only [eval_zmod_eq_zero_iff, Nat.count_eq_card_filter_range, rho]

theorem finite_sieve_full_period (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) :
    Nat.count (AvoidPrimes f k s) (∏ p ∈ s, p.val ^ k) =
      ∏ p ∈ s, (p.val ^ k - rho f (p.val ^ k)) := by
  classical
  have hp : ∀ p : s, 0 < p.val.val ^ k := fun p => pow_pos p.val.property.pos _
  have hcp : Pairwise (fun p q : s => (p.val.val ^ k).Coprime (q.val.val ^ k)) := by
    intro p q hpq
    apply Nat.coprime_pow_primes k k p.val.property q.val.property
    intro heq
    exact hpq (Subtype.ext (Subtype.ext heq))
  let P : ∀ p : s, ZMod (p.val.val ^ k) → Prop :=
    fun p a => f.eval₂ (Int.castRingHom (ZMod (p.val.val ^ k))) a ≠ 0
  have h := count_crt (fun p : s => p.val.val ^ k) hp hcp P
  let : ∀ p : s, NeZero (p.val.val ^ k) := fun p => ⟨ne_of_gt (hp p)⟩
  have hpred : (fun n : ℕ => ∀ p : s, P p (n : ZMod (p.val.val ^ k))) =
      AvoidPrimes f k s := by
    funext n
    dsimp [P, AvoidPrimes]
    simp only [eval_zmod_eq_zero_iff, Nat.cast_pow, Subtype.forall]
  have hqprod : (∏ p : s, p.val.val ^ k) = ∏ p ∈ s, p.val ^ k :=
    Finset.prod_coe_sort s (fun p : Nat.Primes => p.val ^ k)
  have hrprod : (∏ p : s, (p.val.val ^ k - rho f (p.val.val ^ k))) =
      ∏ p ∈ s, (p.val ^ k - rho f (p.val ^ k)) :=
    Finset.prod_coe_sort s (fun p : Nat.Primes => p.val ^ k - rho f (p.val ^ k))
  simpa only [hpred, Nat.card_eq_fintype_card, P, card_good_residues,
    hqprod, hrprod] using h

theorem finite_sieve_periodic (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) :
    Function.Periodic (AvoidPrimes f k s) (∏ p ∈ s, p.val ^ k) := by
  intro n
  apply propext
  unfold AvoidPrimes
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hd : p.val ^ k ∣ ∏ q ∈ s, q.val ^ k := Finset.dvd_prod_of_mem _ hp
  have hz : ((∏ q ∈ s, q.val ^ k : ℕ) : ZMod (p.val ^ k)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have heq : f.eval₂ (Int.castRingHom (ZMod (p.val ^ k)))
      ((n + ∏ q ∈ s, q.val ^ k : ℕ) : ZMod (p.val ^ k)) =
      f.eval₂ (Int.castRingHom (ZMod (p.val ^ k))) (n : ZMod (p.val ^ k)) := by
    simp only [Nat.cast_add, hz, add_zero]
  rw [← Nat.cast_pow, ← eval_zmod_eq_zero_iff,
    ← eval_zmod_eq_zero_iff, heq]

theorem finite_sieve_error (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) (N : ℕ) :
    |(Nat.count (AvoidPrimes f k s) N : ℝ) -
      (∏ p ∈ s, (1 - (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k)) * N| ≤
        (∏ p ∈ s, p.val ^ k : ℕ) := by
  classical
  have hq : 0 < ∏ p ∈ s, p.val ^ k := Finset.prod_pos (fun p _ => pow_pos p.property.pos _)
  have h := count_periodic_error (AvoidPrimes f k s) (∏ p ∈ s, p.val ^ k) N hq
    (finite_sieve_periodic f k s)
  rw [finite_sieve_full_period] at h
  have hprod : ((∏ p ∈ s, (p.val ^ k - rho f (p.val ^ k)) : ℕ) : ℝ) /
      (∏ p ∈ s, p.val ^ k : ℕ) =
        ∏ p ∈ s, (1 - (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (rho_le _ _), Nat.cast_pow, sub_div, div_self]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  rw [hprod] at h
  exact h

theorem count_or_le (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (N : ℕ) :
    Nat.count (fun n => P n ∨ Q n) N ≤ Nat.count P N + Nat.count Q N := by
  simp only [Nat.count_eq_card_filter_range, Finset.filter_or]
  exact Finset.card_union_le _ _

theorem count_exists_le {α : Type*} (s : Finset α) (P : α → ℕ → Prop)
    [∀ a, DecidablePred (P a)] (N : ℕ) :
    Nat.count (fun n => ∃ a ∈ s, P a n) N ≤ ∑ a ∈ s, Nat.count (P a) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert ha]
    exact (count_or_le _ _ _).trans (Nat.add_le_add_left ih _)

theorem root_predicate_periodic (f : Polynomial ℤ) (q : ℕ) :
    Function.Periodic (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) q := by
  intro n
  apply propext
  change (q : ℤ) ∣ f.eval ((n + q : ℕ) : ℤ) ↔ (q : ℤ) ∣ f.eval (n : ℤ)
  rw [← eval_zmod_eq_zero_iff, ← eval_zmod_eq_zero_iff]
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

theorem count_roots_le (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (Nat.count (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) N : ℝ) ≤
      (rho f q : ℝ) * ((N : ℝ) / q + 1) := by
  rw [count_periodic_div_mod _ _ _ (root_predicate_periodic f q)]
  have hrem := Nat.count_monotone (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ))
    (Nat.mod_lt N hq).le
  have hcnt : Nat.count (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) q = rho f q := by
    rw [Nat.count_eq_card_filter_range]; rfl
  rw [hcnt] at hrem ⊢
  have hrem' : (Nat.count (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)) (N % q) : ℝ) ≤
      (rho f q : ℝ) := by exact_mod_cast hrem
  have hdiv : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
    rw [le_div_iff₀ (by exact_mod_cast hq)]
    exact_mod_cast Nat.div_mul_le_self N q
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (rho f q) : (0 : ℝ) ≤ _)]

def primesUpTo (N : ℕ) : Finset Nat.Primes := (Nat.primesLE N).subtype Nat.Prime

@[simp] theorem mem_primesUpTo {N : ℕ} {p : Nat.Primes} :
    p ∈ primesUpTo N ↔ p.val ≤ N := by
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Nat.primesLE N)
    (a := ⟨p.val, p.property⟩)).trans ((Nat.mem_primesLE).trans (and_iff_left p.property))

theorem card_primesUpTo (N : ℕ) : (primesUpTo N).card = Nat.primeCounting N := by
  calc
    _ = ((Nat.primesLE N).filter Nat.Prime).card := Finset.card_subtype _ _
    _ = (Nat.primesLE N).card := congrArg Finset.card (Finset.filter_true_of_mem
      (fun _ hp => (Nat.mem_primesLE.mp hp).2))
    _ = _ := Nat.primesLE_card_eq_primeCounting _

theorem primeCounting_ratio_tendsto :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) / N) atTop (nhds 0) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hupper := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity))
    (g := fun N : ℕ => (Real.log 4 + 1) / Real.log (N : ℝ))
  · filter_upwards [hupper, eventually_gt_atTop 0] with N hN hpos
    have hN' : (Nat.primeCounting N : ℝ) ≤
        (Real.log 4 + 1) * N / Real.log (N : ℝ) := by simpa using hN
    rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
    calc
      _ ≤ _ := hN'
      _ = _ := by ring
  · simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply, Pi.inv_apply] using
      ((Real.tendsto_log_atTop.comp hcast).inv_tendsto_atTop).const_mul (Real.log 4 + 1)

theorem tendsto_primesUpTo : Tendsto primesUpTo atTop atTop := by
  apply tendsto_atTop.2
  intro s
  refine Filter.eventually_atTop.2 ⟨s.sup (fun p => p.val), ?_⟩
  intro N hN p hp
  exact mem_primesUpTo.mpr ((Finset.le_sup (f := fun p => p.val) hp).trans hN)

theorem finite_product_tendsto (f : Polynomial ℤ) (k : ℕ)
    (h : Multipliable (localFactor f k)) :
    Tendsto (fun N : ℕ => ∏ p ∈ primesUpTo N, localFactor f k p)
      atTop (nhds (densityConstant f k)) :=
  h.hasProd.comp tendsto_primesUpTo

theorem finite_local_tail_small (f : Polynomial ℤ) {k : ℕ}
    (h : Summable (fun p : Nat.Primes => (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ s : Finset Nat.Primes, (∀ p ∈ s, Y < p.val) →
      ∑ p ∈ s, (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k < ε := by
  classical
  obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.mp h ε hε
  refine ⟨t.sup (fun p => p.val), ?_⟩
  intro s hs
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (not_lt_of_ge (Finset.le_sup (f := fun p => p.val) hpt)) (hs p hp)
  have hb := ht s hd
  rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))] at hb

noncomputable def natCount (f : Polynomial ℤ) (k N : ℕ) : ℕ := by
  classical
  exact Nat.count (fun n : ℕ => PowerFree k (f.eval (n : ℤ))) N

noncomputable def tailCount (f : Polynomial ℤ) (k N : ℕ) : ℕ := by
  classical
  exact Nat.count (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ N < p ∧
    (p : ℤ) ^ k ∣ f.eval (n : ℤ)) N

theorem natCount_le_finite (f : Polynomial ℤ) (k N : ℕ) (s : Finset Nat.Primes) :
    natCount f k N ≤ Nat.count (AvoidPrimes f k s) N := by
  classical
  apply Nat.count_mono_left
  intro n _ hn p _
  exact hn p.val p.property

theorem finite_sieve_difference_le (f : Polynomial ℤ) (k Y N : ℕ) :
    Nat.count (AvoidPrimes f k (primesUpTo Y)) N ≤ natCount f k N +
      (∑ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
        Nat.count (fun n : ℕ => (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)) N) +
      tailCount f k N := by
  classical
  let P := fun n : ℕ => PowerFree k (f.eval (n : ℤ))
  let I := fun n : ℕ => ∃ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
    (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)
  let T := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ^ k ∣ f.eval (n : ℤ)
  have hsub : ∀ n < N, AvoidPrimes f k (primesUpTo Y) n → (P n ∨ I n) ∨ T n := by
    intro n _ hn
    by_cases hP : P n
    · exact Or.inl (Or.inl hP)
    · obtain ⟨p, hp, hdiv⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval (n : ℤ) := by
        simpa only [P, PowerFree, not_forall, Classical.not_imp, not_not, exists_prop] using hP
      by_cases hlarge : N < p
      · exact Or.inr ⟨p, hp, hlarge, hdiv⟩
      · have hY : Y < p := by
          by_contra h
          exact hn ⟨p, hp⟩ (mem_primesUpTo.mpr (Nat.le_of_not_gt h)) hdiv
        exact Or.inl (Or.inr ⟨⟨p, hp⟩, Finset.mem_filter.mpr
          ⟨mem_primesUpTo.mpr (Nat.le_of_not_gt hlarge), hY⟩, hdiv⟩)
  calc
    _ ≤ Nat.count (fun n => (P n ∨ I n) ∨ T n) N := Nat.count_mono_left hsub
    _ ≤ (Nat.count P N + Nat.count I N) + Nat.count T N :=
      (count_or_le _ _ _).trans (Nat.add_le_add_right (count_or_le _ _ _) _)
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left (count_exists_le _ _ N) _) _

theorem intermediate_sieve_bound (f : Polynomial ℤ) (hdeg : f.natDegree ≠ 0)
    {k Y N : ℕ} (hk : 0 < k)
    (hY : ∀ p : Nat.Primes, (p.val : ℤ) ∣ f.resultant f.derivative → p.val ≤ Y) :
    (∑ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
      (Nat.count (fun n : ℕ => (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)) N : ℝ)) ≤
      (N : ℝ) * (∑ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
        (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) +
      (f.natDegree : ℝ) * Nat.primeCounting N := by
  classical
  let s := (primesUpTo N).filter (fun p => Y < p.val)
  have hr (p : Nat.Primes) (hp : p ∈ s) : rho f (p.val ^ k) ≤ f.natDegree := by
    apply rho_prime_pow_le_degree f hdeg p.property (Nat.ne_of_gt hk)
    intro hbad
    exact (not_lt_of_ge (hY p hbad)) (Finset.mem_filter.mp hp).2
  calc
    _ ≤ ∑ p ∈ s, ((rho f (p.val ^ k) : ℝ) * ((N : ℝ) / p.val ^ k + 1)) := by
      apply Finset.sum_le_sum
      intro p _
      simpa only [Nat.cast_pow] using count_roots_le f (pow_pos p.property.pos k) N
    _ = (N : ℝ) * (∑ p ∈ s, (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) +
        ∑ p ∈ s, (rho f (p.val ^ k) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (N : ℝ) * (∑ p ∈ s, (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) +
        (f.natDegree : ℝ) * Nat.primeCounting N := by
      apply add_le_add_right
      calc
        _ ≤ ∑ _p ∈ s, (f.natDegree : ℝ) :=
          Finset.sum_le_sum (fun p hp => by exact_mod_cast hr p hp)
        _ = (f.natDegree : ℝ) * s.card := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_primesUpTo N))
          (Nat.cast_nonneg _)

theorem finite_sieve_ratio_tendsto (f : Polynomial ℤ) (k : ℕ) (s : Finset Nat.Primes) :
    Tendsto (fun N : ℕ => (Nat.count (AvoidPrimes f k s) N : ℝ) / N)
      atTop (nhds (∏ p ∈ s, localFactor f k p)) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (g := fun N : ℕ => (∏ p ∈ s, p.val ^ k : ℕ) / (N : ℝ))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have heq : (Nat.count (AvoidPrimes f k s) N : ℝ) / N -
        (∏ p ∈ s, localFactor f k p) =
        ((Nat.count (AvoidPrimes f k s) N : ℝ) -
          (∏ p ∈ s, localFactor f k p) * N) / N := by
      field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hN']
    exact div_le_div_of_nonneg_right (finite_sieve_error f k s N) (le_of_lt hN')
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem exists_bad_prime_cutoff (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ Y : ℕ, ∀ p : Nat.Primes, (p.val : ℤ) ∣ f.resultant f.derivative → p.val ≤ Y := by
  classical
  let s : Finset Nat.Primes := (finite_resultant_primes f hf).toFinset
  refine ⟨s.sup (fun p => p.val), ?_⟩
  intro p hp
  exact Finset.le_sup (f := fun p : Nat.Primes => p.val) (by simpa [s] using hp)

theorem finite_ratio_difference_le (f : Polynomial ℤ) (hdeg : f.natDegree ≠ 0)
    {k Y N : ℕ} (hk : 0 < k) (hN : 0 < N)
    (hY : ∀ p : Nat.Primes, (p.val : ℤ) ∣ f.resultant f.derivative → p.val ≤ Y) :
    (Nat.count (AvoidPrimes f k (primesUpTo Y)) N : ℝ) / N -
        (natCount f k N : ℝ) / N ≤
      (∑ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
        (rho f (p.val ^ k) : ℝ) / (p.val : ℝ) ^ k) +
      (f.natDegree : ℝ) * ((Nat.primeCounting N : ℝ) / N) +
      (tailCount f k N : ℝ) / N := by
  classical
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd := finite_sieve_difference_le f k Y N
  have hd' : (Nat.count (AvoidPrimes f k (primesUpTo Y)) N : ℝ) ≤
      (natCount f k N : ℝ) +
      (∑ p ∈ (primesUpTo N).filter (fun p => Y < p.val),
        (Nat.count (fun n : ℕ => (p.val : ℤ) ^ k ∣ f.eval (n : ℤ)) N : ℝ)) +
      (tailCount f k N : ℝ) := by exact_mod_cast hd
  have hi := intermediate_sieve_bound f hdeg hk hY (N := N)
  have hdv := div_le_div_of_nonneg_right hd' (le_of_lt hN')
  have hiv := div_le_div_of_nonneg_right hi (le_of_lt hN')
  simp only [add_div, mul_div_assoc] at hdv hiv
  rw [mul_div_cancel₀ _ (ne_of_gt hN')] at hiv
  linarith

theorem nat_density_from_large_prime_tail (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : f.natDegree ≠ 0)
    {k : ℕ} (hk : 1 < k) (hloc : LocallyAdmissible f k)
    (htail : Tendsto (fun N : ℕ => (tailCount f k N : ℝ) / N) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (natCount f k N : ℝ) / N)
      atTop (nhds (densityConstant f k)) := by
  classical
  have hconv := (densityConstant_converges_pos f hf hdeg hk hloc).1
  have hsum := summable_local_proportion f hf hdeg hk
  obtain ⟨Ybad, hbad⟩ := exists_bad_prime_cutoff f hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨Ylocal, hlocal⟩ := finite_local_tail_small f hsum hε6
  obtain ⟨Yprod, hprod⟩ := Metric.tendsto_atTop.mp (finite_product_tendsto f k hconv)
    (ε / 6) hε6
  let Y := max Ybad (max Ylocal Yprod)
  have hYbad : Ybad ≤ Y := le_max_left _ _
  have hYlocal : Ylocal ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hYprod : Yprod ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have hprod' := hprod Y hYprod
  have hfinite := Metric.tendsto_nhds.mp (finite_sieve_ratio_tendsto f k (primesUpTo Y))
    (ε / 6) hε6
  have hprime : Tendsto (fun N : ℕ => (f.natDegree : ℝ) *
      ((Nat.primeCounting N : ℝ) / N)) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using primeCounting_ratio_tendsto.const_mul (f.natDegree : ℝ)
  have hprime' := Metric.tendsto_nhds.mp hprime (ε / 6) hε6
  have htail' := Metric.tendsto_nhds.mp htail (ε / 6) hε6
  filter_upwards [hfinite, hprime', htail', eventually_gt_atTop 0] with N hF hP hT hN
  have hmid := hlocal ((primesUpTo N).filter (fun p => Y < p.val)) (fun p hp =>
    lt_of_le_of_lt hYlocal (Finset.mem_filter.mp hp).2)
  have hd := finite_ratio_difference_le f hdeg (lt_trans Nat.zero_lt_one hk) hN
    (fun p hp => (hbad p hp).trans hYbad)
  have hle : (natCount f k N : ℝ) / N ≤
      (Nat.count (AvoidPrimes f k (primesUpTo Y)) N : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast natCount_le_finite f k N (primesUpTo Y))
      (Nat.cast_nonneg _)
  simp only [Real.dist_eq, sub_zero] at hF hP hT hprod' ⊢
  have hP' := (le_abs_self _).trans_lt hP
  have hT' := (le_abs_self _).trans_lt hT
  have hF' := abs_sub_lt_iff.mp hF
  have hprod'' := abs_sub_lt_iff.mp hprod'
  apply abs_sub_lt_iff.mpr
  constructor <;> linarith

theorem count_interval_compare (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card ≤ Nat.count P N + 1 ∧
      Nat.count P N ≤ ((Finset.Icc 1 N).filter P).card + 1 := by
  constructor
  · have hs : (Finset.Icc 1 N).filter P ⊆ insert N ((Finset.range N).filter P) := by
      intro n hn
      obtain ⟨hin, hP⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hin
      by_cases heq : n = N
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_le_of_ne hnN heq), hP⟩))
    calc
      _ ≤ (insert N ((Finset.range N).filter P)).card := Finset.card_le_card hs
      _ ≤ _ := by simp [Nat.count_eq_card_filter_range]
  · have hs : (Finset.range N).filter P ⊆ insert 0 ((Finset.Icc 1 N).filter P) := by
      intro n hn
      obtain ⟨hin, hP⟩ := Finset.mem_filter.mp hn
      have hnN := Finset.mem_range.mp hin
      by_cases heq : n = 0
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr heq, hnN.le⟩, hP⟩))
    calc
      _ ≤ (insert 0 ((Finset.Icc 1 N).filter P)).card := by
        simpa only [Nat.count_eq_card_filter_range] using Finset.card_le_card hs
      _ ≤ _ := by simp

theorem count_natCount_error (f : Polynomial ℤ) (k N : ℕ) :
    |(count f k (N : ℝ) : ℝ) - (natCount f k N : ℝ)| ≤ 1 := by
  classical
  have h := count_interval_compare (fun n : ℕ => PowerFree k (f.eval (n : ℤ))) N
  change |(((Finset.Icc 1 ⌊(N : ℝ)⌋₊).filter _).card : ℝ) - (Nat.count _ N : ℝ)| ≤ 1
  rw [Nat.floor_natCast]
  have h₁ : (((Finset.Icc 1 N).filter (fun n : ℕ => PowerFree k (f.eval (n : ℤ)))).card : ℝ) ≤
      (Nat.count (fun n : ℕ => PowerFree k (f.eval (n : ℤ))) N : ℝ) + 1 := by
    exact_mod_cast h.1
  have h₂ : (Nat.count (fun n : ℕ => PowerFree k (f.eval (n : ℤ))) N : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n : ℕ => PowerFree k (f.eval (n : ℤ)))).card : ℝ) + 1 := by
    exact_mod_cast h.2
  rw [abs_le]
  constructor <;> linarith

theorem real_asymptotic_from_nat_ratio (f : Polynomial ℤ) (k : ℕ) (c : ℝ)
    (h : Tendsto (fun N : ℕ => (natCount f k N : ℝ) / N) atTop (nhds c)) :
    (fun X : ℝ => (count f k X : ℝ) - c * X) =o[atTop] (fun X : ℝ => X) := by
  classical
  have herr : Tendsto (fun N : ℕ =>
      ((count f k (N : ℝ) : ℝ) - (natCount f k N : ℝ)) / N) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (g := fun N : ℕ => 1 / (N : ℝ))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      exact div_le_div_of_nonneg_right (count_natCount_error f k N) (Nat.cast_nonneg _)
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnat : Tendsto (fun N : ℕ => (count f k (N : ℝ) : ℝ) / N)
      atTop (nhds c) := by
    have hh := herr.add h
    simpa only [sub_div, sub_add_cancel, zero_add] using hh
  have hfloor := hnat.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hreal : Tendsto (fun X : ℝ => (count f k X : ℝ) / X) atTop (nhds c) := by
    have hh := hfloor.mul (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hfloorpos : (⌊X⌋₊ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_zero_of_lt (Nat.floor_pos.mpr hX))
    have hc : count f k (⌊X⌋₊ : ℝ) = count f k X := by
      simp only [count, Nat.floor_natCast]
    simp only [Function.comp_apply, hc]
    field_simp
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact fun hzero => False.elim (ne_of_gt hX hzero))).mpr
  have hh := hreal.sub_const c
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp

theorem densityStatement_from_large_prime_tail (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : f.natDegree ≠ 0)
    {k : ℕ} (hk : 1 < k) (hloc : LocallyAdmissible f k)
    (htail : Tendsto (fun N : ℕ => (tailCount f k N : ℝ) / N) atTop (nhds 0)) :
    DensityStatement f k := by
  obtain ⟨hprod, hpos⟩ := densityConstant_converges_pos f hf hdeg hk hloc
  exact ⟨hprod, hpos, real_asymptotic_from_nat_ratio f k _
    (nat_density_from_large_prime_tail f hf hdeg hk hloc htail)⟩

theorem linear_envelope_of_halving (a b : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (M : ℕ) (hM : 0 < M)
    (ha : ∀ n, a n ≤ n)
    (hstep : ∀ n, 2 ≤ n → a n ≤ a (n / 2) + b (n / 2))
    (hb : ∀ n, M ≤ n → b n ≤ ε * n) :
    ∀ n, a n ≤ ε * n + 2 * M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2 * M
    · have hcast : (n : ℝ) < 2 * M := by exact_mod_cast hn
      have hnonneg : 0 ≤ ε * n := mul_nonneg hε (Nat.cast_nonneg n)
      linarith [ha n]
    · have hhalf : M ≤ n / 2 := by omega
      have htwo : 2 ≤ n := by omega
      have hsmall : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      have hle : 2 * (n / 2 : ℕ) ≤ n := by omega
      have hcast : 2 * (n / 2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hle
      have hmul := mul_le_mul_of_nonneg_left hcast hε
      have hs := hstep n htwo
      have hi := ih (n / 2) hsmall
      have hh := hb (n / 2) hhalf
      nlinarith

theorem tendsto_zero_of_halving (a b : ℕ → ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ n)
    (hstep : ∀ n, 2 ≤ n → a n ≤ a (n / 2) + b (n / 2))
    (hb : Tendsto (fun n : ℕ => b n / n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => a n / n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hb (ε / 2) (by positivity)
  let M := max M₀ 1
  have hM : 0 < M := by dsimp [M]; omega
  have hbound : ∀ n, M ≤ n → b n ≤ (ε / 2) * n := by
    intro n hn
    have hn0 : 0 < n := hM.trans_le hn
    have hh := hM₀ n ((le_max_left M₀ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at hh
    have hlt := (abs_lt.mp hh).2
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (div_lt_iff₀ hnr).mp hlt |>.le
  have henv := linear_envelope_of_halving a b (ε / 2) (by positivity) M hM
    ha hstep hbound
  have hconst : Tendsto (fun n : ℕ => (2 * M : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop] at hconst
  obtain ⟨N, hN⟩ := hconst (ε / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero] at hh ⊢
  rw [abs_of_nonneg (div_nonneg (ha0 n) hnr.le)]
  have hc := (abs_lt.mp hh).2
  have he := (div_le_div_iff_of_pos_right hnr).mpr (henv n)
  rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hnr)] at he
  linarith

noncomputable def dyadicTailCount (f : Polynomial ℤ) (k M : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc M (2 * M)).filter fun n : ℕ =>
    ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℤ)^k ∣ f.eval (n : ℤ)).card

theorem tailCount_halving (f : Polynomial ℤ) (k N : ℕ) :
    tailCount f k N ≤ tailCount f k (N / 2) + dyadicTailCount f k (N / 2) + 1 := by
  classical
  let E := fun M n : ℕ => ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℤ)^k ∣ f.eval (n : ℤ)
  have hsub : (Finset.range N).filter (E N) ⊆
      ((Finset.range (N / 2)).filter (E (N / 2))) ∪
      insert (N / 2) ((Finset.Ioc (N / 2) (2 * (N / 2))).filter (E (N / 2))) := by
    intro n hn
    obtain ⟨hnN, p, hp, hNp, hdiv⟩ := Finset.mem_filter.mp hn
    have hnN' := Finset.mem_range.mp hnN
    have he : E (N / 2) n := ⟨p, hp, lt_of_le_of_lt (Nat.div_le_self N 2) hNp, hdiv⟩
    by_cases hsmall : n < N / 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall, he⟩)
    · apply Finset.mem_union_right
      by_cases heq : n = N / 2
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · apply Finset.mem_insert.mpr
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), he⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hi := Finset.card_insert_le (N / 2)
    ((Finset.Ioc (N / 2) (2 * (N / 2))).filter (E (N / 2)))
  simp only [tailCount, dyadicTailCount, Nat.count_eq_card_filter_range]
  change ((Finset.range N).filter (E N)).card ≤ _
  change ((Finset.range N).filter (E N)).card ≤
    ((Finset.range (N / 2)).filter (E (N / 2))).card +
      ((Finset.Ioc (N / 2) (2 * (N / 2))).filter (E (N / 2))).card + 1
  omega

theorem global_tail_of_dyadic_tail (f : Polynomial ℤ) (k : ℕ)
    (h : Tendsto (fun M : ℕ => (dyadicTailCount f k M : ℝ) / M) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (tailCount f k N : ℝ) / N) atTop (nhds 0) := by
  classical
  apply tendsto_zero_of_halving (fun n => (tailCount f k n : ℝ))
    (fun n => (dyadicTailCount f k n : ℝ) + 1)
  · intro n; positivity
  · intro n
    have hn : tailCount f k n ≤ n := Nat.count_le _
    exact_mod_cast hn
  · intro n _
    have hh := tailCount_halving f k n
    exact_mod_cast hh
  · have hh := h.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (nhds 0))
    simpa only [← add_div, add_zero] using hh

theorem exists_primitive_positive_normalization (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    ∃ (a : ℤ) (g : Polynomial ℤ), a ≠ 0 ∧ f = C a * g ∧
      g.IsPrimitive ∧ 0 < g.leadingCoeff ∧ g.natDegree = f.natDegree ∧
      Irreducible (g.map (Int.castRingHom ℚ)) := by
  have hf0 : f ≠ 0 := fun he => hf.ne_zero (by simp [he])
  have hc : f.content ≠ 0 := content_eq_zero_iff.not.mpr hf0
  have hu : IsUnit (C (f.content : ℚ)) := isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast hc))
  have hq : Irreducible (f.primPart.map (Int.castRingHom ℚ)) := by
    have he := congrArg (Polynomial.map (Int.castRingHom ℚ)) f.eq_C_content_mul_primPart
    simp only [Polynomial.map_mul, Polynomial.map_C] at he
    rw [he] at hf
    exact (irreducible_isUnit_mul hu).mp hf
  by_cases hpos : 0 < f.primPart.leadingCoeff
  · exact ⟨f.content, f.primPart, hc, f.eq_C_content_mul_primPart,
      f.isPrimitive_primPart, hpos, f.natDegree_primPart, hq⟩
  · refine ⟨-f.content, -f.primPart, neg_ne_zero.mpr hc, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [map_neg, neg_mul_neg] using f.eq_C_content_mul_primPart
    · exact isPrimitive_of_dvd f.isPrimitive_primPart (by simp)
    · rw [leadingCoeff_neg]
      have hne := leadingCoeff_ne_zero.mpr f.primPart_ne_zero
      omega
    · simp [f.natDegree_primPart]
    · rw [Polynomial.map_neg]
      have hi := (irreducible_isUnit_mul (show IsUnit (-1 : Polynomial ℚ) from
        isUnit_neg_one)).mpr hq
      simpa only [neg_one_mul] using hi

theorem prime_power_dvd_scalar_iff (a b : ℤ) (ha : a ≠ 0) (k : ℕ)
    {p : ℕ} (hp : p.Prime) (hpa : a.natAbs < p) :
    (p : ℤ)^k ∣ a * b ↔ (p : ℤ)^k ∣ b := by
  have hcp : p.Coprime a.natAbs := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hpa)
  have hci : IsCoprime (p : ℤ) a := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcp)
  exact ⟨hci.pow_left.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h a⟩

theorem tailCount_scalar_eq (a : ℤ) (ha : a ≠ 0) (g : Polynomial ℤ)
    (k N : ℕ) (hN : a.natAbs ≤ N) :
    tailCount (C a * g) k N = tailCount g k N := by
  classical
  unfold tailCount
  congr 1
  funext n
  apply propext
  constructor <;> rintro ⟨p, hp, hNp, hd⟩
  · refine ⟨p, hp, hNp, ?_⟩
    rw [eval_mul, eval_C] at hd
    exact (prime_power_dvd_scalar_iff a _ ha k hp (hN.trans_lt hNp)).mp hd
  · refine ⟨p, hp, hNp, ?_⟩
    rw [eval_mul, eval_C]
    exact dvd_mul_of_dvd_right hd a

theorem global_tail_scalar_iff (a : ℤ) (ha : a ≠ 0) (g : Polynomial ℤ) (k : ℕ) :
    Tendsto (fun N : ℕ => (tailCount (C a * g) k N : ℝ) / N) atTop (nhds 0) ↔
    Tendsto (fun N : ℕ => (tailCount g k N : ℝ) / N) atTop (nhds 0) := by
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop a.natAbs] with N hN
  rw [tailCount_scalar_eq a ha g k N hN]

theorem dyadic_tail_limit_of_power_saving (f : Polynomial ℤ) (k : ℕ)
    (δ C : ℝ) (hδ : 0 < δ)
    (hbound : ∀ᶠ M : ℕ in atTop,
      (dyadicTailCount f k M : ℝ) ≤ C * (M : ℝ) ^ (1 - δ)) :
    Tendsto (fun M : ℕ => (dyadicTailCount f k M : ℝ) / M) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun M => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg M)))
    (g := fun M : ℕ => C * (M : ℝ) ^ (-δ))
  · filter_upwards [hbound, eventually_gt_atTop 0] with M hM hM0
    have hm : (0 : ℝ) < M := by exact_mod_cast hM0
    calc
      _ ≤ (C * (M : ℝ) ^ (1 - δ)) / M := div_le_div_of_nonneg_right hM hm.le
      _ = C * (M : ℝ) ^ (-δ) := by
        rw [show 1 - δ = -δ + 1 by ring, Real.rpow_add hm, Real.rpow_one]
        field_simp
  · simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C

theorem densityStatement_from_normalized_dyadic_tail (f g : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hdeg : f.natDegree ≠ 0)
    {k : ℕ} (hk : 1 < k) (hloc : LocallyAdmissible f k)
    (a : ℤ) (ha : a ≠ 0) (hfg : f = C a * g)
    (htail : Tendsto (fun M : ℕ => (dyadicTailCount g k M : ℝ) / M) atTop (nhds 0)) :
    DensityStatement f k := by
  apply densityStatement_from_large_prime_tail f hf hdeg hk hloc
  have hg := global_tail_of_dyadic_tail g k htail
  rw [hfg]
  exact (global_tail_scalar_iff a ha g k).mpr hg

section
open Polynomial NumberField
theorem scaleRoots_irreducible {K : Type*} [Field K] (f : Polynomial K)
    (hf : Irreducible f) (r : K) (hr : r ≠ 0) :
    Irreducible (f.scaleRoots r) := by
  have hu (g : Polynomial K) : IsUnit (g.scaleRoots r) ↔ IsUnit g := by
    rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.isUnit_iff_degree_eq_zero,
      Polynomial.degree_scaleRoots]
  refine ⟨fun h => hf.not_isUnit (hu f |>.mp h),?_⟩
  intro a b he
  have hback : f = a.scaleRoots r⁻¹ * b.scaleRoots r⁻¹ := by
    rw [← mul_scaleRoots_of_noZeroDivisors,← he,← scaleRoots_mul, mul_inv_cancel₀ hr,
      scaleRoots_one]
  rcases hf.isUnit_or_isUnit hback with ha | hb
  · left
    simpa only [Polynomial.isUnit_iff_degree_eq_zero,degree_scaleRoots] using ha
  · right
    simpa only [Polynomial.isUnit_iff_degree_eq_zero,degree_scaleRoots] using hb

theorem integralNormalization_irreducible (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    Irreducible (f.integralNormalization.map (Int.castRingHom ℚ)) := by
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  have hc : (f.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hf0
  have hs := scaleRoots_irreducible (f.map (Int.castRingHom ℚ)) hf (f.leadingCoeff : ℚ) hc
  have he := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (integralNormalization_mul_C_leadingCoeff f)
  rw [Polynomial.map_mul,Polynomial.map_C,map_scaleRoots f f.leadingCoeff _ hc] at he
  change f.integralNormalization.map (Int.castRingHom ℚ) * C (f.leadingCoeff : ℚ) =
    (f.map (Int.castRingHom ℚ)).scaleRoots (f.leadingCoeff : ℚ) at he
  rw [← he] at hs
  exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).mp hs

theorem minpoly_integral_normalization {K : Type*} [Field K] [NumberField K]
    (f : Polynomial ℤ) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 1 ≤ f.natDegree) (θ : K) (hθ : f.aeval θ = 0)
    (t : 𝓞 K) (ht : (t : K) = (f.leadingCoeff : K) * θ) :
    minpoly ℤ t = f.integralNormalization := by
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  have he : (f.integralNormalization.map (Int.castRingHom ℚ)).aeval (t : K) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap,
      aeval_def, ht]
    change f.integralNormalization.eval₂ (algebraMap ℤ K)
      ((algebraMap ℤ K) f.leadingCoeff * θ) = 0
    rw [integralNormalization_eval₂_leadingCoeff_mul hd]
    change (f.leadingCoeff : K) ^ (f.natDegree - 1) * f.aeval θ = 0
    rw [hθ, mul_zero]
  have hm := minpoly.eq_of_irreducible_of_monic (integralNormalization_irreducible f hf)
    he ((monic_integralNormalization hf0).map (Int.castRingHom ℚ))
  have htint : IsIntegral ℤ t := t.isIntegral
  have hm' := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K htint
  apply map_injective (Int.castRingHom ℚ) (Int.cast_injective)
  change (minpoly ℤ t).map (algebraMap ℤ ℚ) = _
  rw [← hm']
  change minpoly ℚ (t : K) = _
  exact hm.symm

open Polynomial NumberField
open scoped nonZeroDivisors

theorem exponent_ne_zero_of_powerBasis {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (pb : PowerBasis ℚ K) (hgen : pb.gen = (θ : K)) :
    RingOfIntegers.exponent θ ≠ 0 := by
  classical
  let b := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let A := Algebra.adjoin ℤ {θ}
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : ι × Fin pb.dim => pb.basis.repr ((b ij.1 : 𝓞 K) : K) ij.2)
  choose a ha using hm
  have hmb (i : ι) : (m : ℤ) • b i ∈ A := by
    have he : (m : ℤ) • ((b i : 𝓞 K) : K) =
        ∑ j : Fin pb.dim, (a (i,j) : ℚ) • pb.basis j := by
      conv_lhs => rw [← pb.basis.sum_repr ((b i : 𝓞 K) : K)]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← smul_assoc, ← ha (i,j)]
      rfl
    have he' : (m : ℤ) • b i = ∑ j : Fin pb.dim, a (i,j) • θ ^ (j : ℕ) := by
      apply RingOfIntegers.ext
      simpa [pb.basis_eq_pow,hgen, Algebra.smul_def] using he
    rw [he']
    apply A.sum_mem
    intro j _
    exact A.smul_mem (A.pow_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) _) _
  have hz (z : 𝓞 K) : (m : ℤ) • z ∈ A := by
    rw [← b.sum_repr z]
    rw [Finset.smul_sum]
    apply A.sum_mem
    intro i _
    rw [smul_comm]
    exact A.smul_mem (hmb i) _
  have hmc : (m : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ) := by
    change ((m : ℤ) : 𝓞 K) ∈ conductor ℤ θ
    rw [mem_conductor_iff]
    intro z
    simpa [Algebra.smul_def] using hz z
  intro hzero
  have he := Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ θ))
  change Ideal.span {((RingOfIntegers.exponent θ : ℕ) : ℤ)} = _ at he
  rw [hzero, Nat.cast_zero, Ideal.span_singleton_zero] at he
  rw [← he, Ideal.mem_bot] at hmc
  exact nonZeroDivisors.coe_ne_zero m hmc

end

open Polynomial NumberField

theorem simple_root_ideal_power {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) (f : Polynomial R)
    (a θ : R) (k : ℕ) (hθ : f.eval θ = 0) (haθ : a - θ ∈ P)
    (hd : f.derivative.eval a ∉ P) (hf : f.eval a ∈ P ^ k) : a - θ ∈ P ^ k := by
  let g := f /ₘ (X - C θ)
  have hfac : f.eval a = (a - θ) * g.eval a := by
    have h := congrArg (Polynomial.eval a)
      (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f θ)
    simpa only [eval_mul, eval_sub, eval_X, eval_C, modByMonic_X_sub_C_eq_C_eval,
      hθ, sub_zero] using h.symm
  have hdiag : g.eval θ = f.derivative.eval θ := by
    have h := congrArg (Polynomial.eval θ)
      (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f θ)
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, add_zero] using h
  have hsub (q : Polynomial R) : q.eval a - q.eval θ ∈ P := by
    obtain ⟨t, ht⟩ := Polynomial.sub_dvd_eval_sub a θ q
    rw [ht]
    exact P.mul_mem_right t haθ
  have hg : g.eval a ∉ P := by
    intro hga
    have hgθ := P.sub_mem hga (hsub g)
    have hh : f.derivative.eval θ ∈ P := by simpa [hdiag] using hgθ
    apply hd
    convert P.add_mem (hsub f.derivative) hh using 1
    ring
  cases k with
  | zero => simp
  | succ k =>
    by_contra hx
    apply hg
    exact Ideal.mem_prime_of_mul_mem_pow hP hx (by rwa [← hfac])

theorem root_prime_ideal {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (a : ℤ) (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hc : ¬ p ∣ RingOfIntegers.exponent θ)
    (hd : ¬ (p : ℤ) ∣ (minpoly ℤ θ).derivative.eval a)
    (hf : (p : ℤ) ^ k ∣ (minpoly ℤ θ).eval a) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ P.absNorm = p ∧
      (a : 𝓞 K) - θ ∈ P ^ k := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let Q : Polynomial ℤ := X - C a
  have hf1 : (p : ℤ) ∣ (minpoly ℤ θ).eval a :=
    dvd_trans (dvd_pow_self (p : ℤ) hk.ne') hf
  have hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p := by
    change Q.map _ ∈ (UniqueFactorizationMonoid.normalizedFactors _).toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff
      (Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral))]
    simp only [Q, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩
    rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_map, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf1
  let P' := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hc).symm ⟨_, hQ⟩
  let P : Ideal (𝓞 K) := P'
  let : P.IsPrime := P'.property.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := P'.property.2
  let : P.IsMaximal := Ideal.primesOver.isMaximal P'
  have hspan : P = Ideal.span {(p : 𝓞 K), θ - (a : 𝓞 K)} := by
    dsimp [P, P']
    rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hc hQ]
    simp [Q]
  have hpP : (p : 𝓞 K) ∈ P := by rw [hspan]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hP0 : P ≠ ⊥ := by
    intro h
    have : (p : 𝓞 K) = 0 := by simpa [h] using hpP
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) this
  have hab : (a : 𝓞 K) - θ ∈ P := by
    have h : θ - (a : 𝓞 K) ∈ P := by rw [hspan]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa only [neg_sub] using P.neg_mem h
  have hn : P.absNorm = p := by
    have hdeg := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hc hQ
    have hdeg' : P.inertiaDeg ℤ = 1 := by
      simpa only [P, P', Q, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, natDegree_X_sub_C] using hdeg
    simpa only [hdeg', pow_one, Int.natAbs_natCast] using
      (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P).symm
  refine ⟨P, inferInstance, hP0, hn, ?_⟩
  let f := (minpoly ℤ θ).map (Int.castRingHom (𝓞 K))
  apply simple_root_ideal_power P hP0 f (a : 𝓞 K) θ k
  · rw [show f = (minpoly ℤ θ).map (algebraMap ℤ (𝓞 K)) from rfl, eval_map]
    exact minpoly.aeval ℤ θ
  · exact hab
  · intro h
    have h' : (minpoly ℤ θ).derivative.eval a ∈ Ideal.span {(p : ℤ)} := by
      apply (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) _).mpr
      simpa [f, derivative_map, eval_map, eval₂_at_apply] using h
    exact hd (Ideal.mem_span_singleton.mp h')
  · obtain ⟨t, ht⟩ := hf
    have he : f.eval (a : 𝓞 K) = (p : 𝓞 K) ^ k * (t : 𝓞 K) := by
      dsimp [f]
      rw [eval_map]
      change (minpoly ℤ θ).eval₂ (Int.castRingHom (𝓞 K)) ((Int.castRingHom (𝓞 K)) a) = _
      rw [eval₂_at_apply]
      change (((minpoly ℤ θ).eval a : ℤ) : 𝓞 K) = _
      rw [ht, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [he]
    exact (P ^ k).mul_mem_right _ (Ideal.pow_mem_pow hpP k)

noncomputable section
open scoped Classical
section
open Module

theorem lattice_covering_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ∃ R : ℝ, 0 < R ∧ ∀ x : E, ∃ z : L, ‖x - z‖ ≤ R := by
  classical
  have := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  obtain ⟨R, hR⟩ := B.parallelepiped.isCompact.isBounded.exists_norm_le
  refine ⟨max R 0 + 1, by positivity, fun x => ?_⟩
  let z : L := b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => ⌊B.repr x i⌋)
  refine ⟨z, le_trans (hR _ ?_) (by linarith [le_max_left R 0])⟩
  simp [parallelepiped_basis_eq, z, B]
  exact fun i => (Int.fract_lt_one _).le

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem

theorem logarithmic_units_cover (K : Type*) [Field K] [NumberField K] :
    ∃ R : ℝ, 0 < R ∧ ∀ x : logSpace K, ∃ u : (𝓞 K)ˣ,
      ‖x - logEmbedding K (Additive.ofMul u)‖ ≤ R := by
  obtain ⟨R, hR, h⟩ := lattice_covering_radius (unitLattice K)
  refine ⟨R, hR, fun x => ?_⟩
  obtain ⟨z, hz⟩ := h x
  obtain ⟨u, _, hu⟩ := z.2
  exact ⟨u.toMul, hu ▸ hz⟩

theorem unit_balancing_hyperplane (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ s : InfinitePlace K → ℝ,
      (∑ w, (mult w : ℝ) * s w) = 0 → ∃ u : (𝓞 K)ˣ,
      ∀ w, |Real.log (w (u : K)) + s w| ≤ C := by
  classical
  obtain ⟨R, hR, hcover⟩ := logarithmic_units_cover K
  refine ⟨(Fintype.card (InfinitePlace K) : ℝ) * R,
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hR, fun s hs => ?_⟩
  obtain ⟨u, hu⟩ := hcover (fun w => -(mult w.val : ℝ) * s w.val)
  have hsmall (w : {w : InfinitePlace K // w ≠ w₀}) :
      |(mult w.val : ℝ) * (Real.log (w.val (u : K)) + s w.val)| ≤ R := by
    have hh := (norm_le_pi_norm (fun w => -(mult w.val : ℝ) * s w.val -
      logEmbedding K (Additive.ofMul u) w) w).trans hu
    have he : (-(mult w.val : ℝ) * s w.val -
      logEmbedding K (Additive.ofMul u) w) =
      -((mult w.val : ℝ) * (Real.log (w.val (u : K)) + s w.val)) := by
      rw [logEmbedding_component]
      ring
    rw [he, norm_neg, Real.norm_eq_abs] at hh
    exact hh

  have hmult (w : InfinitePlace K) : (1 : ℝ) ≤ mult w := by
    rw [mult]; split_ifs <;> norm_num
  have habs (w : InfinitePlace K) : |Real.log (w (u : K)) + s w| ≤
      |(mult w : ℝ) * (Real.log (w (u : K)) + s w)| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (hmult w)
  refine ⟨u, fun w => ?_⟩
  by_cases hw : w = w₀
  · have hsum : (mult w : ℝ) * (Real.log (w (u : K)) + s w) =
        -∑ v : {v : InfinitePlace K // v ≠ w₀},
          (mult v.val : ℝ) * (Real.log (v.val (u : K)) + s v.val) := by
      have ht : (∑ v : InfinitePlace K,
          (mult v : ℝ) * (Real.log (v (u : K)) + s v)) = 0 := by
        simp only [mul_add, Finset.sum_add_distrib, NumberField.Units.sum_mult_mul_log, hs,
          add_zero]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at ht
      rw [hw]
      exact eq_neg_of_add_eq_zero_left ht
    refine (habs w).trans ?_
    rw [hsum, abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun v _ => hsmall v)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hR.le
  · exact (habs w).trans ((hsmall ⟨w,hw⟩).trans
      (le_mul_of_one_le_left hR.le (Nat.one_le_cast.mpr Fintype.card_pos)))

theorem unit_balancing_norm (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
      ∀ w : InfinitePlace K,
        C⁻¹ * |(Algebra.norm ℚ x : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤ w ((u : K) * x) ∧
        w ((u : K) * x) ≤ C * |(Algebra.norm ℚ x : ℝ)| ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨R, hR, hbalance⟩ := unit_balancing_hyperplane K
  refine ⟨Real.exp R, Real.exp_pos _, fun x hx => ?_⟩
  let d : ℝ := Module.finrank ℚ K
  let a : ℝ := |(Algebra.norm ℚ x : ℝ)|
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R := ℚ) (M := K)))
  have ha : 0 < a := by
    dsimp [a]
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hx)
  have hwpos (w : InfinitePlace K) : 0 < w x := InfinitePlace.pos_iff.mpr hx
  have hs : (∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w x)) = Real.log a := by
    have h := congrArg Real.log (prod_eq_abs_norm x)
    rw [Real.log_prod (fun w _ => pow_ne_zero _ (ne_of_gt (hwpos w)))] at h
    simpa [a, Real.log_pow] using h
  have hzero : (∑ w : InfinitePlace K,
      (mult w : ℝ) * (Real.log (w x) - Real.log a / d)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hs, ← Finset.sum_mul]
    rw [← Nat.cast_sum, sum_mult_eq]
    change Real.log a - d * (Real.log a / d) = 0
    field_simp
    ring
  obtain ⟨u, hu⟩ := hbalance (fun w => Real.log (w x) - Real.log a / d) hzero
  refine ⟨u, fun w => ?_⟩
  have hb := abs_le.mp (hu w)
  have he : Real.exp (Real.log (w (u : K)) + Real.log (w x)) = w ((u : K) * x) := by
    rw [Real.exp_add, Real.exp_log (pos_at_place u w), Real.exp_log (hwpos w), map_mul]
  have hr : a ^ d⁻¹ = Real.exp (Real.log a / d) := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
  change (Real.exp R)⁻¹ * a ^ d⁻¹ ≤ _ ∧ _ ≤ Real.exp R * a ^ d⁻¹
  rw [hr]
  constructor
  · rw [← Real.exp_neg, ← Real.exp_add, ← he]
    apply Real.exp_le_exp.mpr
    linarith [hb.1]
  · rw [← Real.exp_add, ← he]
    apply Real.exp_le_exp.mpr
    linarith [hb.2]

open NumberField
open scoped nonZeroDivisors

theorem finite_ideal_correction (K : Type*) [Field K] [NumberField K] (k : ℕ) :
    ∃ (μ : ℕ) (S : Finset (Ideal (𝓞 K))), 0 < μ ∧
      (∀ J ∈ S, J ≠ ⊥) ∧
      ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ x ∈ I ^ k,
        ∃ J ∈ S, ∃ α : 𝓞 K, α ≠ 0 ∧ ∃ β : 𝓞 K,
          Ideal.span {α} = I * J ∧ α ^ k * β = (μ : 𝓞 K) * x := by
  classical
  let c : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun g =>
    (ClassGroup.mk0_surjective g⁻¹).choose
  have hc (g : ClassGroup (𝓞 K)) : ClassGroup.mk0 (c g) = g⁻¹ :=
    (ClassGroup.mk0_surjective g⁻¹).choose_spec
  let S : Finset (Ideal (𝓞 K)) := Finset.univ.image (fun g => (c g : Ideal (𝓞 K)))
  let M : ℕ := ∏ g : ClassGroup (𝓞 K), Ideal.absNorm (c g : Ideal (𝓞 K))
  have hMpos : 0 < M := Finset.prod_pos (fun g _ =>
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (c g)))
  refine ⟨M ^ k, S, pow_pos hMpos _, ?_, ?_⟩
  · intro J hJ
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hJ
    exact mem_nonZeroDivisors_iff_ne_zero.mp (c g).property
  · intro I hI x hx
    let I' : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
    let g := ClassGroup.mk0 I'
    have he : ClassGroup.mk0 I' = (ClassGroup.mk0 (c g))⁻¹ := by rw [hc, inv_inv]
    obtain ⟨α, hα, hspan⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
    have hMmem : (M : 𝓞 K) ∈ (c g : Ideal (𝓞 K)) := by
      have hd : Ideal.absNorm (c g : Ideal (𝓞 K)) ∣ M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ g)
      obtain ⟨a, ha⟩ := hd
      rw [ha, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hprod : ((M ^ k : ℕ) : 𝓞 K) * x ∈ Ideal.span {α ^ k} := by
      rw [← Ideal.span_singleton_pow, ← hspan, mul_pow]
      rw [Nat.cast_pow]
      simpa only [mul_comm] using (Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hMmem k))
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp hprod
    refine ⟨c g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, α, hα, β, ?_, hβ.symm⟩
    exact hspan.symm

theorem balanced_ideal_factorization (K : Type*) [Field K] [NumberField K] (k : ℕ) :
    ∃ (μ : ℕ) (S : Finset (Ideal (𝓞 K))) (C : ℝ), 0 < μ ∧ 0 < C ∧
      (∀ J ∈ S, J ≠ ⊥) ∧
      ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ x ∈ I ^ k,
        ∃ J ∈ S, ∃ α : 𝓞 K, α ≠ 0 ∧ ∃ β : 𝓞 K,
          Ideal.span {α} = I * J ∧ α ^ k * β = (μ : 𝓞 K) * x ∧
          ∀ w : InfinitePlace K,
            C⁻¹ * ((I.absNorm * J.absNorm : ℕ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤ w (α : K) ∧
            w (α : K) ≤ C * ((I.absNorm * J.absNorm : ℕ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨μ, S, hμ, hS, hfactor⟩ := finite_ideal_correction K k
  obtain ⟨C, hC, hbalance⟩ := unit_balancing_norm K
  refine ⟨μ, S, C, hμ, hC, hS, fun I hI x hx => ?_⟩
  obtain ⟨J, hJ, α, hα, β, hspan, hβ⟩ := hfactor I hI x hx
  have hαK : (α : K) ≠ 0 := by exact_mod_cast hα
  obtain ⟨u, hu⟩ := hbalance α hαK
  have hn : |(Algebra.norm ℚ (α : K) : ℝ)| = ((I.absNorm * J.absNorm : ℕ) : ℝ) := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast]
    have h := congrArg Ideal.absNorm hspan
    rw [Ideal.absNorm_span_singleton, map_mul] at h
    rw [← h]
    norm_cast
    rw [Nat.cast_natAbs]
  refine ⟨J, hJ, (u : 𝓞 K) * α, mul_ne_zero (Units.ne_zero u) hα,
    ((↑u⁻¹ : 𝓞 K) ^ k) * β, ?_, ?_, ?_⟩
  · simpa only [Ideal.span_singleton_mul_left_unit u.isUnit] using hspan
  · calc
      ((u : 𝓞 K) * α) ^ k * ((↑u⁻¹ : 𝓞 K) ^ k * β) =
          (((u : 𝓞 K) * ↑u⁻¹) ^ k) * (α ^ k * β) := by ring
      _ = (μ : 𝓞 K) * x := by simp [hβ]
  · intro w
    change C⁻¹ * _ ≤ w ((algebraMap (𝓞 K) K) ((u : 𝓞 K) * α)) ∧
      w ((algebraMap (𝓞 K) K) ((u : 𝓞 K) * α)) ≤ C * _
    simpa only [map_mul, hn] using hu w

end

open Polynomial NumberField

theorem arithmetic_factorization_large_primes {K : Type*} [Field K] [NumberField K]
    (f : Polynomial ℤ) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : 1 ≤ f.natDegree) (hc : 0 < f.leadingCoeff)
    (θ : K) (hθ : f.aeval θ = 0) (t : 𝓞 K)
    (ht : (t : K) = (f.leadingCoeff : K) * θ)
    (pb : PowerBasis ℚ K) (hgen : pb.gen = (t : K))
    (k : ℕ) (hk : 0 < k) :
    ∃ (B μ : ℕ) (S : Finset (Ideal (𝓞 K))) (C : ℝ), 0 < μ ∧ 0 < C ∧
      (∀ J ∈ S, J ≠ ⊥) ∧
      ∀ (n : ℤ) (p : ℕ), p.Prime → B < p → (p : ℤ) ^ k ∣ f.eval n →
        ∃ J ∈ S, ∃ α : 𝓞 K, α ≠ 0 ∧ ∃ β : 𝓞 K,
          (α : K) ^ k * (β : K) = (μ : K) * ((n : K) - θ) ∧
          |(Algebra.norm ℚ (α : K) : ℝ)| = ((p * J.absNorm : ℕ) : ℝ) ∧
          ∀ w : InfinitePlace K,
            C⁻¹ * ((p * J.absNorm : ℕ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤ w (α : K) ∧
            w (α : K) ≤ C * ((p * J.absNorm : ℕ) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  let F := f.integralNormalization
  have hmin : minpoly ℤ t = F := minpoly_integral_normalization f hf hd θ hθ t ht
  have hFirr := integralNormalization_irreducible f hf
  have hR := resultant_derivative_ne_zero F hFirr
  have hE := exponent_ne_zero_of_powerBasis t pb hgen
  obtain ⟨q,S,C,hq,hC,hS,hfactor⟩ := balanced_ideal_factorization K k
  refine ⟨max (RingOfIntegers.exponent t) (F.resultant F.derivative).natAbs,
    q * f.leadingCoeff.natAbs, S,C, Nat.mul_pos hq (Int.natAbs_pos.mpr hc.ne'),
    hC,hS,?_⟩
  intro n p hp hBp hfp
  have hpE : ¬ p ∣ RingOfIntegers.exponent t := by
    intro h
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero hE) h
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hBp)) hh
  have hpR : ¬ (p : ℤ) ∣ F.resultant F.derivative := by
    intro h
    have hh : p ≤ (F.resultant F.derivative).natAbs := by
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr hR)
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hBp)) hh
  have heval : F.eval (f.leadingCoeff * n) =
      f.leadingCoeff ^ (f.natDegree - 1) * f.eval n := by
    exact integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id ℤ) n
  have hfpF : (p : ℤ) ^ k ∣ F.eval (f.leadingCoeff * n) := by
    rw [heval]
    exact dvd_mul_of_dvd_right hfp _
  have hdF : F.natDegree ≠ 0 := by
    change f.integralNormalization.natDegree ≠ 0
    rw [natDegree_integralNormalization]
    omega
  have hderiv := derivative_not_dvd_of_good F hdF hpR
    (dvd_trans (dvd_pow_self (p : ℤ) hk.ne') hfpF)
  rw [← hmin] at hderiv hfpF
  obtain ⟨P,_,hP0,hNP,hmem⟩ := root_prime_ideal t (f.leadingCoeff*n) p k hp hk hpE hderiv hfpF
  obtain ⟨J,hJ,α,hα,β,hspan,hfac,hbal⟩ := hfactor P hP0 ((f.leadingCoeff*n : ℤ) - t) hmem
  refine ⟨J,hJ,α,hα,β,?_,?_,?_⟩
  · have hh := congrArg (algebraMap (𝓞 K) K) hfac
    have habs : (f.leadingCoeff.natAbs : K) = (f.leadingCoeff : K) := by
      have hz : (f.leadingCoeff.natAbs : ℤ) = f.leadingCoeff := by
        rw [Int.natCast_natAbs,abs_of_pos hc]
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : K)) hz
    simp only [map_mul,map_pow,map_sub,map_natCast,map_intCast,ht] at hh
    rw [Nat.cast_mul,habs]
    convert hh using 1
    push_cast
    ring
  · rw [← Algebra.coe_norm_int,Rat.cast_intCast]
    have hn := congrArg Ideal.absNorm hspan
    rw [Ideal.absNorm_span_singleton,map_mul,hNP] at hn
    rw [← hn]
    norm_cast
    rw [Nat.cast_natAbs]
  · simpa only [hNP] using hbal

structure ArithmeticModel (f : Polynomial ℤ) where
  Carrier : Type
  [field : Field Carrier]
  [numberField : NumberField Carrier]
  root : Carrier
  root_eq : f.aeval root = 0
  integralRoot : 𝓞 Carrier
  integralRoot_eq : (integralRoot : Carrier) = (f.leadingCoeff : Carrier) * root
  powerBasis : PowerBasis ℚ Carrier
  powerBasis_gen : powerBasis.gen = (integralRoot : Carrier)
  degree_eq : Module.finrank ℚ Carrier = f.natDegree

instance ArithmeticModel.instField {f : ℤ[X]} (M : ArithmeticModel f) : Field M.Carrier :=
  M.field

instance ArithmeticModel.instNumberField {f : ℤ[X]} (M : ArithmeticModel f) : NumberField M.Carrier :=
  M.numberField

noncomputable def arithmeticModel (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hd : 1 ≤ f.natDegree) :
    ArithmeticModel f := by
  let F := f.integralNormalization
  let G := F.map (Int.castRingHom ℚ)
  have hG : Irreducible G := integralNormalization_irreducible f hf
  letI : Fact (Irreducible G) := ⟨hG⟩
  let K := AdjoinRoot G
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hG.ne_zero
  letI : Module.Finite ℚ K := pb.finite
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let r : K := AdjoinRoot.root G
  have hr : G.aeval r = 0 := AdjoinRoot.eval₂_root G
  have hrF : F.aeval r = 0 := by
    change (F.map (algebraMap ℤ ℚ)).aeval r = 0 at hr
    rw [aeval_map_algebraMap] at hr
    exact hr
  have hf0 : f ≠ 0 := fun h => hf.ne_zero (by simp [h])
  have hFmon : F.Monic := monic_integralNormalization hf0
  let t : 𝓞 K := ⟨r,⟨F,hFmon,hrF⟩⟩
  let θ : K := r / (f.leadingCoeff : K)
  have hc : (f.leadingCoeff : K) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr hf0
  have ht : (f.leadingCoeff : K) * θ = r := by
    dsimp only [θ]
    rw [← mul_div_assoc, mul_comm (f.leadingCoeff : K) r, mul_div_cancel_right₀ r hc]
  have hθ : f.aeval θ = 0 := by
    have he := integralNormalization_eval₂_leadingCoeff_mul hd (algebraMap ℤ K) θ
    change F.aeval ((f.leadingCoeff : K) * θ) =
      (f.leadingCoeff : K) ^ (f.natDegree - 1) * f.aeval θ at he
    rw [ht,hrF] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hc)
  refine ⟨K,θ,hθ,t,ht.symm,pb,?_,?_⟩
  · rfl
  · rw [pb.finrank]
    change G.natDegree = f.natDegree
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    exact natDegree_integralNormalization

theorem uniform_root_difference_bounds {K : Type*} [Field K] [NumberField K]
    (θ : K) : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ n : ℤ, X < n → (n : ℝ) ≤ 2*X → ∀ w : InfinitePlace K,
        X/2 ≤ w ((n : K)-θ) ∧ w ((n : K)-θ) ≤ 3*X := by
  classical
  let R := ∑ w : InfinitePlace K, w θ
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => apply_nonneg _ _)
  have hwR (w : InfinitePlace K) : w θ ≤ R := by
    change w θ ≤ ∑ v : InfinitePlace K, v θ
    exact Finset.single_le_sum (fun v _ => apply_nonneg v θ) (Finset.mem_univ w)
  refine ⟨2*R+1,by positivity,fun X hX n hn hn' w => ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity : 0 < 2*R+1) hX
  have hnpos : (0 : ℝ) < n := hXpos.trans hn
  have hwn : w (n : K) = (n : ℝ) := by
    rw [InfinitePlace.map_intCast,Int.norm_eq_abs,abs_of_pos hnpos]
  constructor
  · have hh := w.1.le_sub (n : K) θ
    change w (n : K) - w θ ≤ w ((n : K)-θ) at hh
    rw [hwn] at hh
    linarith [hwR w]
  · have hh := w.1.sub_le_add (n : K) θ
    change w ((n : K)-θ) ≤ w (n : K) + w θ at hh
    rw [hwn] at hh
    linarith [hwR w]

theorem absorb_finite_ideal_norms {K : Type*} [Field K] [NumberField K]
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ J ∈ S, J ≠ ⊥)
    (C : ℝ) (hC : 0 < C) (e : ℝ) (he : 0 ≤ e) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p : ℕ, 0 < p → ∀ J ∈ S, ∀ a : ℝ,
      C⁻¹ * ((p*J.absNorm : ℕ) : ℝ)^e ≤ a →
      a ≤ C * ((p*J.absNorm : ℕ) : ℝ)^e →
      D⁻¹ * (p : ℝ)^e ≤ a ∧ a ≤ D * (p : ℝ)^e := by
  classical
  let M := max 1 (S.sup Ideal.absNorm)
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast le_max_left 1 (S.sup Ideal.absNorm)
  let D := max 1 (C * (M : ℝ)^e)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hCD : C ≤ D := by
    exact (le_mul_of_one_le_right hC.le (Real.one_le_rpow hM he)).trans (le_max_right _ _)
  refine ⟨D,hD1,fun p hp J hJ a hlo hhi => ?_⟩
  have hJpos : 0 < J.absNorm := Nat.pos_of_ne_zero fun hz => hS J hJ
    (Ideal.absNorm_eq_zero_iff.mp hz)
  have hJ1 : (1 : ℝ) ≤ J.absNorm := by exact_mod_cast hJpos
  have hJM : (J.absNorm : ℝ) ≤ M := by
    exact_mod_cast (Finset.le_sup hJ).trans (le_max_right 1 (S.sup Ideal.absNorm))
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Nat.cast_mul,Real.mul_rpow hp0 (Nat.cast_nonneg _)] at hlo hhi
  constructor
  · calc
      D⁻¹ * (p : ℝ)^e ≤ C⁻¹ * (p : ℝ)^e :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hC hCD) (Real.rpow_nonneg hp0 _)
      _ ≤ C⁻¹ * ((p : ℝ)^e * (J.absNorm : ℝ)^e) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg hp0 _)
          (Real.one_le_rpow hJ1 he)) (inv_nonneg.mpr hC.le)
      _ ≤ a := hlo
  · calc
      a ≤ C * ((p : ℝ)^e * (J.absNorm : ℝ)^e) := hhi
      _ ≤ C * ((p : ℝ)^e * (M : ℝ)^e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hJM he) (Real.rpow_nonneg hp0 _)) hC.le
      _ = (C*(M : ℝ)^e) * (p : ℝ)^e := by ring
      _ ≤ D * (p : ℝ)^e := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp0 _)

theorem companion_archimedean_bounds {K : Type*} [Field K] [NumberField K] (w : InfinitePlace K)
    (α β θ : K) (n : ℤ) (μ k : ℕ) (hμ : 0 < μ)
    (hf : α^k*β = (μ : K)*((n : K)-θ))
    (P X C e : ℝ) (hP : 0 < P) (hX : 0 ≤ X) (hC : 0 < C)
    (ha : C⁻¹ * P^e ≤ w α) (ha' : w α ≤ C*P^e)
    (hb : X/2 ≤ w ((n : K)-θ)) (hb' : w ((n : K)-θ) ≤ 3*X) :
    (2*C^k)⁻¹ * (X/P^(e*k)) ≤ w (β / (μ : K)) ∧
    w (β / (μ : K)) ≤ (3*C^k) * (X/P^(e*k)) := by
  have hμK : (μ : K) ≠ 0 := by exact_mod_cast hμ.ne'
  have ha0 : 0 < w α := lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hP e)) ha
  have hrel : w α ^ k * w (β / (μ : K)) = w ((n : K)-θ) := by
    have hh : α^k * (β / (μ : K)) = (n : K)-θ := by
      rw [← mul_div_assoc,hf,mul_div_cancel_left₀ _ hμK]
    simpa only [map_mul,map_pow] using congrArg w hh
  have hwβ : w (β / (μ : K)) = w ((n : K)-θ) / (w α)^k := by
    apply (eq_div_iff (pow_ne_zero _ ha0.ne')).mpr
    simpa only [mul_comm] using hrel
  rw [hwβ]
  have hpow := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hP.le _)) ha k
  have hpow' := pow_le_pow_left₀ ha0.le ha' k
  have heq : P^(e*k) = (P^e)^k := Real.rpow_mul_natCast hP.le e k
  rw [heq]
  constructor
  · have hh : (X/2) / (C*P^e)^k ≤ w ((n : K)-θ) / (w α)^k :=
      div_le_div₀ (apply_nonneg _ _) hb (pow_pos ha0 _) hpow'
    rw [mul_pow] at hh
    convert hh using 1
    ring
  · have hh : w ((n : K)-θ) / (w α)^k ≤ (3*X) / (C⁻¹*P^e)^k :=
      div_le_div₀ (by positivity) hb' (pow_pos (mul_pos (inv_pos.mpr hC)
        (Real.rpow_pos_of_pos hP e)) _) hpow
    rw [mul_pow,inv_pow] at hh
    convert hh using 1
    field_simp

theorem balanced_arithmetic (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hd : 1 ≤ f.natDegree)
    (hc : 0 < f.leadingCoeff) (k : ℕ) (hk : 0 < k) :
    ∃ M : ArithmeticModel f, ∃ (μ : ℕ) (S : Finset (Ideal (𝓞 M.Carrier))) (C X₀ : ℝ),
      0 < μ ∧ 1 ≤ C ∧ 0 < X₀ ∧ (∀ J ∈ S, J ≠ ⊥) ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ (n : ℤ) (p : ℕ),
        X < n → (n : ℝ) ≤ 2*X → p.Prime → X < p → (p : ℤ)^k ∣ f.eval n →
        ¬ (p : ℤ) ∣ f.resultant f.derivative ∧
        ∃ J ∈ S, ∃ α : 𝓞 M.Carrier, α ≠ 0 ∧ ∃ β : 𝓞 M.Carrier,
          (α : M.Carrier)^k * (β : M.Carrier) = (μ : M.Carrier)*((n : M.Carrier)-M.root) ∧
          |(Algebra.norm ℚ (α : M.Carrier) : ℝ)| = ((p*J.absNorm : ℕ) : ℝ) ∧
          ∀ w : InfinitePlace M.Carrier,
            (C⁻¹ * (p : ℝ)^((f.natDegree : ℝ)⁻¹) ≤ w (α : M.Carrier) ∧
              w (α : M.Carrier) ≤ C*(p : ℝ)^((f.natDegree : ℝ)⁻¹)) ∧
            ((2*C^k)⁻¹ * (X/(p : ℝ)^((f.natDegree : ℝ)⁻¹*k)) ≤ w ((β : M.Carrier)/(μ : M.Carrier)) ∧
              w ((β : M.Carrier)/(μ : M.Carrier)) ≤ (3*C^k)*(X/(p : ℝ)^((f.natDegree : ℝ)⁻¹*k))) := by
  let M := arithmeticModel f hf hd
  obtain ⟨B,μ,S,C,hμ,hC,hS,hfac⟩ := arithmetic_factorization_large_primes f hf hd hc
    M.root M.root_eq M.integralRoot M.integralRoot_eq M.powerBasis M.powerBasis_gen k hk
  obtain ⟨D,hD,habsorb⟩ := absorb_finite_ideal_norms S hS C hC
    (f.natDegree : ℝ)⁻¹ (by positivity)
  obtain ⟨R,hR,hdiff⟩ := uniform_root_difference_bounds M.root
  let X₀ := max R (max (B : ℝ) (f.resultant f.derivative).natAbs)
  refine ⟨M,μ,S,D,X₀,hμ,hD,hR.trans_le (le_max_left _ _),hS,?_⟩
  intro X hX n p hn hn' hp hpX hfp
  have hBp : B < p := by
    have hh : (B : ℝ) < p := (le_max_left _ _).trans (le_max_right _ _) |>.trans hX |>.trans_lt hpX
    exact_mod_cast hh
  have hgood : ¬ (p : ℤ) ∣ f.resultant f.derivative := by
    intro h
    have hle : p ≤ (f.resultant f.derivative).natAbs := by
      apply Nat.le_of_dvd (Int.natAbs_pos.mpr (resultant_derivative_ne_zero f hf))
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    have hh : ((f.resultant f.derivative).natAbs : ℝ) < p :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX |>.trans_lt hpX
    exact (not_le_of_gt hh) (by exact_mod_cast hle)
  obtain ⟨J,hJ,α,hα,β,hfactor,hnorm,hbalance⟩ := hfac n p hp hBp hfp
  refine ⟨hgood,J,hJ,α,hα,β,hfactor,hnorm,fun w => ?_⟩
  have hbal := hbalance w
  rw [M.degree_eq] at hbal
  have hαbounds := habsorb p hp.pos J hJ _ hbal.1 hbal.2
  have hXdiff : R ≤ X := (le_max_left _ _).trans hX
  have hβbounds := companion_archimedean_bounds w (α : M.Carrier) (β : M.Carrier)
    M.root n μ k hμ hfactor (p : ℝ) X D (f.natDegree : ℝ)⁻¹
    (by exact_mod_cast hp.pos) (hR.le.trans hXdiff) (lt_of_lt_of_le zero_lt_one hD)
    hαbounds.1 hαbounds.2 (hdiff X hXdiff n hn hn' w).1 (hdiff X hXdiff n hn hn' w).2
  exact ⟨hαbounds,hβbounds⟩
end

section
open NumberField Module MvPolynomial
open scoped Classical BigOperators

structure IntegralEmbeddingChart (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  σ : Fin d ≃ (K →+* ℂ)
  B : Basis (Fin d) ℤ (𝓞 K)
  V : Basis (Fin d) ℚ K
  compatible : ∀ j, V j = (B j:K)
  det_ne_zero : (Matrix.of (fun i j => σ i (V j))).det ≠ 0

noncomputable def integralEmbeddingChart (K : Type*) [Field K] [NumberField K]
    (d : ℕ) (hd : Module.finrank ℚ K = d) : IntegralEmbeddingChart K d := by
  classical
  let e : Fin d ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq ((NumberField.Embeddings.card K ℂ).trans hd)).symm
  let r := (equivReindex K).symm.trans e.symm
  let B := (RingOfIntegers.basis K).reindex r
  let V := (integralBasis K).reindex r
  refine ⟨e,B,V,?_,?_⟩
  · intro j
    simp [V,B,Basis.reindex_apply,integralBasis_apply]
  · have hm : Matrix.of (fun i j => e i (V j)) =
        ((basisMatrix K).transpose).reindex e.symm e.symm := by
      ext i j
      simp [V,r,Matrix.reindex_apply,Matrix.submatrix_apply,basisMatrix,
        canonicalEmbedding.latticeBasis_apply]
    rw [hm,Matrix.det_reindex_self,Matrix.det_transpose]
    exact det_of_basisMatrix_non_zero K

noncomputable def IntegralEmbeddingChart.A {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => T.σ i (T.V j)

noncomputable def IntegralEmbeddingChart.coord {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (α : 𝓞 K) : Fin d → ℤ := T.B.repr α

theorem IntegralEmbeddingChart.embedding {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (α : 𝓞 K) :
    T.A.mulVec (fun j => (T.coord α j:ℂ)) = fun i => T.σ i (α:K) := by
  ext i
  have hh := congrArg (fun t : 𝓞 K => T.σ i (t:K)) (T.B.sum_repr α)
  simpa only [map_sum,map_zsmul,zsmul_eq_mul,map_mul,map_intCast,Matrix.mulVec,dotProduct,
    IntegralEmbeddingChart.A,IntegralEmbeddingChart.coord,T.compatible,mul_comm] using hh

theorem IntegralEmbeddingChart.inverse_coordinates {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (α : 𝓞 K) :
    T.A⁻¹.mulVec (fun i => T.σ i (α:K)) = fun j => (T.coord α j:ℂ) := by
  rw [←T.embedding α,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul T.A (show IsUnit T.A.det from Ne.isUnit T.det_ne_zero),Matrix.one_mulVec]

theorem IntegralEmbeddingChart.coordinates_bound {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (α : 𝓞 K) (R : ℝ), 0 ≤ R →
      (∀ i, ‖T.σ i (α:K)‖ ≤ R) → ∀ j, |(T.coord α j:ℝ)| ≤ E*R := by
  let E : ℝ := 1+∑ j, ∑ i, ‖T.A⁻¹ j i‖
  have hsum : 0 ≤ ∑ j, ∑ i, ‖T.A⁻¹ j i‖ := by positivity
  refine ⟨E,by dsimp [E]; linarith,fun α R hR hα j => ?_⟩
  have hej : ∑ i, ‖T.A⁻¹ j i‖ ≤ E := by
    have hh := Finset.single_le_sum (f := fun j => ∑ i, ‖T.A⁻¹ j i‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ j)
    dsimp [E]; linarith
  have hcoord := congrFun (T.inverse_coordinates α) j
  have hnorm : |(T.coord α j:ℝ)| = ‖(T.coord α j:ℂ)‖ := by simp
  rw [hnorm,←hcoord]
  calc
    ‖∑ i, T.A⁻¹ j i*T.σ i (α:K)‖ ≤ ∑ i, ‖T.A⁻¹ j i‖*‖T.σ i (α:K)‖ :=
      norm_sum_le_of_le _ (fun i _ => (norm_mul _ _).le)
    _ ≤ ∑ i, ‖T.A⁻¹ j i‖*R := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hα i) (norm_nonneg _))
    _ = (∑ i, ‖T.A⁻¹ j i‖)*R := (Finset.sum_mul ..).symm
    _ ≤ E*R := mul_le_mul_of_nonneg_right hej hR

end

open scoped BigOperators

theorem polynomial_dyadic_eval_bound (f : Polynomial ℤ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (X : ℝ), 1 ≤ X → ∀ (n : ℤ), 0 ≤ n → (n:ℝ) ≤ 2*X →
      |((f.eval n:ℤ):ℝ)| ≤ C*X^(f.natDegree:ℝ) := by
  classical
  let A : ℝ := ∑ i ∈ f.support, |(f.coeff i:ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let C := 2+A*2^f.natDegree
  have hC : 2 ≤ C := by dsimp [C]; nlinarith [pow_pos (show (0:ℝ)<2 by norm_num) f.natDegree]
  refine ⟨C,hC,fun X hX n hn hnX => ?_⟩
  have hXp : 0 ≤ X := by linarith
  have hn' : 0 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : |((f.eval n:ℤ):ℝ)| ≤ A*(2*X)^f.natDegree := by
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
    push_cast
    calc
      _ ≤ ∑ i ∈ f.support, |(f.coeff i:ℝ)*(n:ℝ)^i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support, |(f.coeff i:ℝ)| *(2*X)^f.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_pow,abs_of_nonneg hn']
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (pow_le_pow_left₀ hn' hnX i).trans (pow_le_pow_right₀ (by linarith)
          (Polynomial.le_natDegree_of_mem_supp i hi))
      _ = A*(2*X)^f.natDegree := by rw [Finset.sum_mul]
  rw [mul_pow] at hh
  rw [Real.rpow_natCast]
  have hc : A*2^f.natDegree ≤ C := by dsimp [C]; linarith
  exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (pow_nonneg hXp _))

theorem rational_irreducible_squarefree_complex (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (f.map (Int.castRingHom ℂ)) := by
  have h := hf.separable.map (f := Rat.castHom ℂ)
  have he : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
  rw [Polynomial.map_map,he] at h
  exact h.squarefree

theorem rational_irreducible_eval_ne_zero (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hd : 2 ≤ f.natDegree) (n : ℤ) :
    f.eval n ≠ 0 := by
  intro hz
  have hr : (f.map (Int.castRingHom ℚ)).IsRoot (n:ℚ) := by
    change (f.map (Int.castRingHom ℚ)).eval (n:ℚ) = 0
    rw [Polynomial.eval_intCast_map]
    change (Int.castRingHom ℚ) (f.eval n) = 0
    rw [hz,map_zero]
  have hdvd := Polynomial.dvd_iff_isRoot.mpr hr
  have hu : ¬ IsUnit (Polynomial.X-Polynomial.C (n:ℚ)) := by
    exact Polynomial.not_isUnit_of_natDegree_pos _ (by rw [Polynomial.natDegree_X_sub_C]; decide)
  have ha := (hf.dvd_iff.mp hdvd).resolve_left hu
  have he := Polynomial.natDegree_le_of_dvd ha.dvd (Polynomial.X_sub_C_ne_zero (n:ℚ))
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_X_sub_C] at he
  omega

theorem large_prime_power_upper (f : Polynomial ℤ)
    (hf : Irreducible (f.map (Int.castRingHom ℚ))) (hd : 2 ≤ f.natDegree)
    (D X : ℝ) (n : ℤ) (p k : ℕ)
    (hb : |((f.eval n:ℤ):ℝ)| ≤ D*X^(f.natDegree:ℝ))
    (hdiv : (p:ℤ)^k ∣ f.eval n) : (p:ℝ)^k ≤ D*X^(f.natDegree:ℝ) := by
  have hh := Int.natAbs_le_of_dvd_ne_zero hdiv (rational_irreducible_eval_ne_zero f hf hd n)
  have hh' : (p:ℝ)^k ≤ |((f.eval n:ℤ):ℝ)| := by
    have hn : (p:ℝ)^k ≤ ((f.eval n).natAbs:ℝ) := by exact_mod_cast hh
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hn
  exact hh'.trans hb

end CubicSquarefree

-- Classical cubic density: C. Hooley, On the power free values of polynomials,
-- Mathematika 14 (1967), 21–26.

namespace CubicSquarefree

open NumberField
open scoped BigOperators

theorem finite_card_le_mul_of_fibers {ι κ : Type*} [Finite ι] [Finite κ]
    (q : ι → κ) (m : ℕ) (h : ∀ k : κ, Nat.card {x // q x = k} ≤ m) :
    Nat.card ι ≤ Nat.card κ * m := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let (k : κ) : Fintype {x // q x = k} := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card] at h ⊢
  calc
    Fintype.card ι = ∑ k : κ, Fintype.card {x // q x = k} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv q).symm
    _ ≤ ∑ _ : κ, m := Finset.sum_le_sum fun k _ => h k
    _ = _ := by simp

abbrev IntBox (d m : ℕ) := Fin d → Set.Icc (-(m : ℤ)) (m : ℤ)

theorem intBox_card (d m : ℕ) : Nat.card (IntBox d m) = (2 * m + 1) ^ d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  congr 1
  apply (Nat.cast_inj (R := ℤ)).mp
  push_cast
  convert Int.card_fintype_Icc_of_le (a := -(m : ℤ)) (b := (m : ℤ)) (by omega) using 1 <;> ring

theorem cast_int_le_floor_of_abs {z : ℤ} {R : ℝ} (hR : 0 ≤ R)
    (h : |(z : ℝ)| ≤ R) : z ∈ Set.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by
  have hz : ((z.natAbs : ℕ) : ℝ) ≤ R := by simpa using h
  have hz' := (Nat.le_floor_iff hR).mpr hz
  constructor <;> omega

theorem IntegralEmbeddingChart.coord_injective {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) : Function.Injective T.coord := by
  intro x y h
  apply T.B.repr.injective
  ext j
  exact congrFun h j

theorem IntegralEmbeddingChart.rat_coord {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (x : 𝓞 K) (i : Fin d) :
    T.V.repr (x : K) i = (T.coord x i : ℚ) := by
  have he : (x : K) = ∑ j, (T.coord x j : ℚ) • T.V j := by
    have h := congrArg (algebraMap (𝓞 K) K) (T.B.sum_repr x).symm
    simpa only [map_sum, map_zsmul, T.compatible, IntegralEmbeddingChart.coord,
      Int.cast_smul_eq_zsmul] using h
  nth_rw 1 [he]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, smul_eq_mul]

theorem IntegralEmbeddingChart.eq_add_rat_smul_of_wedge_eq
    {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) {u a b : 𝓞 K} {j : Fin d}
    (hj : T.coord u j ≠ 0)
    (h : ∀ i, T.coord a i * T.coord u j - T.coord u i * T.coord a j =
      T.coord b i * T.coord u j - T.coord u i * T.coord b j) :
    (a : K) = (b : K) + (((T.coord a j : ℚ) - T.coord b j) / T.coord u j) • (u : K) := by
  apply T.V.repr.injective
  ext i
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, T.rat_coord]
  have hi : (T.coord a i : ℚ) * T.coord u j - (T.coord u i : ℚ) * T.coord a j =
      (T.coord b i : ℚ) * T.coord u j - (T.coord u i : ℚ) * T.coord b j := by exact_mod_cast h i
  have hj' : (T.coord u j : ℚ) ≠ 0 := by exact_mod_cast hj
  field_simp
  linear_combination hi

theorem quadratic_linear_form {K : Type*} [Field K] [Algebra ℚ K]
    (L : K →ₗ[ℚ] ℚ) (β a u : K) (t : ℚ) :
    L (β * (a + t • u)^2) = L (β * a^2) +
      t * (2 * L (β * a * u)) + t^2 * L (β * u^2) := by
  have h : β * (a + t • u)^2 =
      β * a^2 + (t * 2) • (β * a * u) + (t * t) • (β * u^2) := by
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  simp only [h, map_add, map_smul, smul_eq_mul]
  ring

theorem quadratic_parameter_inj {K : Type*} [Field K] [Algebra ℚ K]
    (L : K →ₗ[ℚ] ℚ) (β a u : K) (hu : L (β * u^2) ≠ 0)
    {s t : ℚ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hs' : L (β * (a + s • u)^2) = L (β * a^2))
    (ht' : L (β * (a + t • u)^2) = L (β * a^2)) : s = t := by
  rw [quadratic_linear_form] at hs' ht'
  have cancel (r : ℚ) (hr : r ≠ 0)
      (he : L (β * a^2) + r * (2 * L (β * a * u)) + r^2 * L (β * u^2) =
        L (β * a^2)) : 2 * L (β * a * u) + r * L (β * u^2) = 0 := by
    apply (mul_eq_zero.mp (show r * _ = 0 by linear_combination he)).resolve_left hr
  apply (sub_eq_zero.mp ((mul_eq_zero.mp (show (s - t) * L (β * u^2) = 0 by
    linear_combination cancel s hs hs' - cancel t ht ht')).resolve_right hu))

-- Each wedge fiber lies on a rational line. The constant nonzero linear form
-- of the squared factor permits at most two points on that line.
theorem card_le_of_wedge {K ι : Type*} [Field K] [NumberField K] [Finite ι] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (a : ι → 𝓞 K) (ha : Function.Injective a)
    (ha0 : ∀ x, a x ≠ 0) (β : K) (L : K →ₗ[ℚ] ℚ) (c : ℚ) (hc : c ≠ 0)
    (hL : ∀ x, L (β * (a x : K)^2) = c)
    (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ x y i j, |(T.coord (a x) i : ℝ) * T.coord (a y) j -
      (T.coord (a y) i : ℝ) * T.coord (a x) j| ≤ W) :
    Nat.card ι ≤ (2 * ⌊W⌋₊ + 1) ^ d * 2 := by
  classical
  by_cases hι : Nonempty ι
  · let u := a (Classical.choice hι)
    have hu : u ≠ 0 := ha0 _
    have hj : ∃ j, T.coord u j ≠ 0 := by
      by_contra! H
      apply hu
      apply T.coord_injective
      ext j
      simpa [IntegralEmbeddingChart.coord] using H j
    obtain ⟨j, hj⟩ := hj
    let q (x : ι) : IntBox d ⌊W⌋₊ := fun i => ⟨
      T.coord (a x) i * T.coord u j - T.coord u i * T.coord (a x) j,
      cast_int_le_floor_of_abs hW (by push_cast; exact hw _ _ _ _)⟩
    rw [← intBox_card]
    apply finite_card_le_mul_of_fibers q
    intro v
    by_cases h : Nonempty {x // q x = v}
    · let base := Classical.choice h
      let t (x : {x // q x = v}) : ℚ :=
        ((T.coord (a x.val) j : ℚ) - T.coord (a base.val) j) / T.coord u j
      have ht (x : {x // q x = v}) : (a x.val : K) = (a base.val : K) + t x • (u : K) := by
        apply T.eq_add_rat_smul_of_wedge_eq hj
        intro i
        exact congrArg (fun z : IntBox d ⌊W⌋₊ => (z i : ℤ)) (x.property.trans base.property.symm)
      have same (x y : {x // q x = v}) (he : t x = t y) : x = y := by
        apply Subtype.ext
        apply ha
        apply RingOfIntegers.ext
        rw [ht x, ht y, he]
      let e (x : {x // q x = v}) : Bool := decide (t x = 0)
      calc
        Nat.card {x // q x = v} ≤ Nat.card Bool := by
          refine Nat.card_le_card_of_injective e ?_
          intro x y he
          apply same
          by_cases hx : t x = 0
          · have hy : t y = 0 := by simpa [e, hx] using he.symm
            exact hx.trans hy.symm
          · have hy : t y ≠ 0 := by simpa [e, hx] using he.symm
            refine quadratic_parameter_inj L β (a base.val : K) (u : K) ((hL _).trans_ne hc)
              hx hy ?_ ?_
            · rw [← ht x, hL, hL]
            · rw [← ht y, hL, hL]
        _ = 2 := by simp [Nat.card_eq_fintype_card]
    · have : IsEmpty {x // q x = v} := not_nonempty_iff.mp h
      simp
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

end CubicSquarefree

namespace CubicSquarefree

open NumberField
open scoped BigOperators

theorem IntegralEmbeddingChart.inverse_norm_bound
    {K : Type*} [Field K] [NumberField K] {d : ℕ} (T : IntegralEmbeddingChart K d) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (b : Fin d → ℂ) (R : ℝ), 0 ≤ R →
      (∀ i, ‖b i‖ ≤ R) → ∀ j, ‖(T.A⁻¹).mulVec b j‖ ≤ E * R := by
  let E : ℝ := 1 + ∑ j, ∑ i, ‖T.A⁻¹ j i‖
  have hE : 1 ≤ E := by
    dsimp [E]
    have hs : 0 ≤ ∑ j, ∑ i, ‖T.A⁻¹ j i‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨E, hE, fun b R hR hb j => ?_⟩
  have hj : ∑ i, ‖T.A⁻¹ j i‖ ≤ E := by
    have h := Finset.single_le_sum (f := fun j => ∑ i, ‖T.A⁻¹ j i‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp [E]
    linarith
  calc
    _ ≤ ∑ i, ‖T.A⁻¹ j i‖ * ‖b i‖ := norm_sum_le_of_le _ fun i _ => (norm_mul _ _).le
    _ ≤ ∑ i, ‖T.A⁻¹ j i‖ * R := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
    _ = (∑ i, ‖T.A⁻¹ j i‖) * R := (Finset.sum_mul ..).symm
    _ ≤ E * R := mul_le_mul_of_nonneg_right hj hR

theorem IntegralEmbeddingChart.inverse_normalized_sub
    {K : Type*} [Field K] [NumberField K] {d : ℕ} (T : IntegralEmbeddingChart K d)
    (a b : 𝓞 K) (u v : ℝ) (j : Fin d) :
    (T.A⁻¹).mulVec (fun i => T.σ i (a : K) / (u : ℂ) - T.σ i (b : K) / (v : ℂ)) j =
    (T.coord a j : ℂ) / (u : ℂ) - (T.coord b j : ℂ) / (v : ℂ) := by
  rw [← congrFun (T.inverse_coordinates a) j, ← congrFun (T.inverse_coordinates b) j]
  simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← mul_div_assoc]

theorem complex_square_branch {u v : ℂ} (hv : v ≠ 0) {B : ℝ}
    (h : ‖u^2 - v^2‖ ≤ B * ‖v‖) :
    ∃ s : Bool, ‖u - (if s then v else -v)‖ ≤ B := by
  have hmul : ‖u - v‖ * ‖u + v‖ ≤ B * ‖v‖ := by
    rw [← norm_mul, mul_comm, ← sq_sub_sq]
    exact h
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hh : ‖v‖ ≤ ‖u + v‖
  · refine ⟨true, ?_⟩
    simp only [if_true]
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans hmul) hvpos
  · have hv' : ‖v‖ ≤ ‖u - v‖ := by
      have he : (u + v) - (u - v) = (2 : ℂ) * v := by ring
      have htri := norm_sub_le (u + v) (u - v)
      rw [he, norm_mul, Complex.norm_ofNat] at htri
      linarith
    refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, if_false, sub_neg_eq_add]
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hv' (norm_nonneg _)).trans (by rwa [mul_comm ‖u + v‖])) hvpos

theorem norm_sub_div_bound {θ : ℂ} {R X t : ℝ} (hθ : ‖θ‖ ≤ R)
    (hX : 0 < X) (ht : X ≤ t) :
    ‖(1 - θ / (t : ℂ)) - 1‖ ≤ R / X := by
  rw [sub_sub_cancel_left, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (hX.le.trans ht)]
  exact (div_le_div_of_nonneg_right hθ (hX.le.trans ht)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg θ).trans hθ) hX ht)

theorem relative_square_branch {c θ u v : ℂ} {R X n m A : ℝ}
    (hθ : ‖θ‖ ≤ R) (hX : 0 < X) (hXR : 2 * R ≤ X)
    (hn : X ≤ n) (hm : X ≤ m) (hv : v ≠ 0) (hA : ‖v‖ ≤ A)
    (hu : u^2 * c = 1 - θ / (n : ℂ)) (hv' : v^2 * c = 1 - θ / (m : ℂ)) :
    ∃ s : Bool, ‖u - (if s then v else -v)‖ ≤ 4 * R * A / X := by
  let q := 1 - θ / (n : ℂ)
  let r := 1 - θ / (m : ℂ)
  have hq : ‖q - 1‖ ≤ R / X := norm_sub_div_bound hθ hX hn
  have hr : ‖r - 1‖ ≤ R / X := norm_sub_div_bound hθ hX hm
  have hr' : (1 : ℝ) / 2 ≤ ‖r‖ := by
    have h := norm_sub_le r (r - 1)
    rw [sub_sub_cancel, norm_one] at h
    have hd : R / X ≤ 1 / 2 := (div_le_iff₀ hX).mpr (by linarith)
    linarith
  have hdiff : ‖q - r‖ ≤ 2 * R / X := by
    have h := norm_sub_le (q - 1) (r - 1)
    rw [sub_sub_sub_cancel_right] at h
    simpa only [← add_div, two_mul] using h.trans (add_le_add hq hr)
  have he : (u^2 - v^2) * r = v^2 * (q - r) := by
    change (u^2 - v^2) * (1 - θ / (m : ℂ)) =
      v^2 * ((1 - θ / (n : ℂ)) - (1 - θ / (m : ℂ)))
    rw [← hu, ← hv']
    ring
  have he' : ‖u^2 - v^2‖ * ‖r‖ = ‖v‖^2 * ‖q - r‖ := by
    simpa only [norm_mul, norm_pow] using congrArg norm he
  have hb : ‖u^2 - v^2‖ ≤ (4 * R * A / X) * ‖v‖ := by
    have hR : 0 ≤ R := (norm_nonneg θ).trans hθ
    have h1 := mul_le_mul_of_nonneg_left hr' (norm_nonneg (u^2 - v^2))
    have h2 := mul_le_mul_of_nonneg_left hdiff (sq_nonneg ‖v‖)
    have h3 := mul_le_mul_of_nonneg_left hA (show 0 ≤ (2 * R / X) * ‖v‖ by positivity)
    rw [show (4 * R * A / X) * ‖v‖ = 2 * ((2 * R / X) * ‖v‖ * A) by ring]
    rw [show ‖v‖^2 * (2 * R / X) = (2 * R / X) * ‖v‖ * ‖v‖ by ring] at h2
    linarith only [h1, he', h2, h3]
  exact complex_square_branch hv hb

theorem normalized_factor_square {a b θ : ℂ} {μ : ℕ} {n : ℤ}
    (hμ : 0 < μ) (hn : 0 < n) (h : a^2 * b = (μ : ℂ) * ((n : ℂ) - θ)) :
    (a / (Real.sqrt (n : ℝ) : ℂ))^2 * (b / (μ : ℂ)) = 1 - θ / (n : ℂ) := by
  have hs : (Real.sqrt (n : ℝ) : ℂ)^2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast hn.le : 0 ≤ (n : ℝ))
  rw [div_pow, hs, div_mul_div_comm, h]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp

theorem wedge_of_scaled_coordinates {X V B rx ry a b c d : ℝ}
    (hX : 0 < X) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hx : 0 < rx) (hy : 0 < ry) (hxy : rx * ry ≤ 2 * X)
    (hb : |b / ry| ≤ V) (hd : |d / ry| ≤ V)
    (h₁ : |a / rx - b / ry| ≤ B / X) (h₂ : |c / rx - d / ry| ≤ B / X) :
    |a * d - b * c| ≤ 4 * V * B := by
  have he : a * d - b * c =
      rx * ry * ((a / rx - b / ry) * (d / ry) - (b / ry) * (c / rx - d / ry)) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ rx * ry)]
  calc
    _ ≤ rx * ry * (|a / rx - b / ry| * |d / ry| + |b / ry| * |c / rx - d / ry|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.norm_eq_abs, abs_mul] using (norm_sub_le ((a / rx - b / ry) * (d / ry))
        ((b / ry) * (c / rx - d / ry)))
    _ ≤ (2 * X) * (B / X * V + V * (B / X)) := by
      apply mul_le_mul hxy _ (by positivity) (by positivity)
      exact add_le_add (mul_le_mul h₁ hd (abs_nonneg _) (by positivity))
        (mul_le_mul hb h₂ (abs_nonneg _) hV)
    _ = _ := by field_simp; ring

-- For a fixed companion factor, the other factor has uniformly bounded
-- multiplicity, once the conjugates have size O(√X).
theorem bounded_square_fiber {K : Type} [Field K] [NumberField K] {d : ℕ}
    (T : IntegralEmbeddingChart K d) (θ : K) (L : K →ₗ[ℚ] ℚ)
    (hL1 : L 1 = 0) (hLθ : L θ ≠ 0) (μ : ℕ) (hμ : 0 < μ)
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ (M : ℕ) (cut : ℝ), 1 ≤ cut ∧ ∀ (X : ℝ), cut ≤ X →
      ∀ {ι : Type} [Finite ι] (n : ι → ℤ), Function.Injective n →
        (∀ x, X ≤ (n x : ℝ) ∧ (n x : ℝ) ≤ 2 * X) →
        ∀ (a : ι → 𝓞 K) (b : 𝓞 K),
          (∀ x, a x ≠ 0) →
          (∀ x, (a x : K)^2 * (b : K) = (μ : K) * ((n x : K) - θ)) →
          (∀ x i, ‖T.σ i (a x : K)‖ ≤ A * Real.sqrt X) →
          Nat.card ι ≤ M := by
  classical
  obtain ⟨E, hE, hEbound⟩ := T.inverse_norm_bound
  obtain ⟨F, hF, hFbound⟩ := T.coordinates_bound
  let R := 1 + ∑ i, ‖T.σ i θ‖
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (T.σ i θ))]
  have hθ (i : Fin d) : ‖T.σ i θ‖ ≤ R := by
    have h := Finset.single_le_sum (f := fun i => ‖T.σ i θ‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [R]; linarith
  let W := 4 * (F * A) * (E * (8 * R * A))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨2^d * ((2 * ⌊W⌋₊ + 1)^d * 2), 2 * R, by linarith, ?_⟩
  intro X hXR ι _ n hn hrange a b ha hb hbound
  have hX : 0 < X := by linarith
  by_cases hι : Nonempty ι
  · let x₀ := Classical.choice hι
    let r (x : ι) := Real.sqrt (n x : ℝ)
    have hr (x : ι) : 0 < r x := Real.sqrt_pos.2 (hX.trans_le (hrange x).1)
    have hrl (x : ι) : Real.sqrt X ≤ r x := Real.sqrt_le_sqrt (hrange x).1
    have hru (x : ι) : r x ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt (hrange x).2
    let u (x : ι) (i : Fin d) := T.σ i (a x : K) / (r x : ℂ)
    have hp (x : ι) (i : Fin d) : u x i ≠ 0 :=
      div_ne_zero ((map_ne_zero (T.σ i)).mpr (by exact_mod_cast ha x))
        (by exact_mod_cast (hr x).ne')
    have hnorm (x : ι) (i : Fin d) : ‖u x i‖ ≤ A := by
      change ‖T.σ i (a x : K) / (r x : ℂ)‖ ≤ A
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr x).le]
      exact (div_le_iff₀ (hr x)).mpr ((hbound x i).trans
        (mul_le_mul_of_nonneg_left (hrl x) (by positivity)))
    have hsq (x : ι) (i : Fin d) :
        (u x i)^2 * (T.σ i (b : K) / (μ : ℂ)) = 1 - T.σ i θ / ((n x : ℝ) : ℂ) := by
      rw [Complex.ofReal_intCast]
      apply normalized_factor_square hμ (by exact_mod_cast hX.trans_le (hrange x).1)
      simpa only [map_mul, map_pow, map_natCast, map_intCast, map_sub] using
        congrArg (T.σ i) (hb x)
    have hsign (x : ι) (i : Fin d) :
        ∃ s : Bool, ‖u x i - (if s then u x₀ i else -u x₀ i)‖ ≤ 4 * R * A / X :=
      relative_square_branch (hθ i) hX hXR (hrange x).1 (hrange x₀).1
        (hp x₀ i) (hnorm x₀ i) (hsq x i) (hsq x₀ i)
    choose sign hsign using hsign
    have hclose (x y : ι) (h : sign x = sign y) (i : Fin d) :
        ‖u x i - u y i‖ ≤ 8 * R * A / X := by
      let v := if sign y i then u x₀ i else -u x₀ i
      have h1 : ‖u x i - v‖ ≤ 4 * R * A / X := by simpa only [v, h] using hsign x i
      have h2 := hsign y i
      have hh := norm_sub_le (u x i - v) (u y i - v)
      rw [sub_sub_sub_cancel_right] at hh
      change ‖u y i - v‖ ≤ 4 * R * A / X at h2
      calc
        _ ≤ _ := hh.trans (add_le_add h1 h2)
        _ = _ := by ring
    have hcoord (x : ι) (j : Fin d) : |(T.coord (a x) j : ℝ) / r x| ≤ F * A := by
      rw [abs_div, abs_of_pos (hr x)]
      have h := hFbound (a x) (A * Real.sqrt X) (by positivity) (hbound x) j
      apply (div_le_iff₀ (hr x)).mpr
      exact h.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hrl x) (by positivity))
    have hcoordclose (x y : ι) (h : sign x = sign y) (j : Fin d) :
        |(T.coord (a x) j : ℝ) / r x - (T.coord (a y) j : ℝ) / r y| ≤
          (E * (8 * R * A)) / X := by
      have he := hEbound (fun i => u x i - u y i) (8 * R * A / X)
        (by positivity) (hclose x y h) j
      change ‖(T.A⁻¹).mulVec (fun i => _ / (r x : ℂ) - _ / (r y : ℂ)) j‖ ≤ _ at he
      rw [T.inverse_normalized_sub, ← mul_div_assoc] at he
      simpa only [← Complex.ofReal_intCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using he
    have hw (x y : ι) (h : sign x = sign y) (i j : Fin d) :
        |(T.coord (a x) i : ℝ) * T.coord (a y) j -
          (T.coord (a y) i : ℝ) * T.coord (a x) j| ≤ W := by
      have hrprod : r x * r y ≤ 2 * X := by
        have hh := mul_le_mul (hru x) (hru y) (hr y).le (Real.sqrt_nonneg _)
        simpa only [← pow_two, Real.sq_sqrt (show 0 ≤ 2 * X by positivity)] using hh
      exact wedge_of_scaled_coordinates hX (by positivity) (by positivity)
        (hr x) (hr y) hrprod (hcoord y i) (hcoord y j)
        (hcoordclose x y h i) (hcoordclose x y h j)
    have hai : Function.Injective a := by
      intro x y h
      apply hn
      have hh := hb x
      rw [h] at hh
      have hι := mul_left_cancel₀ (show (μ : K) ≠ 0 by exact_mod_cast hμ.ne')
        (hh.symm.trans (hb y))
      exact_mod_cast sub_left_inj.mp hι
    let c := -(μ : ℚ) * L θ
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hμ.ne')) hLθ
    have hconst (x : ι) : L ((b : K) * (a x : K)^2) = c := by
      rw [mul_comm, hb]
      have he : (μ : K) * ((n x : K) - θ) =
          (μ : ℚ) • ((n x : ℚ) • (1 : K) - θ) := by simp [Algebra.smul_def]
      simp only [he, map_smul, map_sub, hL1, smul_eq_mul, mul_zero, zero_sub, c]
      ring
    have hsg : Nat.card (Fin d → Bool) = 2 ^ d := by
      simp [Nat.card_eq_fintype_card]
    rw [← hsg]
    apply finite_card_le_mul_of_fibers sign
    intro s
    exact card_le_of_wedge T (fun x : {x // sign x = s} => a x.val)
      (hai.comp Subtype.val_injective) (fun x => ha x.val) (b : K) L c hc
      (fun x => hconst x.val) W hW
      (fun x y i j => hw x.val y.val (x.property.trans y.property.symm) i j)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp

end CubicSquarefree

namespace CubicSquarefree

open Filter Polynomial NumberField
open scoped Topology BigOperators

theorem separating_form (f : ℤ[X]) (M : ArithmeticModel f) (hd : 2 ≤ f.natDegree) :
    ∃ L : M.Carrier →ₗ[ℚ] ℚ, L (1 : M.Carrier) = 0 ∧ L M.root ≠ 0 := by
  let pb := M.powerBasis
  have hdim : 2 ≤ pb.dim := by
    rw [← pb.finrank, M.degree_eq]
    exact hd
  let i : Fin pb.dim := ⟨0, by omega⟩
  let j : Fin pb.dim := ⟨1, by omega⟩
  let L := pb.basis.coord j
  have hi : pb.basis i = 1 := by simp [PowerBasis.basis_eq_pow, i]
  have hj : pb.basis j = (f.leadingCoeff : M.Carrier) * M.root := by
    rw [PowerBasis.basis_eq_pow, show j.val = 1 from rfl, pow_one]
    exact M.powerBasis_gen.trans M.integralRoot_eq
  have hij : i ≠ j := by
    intro h
    have he : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  refine ⟨L, ?_, ?_⟩
  · change pb.basis.repr (1 : M.Carrier) j = 0
    rw [← hi, Module.Basis.repr_self_apply, if_neg hij]
  · intro he
    have hL : L (pb.basis j) = 1 := by
      change pb.basis.repr (pb.basis j) j = 1
      rw [Module.Basis.repr_self_apply, if_pos rfl]
    have hz : L (pb.basis j) = 0 := by
      rw [hj, show (f.leadingCoeff : M.Carrier) * M.root =
          (f.leadingCoeff : ℚ) • M.root by simp [Algebra.smul_def], map_smul, he, smul_zero]
    exact zero_ne_one (hz.symm.trans hL)

theorem cubic_prime_root_bound {X F p : ℝ} (hX : 0 ≤ X) (hF : 1 ≤ F) (hp : 0 ≤ p)
    (h : p^2 ≤ F * X^3) : p ^ (1/3 : ℝ) ≤ F * Real.sqrt X := by
  have hh := Real.rpow_le_rpow (sq_nonneg p) h (show (0 : ℝ) ≤ 1/6 by norm_num)
  rw [← Real.rpow_natCast_mul hp 2, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hX 3] at hh
  norm_num at hh
  rw [Real.sqrt_eq_rpow]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hF (show (1/6 : ℝ) ≤ 1 by norm_num)) (by positivity))

theorem cubic_companion_bound {X D p : ℝ} (hX : 0 < X) (hD : 0 < D)
    (h : D * X ≤ p) : X / p ^ (2/3 : ℝ) ≤ (X / D^2) ^ (1/3 : ℝ) := by
  have hDX : 0 < D * X := by positivity
  have hh := Real.rpow_le_rpow hDX.le h (show (0 : ℝ) ≤ 2/3 by norm_num)
  refine (div_le_div_of_nonneg_left hX.le (Real.rpow_pos_of_pos hDX _) hh).trans_eq ?_
  have he : X ^ (1/3 : ℝ) * X ^ (2/3 : ℝ) = X := by
    rw [← Real.rpow_add hX, show (1/3 + 2/3 : ℝ) = 1 by norm_num, Real.rpow_one]
  calc
    X / (D * X) ^ (2/3 : ℝ) =
        (X ^ (1/3 : ℝ) * X ^ (2/3 : ℝ)) /
          (D ^ (2/3 : ℝ) * X ^ (2/3 : ℝ)) := by
        rw [he, Real.mul_rpow hD.le hX.le]
    _ = (X / D^2) ^ (1/3 : ℝ) := by
      rw [Real.div_rpow hX.le (by positivity), ← Real.rpow_natCast_mul hD.le 2]
      norm_num
      field_simp

noncomputable def farBad (f : ℤ[X]) (D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc N (2 * N)).filter (fun n =>
    ∃ p : ℕ, p.Prime ∧ D * N < p ∧ (p : ℤ)^2 ∣ f.eval (n : ℤ))

noncomputable def nearBad (f : ℤ[X]) (D N : ℕ) : Finset ℕ := by
  classical
  exact ((primesUpTo (D * N)).filter (fun p => N < p.val)).biUnion (fun p =>
    (Finset.Ioc N (2 * N)).filter (fun n : ℕ => (p.val : ℤ)^2 ∣ f.eval (n : ℤ)))

theorem dyadic_le_near_add_far (f : ℤ[X]) (D N : ℕ) :
    dyadicTailCount f 2 N ≤ (nearBad f D N).card + (farBad f D N).card := by
  classical
  refine (Finset.card_le_card (t := nearBad f D N ∪ farBad f D N) ?_).trans
    (Finset.card_union_le _ _)
  intro n hn
  obtain ⟨hn, p, hp, hNp, hdiv⟩ := Finset.mem_filter.mp hn
  by_cases hd : D * N < p
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, p, hp, hd, hdiv⟩)
  · apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr
      ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr (le_of_not_gt hd), hNp⟩,
        Finset.mem_filter.mpr ⟨hn, hdiv⟩⟩

theorem nearBad_bound (f : ℤ[X]) (hd : f.natDegree = 3)
    {Y : ℕ} (hbad : ∀ p : Nat.Primes, (p.val : ℤ) ∣ f.resultant f.derivative → p.val ≤ Y)
    (D N : ℕ) (hY : Y ≤ N) : (nearBad f D N).card ≤ 3 * Nat.primeCounting (D * N) := by
  classical
  let s := (primesUpTo (D * N)).filter (fun p => N < p.val)
  let F := fun p : Nat.Primes => (Finset.Ioc N (2 * N)).filter (fun n : ℕ =>
    (p.val : ℤ)^2 ∣ f.eval (n : ℤ))
  have hF (p : Nat.Primes) (hp : p ∈ s) : (F p).card ≤ 3 := by
    have hNp := (Finset.mem_filter.mp hp).2
    have hNp2 : 2 * N < p.val ^ 2 := by
      have hh := Nat.pow_le_pow_left (show N + 1 ≤ p.val by omega) 2
      nlinarith
    have sub : F p ⊆ (Finset.range (p.val^2)).filter (fun n : ℕ =>
        ((p.val^2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)) := by
      intro n hn
      obtain ⟨hin, hdiv⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_Ioc.mp hin).2.trans_lt hNp2), ?_⟩
      simpa only [Nat.cast_pow] using hdiv
    have hgood : ¬ (p.val : ℤ) ∣ f.resultant f.derivative :=
      fun h => (not_le_of_gt hNp) ((hbad p h).trans hY)
    exact (Finset.card_le_card sub).trans
      ((rho_prime_pow_le_degree f (by omega) p.property (by decide : (2 : ℕ) ≠ 0) hgood).trans_eq hd)
  calc
    (nearBad f D N).card ≤ ∑ p ∈ s, (F p).card := by
      change (s.biUnion F).card ≤ _
      exact Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ s, 3 := Finset.sum_le_sum hF
    _ = 3 * s.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans_eq (card_primesUpTo _))

-- Fixed D: above DN, the companion has O(N / D²) possible integer coordinate vectors.
theorem farBad_bound (f : ℤ[X]) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : f.natDegree = 3) (hc : 0 < f.leadingCoeff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, 1 ≤ D → ∀ᶠ N : ℕ in atTop,
      ((farBad f D N).card : ℝ) ≤ C * ((N : ℝ) / (D : ℝ)^2) := by
  classical
  obtain ⟨M, μ, S₀, C, cut, hμ, hC, hcut, hS₀, hfactor⟩ :=
    balanced_arithmetic f hf (by omega) hc 2 (by decide)
  let T := integralEmbeddingChart M.Carrier 3 (M.degree_eq.trans hd)
  obtain ⟨L, hL1, hLθ⟩ := separating_form f M (by omega)
  obtain ⟨F, hF, hFeval⟩ := polynomial_dyadic_eval_bound f
  obtain ⟨E, hE, hEco⟩ := T.coordinates_bound
  let A : ℝ := C * F
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hC (by linarith)
  obtain ⟨U, cut', hcut', hsmall⟩ := bounded_square_fiber T M.root L hL1 hLθ μ hμ A hA
  let B : ℝ := E * ((μ : ℝ) * (3 * C^2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(U : ℝ) * (2 * B + 1)^3, by positivity, fun D hD => ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (max cut cut')), eventually_ge_atTop (D^2)]
    with N hN hDN
  have hNcut : cut ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNcut' : cut' ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ (N : ℝ) := hcut'.trans hNcut'
  have hNp : 0 < (N : ℝ) := by linarith
  have hDp : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  let S := farBad f D N
  let n (x : S) : ℤ := (x.val : ℤ)
  have hinj : Function.Injective n := by
    intro x y h
    exact Subtype.ext (Int.natCast_inj.mp h)
  have hS (x : S) : x.val ∈ Finset.Ioc N (2 * N) ∧
      ∃ p : ℕ, p.Prime ∧ D * N < p ∧ (p : ℤ)^2 ∣ f.eval (n x) :=
    Finset.mem_filter.mp x.property
  choose p hprime hpD hdiv using (fun x => (hS x).2)
  have hr (x : S) : (N : ℝ) < (n x : ℝ) ∧ (n x : ℝ) ≤ 2 * N := by
    have h := Finset.mem_Ioc.mp (hS x).1
    constructor
    · dsimp [n]; exact_mod_cast h.1
    · dsimp [n]; exact_mod_cast h.2
  have hpN (x : S) : (N : ℝ) < (p x : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left N (by omega : 0 < D)).trans_lt (hpD x)
  have hfac (x : S) := (hfactor N hNcut (n x) (p x) (hr x).1 (hr x).2
    (hprime x) (hpN x) (hdiv x)).2
  choose J hJ a ha b hab hnorm harch using hfac
  have hEmbA (x : S) (i : Fin 3) : ‖T.σ i (a x : M.Carrier)‖ ≤ A * Real.sqrt N := by
    have hp2 := large_prime_power_upper f hf (by omega) F N (n x) (p x) 2
      (hFeval N hN1 (n x) (by dsimp [n]; positivity) (hr x).2) (hdiv x)
    rw [hd] at hp2
    simp only [Nat.cast_ofNat, Real.rpow_ofNat] at hp2
    have he := (harch x (InfinitePlace.mk (T.σ i))).1.2
    rw [InfinitePlace.apply, hd, Nat.cast_ofNat, inv_eq_one_div] at he
    exact he.trans (by
      change _ ≤ (C * F) * Real.sqrt N
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cubic_prime_root_bound hNp.le (by linarith)
        (Nat.cast_nonneg _) hp2) (by positivity))
  let Z := ((N : ℝ) / (D : ℝ)^2) ^ (1/3 : ℝ)
  have hZ : 1 ≤ Z := by
    have hn : (D : ℝ)^2 ≤ N := by exact_mod_cast hDN
    have hh := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num)
      ((le_div_iff₀ (sq_pos_of_pos hDp)).mpr (by simpa using hn))
      (show (0 : ℝ) ≤ 1/3 by norm_num)
    simpa only [Real.one_rpow] using hh
  have hbco (x : S) (j : Fin 3) : |(T.coord (b x) j : ℝ)| ≤ B * Z := by
    have he (i : Fin 3) :
        ‖T.σ i (b x : M.Carrier)‖ ≤ (μ : ℝ) * (3 * C^2) * Z := by
      have hh := (harch x (InfinitePlace.mk (T.σ i))).2.2
      simp only [InfinitePlace.apply, map_div₀, map_natCast, Complex.norm_natCast, hd,
        Nat.cast_ofNat, inv_eq_one_div] at hh
      rw [show (1 / (3 : ℝ)) * 2 = 2/3 by norm_num] at hh
      have hDpx : (D : ℝ) * N ≤ (p x : ℝ) := by exact_mod_cast (hpD x).le
      have hq := cubic_companion_bound hNp hDp hDpx
      have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
      have hdiv' := hh.trans (mul_le_mul_of_nonneg_left hq (show 0 ≤ 3 * C^2 by positivity))
      exact (div_le_iff₀ hμ').mp hdiv' |>.trans_eq (by dsimp [Z]; ring)
    simpa only [B, mul_assoc] using hEco (b x) _ (by positivity) he j
  let q (x : S) : IntBox 3 ⌊B * Z⌋₊ := fun j => ⟨T.coord (b x) j,
    cast_int_le_floor_of_abs (by positivity) (hbco x j)⟩
  have hcount : Nat.card S ≤ Nat.card (IntBox 3 ⌊B * Z⌋₊) * U := by
    apply finite_card_le_mul_of_fibers q
    intro y
    by_cases hy : Nonempty {x // q x = y}
    · let x₀ := Classical.choice hy
      have hbe (x : {x // q x = y}) : b x.val = b x₀.val := by
        apply T.coord_injective
        funext j
        exact congrArg (fun v : IntBox 3 ⌊B * Z⌋₊ => (v j : ℤ)) (x.property.trans x₀.property.symm)
      apply hsmall N hNcut' (fun x : {x // q x = y} => n x.val)
        (hinj.comp Subtype.val_injective) (fun x => ⟨(hr x.val).1.le, (hr x.val).2⟩)
        (fun x => a x.val) (b x₀.val) (fun x => ha x.val)
      · intro x
        rw [← hbe x]
        exact hab x.val
      · exact fun x => hEmbA x.val
    · have : IsEmpty {x // q x = y} := not_nonempty_iff.mp hy
      simp
  have hcountR : (S.card : ℝ) ≤ (2 * (⌊B * Z⌋₊ : ℝ) + 1)^3 * (U : ℝ) := by
    rw [intBox_card, Nat.card_eq_fintype_card, Fintype.card_coe] at hcount
    exact_mod_cast hcount
  have hFl : (⌊B * Z⌋₊ : ℝ) ≤ B * Z := Nat.floor_le (by positivity)
  have hbase : 2 * (⌊B * Z⌋₊ : ℝ) + 1 ≤ (2 * B + 1) * Z := by linarith
  have hZcube : Z^3 = (N : ℝ) / (D : ℝ)^2 := by
    dsimp [Z]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  calc
    (S.card : ℝ) ≤ _ := hcountR
    _ ≤ ((2 * B + 1) * Z)^3 * (U : ℝ) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hbase 3) (Nat.cast_nonneg _)
    _ = (U : ℝ) * (2 * B + 1)^3 * ((N : ℝ) / (D : ℝ)^2) := by
      rw [mul_pow, hZcube]
      ring

theorem near_ratio_tendsto (D : ℕ) (hD : 1 ≤ D) :
    Tendsto (fun N : ℕ => (3 : ℝ) * (Nat.primeCounting (D * N) : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  have hm : Tendsto (fun N : ℕ => D * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    exact hN.trans (Nat.le_mul_of_pos_left N (by omega))
  have h := (primeCounting_ratio_tendsto.comp hm).const_mul (3 * (D : ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hNn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Function.comp_apply, Nat.cast_mul]
  field_simp

theorem cubic_dyadic_tail (f : ℤ[X]) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : f.natDegree = 3) (hc : 0 < f.leadingCoeff) :
    Tendsto (fun N : ℕ => (dyadicTailCount f 2 N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  obtain ⟨C, hC, hfar⟩ := farBad_bound f hf hd hc
  obtain ⟨Y, hY⟩ := exists_bad_prime_cutoff f hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (max 1 (C / (ε / 2)))
  have hD1 : 1 ≤ (D : ℝ) := ((le_max_left _ _).trans hD.le)
  have hDnat : 1 ≤ D := by exact_mod_cast hD1
  have hε2 : 0 < ε / 2 := by positivity
  have hCD : C / (D : ℝ)^2 < ε / 2 := by
    have hq := (div_lt_iff₀ hε2).mp ((le_max_right _ _).trans_lt hD)
    have hd2 : (D : ℝ) ≤ (D : ℝ)^2 := by nlinarith
    apply (div_lt_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hD1))).mpr
    exact hq.trans_le ((mul_le_mul_of_nonneg_right hd2 hε2.le).trans_eq (mul_comm _ _))
  have hnear := Metric.tendsto_nhds.mp (near_ratio_tendsto D hDnat) (ε / 2) hε2
  filter_upwards [hnear, hfar D hDnat, eventually_ge_atTop Y, eventually_gt_atTop 0]
    with N hnear hfar hYN hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit := dyadic_le_near_add_far f D N
  have hnearB := nearBad_bound f hd hY D N hYN
  have hcnt : (dyadicTailCount f 2 N : ℝ) ≤ 3 * (Nat.primeCounting (D * N) : ℝ) +
      C * ((N : ℝ) / (D : ℝ)^2) := by
    have he : (dyadicTailCount f 2 N : ℝ) ≤
        3 * (Nat.primeCounting (D * N) : ℝ) + ((farBad f D N).card : ℝ) := by
      exact_mod_cast (hsplit.trans (Nat.add_le_add_right hnearB _))
    exact he.trans (add_le_add_right hfar _)
  have hdiv := div_le_div_of_nonneg_right hcnt hn.le
  rw [add_div, show (C * ((N : ℝ) / (D : ℝ)^2)) / (N : ℝ) = C / (D : ℝ)^2 by
    field_simp] at hdiv
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (dyadicTailCount f 2 N : ℝ) / N)]
  simp only [Real.dist_eq, sub_zero] at hnear
  linarith [(le_abs_self _).trans_lt hnear]

theorem local_of_no_fixed_square (f : ℤ[X])
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ)^2 ∣ f.eval n) :
    LocallyAdmissible f 2 := by
  intro p hp
  obtain ⟨n, hn⟩ := h p hp
  let q := p^2
  have hq : 0 < (q : ℤ) := by dsimp [q]; exact_mod_cast pow_pos hp.pos 2
  let a := (n % (q : ℤ)).toNat
  have ha : (a : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have haq : a < q := by exact_mod_cast (show (a : ℤ) < q by rw [ha]; exact Int.emod_lt_of_pos _ hq)
  have hdiv : (q : ℤ) ∣ n - (a : ℤ) := by
    rw [ha, Int.emod_def]
    refine ⟨n / (q : ℤ), ?_⟩
    ring
  have hnd : ¬ (q : ℤ) ∣ f.eval (a : ℤ) := by
    intro he
    have hh := dvd_add (hdiv.trans (Polynomial.sub_dvd_eval_sub n (a : ℤ) f)) he
    apply hn
    simpa only [sub_add_cancel, q, Nat.cast_pow] using hh
  change ((Finset.range q).filter (fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ))).card < q
  apply LT.lt.trans_eq _ (Finset.card_range q)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
  have hm := Finset.mem_range.mpr haq
  rw [← he] at hm
  exact hnd (Finset.mem_filter.mp hm).2

theorem cubic_input_density (f : ℤ[X]) (hd : f.natDegree = 3) (hc : 0 < f.leadingCoeff)
    (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hloc : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ)^2 ∣ f.eval n) :
    Tendsto (fun N : ℕ => (natCount f 2 N : ℝ) / N) atTop (nhds (densityConstant f 2)) :=
  nat_density_from_large_prime_tail f hf (by omega) (by decide) (local_of_no_fixed_square f hloc)
    (global_tail_of_dyadic_tail f 2 (cubic_dyadic_tail f hf hd hc))

end CubicSquarefree

namespace CubicSquarefree

open Polynomial Filter Set OMA.S_mo_220330
open scoped Topology

private theorem cubic_tails (f : ℤ[X]) (hd : f.natDegree = 3) (hc : 0 < f.leadingCoeff) :
    ∃ M : ℕ, (∀ x : ℤ, (M : ℤ) ≤ x → 0 ≤ f.eval x) ∧
      (∀ x : ℤ, x ≤ -(M : ℤ) → f.eval x < 0) ∧
      StrictMonoOn f.eval (Ici (M : ℤ)) ∧
      Tendsto (fun n : ℕ => ((f.eval (n : ℤ) : ℤ) : ℝ)) atTop atTop := by
  let F := f.map (Int.castRingHom ℝ)
  have hcast (x : ℤ) : F.eval (x : ℝ) = ((f.eval x : ℤ) : ℝ) := by
    exact (eval_map (Int.castRingHom ℝ) (x : ℝ)).trans (eval₂_at_apply _ x)
  have hdF : F.natDegree = 3 := (natDegree_map_eq_of_injective Int.cast_injective _).trans hd
  have hlF : 0 < F.leadingCoeff := by
    change 0 < (f.map (Int.castRingHom ℝ)).leadingCoeff
    rw [leadingCoeff_map_of_injective Int.cast_injective]
    change 0 < (f.leadingCoeff : ℝ)
    exact_mod_cast hc
  have hF : Tendsto F.eval atTop atTop :=
    F.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [← natDegree_pos_iff_degree_pos, hdF]; decide) hlF.le
  have hder : Tendsto F.derivative.eval atTop atTop :=
    F.derivative.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [degree_derivative (by omega), hdF]; decide)
      (by rw [leadingCoeff_derivative, hdF]; positivity)
  have hneg : Tendsto (F.comp (-X)).eval atTop atBot :=
    (F.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
      (by rw [degree_comp_neg_X, ← natDegree_pos_iff_degree_pos, hdF]; decide)
      (by rw [comp_neg_X_leadingCoeff_eq, hdF]; norm_num; linarith)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp <|
    (hF.eventually_gt_atTop 0).and ((hneg.eventually_lt_atBot 0).and (hder.eventually_gt_atTop 0))
  obtain ⟨M, hM⟩ := exists_nat_gt J
  have ht (x : ℤ) (hx : (M : ℤ) ≤ x) := hJ (x : ℝ) (hM.le.trans (by exact_mod_cast hx))
  have hm : StrictMonoOn F.eval (Ici (M : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) F.continuous.continuousOn (by
      intro x hx
      rw [interior_Ici] at hx
      rw [F.deriv]
      exact (hJ x (hM.le.trans (le_of_lt hx))).2.2)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := (ht x hx).1.le
    rw [hcast] at h
    exact_mod_cast h
  · intro x hx
    have h := (ht (-x) (by omega)).2.1
    simp only [eval_comp, eval_neg, eval_X, Int.cast_neg, neg_neg, hcast] at h
    exact_mod_cast h
  · intro x hx y hy hxy
    have hx' : (M : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show (M : ℤ) ≤ x from hx)
    have hy' : (M : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show (M : ℤ) ≤ y from hy)
    have h : F.eval (x : ℝ) < F.eval (y : ℝ) :=
      hm hx' hy' (show (x : ℝ) < y by exact_mod_cast hxy)
    rw [hcast, hcast] at h
    exact_mod_cast h
  · simpa only [Function.comp_def, ← Int.cast_natCast (R := ℝ), hcast] using
      hF.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem first_excluded_index (F : ℕ → ℝ) (M : ℕ) (hm : MonotoneOn F (Ici M))
    (hF : Tendsto F atTop atTop) :
    ∃ N : ℝ → ℕ, Tendsto N atTop atTop ∧ (∀ B, M ≤ N B) ∧
      ∀ B n, M ≤ n → (n < N B ↔ F n ≤ B) := by
  classical
  have hex (B : ℝ) : ∃ k : ℕ, B < F (M + k) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hF.eventually_gt_atTop B)
    exact ⟨k, hk _ (by omega)⟩
  let N := fun B => M + Nat.find (hex B)
  have hMN (B : ℝ) : M ≤ N B := by dsimp [N]; omega
  have hcut (B : ℝ) (n : ℕ) (hn : M ≤ n) : n < N B ↔ F n ≤ B := by
    constructor
    · intro h
      have hk : n - M < Nat.find (hex B) := by dsimp [N] at h; omega
      have hn' := Nat.find_min (hex B) hk
      rwa [Nat.add_sub_of_le hn, not_lt] at hn'
    · intro h
      by_contra! h'
      exact (Nat.find_spec (hex B)).not_ge ((hm (hMN B) hn h').trans h)
  refine ⟨N, tendsto_atTop.mpr fun k => ?_, hMN, hcut⟩
  filter_upwards [eventually_ge_atTop (F (max k M))] with B hB
  exact (le_max_left _ _).trans ((hcut _ _ (le_max_right _ _)).mpr hB).le

private theorem nat_count_as_ncard (Q : ℕ → Prop) [DecidablePred Q] (N : ℕ) :
    Nat.count Q N = ({n : ℕ | n < N ∧ Q n} : Set ℕ).ncard := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext n
  simp

private theorem ncard_le_add_of_subset_union {s t e : Set ℕ} (ht : t.Finite) (he : e.Finite)
    (h : s ⊆ t ∪ e) : s.ncard ≤ t.ncard + e.ncard :=
  (Set.ncard_le_ncard h (ht.union he)).trans (Set.ncard_union_le t e)

private theorem tendsto_of_count_error {a b N : ℝ → ℕ} {C : ℕ} {L : ℝ}
    (hN : Tendsto (fun B => (N B : ℝ)) atTop atTop)
    (h : ∀ B, a B ≤ b B + C ∧ b B ≤ a B + C)
    (hb : Tendsto (fun B => (b B : ℝ) / N B) atTop (𝓝 L)) :
    Tendsto (fun B => (a B : ℝ) / N B) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun B => ((a B : ℝ) - b B) / N B) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ (hN.const_div_atTop (C : ℝ))
    intro B
    rw [abs_div, abs_of_nonneg (show 0 ≤ (N B : ℝ) from Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₁ : (a B : ℝ) ≤ (b B : ℝ) + C := by exact_mod_cast (h B).1
    have h₂ : (b B : ℝ) ≤ (a B : ℝ) + C := by exact_mod_cast (h B).2
    rw [abs_le]
    constructor <;> linarith
  simpa only [sub_div, sub_add_cancel, zero_add] using hdiff.add hb

private theorem squarefree_toNat_iff (z : ℤ) (hz : 0 ≤ z) :
    Squarefree z.toNat ↔ PowerFree 2 z := by
  rw [Nat.squarefree_iff_prime_squarefree, PowerFree, ← Int.toNat_of_nonneg hz]
  simp only [pow_two, ← Nat.cast_mul, Int.natCast_dvd_natCast, Int.toNat_natCast]

private theorem positive_cubic_ratio (f : ℤ[X]) (hd : f.natDegree = 3)
    (hc : 0 < f.leadingCoeff) (hf : Irreducible (f.map (Int.castRingHom ℚ)))
    (hloc : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ)^2 ∣ f.eval n) :
    Tendsto (fun B : ℝ => ((S f B).ncard : ℝ) / ((T f B).ncard : ℝ)) atTop
      (𝓝 (densityConstant f 2)) := by
  classical
  obtain ⟨M, hpos, hneg, hm, hF⟩ := cubic_tails f hd hc
  let F := fun n : ℕ => ((f.eval (n : ℤ) : ℤ) : ℝ)
  have hMInt {n : ℕ} (hn : n ∈ Ici M) : (n : ℤ) ∈ Ici (M : ℤ) := by
    change (M : ℤ) ≤ (n : ℤ)
    exact_mod_cast (show M ≤ n from hn)
  have hmF : MonotoneOn F (Ici M) := by
    intro k hk n hn hkn
    change ((f.eval (k : ℤ) : ℤ) : ℝ) ≤ ((f.eval (n : ℤ) : ℤ) : ℝ)
    exact_mod_cast hm.monotoneOn (hMInt hk) (hMInt hn) (show (k : ℤ) ≤ n by exact_mod_cast hkn)
  obtain ⟨N, hN, hMN, hcut⟩ := first_excluded_index F M hmF hF
  have hNr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  let g := fun n : ℕ => (f.eval (n : ℤ)).toNat
  have heval (n : ℕ) (hn : M ≤ n) : (g n : ℤ) = f.eval (n : ℤ) :=
    Int.toNat_of_nonneg (hpos _ (by exact_mod_cast hn))
  have hg : InjOn g (Ici M) := by
    intro k hk n hn hkn
    apply Nat.cast_injective (R := ℤ)
    apply hm.injOn (hMInt hk) (hMInt hn)
    change f.eval (k : ℤ) = f.eval (n : ℤ)
    rw [← heval k hk, ← heval n hn, hkn]
  let E := (fun x : ℤ => (f.eval x).toNat) '' Ioo (-(M : ℤ)) (M : ℤ)
  have hE : E.Finite := (finite_Ioo _ _).image _
  have transfer (P Q : ℕ → Prop) [DecidablePred Q] (hPQ : ∀ n ≥ M, P (g n) ↔ Q n)
      {L : ℝ} (h : Tendsto (fun m : ℕ => (Nat.count Q m : ℝ) / m) atTop (𝓝 L)) :
      Tendsto (fun B : ℝ => (({t | t ∈ T f B ∧ P t} : Set ℕ).ncard : ℝ) / N B) atTop (𝓝 L) := by
    apply tendsto_of_count_error hNr (C := E.ncard + M) _ (h.comp hN)
    intro B
    rw [nat_count_as_ncard]
    let A := {n : ℕ | n < N B ∧ Q n}
    let I := {n : ℕ | n < N B ∧ M ≤ n ∧ Q n}
    let V := {t : ℕ | t ∈ T f B ∧ P t}
    let W := g '' I
    have hcard : W.ncard = I.ncard := (hg.mono (fun _ hn => hn.2.1)).ncard_image
    have hA : A.Finite := (finite_Iio _).subset fun _ hn => hn.1
    have hW : W.Finite := (hA.subset (fun _ hn => ⟨hn.1, hn.2.2⟩)).image g
    have hWV : W ⊆ V := by
      rintro t ⟨n, ⟨hn, hm, hQ⟩, rfl⟩
      have hb : (g n : ℝ) ≤ B := by
        rw [← Int.cast_natCast (R := ℝ), heval n hm]
        exact (hcut B n hm).mp hn
      exact ⟨⟨hb, ↑n, (heval n hm).symm⟩, (hPQ n hm).mpr hQ⟩
    have hVW : V ⊆ W ∪ E := by
      rintro t ⟨⟨ht, x, hx⟩, hPt⟩
      by_cases hmx : (M : ℤ) ≤ x
      · have he : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
        have hm : M ≤ x.toNat := by exact_mod_cast (show (M : ℤ) ≤ (x.toNat : ℤ) from he ▸ hmx)
        have hv : g x.toNat = t := by simp [g, he, hx]
        have hB : F x.toNat ≤ B := by simpa [F, he, hx] using ht
        exact Or.inl ⟨x.toNat, ⟨(hcut B _ hm).mpr hB, hm, (hPQ _ hm).mp (hv ▸ hPt)⟩, hv⟩
      · have hxm : -(M : ℤ) < x := by
          by_contra! hle
          have hh := hneg x hle
          rw [hx] at hh
          exact (Int.natCast_nonneg t).not_gt hh
        exact Or.inr ⟨x, ⟨hxm, lt_of_not_ge hmx⟩, by simp [hx]⟩
    have hAI : A ⊆ I ∪ Iio M := by
      intro n hn
      by_cases hm : M ≤ n
      · exact Or.inl ⟨hn.1, hm, hn.2⟩
      · exact Or.inr (lt_of_not_ge hm)
    have h₁ := ncard_le_add_of_subset_union hW hE hVW
    have h₂ := ncard_le_add_of_subset_union
      (hA.subset (show I ⊆ A from fun _ hn => ⟨hn.1, hn.2.2⟩)) (finite_Iio M) hAI
    have h₃ := ncard_le_ncard hWV ((hW.union hE).subset hVW)
    have h₄ := ncard_le_ncard (show I ⊆ A from fun _ hn => ⟨hn.1, hn.2.2⟩) hA
    rw [hcard] at h₁ h₃
    rw [ncard_Iio_nat] at h₂
    change V.ncard ≤ A.ncard + (E.ncard + M) ∧ A.ncard ≤ V.ncard + (E.ncard + M)
    omega
  have htr : Tendsto (fun B : ℝ => ((T f B).ncard : ℝ) / N B) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (Nat.count (fun _ => True) m : ℝ) / m) atTop (𝓝 1) := by
      simp only [Nat.count_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      exact (div_self (by positivity : (m : ℝ) ≠ 0)).symm
    simpa only [and_true, Set.ofPred_mem_eq] using
      transfer (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl) h1
  have hsr : Tendsto (fun B : ℝ => ((S f B).ncard : ℝ) / N B) atTop
      (𝓝 (densityConstant f 2)) := by
    have hs (B : ℝ) : {t | t ∈ T f B ∧ Squarefree t} = S f B := by
      ext t
      simp only [mem_ofPred_eq, T, S]
      tauto
    simpa only [hs] using transfer Squarefree (fun n => PowerFree 2 (f.eval (n : ℤ)))
      (fun n hn => squarefree_toNat_iff _ (hpos _ (by exact_mod_cast hn)))
      (cubic_input_density f hd hc hf hloc)
  have hratio := hsr.div htr one_ne_zero
  rw [div_one] at hratio
  apply hratio.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with B hB
  exact div_div_div_cancel_right₀ (by positivity : (N B : ℝ) ≠ 0) _ _

private theorem represented_comp_neg_X (f : ℤ[X]) (t : ℕ) :
    (∃ x : ℤ, (f.comp (-X)).eval x = t) ↔ ∃ x : ℤ, f.eval x = t := by
  simp only [eval_comp, eval_neg, eval_X]
  exact ⟨fun ⟨x, h⟩ => ⟨-x, h⟩, fun ⟨x, h⟩ => ⟨-x, by simpa⟩⟩

end CubicSquarefree

theorem OMA.solution : type_of% @OMA.S_mo_220330.main := by
  open Polynomial CubicSquarefree OMA.S_mo_220330 in
  intro f hd hf hloc
  by_cases hc : 0 < f.leadingCoeff
  · exact ⟨densityConstant f 2, positive_cubic_ratio f hd hc hf hloc⟩
  · let g := f.comp (-X)
    have hfg : f ≠ 0 := by rintro rfl; simp at hd
    have hgc : 0 < g.leadingCoeff := by
      have hlt : f.leadingCoeff < 0 :=
        lt_of_le_of_ne (le_of_not_gt hc) (leadingCoeff_ne_zero.mpr hfg)
      dsimp [g]
      rw [comp_neg_X_leadingCoeff_eq, hd]
      norm_num
      linarith
    have hgd : g.natDegree = 3 := by simp [g, natDegree_comp, hd]
    have hgf : Irreducible (g.map (Int.castRingHom ℚ)) := by
      have h : Irreducible (algEquivAevalNegX (f.map (Int.castRingHom ℚ))) :=
        hf.map (algEquivAevalNegX (R := ℚ)).toRingEquiv
      simpa only [g, map_comp, Polynomial.map_neg, map_X, algEquivAevalNegX_apply, ← comp_eq_aeval]
        using h
    have hgl : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ)^2 ∣ g.eval n := by
      intro p hp
      obtain ⟨n, hn⟩ := hloc p hp
      exact ⟨-n, by simpa [g, eval_comp] using hn⟩
    have ht (B : ℝ) : T g B = T f B := by
      ext t
      simp only [T, Set.mem_ofPred_eq, g, represented_comp_neg_X]
    have hs (B : ℝ) : S g B = S f B := by
      ext t
      simp only [S, Set.mem_ofPred_eq, g, represented_comp_neg_X]
    exact ⟨densityConstant g 2, by simpa only [ht, hs] using positive_cubic_ratio g hgd hgc hgf hgl⟩