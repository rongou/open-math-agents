import OMAStatements.S_mo_258314

/-!
# Transcendence of the dyadic lacunary series at nonzero algebraic p-adic points

Source: https://mathoverflow.net/questions/258314
The nonzero condition is essential, as in the accepted statement.

This is an elementary application of Mahler's auxiliary-function method, not a
priority claim. For historical context on the nonarchimedean method, see
Yuval Z. Flicker, Algebraic independence by a method of Mahler (1979),
https://doi.org/10.1017/S144678870001209X.

We use integer polynomials and a fixed finite truncation. A binary digit
argument isolates one term and prevents accidental vanishing of the auxiliary
polynomial. The ultrametric estimate compares its leading term with the entire
tail of the original series. If the value belonged to a number field, the
field norm, evaluated at the complex and p-adic embeddings, would contradict
this estimate. All arguments, including the norm lower bound and the choice
of the truncation, are proved below.
-/

/-! ## Truncating the series and evaluating the bivariate polynomial -/

section
namespace M258
noncomputable section

abbrev JX (m : ℕ) := Fin (m+1) × Fin (m+1)

def lac {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, x ^ (2 ^ j)

def pa {R : Type*} [CommRing R] {m : ℕ} (c : JX m → ℤ) (x y : R) : R :=
  ∑ i : JX m, (c i : R) * x ^ i.1.val * y ^ i.2.val

def ep {m : ℕ} (c : JX m → ℤ) : Polynomial ℤ :=
  pa c Polynomial.X (lac Polynomial.X (2*m+3))

def ev {R : Type*} [CommRing R] {m : ℕ} (c : JX m → ℤ) (x y : R) (n : ℕ) : R :=
  pa c (x ^ (2 ^ n)) (y - lac x n)

end
end M258
end

/-! ## Isolating a monomial by a block of binary digits -/

section
open scoped BigOperators
namespace M258

private abbrev ds (n : ℕ) := (Nat.digits 2 n).sum

@[simp] private theorem ds_zero : ds 0 = 0 := by decide

private theorem ds_step (a b : ℕ) (hb : b < 2) : ds (2*a+b) = ds a + b := by
  by_cases h : b ≠ 0 ∨ a ≠ 0
  · change (Nat.digits 2 (2*a+b)).sum = ds a + b
    rw [Nat.add_comm (2*a) b, Nat.digits_add 2 (by decide) b a hb h]
    simp [Nat.add_comm]
  · have ha : a = 0 := by omega
    have hb' : b = 0 := by omega
    simp [ha, hb']

private theorem ds_block (L a b : ℕ) (hb : b < 2^L) :
    ds (2^L*a+b) = ds a + ds b := by
  induction L generalizing b with
  | zero =>
      have hb0 : b = 0 := by simpa using hb
      simp [hb0]
  | succ L ih =>
      have he : b = 2*(b/2) + b%2 := by omega
      have hb' : b/2 < 2^L := by rw [pow_succ] at hb; omega
      have hr : b%2 < 2 := Nat.mod_lt _ (by decide)
      have he' : 2^(L+1)*a+b = 2*(2^L*a+b/2)+b%2 := by
        rw [pow_succ]
        nlinarith
      rw [he', ds_step _ _ hr, ih _ hb']
      conv_rhs => arg 2; rw [he, ds_step _ _ (by omega : b % 2 < 2)]
      omega

private theorem ds_rep (n : ℕ) : ds (2^n-1) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : 0 < (2:ℕ)^n := pow_pos (by decide) _
      have he : 2^(n+1)-1 = 2*(2^n-1)+1 := by rw [pow_succ]; omega
      rw [he, ds_step _ _ (by decide), ih]

private theorem ds_pos {a : ℕ} (ha : 0 < a) : 0 < ds a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      have he : a = 2*(a/2)+a%2 := by omega
      have hr : a%2 < 2 := Nat.mod_lt _ (by decide)
      have he' : ds a = ds (a/2) + a%2 := by
        conv_lhs => rw [he, ds_step _ _ hr]
      by_cases hq : 0 < a/2
      · have hp := ih (a/2) (by omega) hq
        omega
      · omega

private theorem ds_add_le (a b : ℕ) : ds (a+b) ≤ ds a + ds b := by
  have h (n : ℕ) : (n.factorial.factorization 2) = n - ds n := by
    simpa using (Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two)
  have hc : (a+b).choose b ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left b a))
  have hf : ((a+b).choose b * a.factorial) ≠ 0 := Nat.mul_ne_zero hc (Nat.factorial_ne_zero a)
  have he := congrArg (fun n : ℕ => n.factorization 2)
    (Nat.add_choose_mul_factorial_mul_factorial a b)
  rw [Nat.factorization_mul hf (Nat.factorial_ne_zero b),
      Nat.factorization_mul hc (Nat.factorial_ne_zero a)] at he
  simp only [Finsupp.add_apply] at he
  rw [h a, h b, h (a+b)] at he
  have h₁ := Nat.digit_sum_le 2 a
  have h₂ := Nat.digit_sum_le 2 b
  have h₃ := Nat.digit_sum_le 2 (a+b)
  change ds a ≤ a at h₁
  change ds b ≤ b at h₂
  change ds (a+b) ≤ a+b at h₃
  omega

private theorem ds_pow (n : ℕ) : ds (2^n) = 1 := by
  have h := ds_block n 1 0 (pow_pos (by decide : 0 < (2:ℕ)) n)
  simpa [show ds 1 = 1 by decide] using h

private theorem ds_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    ds (∑ i ∈ s, 2^(f i)) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      exact (ds_add_le _ _).trans (by rw [ds_pow]; omega)

private theorem sum_exp (L n : ℕ) :
    (∑ i : Fin n, (2:ℕ)^(L+i.val)) = 2^L*(2^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      rw [pow_add, pow_succ]
      have hd : 0 < (2:ℕ)^n := pow_pos (by decide) _
      have he : 2 ^ n * 2 - 1 = (2 ^ n - 1) + 2 ^ n := by omega
      rw [he, Nat.mul_add]

theorem isolate (m d k : ℕ) (hd : d ≤ m) (hk : k ≤ m) :
    ∃ N : ℕ, N < 2 ^ (2*m+3) ∧
      (∃ f : Fin d → Fin (2*m+3), k + (∑ r, 2 ^ (f r).val) = N) ∧
      ∀ (i j : ℕ), i ≤ m → j ≤ d → ∀ f : Fin j → Fin (2*m+3),
        i + (∑ r, 2 ^ (f r).val) = N → i = k ∧ j = d := by
  let L : ℕ := m+2
  let B : ℕ := 2^L
  let S : ℕ := B*(2^d-1)
  let N : ℕ := k+S
  have hp : m < (2:ℕ)^m := Nat.lt_two_pow_self
  have hB : B = (2:ℕ)^m * 4 := by dsimp [B,L]; rw [pow_add]; rfl
  have hml : m < B := by rw [hB]; omega
  have hn : N < 2^(L+d) := by
    rw [pow_add]
    have hpow : 0 < (2:ℕ)^d := pow_pos (by decide) _
    have hS : S+B = B*2^d := by
      dsimp [S]
      rw [← Nat.mul_succ]
      congr 1
      omega
    dsimp [N,B] at *
    omega
  have hn' : N < 2^(2*m+3) := hn.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega))
  let g : Fin d → Fin (2*m+3) := fun r => ⟨L+r.val, by have := r.isLt; dsimp [L]; omega⟩
  refine ⟨N, hn', ⟨g, ?_⟩, ?_⟩
  · change k + (∑ r : Fin d, 2^(L+r.val)) = N
    rw [sum_exp]
  · intro i j hi hj f he
    let F : ℕ := ∑ r : Fin j, 2^(f r).val
    change i+F = k+S at he
    have hF : ds F ≤ j := by
      simpa [F] using ds_sum (Finset.univ : Finset (Fin j)) (fun r => (f r).val)
    by_cases hdz : d = 0
    · have hjz : j = 0 := by omega
      subst d
      subst j
      simp [F, S] at he
      exact ⟨he, rfl⟩
    rcases lt_trichotomy i k with hil | heq | hik
    · have hrem : k-i < B := by omega
      have hFF : F = B*(2^d-1)+(k-i) := by dsimp [S] at he; omega
      have hpos : 0 < ds (k-i) := ds_pos (by omega)
      rw [hFF, ds_block L _ _ hrem, ds_rep] at hF
      omega
    · have hFF : F = 2^L*(2^d-1) := by dsimp [S,B] at he; omega
      rw [hFF, ← Nat.add_zero (2^L*(2^d-1)),
          ds_block L _ _ (pow_pos (by decide) _), ds_rep] at hF
      exact ⟨heq, by omega⟩
    · let t := i-k
      have ht : 0 < t ∧ t < (2:ℕ)^m := by dsimp [t]; omega
      have hG : (2:ℕ)^d-1 = ((2:ℕ)^d-2)+1 := by
        have h : 2 ≤ (2:ℕ)^d := by
          simpa using Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ d)
        omega
      have hSn : S = B*((2:ℕ)^d-2)+B := by
        dsimp [S]
        rw [hG, Nat.mul_add, Nat.mul_one]
      have hFF : F = B*((2:ℕ)^d-2)+(B-t) := by omega
      have hrem : B-t < 2^L := by change B-t < B; omega
      have hrem' : B-t = 2^m*3+(2^m-t) := by rw [hB]; omega
      have ht' : 2^m-t < (2:ℕ)^m := by omega
      have hD : ds ((2:ℕ)^d-2) = d-1 := by
        cases d with
        | zero => omega
        | succ e =>
            have hp' : 0 < (2:ℕ)^e := pow_pos (by decide) _
            have he' : 2^(e+1)-2 = 2*(2^e-1)+0 := by rw [pow_succ]; omega
            rw [he', ds_step _ _ (by decide), ds_rep]
            omega
      rw [hFF, ds_block L _ _ hrem, hD, hrem', ds_block m _ _ ht',
          show ds 3 = 2 by decide] at hF
      omega

end M258
end

/-! ## Existence and order of the auxiliary polynomial -/

section
namespace M258

open scoped BigOperators
open Polynomial

noncomputable section

private abbrev width (m : ℕ) := 2*m+3

private def atom (m : ℕ) (a : JX m) : Polynomial ℤ :=
  X ^ a.1.val * lac X (width m) ^ a.2.val

private theorem ep_coeff {m : ℕ} (c : JX m → ℤ) (n : ℕ) :
    (ep c).coeff n = ∑ a, c a * (atom m a).coeff n := by
  unfold ep pa atom
  simp only [finsetSum_coeff, ← C_eq_intCast, coeff_C_mul, mul_assoc, Int.cast_id, width]

private theorem atom_coeff (m : ℕ) (a : JX m) (n : ℕ) :
    (atom m a).coeff n =
      ∑ f : Fin a.2.val → Fin (width m),
        if n = a.1.val + ∑ r, 2^(f r).val then (1 : ℤ) else 0 := by
  unfold atom lac
  rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_pow, Finset.mul_sum]
  simp only [Finset.prod_pow_eq_pow_sum, ← pow_add, finsetSum_coeff, coeff_X_pow]

private theorem ep_nonzero
    (hisolate : ∀ (m d k : ℕ), d ≤ m → k ≤ m → ∃ N : ℕ,
      N < 2 ^ (2*m+3) ∧
      (∃ f : Fin d → Fin (2*m+3), k + (∑ r, 2 ^ (f r).val) = N) ∧
      ∀ (i j : ℕ), i ≤ m → j ≤ d → ∀ f : Fin j → Fin (2*m+3),
        i + (∑ r, 2 ^ (f r).val) = N → i = k ∧ j = d)
    {m : ℕ} {c : JX m → ℤ} (hc : c ≠ 0) :
    ∃ n < 2 ^ (2*m+3), (ep c).coeff n ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun a : JX m => c a ≠ 0)
  have hs : s.Nonempty := by
    by_contra hh
    apply hc
    funext a
    change c a = 0
    by_contra ha
    exact hh ⟨a, by simp [s, ha]⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (fun a => a.2.val) hs
  have ha' : c a ≠ 0 := (Finset.mem_filter.mp ha).2
  obtain ⟨n, hn, ⟨f, hf⟩, huniq⟩ :=
    hisolate m a.2.val a.1.val (Nat.le_of_lt_succ a.2.isLt) (Nat.le_of_lt_succ a.1.isLt)
  have hAtom : 0 < (atom m a).coeff n := by
    rw [atom_coeff]
    apply lt_of_lt_of_le (b := (1 : ℤ)) (by norm_num)
    have hf' : (if n = a.1.val + ∑ r, 2 ^ (f r).val then (1 : ℤ) else 0) = 1 :=
      if_pos hf.symm
    calc
      (1 : ℤ) = (if n = a.1.val + ∑ r, 2 ^ (f r).val then 1 else 0) := hf'.symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun g => if n = a.1.val + ∑ r, 2 ^ (g r).val then (1 : ℤ) else 0)
        (fun g _ => by split <;> norm_num) (Finset.mem_univ f)
  refine ⟨n, hn, ?_⟩
  rw [ep_coeff, Finset.sum_eq_single a]
  · exact mul_ne_zero ha' (ne_of_gt hAtom)
  · intro b hb hba
    by_cases hc' : c b = 0
    · simp [hc']
    have hba' : b.2.val ≤ a.2.val := hmax b (by simp [s, hc'])
    have hb0 : (atom m b).coeff n = 0 := by
      rw [atom_coeff]
      apply Finset.sum_eq_zero
      intro g _
      apply if_neg
      intro he
      obtain ⟨h₁, h₂⟩ := huniq b.1.val b.2.val (Nat.le_of_lt_succ b.1.isLt) hba' g he.symm
      exact hba (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
    simp [hb0]
  · simp

private def equations (m : ℕ) : (JX m → ℚ) →ₗ[ℚ] (Fin (m*m) → ℚ) where
  toFun u n := ∑ a, u a * ((atom m a).coeff n.val : ℚ)
  map_add' u v := by
    ext n
    change (∑ a, (u a + v a) * _) = (∑ a, u a * _) + (∑ a, v a * _)
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' t u := by
    ext n
    change (∑ a, (t * u a) * _) = t * (∑ a, u a * _)
    simp only [Finset.mul_sum, mul_assoc]

private theorem exists_integer_kernel (m : ℕ) :
    ∃ c : JX m → ℤ, c ≠ 0 ∧ ∀ n < m*m, (ep c).coeff n = 0 := by
  classical
  have hdim : Module.finrank ℚ (Fin (m*m) → ℚ) < Module.finrank ℚ (JX m → ℚ) := by
    simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_prod]
    nlinarith
  obtain ⟨u, hu, hu0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := equations m) hdim)
  let D : ℕ := ∏ a, (u a).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => (u a).den_ne_zero)
  have hdvd (a : JX m) : (u a).den ∣ D :=
    Finset.dvd_prod_of_mem (fun a => (u a).den) (Finset.mem_univ a)
  choose q hq using hdvd
  let c : JX m → ℤ := fun a => (u a).num * (q a : ℤ)
  have hc (a : JX m) : (c a : ℚ) = (D : ℚ) * u a := by
    change (↑((u a).num * (q a : ℤ)) : ℚ) = (D : ℚ) * u a
    rw [hq a]
    push_cast
    have hr := (u a).num_div_den
    have hd : ((u a).den : ℚ) ≠ 0 := by exact_mod_cast (u a).den_ne_zero
    have hh := (div_eq_iff hd).mp hr
    rw [hh]
    ring
  refine ⟨c, ?_, ?_⟩
  · intro hz
    apply hu0
    funext a
    have he := hc a
    rw [hz] at he
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    exact (mul_eq_zero.mp he.symm).resolve_left hD'
  · intro n hn
    have he : (equations m) u = 0 := LinearMap.mem_ker.mp hu
    have hn' := congrFun he ⟨n, hn⟩
    change (∑ a, u a * ((atom m a).coeff n : ℚ)) = 0 at hn'
    rw [ep_coeff]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp_rw [hc, mul_assoc, ← Finset.mul_sum, hn', mul_zero]

theorem auxiliary
    (hisolate : ∀ (m d k : ℕ), d ≤ m → k ≤ m → ∃ N : ℕ,
      N < 2 ^ (2*m+3) ∧
      (∃ f : Fin d → Fin (2*m+3), k + (∑ r, 2 ^ (f r).val) = N) ∧
      ∀ (i j : ℕ), i ≤ m → j ≤ d → ∀ f : Fin j → Fin (2*m+3),
        i + (∑ r, 2 ^ (f r).val) = N → i = k ∧ j = d)
    (m : ℕ) :
    ∃ (c : JX m → ℤ) (j : ℕ), m*m ≤ j ∧ j < 2 ^ (2*m+3) ∧
      (ep c).coeff j ≠ 0 ∧ ∀ i < j, (ep c).coeff i = 0 := by
  classical
  obtain ⟨c, hc, hz⟩ := exists_integer_kernel m
  obtain ⟨n, hn, hc'⟩ := ep_nonzero hisolate hc
  let P : ℕ → Prop := fun i => (ep c).coeff i ≠ 0
  have hex : ∃ i, P i := ⟨n, hc'⟩
  let j := Nat.find hex
  have hj : P j := Nat.find_spec hex
  refine ⟨c, j, ?_, (Nat.find_min' hex hc').trans_lt hn, hj, ?_⟩
  · by_contra! h
    exact hj (hz j h)
  · intro i hi
    by_contra h
    exact (not_le_of_gt hi) (Nat.find_min' hex h)

end
end M258
end

/-! ## The ultrametric estimate after iteration -/

section
namespace M258
noncomputable section
open Filter
open scoped BigOperators Topology

section Ultra
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

omit [CompleteSpace K] in
private lemma usum {ι : Type*} (s : Finset ι) (f : ι → K) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <|
      max_le (h _ (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma utsum (f : ℕ → K) (hf : Summable f) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, ‖f i‖ ≤ b) : ‖∑' i, f i‖ ≤ b := by
  refine le_of_tendsto' (hf.hasSum.tendsto_sum_nat.norm) ?_
  exact fun n => usum (Finset.range n) f hb (fun i _ => h i)

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma pow_bound {x : K} (h : ‖x‖ ≤ 1) (a b : ℕ) (hab : a ≤ b) :
    ‖x ^ b‖ ≤ ‖x‖ ^ a := by
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) h hab

private lemma le_two_pow_local (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hh : 0 < (2 : ℕ) ^ n := by positivity
    omega

private lemma lac_summable (x : K) (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => x ^ (2 ^ k)) := by
  refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded ?_
  intro n
  exact pow_bound hx.le n (2 ^ n) (le_two_pow_local n)

private lemma lac_tail (x : K) (hx : ‖x‖ < 1) (n : ℕ) :
    (∑' k : ℕ, x ^ (2 ^ k)) - lac x n =
      ∑' k : ℕ, (x ^ (2 ^ n)) ^ (2 ^ k) := by
  have hs := (lac_summable x hx).sum_add_tsum_nat_add n
  change lac x n + (∑' i : ℕ, x ^ (2 ^ (i + n))) =
    (∑' k : ℕ, x ^ (2 ^ k)) at hs
  rw [← hs, add_sub_cancel_left]
  congr 1
  funext i
  rw [← pow_mul, ← pow_add, Nat.add_comm]

private lemma tail_bound (x : K) (hx : ‖x‖ < 1) (n : ℕ) :
    ‖(∑' k : ℕ, x ^ (2 ^ k)) - lac x n‖ ≤ ‖x‖ ^ (2 ^ n) := by
  have hu : ‖x ^ (2 ^ n)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by positivity)
  rw [lac_tail x hx n, ← norm_pow]
  refine utsum _ (lac_summable _ hu) (norm_nonneg _) ?_
  intro i
  have hp : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_two_pow
  simpa only [pow_one] using pow_bound hu.le 1 (2 ^ i) hp

private lemma f_bound (x : K) (hx : ‖x‖ < 1) : ‖∑' k : ℕ, x ^ (2 ^ k)‖ ≤ 1 := by
  refine utsum _ (lac_summable x hx) zero_le_one ?_
  exact fun i => by simpa using pow_bound hx.le 0 (2 ^ i) (Nat.zero_le _)

private lemma l_bound (x : K) (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖lac x n‖ ≤ 1 := by
  refine usum _ _ zero_le_one ?_
  exact fun i _ => by simpa using pow_bound hx 0 (2 ^ i) (Nat.zero_le _)

private lemma pow_diff {y z : K} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (d : ℕ) :
    ‖y ^ d - z ^ d‖ ≤ ‖y - z‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have eq : y ^ (d + 1) - z ^ (d + 1) =
        (y ^ d - z ^ d) * y + z ^ d * (y - z) := by
      simp only [pow_succ]
      ring
    rw [eq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hy |>.trans ih
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        simpa using pow_bound hz 0 d (Nat.zero_le _))

private lemma pa_diff {m : ℕ} (c : JX m → ℤ) {x y z : K}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖pa c x y - pa c x z‖ ≤ ‖y - z‖ := by
  classical
  unfold pa
  rw [← Finset.sum_sub_distrib]
  refine usum _ _ (norm_nonneg _) ?_
  intro i _
  rw [← mul_sub, norm_mul, norm_mul]
  have hc := IsUltrametricDist.norm_intCast_le_one K (c i)
  have hp : ‖x ^ i.1.val‖ ≤ 1 := by
    simpa using pow_bound hx 0 i.1.val (Nat.zero_le _)
  have hb : ‖(c i : K)‖ * ‖x ^ i.1.val‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans hc
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (pow_diff hy hz _)

private lemma ep_eval {m : ℕ} (c : JX m → ℤ) (x : K) :
    (ep c).eval₂ (Int.castRingHom K) x = pa c x (lac x (2*m+3)) := by
  change Polynomial.eval₂RingHom (Int.castRingHom K) x (ep c) = _
  have hX : Polynomial.eval₂RingHom (Int.castRingHom K) x Polynomial.X = x :=
    Polynomial.eval₂_X _ _
  simp only [ep, pa, lac, map_sum, map_mul, map_intCast, map_pow, hX]

private lemma polynomial_main {P : Polynomial ℤ} {j : ℕ}
    (hne : P.coeff j ≠ 0) (hzero : ∀ i < j, P.coeff i = 0)
    {u : K} [CharZero K] (hu0 : 0 < ‖u‖) (hu : ‖u‖ < 1)
    (hsmall : ‖u‖ < ‖(P.coeff j : K)‖) :
    ‖P.eval₂ (Int.castRingHom K) u‖ = ‖(P.coeff j : K)‖ * ‖u‖ ^ j := by
  classical
  let s := Finset.range (P.natDegree + 1)
  let f : ℕ → K := fun i => (P.coeff i : K) * u ^ i
  have hj : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hne))
  have hf : P.eval₂ (Int.castRingHom K) u = (∑ i ∈ s.erase j, f i) + f j := by
    rw [Finset.sum_erase_add _ _ hj, Polynomial.eval₂_eq_sum_range]
    rfl
  have htail : ‖∑ i ∈ s.erase j, f i‖ ≤ ‖u‖ ^ (j + 1) := by
    refine usum _ _ (by positivity) ?_
    intro i hi
    by_cases hij : i < j
    · simp [f, hzero i hij, norm_nonneg]
    · have hneq := (Finset.mem_erase.mp hi).1
      have hge : j + 1 ≤ i := by omega
      dsimp [f]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one K _)).trans (pow_bound hu.le _ _ hge)
  have hjval : ‖f j‖ = ‖(P.coeff j : K)‖ * ‖u‖ ^ j := by
    simp only [f, norm_mul, norm_pow]
  have hpos : 0 < ‖u‖ ^ j := pow_pos hu0 _
  have hlt : ‖∑ i ∈ s.erase j, f i‖ < ‖f j‖ := by
    rw [hjval]
    refine htail.trans_lt ?_
    rw [pow_succ, mul_comm (‖u‖ ^ j)]
    exact mul_lt_mul_of_pos_right hsmall hpos
  rw [hf, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hjval]

end Ultra

theorem sharp_eval {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) (hx0 : 0 < ‖x‖) (hx : ‖x‖ < 1)
    {m : ℕ} (c : JX m → ℤ) (j : ℕ) (hj : j < 2 ^ (2*m+3))
    (hne : (ep c).coeff j ≠ 0) (hzero : ∀ i < j, (ep c).coeff i = 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let z := ev c x (∑' k : ℕ, x ^ (2 ^ k)) n
      z ≠ 0 ∧ ‖z‖ ≤ ‖x‖ ^ (j * 2 ^ n) := by
  let P := ep c
  have hb : 0 < ‖(P.coeff j : ℂ_[p])‖ := norm_pos_iff.mpr (Int.cast_ne_zero.mpr hne)
  have ht : Tendsto (fun n : ℕ => ‖x‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn
  let u := x ^ (2 ^ n)
  let z := ev c x (∑' k : ℕ, x ^ (2 ^ k)) n
  change z ≠ 0 ∧ ‖z‖ ≤ ‖x‖ ^ (j * 2 ^ n)
  have hu0 : 0 < ‖u‖ := by simpa [u, norm_pow] using pow_pos hx0 (2 ^ n)
  have hu : ‖u‖ < 1 := by
    simpa [u, norm_pow] using pow_lt_one₀ hx0.le hx (show 2 ^ n ≠ 0 by positivity)
  have hsmall : ‖u‖ < ‖(P.coeff j : ℂ_[p])‖ :=
    (by simpa [u, norm_pow] using pow_bound hx.le n (2 ^ n) (le_two_pow_local n) :
      ‖u‖ ≤ ‖x‖ ^ n).trans_lt hn
  let v := P.eval₂ (Int.castRingHom ℂ_[p]) u
  have hv : ‖v‖ = ‖(P.coeff j : ℂ_[p])‖ * ‖u‖ ^ j :=
    polynomial_main hne hzero hu0 hu hsmall
  have hz : z = pa c u (∑' k : ℕ, u ^ (2 ^ k)) := by
    dsimp [z, ev, u]
    rw [lac_tail x hx n]
  have herr : ‖z - v‖ ≤ ‖u‖ ^ (2 ^ (2*m+3)) := by
    rw [hz, show v = pa c u (lac u (2*m+3)) from ep_eval c u]
    exact (pa_diff c hu.le (f_bound u hu) (l_bound u hu.le _)).trans
      (tail_bound u hu _)
  have he : ‖z-v‖ < ‖v‖ := by
    refine herr.trans_lt ?_
    rw [hv]
    refine (pow_le_pow_of_le_one hu0.le hu.le (show j + 1 ≤ 2 ^ (2*m+3) by omega)).trans_lt ?_
    rw [pow_succ, mul_comm (‖u‖ ^ j)]
    exact mul_lt_mul_of_pos_right hsmall (pow_pos hu0 _)
  have hzv : ‖z‖ = ‖v‖ := by
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne
    rw [sub_add_cancel, max_eq_right he.le] at e
    exact e
  constructor
  · exact norm_pos_iff.mp (by rw [hzv,hv]; positivity)
  · rw [hzv, hv]
    have hcap := IsUltrametricDist.norm_intCast_le_one ℂ_[p] (P.coeff j)
    have hb' := mul_le_of_le_one_left (pow_nonneg (norm_nonneg u) j) hcap
    simpa [u, norm_pow, ← pow_mul, Nat.mul_comm j] using hb'

end
end M258
end

/-! ## A product lower bound from the norm of an algebraic integer -/

section
namespace M258

noncomputable section

private theorem int_norm_product {p : ℕ} [Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    1 ≤ ‖(z : ℂ)‖ * ‖(z : ℂ_[p])‖ := by
  have hn : z.natAbs ≠ 0 := by simpa using hz
  have hq : (z.natAbs : ℚ) ≠ 0 := by exact_mod_cast hn
  have hpow : (p : ℝ) ^ padicValNat p z.natAbs ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (pow_padicValNat_dvd (p := p) (n := z.natAbs))
  have hpos : 0 < (p : ℝ) ^ padicValNat p z.natAbs :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hC : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
    rw [← norm_natAbs z, Complex.norm_natCast]
  have hcoe : ((z.natAbs : ℚ_[p]) : ℂ_[p]) = (z.natAbs : ℂ_[p]) := by
    change algebraMap ℚ_[p] ℂ_[p] _ = _
    exact map_natCast _ _
  have hP : ‖(z : ℂ_[p])‖ = ((p : ℝ) ^ padicValNat p z.natAbs)⁻¹ := by
    rw [← norm_natAbs z, ← hcoe, PadicComplex.norm_extends' p]
    calc
      ‖(z.natAbs : ℚ_[p])‖ = (padicNorm p (z.natAbs : ℚ) : ℝ) := by
        simpa only [Rat.cast_natCast] using Padic.eq_padicNorm (p := p) (z.natAbs : ℚ)
      _ = ((p : ℝ) ^ padicValNat p z.natAbs)⁻¹ := by
        rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_nat, Rat.cast_zpow,
          Rat.cast_natCast, zpow_neg, zpow_natCast]
  rw [hC, hP, ← div_eq_mul_inv]
  exact (le_div_iff₀ hpos).mpr (by simpa using hpow)

theorem product_lower {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (incl : K →ₐ[ℚ] ℂ_[p]) (x : K) (hx : x ≠ 0) (hI : IsIntegral ℤ x)
    (B : ℝ) (hB : 1 ≤ B) (hc : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B)
    (hp : ∀ σ : K →ₐ[ℚ] ℂ_[p], ‖σ x‖ ≤ B) :
    1 ≤ ‖incl x‖ * B ^ (2 * Module.finrank ℚ K) := by
  classical
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (Algebra.isIntegral_norm ℚ hI)
  have hz0 : z ≠ 0 := by
    intro h
    apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hx
    rw [← hz, h, map_zero]
  have hcEq : ‖(z : ℂ)‖ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
    rw [← norm_prod]
    congr 1
    rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ x, ← hz]
    simp
  have hpEq : ‖(z : ℂ_[p])‖ = ∏ σ : K →ₐ[ℚ] ℂ_[p], ‖σ x‖ := by
    rw [← norm_prod]
    congr 1
    rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] x, ← hz]
    simp
  have hcCard : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card ≤ Module.finrank ℚ K := by
    simpa [Nat.card_eq_fintype_card] using card_algHom_le_finrank ℚ K ℂ
  have hpCard : (Finset.univ.erase incl).card ≤ Module.finrank ℚ K := by
    refine (Finset.card_le_card (Finset.erase_subset incl Finset.univ)).trans ?_
    simpa [Nat.card_eq_fintype_card] using card_algHom_le_finrank ℚ K ℂ_[p]
  have hcLe : ‖(z : ℂ)‖ ≤ B ^ Module.finrank ℚ K := by
    rw [hcEq]
    calc
      _ ≤ ∏ σ : K →ₐ[ℚ] ℂ, B := Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun σ _ => hc σ)
      _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ hB hcCard
  have hpLe : ‖(z : ℂ_[p])‖ ≤ ‖incl x‖ * B ^ Module.finrank ℚ K := by
    rw [hpEq, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ incl), mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∏ σ ∈ Finset.univ.erase incl, B := Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun σ _ => hp σ)
      _ ≤ _ := by rw [Finset.prod_const]; exact pow_le_pow_right₀ hB hpCard
  refine (int_norm_product (p := p) z hz0).trans ?_
  calc
    _ ≤ B ^ Module.finrank ℚ K * (‖incl x‖ * B ^ Module.finrank ℚ K) :=
      mul_le_mul hcLe hpLe (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
    _ = _ := by rw [two_mul, pow_add]; ac_rfl

end
end M258
end

/-! ## Simultaneous denominators and bounds in every embedding -/

section
namespace M258
open scoped BigOperators

theorem scale_integral {K : Type} [Field K] [NumberField K] (x y : K) (D : ℕ)
    (hx : IsIntegral ℤ ((D : K) * x)) (hy : IsIntegral ℤ ((D : K) * y))
    {m : ℕ} (c : JX m → ℤ) (n : ℕ) :
    IsIntegral ℤ ((D : K) ^ (2*m*2^n) * ev c x y n) := by
  let M : ℕ := 2^n
  let d : K := D
  have hd : IsIntegral ℤ d := by
    simpa [d] using (isIntegral_intCast (B := K) (D : ℤ))
  have hs (j : ℕ) (hj : j ≤ M) (z : K) (hz : IsIntegral ℤ (d*z)) :
      IsIntegral ℤ (d^M * z^j) := by
    have heq : d^(M-j) * (d*z)^j = d^M * z^j := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    rw [← heq]
    exact (hd.pow (M-j)).mul (hz.pow j)
  have hM : 1 ≤ M := by change 0 < (2:ℕ)^n; positivity
  have hx' : IsIntegral ℤ (d^M * x^M) := hs M le_rfl x hx
  have hy' : IsIntegral ℤ (d^M * (y - lac x n)) := by
    rw [mul_sub, lac, Finset.mul_sum]
    apply (by simpa only [pow_one] using hs 1 hM y hy : IsIntegral ℤ (d^M * y)).sub
    apply IsIntegral.sum
    intro j hj
    apply hs _ _ x hx
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Finset.mem_range.mp hj))
  change IsIntegral ℤ (d^(2*m*M) * pa c (x^M) (y-lac x n))
  rw [pa, Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  have hi : i.1.val + i.2.val ≤ 2*m := by have := i.1.isLt; have := i.2.isLt; omega
  have he : (2*m - (i.1.val+i.2.val))*M + M*i.1.val + M*i.2.val = 2*m*M := by
    calc
      _ = ((2*m - (i.1.val+i.2.val)) + (i.1.val+i.2.val))*M := by ring
      _ = _ := by rw [Nat.sub_add_cancel hi]
  have heq :
      d ^ ((2*m - (i.1.val+i.2.val))*M) * (c i : K) *
        (d^M * x^M)^i.1.val * (d^M * (y-lac x n))^i.2.val =
      d^(2*m*M) * ((c i : K) * (x^M)^i.1.val * (y-lac x n)^i.2.val) := by
    simp only [mul_pow, ← pow_mul]
    rw [← he, pow_add, pow_add]
    ring
  rw [← heq]
  exact (((hd.pow ((2*m - (i.1.val+i.2.val))*M)).mul
      (isIntegral_intCast (B := K) (c i))).mul (hx'.pow i.1.val)).mul (hy'.pow i.2.val)

private theorem norm_nat_bound {K : Type} [NormedField K] (n : ℕ) :
    ‖(n : K)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ]
    calc
      ‖(n : K) + 1‖ ≤ ‖(n : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
      _ ≤ _ := by simpa using add_le_add_right ih 1

private theorem norm_int_bound {K : Type} [NormedField K] (n : ℤ) :
    ‖(n : K)‖ ≤ |(n : ℝ)| := by
  cases n with
  | ofNat n => simpa [abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] using (norm_nat_bound (K:=K) n)
  | negSucc n =>
    rw [Int.cast_negSucc, Int.cast_negSucc, norm_neg, abs_neg, abs_of_nonneg (by positivity)]
    simpa only [Nat.cast_succ] using (norm_nat_bound (K:=K) (n+1))

theorem ev_bound {K : Type} [NormedField K] (x y : K) (D : ℕ) (R : ℝ)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    {m : ℕ} (c : JX m → ℤ) (n : ℕ) :
    ‖(D : K) ^ (2*m*2^n) * ev c x y n‖ ≤
      (1 + ∑ i, |(c i : ℝ)|) * (D * (2*R)) ^ (2*m*2^n) := by
  let M : ℕ := 2^n
  change ‖(D : K)^(2*m*M) * pa c (x^M) (y-lac x n)‖ ≤ _
  have hM : 1 ≤ M := by change 0 < (2:ℕ)^n; positivity
  have hn (i : ℕ) : i+1 ≤ 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have h  (j : ℕ) (hj : j ≤ n) : ‖x^(2^j)‖ ≤ R^M := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans
      (pow_le_pow_right₀ hR (Nat.pow_le_pow_right (by decide) hj))
  have hx' : ‖x^M‖ ≤ (2*R)^M :=
    (h n le_rfl).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hy' : ‖y-lac x n‖ ≤ (2*R)^M := by
    have hlac : ‖lac x n‖ ≤ (n : ℝ)*R^M := by
      unfold lac
      calc
        _ ≤ ∑ j ∈ Finset.range n, ‖x^(2^j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, R^M :=
          Finset.sum_le_sum fun j hj => h j (Nat.le_of_lt (Finset.mem_range.mp hj))
        _ = _ := by simp
    calc
      _ ≤ ‖y‖ + ‖lac x n‖ := norm_sub_le _ _
      _ ≤ R^M + (n : ℝ)*R^M := add_le_add
        (hy.trans (by simpa using (pow_le_pow_right₀ hR hM))) hlac
      _ = ((n : ℝ)+1)*R^M := by ring
      _ ≤ (2:ℝ)^M * R^M := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (hn n).trans (Nat.le_of_succ_le (hn M))
      _ = _ := by rw [mul_pow]
  have hB : 1 ≤ (2*R)^M := one_le_pow₀ (by linarith)
  have hpa : ‖pa c (x^M) (y-lac x n)‖ ≤ (∑ i, |(c i : ℝ)|) * (2*R)^(2*m*M) := by
    unfold pa
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, norm_pow (x^M), norm_pow (y-lac x n)]
    have hi : i.1.val+i.2.val ≤ 2*m := by have := i.1.isLt; have := i.2.isLt; omega
    calc
      _ ≤ |(c i : ℝ)| * ((2*R)^M)^i.1.val * ((2*R)^M)^i.2.val := by
        exact mul_le_mul (mul_le_mul (norm_int_bound (c i))
          (pow_le_pow_left₀ (norm_nonneg _) hx' _) (by positivity) (abs_nonneg _))
          (pow_le_pow_left₀ (norm_nonneg _) hy' _) (by positivity) (by positivity)
      _ = |(c i : ℝ)| * ((2*R)^M)^(i.1.val+i.2.val) := by rw [pow_add]; ring
      _ ≤ |(c i : ℝ)| * ((2*R)^M)^(2*m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hi) (abs_nonneg _)
      _ = _ := by rw [← pow_mul, Nat.mul_comm M]
  rw [norm_mul, norm_pow, mul_pow]
  calc
    _ ≤ (D : ℝ)^(2*m*M) * ((∑ i, |(c i : ℝ)|) * (2*R)^(2*m*M)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_nat_bound D) _) hpa
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith

end M258
end

/-! ## Algebraic setup and the exponential comparison -/

section
open Filter
namespace M258
noncomputable section

theorem commonScale {K : Type} [Field K] [NumberField K] (x y : K) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ IsIntegral ℤ ((D : K) * y) := by
  classical
  have : Algebra.IsAlgebraic ℤ K := IsFractionRing.comap_isAlgebraic_iff.mpr (NumberField.isAlgebraic K)
  obtain ⟨d, hd, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ({x,y} : Finset K)
  have hfun (z : K) (hz : z ∈ ({x,y} : Finset K)) :
      IsIntegral ℤ ((d.natAbs : K) * z) := by
    have hd' := h z hz
    rw [zsmul_eq_mul] at hd'
    rw [Nat.cast_natAbs]
    rcases le_total 0 d with h0 | h0
    · rwa [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Int.cast_neg, neg_mul]
      exact hd'.neg
  exact ⟨_, Int.natAbs_pos.mpr hd, hfun x (by simp), hfun y (by simp)⟩

theorem boundEmbeddings (K L : Type) [Field K] [NumberField K] [NormedField L]
    [CharZero L] (x y : K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ σ : K →ₐ[ℚ] L, ‖σ x‖ ≤ R ∧ ‖σ y‖ ≤ R := by
  obtain ⟨r, hr⟩ := (Set.finite_range (fun σ : K →ₐ[ℚ] L => max ‖σ x‖ ‖σ y‖)).bddAbove
  refine ⟨max 1 r, le_max_left _ _, ?_⟩
  intro σ
  exact max_le_iff.mp ((hr (Set.mem_range_self σ)).trans (le_max_right _ _))

theorem map_scaled_ev {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (σ : K →ₐ[ℚ] L) (a b : K) (D : ℕ) {m : ℕ} (c : JX m → ℤ) (n : ℕ) :
    σ ((D : K) ^ (2*m*2^n) * ev c a b n) =
      (D : L) ^ (2*m*2^n) * ev c (σ a) (σ b) n := by
  simp only [ev, pa, lac, map_sum, map_mul, map_sub, map_pow, map_natCast, map_intCast]

theorem smallPower {r A : ℝ} (hr : 0 < r) (hr1 : r < 1) (hA : 1 ≤ A) (e : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (C : ℝ), 0 < C → ∀ j : ℕ, m*m ≤ j →
      ∀ᶠ n : ℕ in atTop, r ^ (j*2^n) * (C*A^(2*m*2^n)) ^ e < 1 := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul_const (A ^ (2*e))
  rw [zero_mul] at h
  obtain ⟨m, hm, ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))).exists
  refine ⟨m, hm, ?_⟩
  intro C hC j hj
  let B := r ^ m * A ^ (2*e)
  have hB : B < 1 := ht
  have hB0 : 0 < B := by unfold B; positivity
  have hBm : B^m < 1 := by
    simpa using pow_lt_pow_left₀ hB hB0.le hm.ne'
  have hN := (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hB0.le m) hBm).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  have hT := hN.const_mul (C^e)
  rw [mul_zero] at hT
  filter_upwards [hT.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with n hn
  calc
    _ ≤ r^(m*m*2^n) * (C*A^(2*m*2^n)) ^ e :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr.le hr1.le (Nat.mul_le_mul_right _ hj)) (by positivity)
    _ = C^e * (B^m)^(2^n) := by
      unfold B
      simp only [mul_pow, ← pow_mul]
      ring
    _ < 1 := hn

end
end M258
end

/-! ## The number field contradiction -/

section
namespace M258

private theorem impossible {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (ι : K →ₐ[ℚ] ℂ_[p]) (a b : K)
    (ha : 0 < ‖ι a‖) (ha1 : ‖ι a‖ < 1) (hb : ι b = ∑' j : ℕ, (ι a) ^ (2 ^ j)) :
    False := by
  classical
  obtain ⟨D, hD, hDa, hDb⟩ := commonScale a b
  obtain ⟨r, hr, hrc⟩ := boundEmbeddings K ℂ a b
  obtain ⟨s, _, hsp⟩ := boundEmbeddings K ℂ_[p] a b
  let R : ℝ := max r s
  have hR : 1 ≤ R := hr.trans (le_max_left _ _)
  let A : ℝ := D * (2*R)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ D from hD)) (by linarith)
  let e : ℕ := 2 * Module.finrank ℚ K
  obtain ⟨m, _, hm⟩ := smallPower ha ha1 hA e
  obtain ⟨c,j,hjm,hj,hne,hzero⟩ := auxiliary isolate m
  let C : ℝ := 1 + ∑ i, |(c i : ℝ)|
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hsmall := hm C (lt_of_lt_of_le zero_lt_one hC) j hjm
  have heval := sharp_eval (ι a) ha ha1 c j hj hne hzero
  rw [← hb] at heval
  obtain ⟨n, hn, hn0, hnu⟩ := (hsmall.and heval).exists
  let z := (D : K) ^ (2*m*2^n) * ev c a b n
  let B := C * A ^ (2*m*2^n)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA)
  have hz : z ≠ 0 := by
    intro h
    have hi := congrArg ι h
    unfold z at hi
    rw [map_scaled_ev, map_zero] at hi
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne')) hn0 hi
  have hlow : 1 ≤ ‖ι z‖ * B^e := by
    apply product_lower ι z hz (scale_integral a b D hDa hDb c n) B hB
    · intro σ
      unfold z
      rw [map_scaled_ev]
      exact ev_bound _ _ _ _ hR ((hrc σ).1.trans (le_max_left _ _))
        ((hrc σ).2.trans (le_max_left _ _)) c n
    · intro σ
      unfold z
      rw [map_scaled_ev]
      exact ev_bound _ _ _ _ hR ((hsp σ).1.trans (le_max_right _ _))
        ((hsp σ).2.trans (le_max_right _ _)) c n
  have hup : ‖ι z‖ ≤ ‖ι a‖ ^ (j*2^n) := by
    unfold z
    rw [map_scaled_ev, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] D))).trans hnu
  exact (not_lt_of_ge (hlow.trans (mul_le_mul_of_nonneg_right hup
    (pow_nonneg (zero_le_one.trans hB) _)))) hn

theorem main (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (ha : IsAlgebraic ℚ a)
    (hp : 0 < ‖a‖) (hlt : ‖a‖ < 1) :
    Transcendental ℚ (∑' j : ℕ, a ^ (2 ^ j)) := by
  intro hb
  let b := ∑' j : ℕ, a ^ (2 ^ j)
  let K := IntermediateField.adjoin ℚ ({a,b} : Set ℂ_[p])
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  have hnum : NumberField K := NumberField.of_module_finite ℚ K
  exact impossible K.val ⟨a, IntermediateField.mem_adjoin_pair_left ℚ a b⟩
    ⟨b, IntermediateField.mem_adjoin_pair_right ℚ a b⟩ hp hlt rfl

end M258
end

theorem OMA.solution : type_of% @OMA.S_mo_258314.main :=
  M258.main
