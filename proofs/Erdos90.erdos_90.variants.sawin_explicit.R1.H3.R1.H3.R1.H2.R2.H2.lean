import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2
import Mathlib

/-!
The ramification and inertia degree formula bounds the number of prime ideals above
each rational prime by the degree of the field. Give those prime ideals distinct
positions. Factoring a nonzero ideal and recording its rational primes at the assigned
positions gives a tuple of positive integers. The tuple recovers the ideal, and its
entries multiply to at most the ideal norm. Summing gives the zeta bound.
-/

open scoped BigOperators
open Ideal NumberField Module UniqueFactorizationMonoid Finset

noncomputable section
namespace ZetaBound

private abbrev Atom (F : Type*) [Field F] [NumberField F] :=
  {P : Ideal (𝓞 F) // Prime P}

variable {F : Type*} [Field F] [NumberField F]

private def below (P : Atom F) : Nat.Primes := by
  letI : P.1.IsPrime := Ideal.isPrime_of_prime P.2
  letI : NeZero P.1 := ⟨P.2.ne_zero⟩
  exact ⟨(P.1.under ℤ).absNorm, Nat.absNorm_under_prime P.1⟩

private def abovePrime (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) :=
  (Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 F)

private lemma mem_over (P : Atom F) : P.1 ∈ abovePrime F (below P) :=
  ⟨Ideal.isPrime_of_prime P.2, Int.liesOver_span_absNorm P.1⟩

/-- Each prime above p contributes at least one to the degree formula. -/
private def indexOver (p : Nat.Primes) : ↥(abovePrime F p) ↪ Fin (finrank ℚ F) := by
  classical
  let : Fact p.1.Prime := ⟨p.2⟩
  let q : Ideal ℤ := Ideal.span {(p.1 : ℤ)}
  let : q.IsMaximal := inferInstanceAs (Ideal.span {(p.1 : ℤ)}).IsMaximal
  have h : Fintype.card (q.primesOver (𝓞 F)) ≤ finrank ℚ F := calc
    _ = ∑ _ : q.primesOver (𝓞 F), 1 := by simp
    _ ≤ ∑ u : q.primesOver (𝓞 F), u.1.ramificationIdx ℤ * u.1.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro u _
      let : u.1.IsPrime := u.2.1
      exact Nat.mul_pos (by apply Ideal.ramificationIdx_pos) (by apply Ideal.inertiaDeg_pos)
    _ = _ := (Ideal.sum_ramification_inertia_eq_finrank q (𝓞 F)).trans (RingOfIntegers.rank F)
  exact (Fintype.equivFin (q.primesOver (𝓞 F))).toEmbedding.trans (Fin.castLEEmb h)

private def label (P : Atom F) : Fin (finrank ℚ F) × Nat.Primes :=
  (indexOver (below P) ⟨P.1, mem_over P⟩, below P)

private lemma same_index {p q : Nat.Primes} {A B : Ideal (𝓞 F)}
    (ha : A ∈ abovePrime F p) (hb : B ∈ abovePrime F q) (ep : p = q)
    (ei : indexOver p ⟨A,ha⟩ = indexOver q ⟨B,hb⟩) : A = B := by
  subst q
  exact congrArg Subtype.val ((indexOver p).injective ei)

private lemma label_injective : Function.Injective (label (F := F)) := by
  intro A B h
  exact Subtype.ext (same_index (mem_over A) (mem_over B) (congrArg Prod.snd h)
    (congrArg Prod.fst h))

private lemma below_le_norm (P : Atom F) : (below P : ℕ) ≤ P.1.absNorm := by
  apply Nat.le_of_dvd
  · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.2.ne_zero)
  · exact Int.absNorm_under_dvd_absNorm P.1

private def atoms (I : Ideal (𝓞 F)) : Multiset (Atom F) :=
  (normalizedFactors I).attach.map fun p => ⟨p.1, prime_of_normalized_factor _ p.2⟩

private lemma atoms_map (I : Ideal (𝓞 F)) :
    (atoms I).map Subtype.val = normalizedFactors I := by
  simp [atoms, Multiset.map_map]

private lemma atoms_prod (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ((atoms I).map Subtype.val).prod = I := by
  rw [atoms_map, Ideal.prod_normalizedFactors_eq_self hI]

private def entries {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : Multiset ℕ :=
  (m.filter (fun a => a.1 = i)).map fun a => a.2.1

private def column {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) : ℕ :=
  (entries m i).prod

private lemma entries_count {d : ℕ} (m : Multiset (Fin d × Nat.Primes))
    (i : Fin d) (p : Nat.Primes) : (entries m i).count p.1 = m.count (i,p) := by
  induction m using Multiset.induction_on with
  | empty => simp [entries]
  | cons a m ih =>
    obtain ⟨j,q⟩ := a
    by_cases hi : j = i
    · subst j
      by_cases hp : q = p
      · subst q
        simpa [entries, Multiset.count_cons] using ih
      · have hn : q.1 ≠ p.1 := fun h => hp (Subtype.ext h)
        simpa [entries, Multiset.count_cons, hp, Ne.symm hp, hn, Ne.symm hn] using ih
    · simpa [entries, Multiset.count_cons, hi, Ne.symm hi] using ih

/-- Factoring a coordinate recovers the primes recorded in that position. -/
private lemma decode {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    normalizedFactors (column m i) = entries m i := by
  apply normalizedFactors_prod_of_prime
  intro n hn
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hn
  exact a.2.2.prime

private lemma column_injective {d : ℕ} : Function.Injective (@column d) := by
  intro u v h
  apply Multiset.ext.mpr
  rintro ⟨i,p⟩
  rw [← entries_count u i p, ← entries_count v i p, ← decode, ← decode, congrFun h i]

private lemma column_cons {d : ℕ} (a : Fin d × Nat.Primes)
    (m : Multiset (Fin d × Nat.Primes)) (i : Fin d) :
    column (a ::ₘ m) i = (if a.1 = i then a.2.1 else 1) * column m i := by
  by_cases h : a.1 = i <;> simp [column, entries, h]

private lemma column_prod {d : ℕ} (m : Multiset (Fin d × Nat.Primes)) :
    (∏ i, column m i) = (m.map fun a => a.2.1).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [column, entries]
  | cons a m ih =>
    simp only [column_cons, Finset.prod_mul_distrib, ih, Multiset.map_cons, Multiset.prod_cons]
    simp

private def tuple (I : Ideal (𝓞 F)) : Fin (finrank ℚ F) → ℕ :=
  column ((atoms I).map label)

private lemma tuple_inj : Set.InjOn (tuple (F := F)) {I | I ≠ ⊥} := by
  intro I hi J hj h
  have h1 := column_injective h
  have h2 := Multiset.map_injective label_injective h1
  exact (atoms_prod I hi).symm.trans ((congrArg (fun m : Multiset (Atom F) =>
    (m.map Subtype.val).prod) h2).trans (atoms_prod J hj))

private lemma tuple_prod_le (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    (∏ i, tuple I i) ≤ I.absNorm := by
  rw [tuple, column_prod, Multiset.map_map]
  have bound (m : Multiset (Atom F)) :
      (m.map fun P => (below P : ℕ)).prod ≤ (m.map fun P => P.1.absNorm).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons P m ih => simpa only [Multiset.map_cons, Multiset.prod_cons] using
        Nat.mul_le_mul (below_le_norm P) ih
  apply (bound (atoms I)).trans_eq
  calc
    _ = Ideal.absNorm (((atoms I).map Subtype.val).prod) := by
      rw [map_multiset_prod, Multiset.map_map]
      rfl
    _ = I.absNorm := congrArg (fun J : Ideal (𝓞 F) => J.absNorm) (atoms_prod I hI)

private lemma tuple_pos (I : Ideal (𝓞 F)) (i : Fin (finrank ℚ F)) :
    0 < tuple I i := by
  change 0 < (entries _ _).prod
  apply Nat.pos_of_ne_zero
  rw [Ne, Multiset.prod_eq_zero_iff]
  rintro h
  obtain ⟨a, _, e⟩ := Multiset.mem_map.mp h
  exact a.2.2.ne_zero e

private lemma tuple_sum (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable w)
    (d : ℕ) : HasSum (fun a : Fin d → ℕ => ∏ i, w (a i)) ((∑' n, w n) ^ d) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let v (a : Fin d → ℕ) := ∏ i, w (a i)
    have hv : ∀ a, 0 ≤ v a := fun a => Finset.prod_nonneg fun i _ => hw (a i)
    have vv : Summable v := ih.summable
    have hm : Summable (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2) :=
      Summable.mul_of_nonneg (f := w) (g := v) hs vv hw hv
    have mixed : HasSum (fun x : ℕ × (Fin d → ℕ) => w x.1 * v x.2)
        ((∑' n, w n) * (∑' n, w n) ^ d) := hs.hasSum.mul ih hm
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff.mp
    apply mixed.congr_fun
    rintro ⟨x,a⟩
    change (∏ i : Fin (d+1), w (Fin.consEquiv (fun _ : Fin (d+1) => ℕ) (x,a) i)) = w x * ∏ i, w (a i)
    rw [Fin.prod_univ_succ] <;> rfl

private abbrev NonzeroIdeal (F : Type*) [Field F] [NumberField F] :=
  {I : Ideal (𝓞 F) // I ≠ ⊥}

private def idealNorm (I : NonzeroIdeal F) : ℕ := I.1.absNorm

private def fiberEquiv {n : ℕ} (hn : n ≠ 0) :
    (idealNorm (F := F) ⁻¹' {n}) ≃ {I : Ideal (𝓞 F) // I.absNorm = n} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, fun h => hn (by rw [← x.2, h, Ideal.absNorm_bot])⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma zeta_eq_weighted (t : ℝ) (ht : 0 < t) :
    (dedekindZeta F (1+(t:ℂ))).re =
      ∑' n : ℕ, (Nat.card {I : Ideal (𝓞 F) // I.absNorm = n} : ℝ) * (n:ℝ)^(-(1+t)) := by
  have e : dedekindZeta F (1+(t:ℂ)) =
      ((∑' n : ℕ, (Nat.card {I : Ideal (𝓞 F) // I.absNorm = n} : ℝ) *
        (n:ℝ)^(-(1+t)) : ℝ) : ℂ) := by
    rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases h : n = 0
    · subst n
      simp only [LSeries.term_zero, Nat.cast_zero, Real.zero_rpow (by linarith : -(1+t) ≠ 0),
        mul_zero, Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero h, Complex.ofReal_mul, Real.rpow_neg (Nat.cast_nonneg n),
          Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      simp [div_eq_mul_inv]
  exact congrArg Complex.re e

/-- Group the ideal series by norm and compare it with a product of positive series. -/
private lemma zeta_bound (t : ℝ) (ht : 0 < t) :
    (dedekindZeta F (1+(t:ℂ))).re ≤ (∑' n : ℕ, (n:ℝ)^(-(1+t))) ^ finrank ℚ F := by
  let w (n : ℕ) : ℝ := (n:ℝ)^(-(1+t))
  have wn (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ws : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  let W (a : Fin (finrank ℚ F) → ℕ) : ℝ := ∏ i, w (a i)
  have wn' (a : Fin (finrank ℚ F) → ℕ) : 0 ≤ W a := Finset.prod_nonneg fun i _ => wn (a i)
  have hW := tuple_sum w wn ws (finrank ℚ F)
  let e (I : NonzeroIdeal F) := tuple I.1
  have inj : Function.Injective e := fun I J h => Subtype.ext (tuple_inj I.2 J.2 h)
  have pos (I : NonzeroIdeal F) : 0 < ∏ i, tuple I.1 i :=
    Finset.prod_pos fun i _ => tuple_pos I.1 i
  have compare (I : NonzeroIdeal F) : w (idealNorm I) ≤ W (e I) := by
    change (_ : ℝ)^(-(1+t)) ≤ ∏ i, (tuple I.1 i : ℝ)^(-(1+t))
    rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _, ← Nat.cast_prod]
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast pos I
    · exact_mod_cast tuple_prod_le I.1 I.2
    · linarith
  have he : Summable (W ∘ e) := hW.summable.comp_injective inj
  have hs : Summable (fun I : NonzeroIdeal F => w (idealNorm I)) :=
    .of_nonneg_of_le (fun I => wn _) compare he
  have grouping := hs.hasSum.tsum_fiberwise (idealNorm (F := F))
  have terms (n : ℕ) :
      (∑' I : (idealNorm (F := F) ⁻¹' {n}), w (idealNorm I.1)) =
        (Nat.card {I : Ideal (𝓞 F) // I.absNorm = n} : ℝ) * w n := by
    calc
      _ = ∑' _ : (idealNorm (F := F) ⁻¹' {n}), w n :=
        tsum_congr fun I => congrArg w I.2
      _ = _ := by
        rw [tsum_const, nsmul_eq_mul]
        by_cases hn : n = 0
        · subst n
          have h0 : w 0 = 0 := by
            simp only [w, Nat.cast_zero, Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
          rw [h0, mul_zero, mul_zero]
        · rw [Nat.card_congr (fiberEquiv (F := F) hn)]
  rw [zeta_eq_weighted t ht]
  calc
    _ = ∑' I : NonzeroIdeal F, w (idealNorm I) :=
      (grouping.congr_fun (fun n => (terms n).symm)).tsum_eq
    _ ≤ tsum (W ∘ e) := hs.tsum_le_tsum compare he
    _ ≤ tsum W := tsum_comp_le_tsum_of_inj hW.summable wn' inj
    _ = _ := hW.tsum_eq

end ZetaBound

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2.H2 := by
  intro F _ _ _ t ht
  rw [OMA.Louboutin.zeta_series ht]
  exact ZetaBound.zeta_bound (F := F) t ht
