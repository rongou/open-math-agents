import OMAStatements.S_mo_347464
import Mathlib

/-!
Fix two even indices a < c from opposite sides of the equation.
Write P/Q = 1/(a²-1) - 1/(c²-1) in lowest terms. The remaining two
denominators B and D satisfy (Q-PD)(Q+PB) = Q². The first factor is
positive and at most Q-P(c²-1) if c ≤ d. This leaves one divisor for
the diagonal case and a finite list of smaller divisors for the strict case.
-/

namespace OMA.R_mo_347464_R2

/-- For c=d the first factor has a prescribed value. -/
def H1 : Prop :=
  let den (n : ℕ) : ℤ := (n : ℤ)^2 - 1
  let term (n : ℕ) : ℚ := 1 / (den n : ℚ)
  let gap (a c : ℕ) : ℚ := term a - term c
  let fits (p r : ℤ) : Prop := p ∣ r ∧ ∃ n : ℕ, 2 ≤ n ∧ Even n ∧ den n = r / p
  ∀ a c : ℕ, 2 ≤ a → a < c → Even a → Even c →
  let p := (gap a c).num
  let q : ℤ := (gap a c).den
  let u := q - p * den c
  0 < u → u ∣ q^2 → ¬ fits p (q^2 / u - q)

/-- For c<d it is enough to test proper divisors below the diagonal cutoff. -/
def H2 : Prop :=
  let den (n : ℕ) : ℤ := (n : ℤ)^2 - 1
  let term (n : ℕ) : ℚ := 1 / (den n : ℚ)
  let gap (a c : ℕ) : ℚ := term a - term c
  let fits (p r : ℤ) : Prop := p ∣ r ∧ ∃ n : ℕ, 2 ≤ n ∧ Even n ∧ den n = r / p
  ∀ a c : ℕ, 2 ≤ a → a < c → Even a → Even c →
  let p := (gap a c).num
  let q : ℤ := (gap a c).den
  ∀ u : ℤ, 0 < u → u < q - p * den c → u ∣ q^2 →
    fits p (q - u) → ¬ fits p (q^2 / u - q)

/-- The factor identity is reversible whenever the gap numerator is nonzero. -/
theorem factor_iff (p q B D : ℤ) (hp : p ≠ 0) :
    (q - p*D) * (q + p*B) = q^2 ↔ p*(B*D) = (B-D)*q := by
  constructor
  · intro h
    have h' : p * (p*(B*D) - (B-D)*q) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hp)
  · intro h
    linear_combination -p * h

/-- Both directions of the fixed-gap equation for positive denominators. -/
theorem gap_iff (s t : ℚ) (B D : ℤ) (hB : 0 < B) (hD : 0 < D) :
    s + 1/(B : ℚ) = t + 1/(D : ℚ) ↔
      (s-t).num * (B*D) = (B-D) * ((s-t).den : ℤ) := by
  have nB : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have nD : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have nQ : ((s-t).den : ℚ) ≠ 0 := by exact_mod_cast (s-t).den_ne_zero
  have frac : 1/(D : ℚ) - 1/(B : ℚ) = ((B : ℚ)-D)/(B*D) := by field_simp
  calc
    _ ↔ s-t = 1/(D : ℚ) - 1/(B : ℚ) := by constructor <;> intro h <;> linarith
    _ ↔ ((s-t).num : ℚ)/(s-t).den = ((B : ℚ)-D)/(B*D) := by rw [Rat.num_div_den, frac]
    _ ↔ _ := by rw [div_eq_div_iff nQ (mul_ne_zero nB nD)]; norm_cast

/-- Every divisor that passes the two recovery tests gives an actual equality. -/
theorem reconstruct (s t : ℚ) (B D u : ℤ) (hst : t < s) (hB : 0 < B) (hD : 0 < D) :
    let p := (s-t).num
    let q : ℤ := (s-t).den
    u ∣ q^2 → p*D = q-u → p*B = q^2/u-q →
    s + 1/(B : ℚ) = t + 1/(D : ℚ) := by
  intro p q hu hleft hright
  apply (gap_iff s t B D hB hD).2
  apply (factor_iff p q B D (Rat.num_pos.mpr (sub_pos.mpr hst)).ne').1
  have l : q-p*D = u := by omega
  have r : q+p*B = q^2/u := by omega
  rw [l, r, mul_comm, Int.ediv_mul_cancel hu]

/-- With signed coordinates subject to b=a+c+d, any nontrivial solution
is primitive: a common divisor m≥2 would force m² to divide 2. -/
theorem signed_additive {a b c d m : ℤ} (hm : 2 ≤ m)
    (ma : m ∣ a) (mc : m ∣ c) (md : m ∣ d)
    (hs : b = a+c+d)
    (he : ((a^2-1)+(b^2-1))*(c^2-1)*(d^2-1) =
      ((c^2-1)+(d^2-1))*(a^2-1)*(b^2-1)) : a = -c ∨ a = -d := by
  subst b
  let F := a*(a+c+d)*(c^2+d^2-2) - c*d*((c+d)^2-2) + 2
  have hf : (a+c)*(a+d)*F = 0 := by
    dsimp [F]
    linear_combination -he
  have hn : F ≠ 0 := by
    rintro hz
    obtain ⟨i, hi⟩ := ma
    obtain ⟨j, hj⟩ := mc
    obtain ⟨k, hk⟩ := md
    have hsq : m^2 ∣ F-2 := by
      refine ⟨i*(i+j+k)*(c^2+d^2-2) - j*k*((c+d)^2-2), ?_⟩
      dsimp [F]
      rw [hi, hj, hk]
      ring
    have htwo : m^2 ∣ (2 : ℤ) := by simpa [hz] using hsq
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) htwo
    nlinarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn) with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem additive_primitive {a b c d m : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hd : 2 ≤ d) (hm : 2 ≤ m) (ma : m ∣ a) (mc : m ∣ c) (md : m ∣ d)
    (hs : b = a+c+d) :
    let den (n : ℕ) : ℤ := (n : ℤ)^2 - 1
    let term (n : ℕ) : ℚ := 1 / (den n : ℚ)
    term a + term b = term c + term d → False := by
  intro den term h
  have nz (n : ℕ) (hn : 2 ≤ n) : (den n : ℚ) ≠ 0 := by
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hz : 0 < den n := by dsimp [den]; nlinarith
    exact_mod_cast hz.ne' 
  have he : ((den a : ℚ) + den b) * den c * den d =
      ((den c : ℚ) + den d) * den a * den b := by
    unfold term at h
    field_simp [nz a ha, nz b hb, nz c hc, nz d hd] at h
    linear_combination h
  have he' : (den a + den b) * den c * den d = (den c + den d) * den a * den b := by
    exact_mod_cast he
  have hic : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hid : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hia : (2 : ℤ) ≤ a := by exact_mod_cast ha
  rcases signed_additive (m := (m : ℤ)) (a := (a : ℤ)) (c := (c : ℤ))
      (d := (d : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast ma)
      (by exact_mod_cast mc) (by exact_mod_cast md) (by exact_mod_cast hs) he' with h' | h'
  all_goals omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_347464.main := by
  let den (n : ℕ) : ℤ := (n : ℤ)^2 - 1
  let term (n : ℕ) : ℚ := 1 / (den n : ℚ)
  let gap (a c : ℕ) : ℚ := term a - term c
  let fits (p r : ℤ) : Prop := p ∣ r ∧ ∃ n : ℕ, 2 ≤ n ∧ Even n ∧ den n = r / p
  have den_pos {n : ℕ} (hn : 2 ≤ n) : 0 < den n := by
    have h : (2 : ℤ) ≤ n := by exact_mod_cast hn
    unfold den
    nlinarith
  have den_lt {a c : ℕ} (hac : a < c) : den a < den c := by
    have h : (a : ℤ) < c := by exact_mod_cast hac
    have ha : (0 : ℤ) ≤ a := by positivity
    unfold den
    nlinarith
  have term_gt {a c : ℕ} (ha : 2 ≤ a) (hac : a < c) : term c < term a := by
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast den_pos ha
    · exact_mod_cast den_lt hac
  have term_injective {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
      (h : term b = term d) : b = d := by
    rcases lt_trichotomy b d with h' | h' | h'
    · exact ((term_gt hb h').ne h.symm).elim
    · exact h'
    · exact ((term_gt hd h').ne h).elim
  have fits_mul {n : ℕ} {p : ℤ} (hp : 0 < p) (hn : 2 ≤ n) (he : Even n) :
      fits p (p * den n) := by
    exact ⟨dvd_mul_right _ _, n, hn, he, by simp [hp.ne']⟩
  have ordered {a b c d : ℕ} (h1 : H1) (h2 : H2)
      (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : 2 ≤ d) (hac : a < c) (hcd : c ≤ d)
      (ea : Even a) (eb : Even b) (ec : Even c) (ed : Even d)
      (h : term a + term b = term c + term d) : False := by
    let p := (gap a c).num
    let q : ℤ := (gap a c).den
    let u := q - p * den d
    let v := q + p * den b
    have hp : 0 < p := Rat.num_pos.mpr (sub_pos.mpr (term_gt ha hac))
    have hq : 0 < q := Int.natCast_pos.mpr (gap a c).den_pos
    have hv : 0 < v := add_pos hq (mul_pos hp (den_pos hb))
    have prod : u * v = q^2 := (factor_iff _ _ _ _ hp.ne').2 ((gap_iff (term a) (term c) (den b) (den d) (den_pos hb) (den_pos hd)).1 h)
    have hu : 0 < u := by
      apply pos_of_mul_pos_left _ hv.le
      rw [prod]
      exact sq_pos_of_pos hq
    have hdiv : u ∣ q^2 := ⟨v, prod.symm⟩
    have hquot : q^2 / u = v := by rw [← prod, Int.mul_ediv_cancel_left _ hu.ne']
    have fb : fits p (q^2 / u - q) := by
      rw [hquot]; change fits p (q + p * den b - q)
      simpa using fits_mul hp hb eb
    rcases eq_or_lt_of_le hcd with heq | hlt
    · subst d
      exact h1 a c ha hac ea ec hu hdiv fb
    · have hbound : u < q - p * den c := sub_lt_sub_left (mul_lt_mul_of_pos_left (den_lt hlt) hp) q
      have fd : fits p (q-u) := by
        change fits p (q - (q - p * den d))
        simpa using fits_mul hp hd ed
      exact h2 a c ha hac ea ec u hu hbound hdiv fd fb
  intro h1 h2 a b c d ha hb hc hd ea eb ec ed h
  replace h : term a + term b = term c + term d := by simpa [term, den] using h
  wlog hab : a ≤ b generalizing a b c d
  · have h' := this b a c d hb ha hc hd eb ea ec ed (by linarith) (by omega)
    tauto
  wlog hcd : c ≤ d generalizing a b c d
  · have h' := this a b d c ha hb hd hc ea eb ed ec (by linarith) hab (by omega)
    tauto
  rcases lt_trichotomy a c with hac | hac | hca
  · exact (ordered h1 h2 ha hb hd hac hcd ea eb ec ed h).elim
  · subst c
    exact Or.inl ⟨rfl, term_injective hb hd (by linarith)⟩
  · exact (ordered h1 h2 hc hd hb hca hab ec ed ea eb h.symm).elim

end OMA.R_mo_347464_R2
