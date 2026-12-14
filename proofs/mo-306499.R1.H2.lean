import OMAReductions.R_mo_306499_R1

/-! A constant exponent along an orbit forces a repeated value. -/

open Finset Function

private theorem primitive_ge_two {a : ℕ} (primitive : ∀ b k : ℕ, b ^ k = a → k = 1) :
    2 ≤ a := by
  by_contra hn
  have ha : a = 0 ∨ a = 1 := by omega
  rcases ha with rfl | rfl
  · have h := primitive 0 2 (by decide)
    omega
  · have h := primitive 1 0 (by decide)
    omega

private theorem split_product {a g : ℕ} (ha : 2 ≤ a) (hg : g < a) (hg0 : 0 < g) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (a ^ ·), x) =
      (∏ x ∈ g.divisors, x) * a ^ (∑ x ∈ g.properDivisors, x) := by
  have disj : Disjoint g.divisors (g.properDivisors.image (a ^ ·)) := by
    refine disjoint_left.mpr ?_
    intro x hd hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    have ep := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp he).1 hg0
    have ge := Nat.le_of_dvd hg0 (Nat.dvd_of_mem_divisors hd)
    have hg' : a ≤ a ^ e := le_self_pow (by omega) ep.ne'
    omega
  rw [prod_union disj, prod_image (Nat.pow_right_injective ha).injOn, Finset.prod_pow_eq_pow_sum]

private theorem product_divisor_valuation (g : ℕ) (hg : 1 < g) :
    ∃ p, p.Prime ∧ 0 < (∏ x ∈ g.divisors, x).factorization p ∧
      (∏ x ∈ g.divisors, x).factorization p < g := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  let P := ∏ x ∈ g.divisors, x
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun x hx => (Nat.pos_of_mem_divisors hx).ne')
  have hfact : P ∣ g.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hx,
        Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx))⟩)
  have hpP : p ∣ P := hpd.trans (Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr
    ⟨dvd_rfl, by omega⟩))
  refine ⟨p, hp, hp.factorization_pos_of_dvd hP hpP, ?_⟩
  have hh := Nat.factorization_le_iff_dvd hP g.factorial_ne_zero |>.mpr hfact
  have hlt : g.factorial.factorization p < g := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def g.factorial hp]
    exact padicValNat_factorial_lt_of_ne_zero p (by omega)
  exact lt_of_le_of_lt (hh p) hlt

private theorem recurrence_diff {g s c : ℕ} {x : ℕ → ℕ}
    (h : ∀ k, g * x (k+1) = c + s * x k) (k : ℕ) :
    g * Nat.dist (x (k+2)) (x (k+1)) = s * Nat.dist (x (k+1)) (x k) := by
  rw [← Nat.dist_mul_left, ← Nat.dist_mul_left, show k+2=k+1+1 by omega, h (k+1), h k]
  exact Nat.dist_add_add_left _ _ _

private theorem denominator_forces_constant {g s : ℕ} (hg : 0 < g) (hdvd : ¬ g ∣ s)
    (d : ℕ → ℕ) (h : ∀ k, g * d (k+1) = s * d k) :
    d 0 = 0 := by
  let c := g.gcd s
  let G := g / c
  let S := s / c
  have hc : 0 < c := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hg.ne')
  have hG : G*c = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g s)
  have hS : S*c = s := Nat.div_mul_cancel (Nat.gcd_dvd_right g s)
  have hcp : G.Coprime S := Nat.coprime_div_gcd_div_gcd hc
  have hg2 : 2 ≤ G := by
    by_contra! he
    interval_cases G
    · simp_all
    · have hh : c = g := by simpa using hG
      exact hdvd (hh ▸ (show c ∣ s from Nat.gcd_dvd_right g s))
  have hstep (k : ℕ) : G * d (k+1) = S * d k := by
    apply Nat.mul_right_cancel hc
    calc
      (G * d (k+1))*c = (G*c)*d (k+1) := by ring
      _ = (S*c)*d k := by rw [hG,hS,h]
      _ = (S*d k)*c := by ring
  have hall (k : ℕ) : G^k * d k = S^k * d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          G^k.succ * d k.succ = G^k * (G*d (k+1)) := by rw [pow_succ,mul_assoc]
          _ = S * (G^k * d k) := by rw [hstep]; ring
          _ = S^k.succ * d 0 := by rw [ih,pow_succ]; ring
  by_contra hne
  have hbig := d 0 |>.lt_two_pow_self
  have hsmall : G ^ (d 0) ≤ d 0 := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
    exact ((hcp.pow _ _).dvd_of_dvd_mul_left
      ⟨d (d 0), (hall (d 0)).symm⟩)
  exact (not_le_of_gt (hbig.trans_le (Nat.pow_le_pow_left hg2 _))) hsmall

private theorem orbit_inj (f : ℕ → ℕ) (n : ℕ)
    (h : ¬ ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n) :
    Injective (fun k : ℕ => f^[k] n) := by
  intro i j heq
  rcases lt_trichotomy i j with hij | hEq | hji
  · exfalso
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hij.le
    exact h ⟨i, p, by omega, by rw [←hp]; exact heq.symm⟩
  · exact hEq
  · exfalso
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hji.le
    exact h ⟨j, p, by omega, by rw [←hp]; exact heq⟩

private theorem stationaryPowers (f : ℕ → ℕ)
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (a ^ ·), x)
    (n : ℕ) (h : ∃ K g : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) :
    ∃ k p : ℕ, 0 < p ∧ f^[k+p] n = f^[k] n := by
  by_contra noRepeat
  have hn := orbit_inj f n noRepeat
  obtain ⟨K,g,hroots⟩ := h
  have every (i : ℕ) := hroots (K+i) (Nat.le_add_right _ _)
  choose a primitive ha using every
  have a_inj : Injective a := by
    intro i j hh
    have he : f^[K+i] n = f^[K+j] n := (ha i).trans ((congrArg (· ^ g) hh).trans (ha j).symm)
    exact Nat.add_left_cancel (hn he)
  have fg0 : g ≠ 0 := by
    intro hg
    have h₀ : f^[K+0] n = 1 := by rw [ha 0, hg, pow_zero]
    have h₁ : f^[K+1] n = 1 := by simp [ha 1,hg]
    exact Nat.ne_of_lt (Nat.lt_add_one K) (by simpa using hn (h₀.trans h₁.symm))
  have finite : {k : ℕ | a k ≤ g}.Finite := (Set.finite_Iic g).preimage a_inj.injOn
  obtain ⟨B,hB⟩ := finite.bddAbove
  let u : ℕ → ℕ := fun i => a (B+1+i)
  have ularge (i : ℕ) : g < u i := by
    by_contra! hb
    have hle := hB (show B+1+i ∈ {k : ℕ | a k ≤ g} from hb)
    omega
  have u2 (i : ℕ) : 2 ≤ u i := primitive_ge_two (primitive (B+1+i))
  let P := ∏ x ∈ g.divisors, x
  let S := ∑ x ∈ g.properDivisors, x
  have hstep (i : ℕ) : u (i+1) ^ g = P * u i ^ S := by
    calc
      u (i+1) ^ g = f^[K+(B+1+(i+1))] n := (ha _).symm
      _ = f (u i ^ g) := by
        rw [show K+(B+1+(i+1)) = (K+(B+1+i)).succ by omega, Function.iterate_succ_apply', ha]
      _ = P * u i ^ S := (hf (u i) g (primitive _)).trans
        (split_product (u2 i) (ularge i) (Nat.pos_of_ne_zero fg0))
  have fg : 1 < g := by
    by_contra! h
    have eg : g = 1 := by omega
    have h' := hstep 0
    simp [P,S,eg] at h'
    have hlarge := u2 1
    omega
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (Nat.pos_of_mem_divisors hx).ne')
  have recurr (p i : ℕ) :
      g * (u (i+1)).factorization p = P.factorization p + S * (u i).factorization p := by
    have heq := congrArg (fun x : ℕ => x.factorization p) (hstep i)
    rw [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ (by have hh := u2 i; omega)),
      Nat.factorization_pow] at heq
    simpa using heq
  by_cases hs : g ∣ S
  · obtain ⟨q, _, hpositive, hlt⟩ := product_divisor_valuation g fg
    have heq := congrArg (· % g) (recurr q 0)
    have hs' : S % g = 0 := Nat.mod_eq_zero_of_dvd hs
    simp only [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod S, hs', zero_mul,
      Nat.zero_mod, add_zero, Nat.mod_mod] at heq
    rw [Nat.mod_eq_of_lt hlt] at heq
    omega
  · have hu01 : u 1 = u 0 := by
      apply Nat.eq_of_factorization_eq (by have ht := u2 1; omega) (by have ht := u2 0; omega)
      intro p
      have hz := denominator_forces_constant (Nat.pos_of_ne_zero fg0) hs
        (fun i => Nat.dist ((u (i+1)).factorization p) ((u i).factorization p))
        (fun k => by
          simpa only [show k+1+1=k+2 by omega] using
            (recurrence_diff (x := fun i => (u i).factorization p) (recurr p) k))
      change Nat.dist ((u 1).factorization p) ((u 0).factorization p) = 0 at hz
      simp only [Nat.dist] at hz
      omega
    change a (B+1+1) = a (B+1+0) at hu01
    have hbad := a_inj hu01
    omega

theorem OMA.solution : OMA.R_mo_306499_R1.H2 := by
  intro f hf n _ hn
  exact stationaryPowers f hf n hn
