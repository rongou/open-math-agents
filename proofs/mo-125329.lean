import OMAStatements.S_mo_125329

namespace OMA.P_mo_125329

open OMA.S_mo_125329

private lemma pow_mem_ideal_of_pos {R : Type} [CommRing R] {I : Ideal R} {x : R}
    {k : ℕ} (hk : 0 < k) (hx : x ∈ I) : x ^ k ∈ I := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
  rw [pow_succ]
  exact I.mul_mem_left _ hx

private lemma pow_p_pow_lift {R : Type} [CommRing R] {p n N : ℕ} (h : n ≤ N) (x : R) :
    (x ^ (p ^ n)) ^ (p ^ (N - n)) = x ^ (p ^ N) := by
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h]

/-- Part 1a: Pullback along an F-isomorphism reflects and preserves inclusion of prime ideals. -/
private lemma comap_le_iff_of_fIso {p : ℕ} (hp : p.Prime)
    {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : IsFIsomorphism p φ)
    (Q₁ Q₂ : Ideal S) (hQ₂ : Q₂.IsPrime) :
    Ideal.comap φ Q₁ ≤ Ideal.comap φ Q₂ ↔ Q₁ ≤ Q₂ := by
  constructor
  · intro hle y hy
    rcases hφ.2 y with ⟨n, x, hx⟩
    have hx₁ : x ∈ Ideal.comap φ Q₁ := by
      rw [Ideal.mem_comap, hx]
      exact pow_mem_ideal_of_pos (pow_pos hp.pos n) hy
    have hx₂ : φ x ∈ Q₂ := hle hx₁
    rw [hx] at hx₂
    exact hQ₂.mem_of_pow_mem (p ^ n) hx₂
  · intro hle
    exact Ideal.comap_mono hle

/-- Part 1b: Existence and uniqueness of a prime ideal lying over `P`. -/
private lemma exists_unique_prime_of_fIso {p : ℕ} (hp : p.Prime)
    {R S : Type} [CommRing R] [CommRing S] [CharP S p]
    (φ : R →+* S) (hφ : IsFIsomorphism p φ)
    (P : Ideal R) (hP : P.IsPrime) :
    ∃! Q : Ideal S, Q.IsPrime ∧ Ideal.comap φ Q = P := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Ideal S :=
    { carrier := {y : S | ∃ n : ℕ, ∃ x ∈ P, φ x = y ^ (p ^ n)}
      zero_mem' := ⟨0, 0, P.zero_mem, by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨n₁, x₁, hx₁, hy₁⟩ ⟨n₂, x₂, hx₂, hy₂⟩
        let N := max n₁ n₂
        have hn₁ : n₁ ≤ N := le_max_left n₁ n₂
        have hn₂ : n₂ ≤ N := le_max_right n₁ n₂
        refine ⟨N, x₁ ^ (p ^ (N - n₁)) + x₂ ^ (p ^ (N - n₂)),
          P.add_mem (pow_mem_ideal_of_pos (pow_pos hp.pos _) hx₁)
            (pow_mem_ideal_of_pos (pow_pos hp.pos _) hx₂), ?_⟩
        rw [map_add, map_pow, map_pow, hy₁, hy₂, pow_p_pow_lift hn₁, pow_p_pow_lift hn₂,
          add_pow_char_pow]
      smul_mem' := by
        rintro s y ⟨n, x, hx, hy⟩
        rcases hφ.2 s with ⟨m, r, hr⟩
        let N := max m n
        have hm : m ≤ N := le_max_left m n
        have hn : n ≤ N := le_max_right m n
        refine ⟨N, r ^ (p ^ (N - m)) * x ^ (p ^ (N - n)),
          P.mul_mem_left _ (pow_mem_ideal_of_pos (pow_pos hp.pos _) hx), ?_⟩
        change φ (r ^ (p ^ (N - m)) * x ^ (p ^ (N - n))) = (s * y) ^ (p ^ N)
        rw [map_mul, map_pow, map_pow, hr, hy, pow_p_pow_lift hm, pow_p_pow_lift hn, mul_pow] }
  have hQ_ne_top : Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ Q := by rw [htop]; trivial
    rcases h1 with ⟨n, x, hx, hφx⟩
    rw [one_pow] at hφx
    have hker : φ (x - 1) = 0 := by rw [map_sub, hφx, map_one, sub_self]
    rcases hφ.1 (x - 1) hker with ⟨k, hk⟩
    have hx1 : x - 1 ∈ P := hP.mem_of_pow_mem (p ^ k) (by rw [hk]; exact P.zero_mem)
    have h1P : (1 : R) ∈ P := by
      have := P.sub_mem hx hx1
      simpa using this
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
  have hQ_prime : Q.IsPrime := by
    refine ⟨hQ_ne_top, ?_⟩
    rintro y₁ y₂ ⟨n, x, hx, hxy⟩
    rcases hφ.2 y₁ with ⟨n₁, x₁, hx₁⟩
    rcases hφ.2 y₂ with ⟨n₂, x₂, hx₂⟩
    let N := max n (max n₁ n₂)
    have hn : n ≤ N := le_max_left _ _
    have hn₁ : n₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hn₂ : n₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    let x' := x ^ (p ^ (N - n))
    let x₁' := x₁ ^ (p ^ (N - n₁))
    let x₂' := x₂ ^ (p ^ (N - n₂))
    have hx'P : x' ∈ P := pow_mem_ideal_of_pos (pow_pos hp.pos _) hx
    have hφeq : φ (x₁' * x₂' - x') = 0 := by
      rw [map_sub, map_mul, map_pow, map_pow, map_pow, hx₁, hx₂, hxy,
        pow_p_pow_lift hn₁, pow_p_pow_lift hn₂, pow_p_pow_lift hn, mul_pow, sub_self]
    rcases hφ.1 (x₁' * x₂' - x') hφeq with ⟨k, hk⟩
    have hsubP : x₁' * x₂' - x' ∈ P :=
      hP.mem_of_pow_mem (p ^ k) (by rw [hk]; exact P.zero_mem)
    have hmulP : x₁' * x₂' ∈ P := by
      have := P.add_mem hsubP hx'P
      simpa using this
    rcases hP.mem_or_mem hmulP with h1 | h2
    · left
      refine ⟨N, x₁', h1, ?_⟩
      rw [map_pow, hx₁, pow_p_pow_lift hn₁]
    · right
      refine ⟨N, x₂', h2, ?_⟩
      rw [map_pow, hx₂, pow_p_pow_lift hn₂]
  have hcomap : Ideal.comap φ Q = P := by
    ext r
    simp only [Ideal.mem_comap]
    constructor
    · rintro ⟨n, x, hx, hφx⟩
      have hker : φ (r ^ (p ^ n) - x) = 0 := by
        rw [map_sub, map_pow, hφx, sub_self]
      rcases hφ.1 (r ^ (p ^ n) - x) hker with ⟨k, hk⟩
      have hsub : r ^ (p ^ n) - x ∈ P :=
        hP.mem_of_pow_mem (p ^ k) (by rw [hk]; exact P.zero_mem)
      have hrpow : r ^ (p ^ n) ∈ P := by
        have := P.add_mem hsub hx
        simpa using this
      exact hP.mem_of_pow_mem (p ^ n) hrpow
    · intro hr
      exact ⟨0, r, hr, by simp⟩
  refine ⟨Q, ⟨hQ_prime, hcomap⟩, ?_⟩
  rintro Q' ⟨hQ'_prime, hQ'_comap⟩
  apply le_antisymm
  · rw [← comap_le_iff_of_fIso hp φ hφ Q' Q hQ_prime, hQ'_comap, hcomap]
  · rw [← comap_le_iff_of_fIso hp φ hφ Q Q' hQ'_prime, hQ'_comap, hcomap]

/-- Part 2a: Composition of F-isomorphisms is an F-isomorphism. -/
private lemma fIso_comp {p : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (hφ : IsFIsomorphism p φ) (hψ : IsFIsomorphism p ψ) :
    IsFIsomorphism p (ψ.comp φ) := by
  constructor
  · intro x hx
    rcases hψ.1 (φ x) hx with ⟨n, hn⟩
    have hφpow : φ (x ^ (p ^ n)) = 0 := by rw [map_pow, hn]
    rcases hφ.1 (x ^ (p ^ n)) hφpow with ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, pow_mul]
    exact hm
  · intro z
    rcases hψ.2 z with ⟨n, y, hy⟩
    rcases hφ.2 y with ⟨m, x, hx⟩
    refine ⟨n + m, x, ?_⟩
    simp only [RingHom.comp_apply, hx, map_pow, hy, ← pow_mul, ← pow_add]

private lemma exists_fin_bound {n : ℕ} (f : Fin n → ℕ) : ∃ N : ℕ, ∀ i : Fin n, f i ≤ N := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih (fun i => f i.succ) with ⟨N, hN⟩
    refine ⟨max (f 0) N, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · exact le_max_left _ _
    · intro j; exact (hN j).trans (le_max_right _ _)

/-- Part 2b: Finite products of F-isomorphisms are F-isomorphisms. -/
private lemma fIso_fin_pi {p : ℕ} (hp : p.Prime) (n : ℕ)
    (R S : Fin n → Type) [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
    (φ : ∀ i, R i →+* S i) (hφ : ∀ i, IsFIsomorphism p (φ i)) :
    IsFIsomorphism p (RingHom.pi (fun i => (φ i).comp (Pi.evalRingHom R i))) := by
  constructor
  · intro x hx
    have hcomp : ∀ i, ∃ k : ℕ, (x i) ^ (p ^ k) = 0 := fun i =>
      (hφ i).1 (x i) (congrFun hx i)
    choose k hk using hcomp
    rcases exists_fin_bound k with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    funext i
    change (x i) ^ (p ^ N) = 0
    rw [← pow_p_pow_lift (hN i), hk i, zero_pow (pow_ne_zero _ hp.ne_zero)]
  · intro y
    have hcomp : ∀ i, ∃ k : ℕ, ∃ a : R i, φ i a = (y i) ^ (p ^ k) := fun i =>
      (hφ i).2 (y i)
    choose k a ha using hcomp
    rcases exists_fin_bound k with ⟨N, hN⟩
    refine ⟨N, fun i => (a i) ^ (p ^ (N - k i)), ?_⟩
    funext i
    change φ i ((a i) ^ (p ^ (N - k i))) = (y i) ^ (p ^ N)
    rw [map_pow, ha i, pow_p_pow_lift (hN i)]

/-- Part 3a: Terminal-object bijectivity for elementary abelian `p`-groups. -/
private lemma quillenRes_bijective_of_elemAbelian {p : ℕ} {G : Type} [Group G]
    (Q : QuillenSystem p G) (htop : IsElemAbelian p (⊤ : Subgroup G))
    (hbij : letI := Q.commRingH; letI := Q.commRingObj
      Function.Bijective (Q.res ⟨⊤, htop⟩)) :
    letI := Q.commRingH; letI := Q.commRingObj
    Function.Bijective (quillenRes Q) := by
  let _ := Q.commRingH; let _ := Q.commRingObj
  constructor
  · intro x y hxy
    apply hbij.1
    exact congrFun (congrArg Subtype.val hxy) ⟨⊤, htop⟩
  · rintro ⟨f, hf_incl, _⟩
    rcases hbij.2 (f ⟨⊤, htop⟩) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext E
    change Q.res E x = f E
    rw [← Q.res_incl (E₂ := ⟨⊤, htop⟩) le_top x, hx]
    exact hf_incl E ⟨⊤, htop⟩ le_top

/-- Part 3b: Exact F-isomorphism reduction for `p`-torsion-free groups. -/
private lemma quillenRes_fIso_iff_of_torsionFree {p : ℕ} {G : Type} [Group G]
    (Q : QuillenSystem p G) (htf : ∀ g : G, g ^ p = 1 → g = 1)
    (hbot : IsElemAbelian p (⊥ : Subgroup G)) :
    letI := Q.commRingH; letI := Q.commRingObj
    IsFIsomorphism p (quillenRes Q) ↔ IsFIsomorphism p (Q.res ⟨⊥, hbot⟩) := by
  let _ := Q.commRingH; let _ := Q.commRingObj
  have huniq : ∀ E : {E : Subgroup G // IsElemAbelian p E}, E = ⟨⊥, hbot⟩ := by
    intro E
    apply Subtype.ext
    ext g
    simp only [Subgroup.mem_bot]
    exact ⟨fun hg => htf g (E.2.2 g hg), fun hg => hg ▸ E.1.one_mem⟩
  let evalBot : QuillenLimit Q →+* Q.obj ⟨⊥, hbot⟩ :=
    { toFun := fun f => f.1 ⟨⊥, hbot⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have heval_inj : Function.Injective evalBot := by
    intro f₁ f₂ h
    apply Subtype.ext
    funext E
    rw [huniq E]
    exact h
  have heval_surj : Function.Surjective evalBot := by
    intro a
    have hle : ∀ E : {E : Subgroup G // IsElemAbelian p E}, E.1 ≤ ⊥ := fun E => by
      rw [huniq E]
    refine ⟨⟨fun E => Q.incl (hle E) a, ⟨?_, ?_⟩⟩, ?_⟩
    · intro E₁ E₂ h
      have h1 := huniq E₁
      have h2 := huniq E₂
      subst h1; subst h2
      change Q.incl (le_refl ⊥) (Q.incl (le_refl ⊥) a) = Q.incl (le_refl ⊥) a
      rw [Q.incl_id]
    · intro g E E' h
      have h1 := huniq E
      have h2 := huniq E'
      subst h1; subst h2
      change Q.conj g ⟨⊥, hbot⟩ ⟨⊥, hbot⟩ h (Q.incl (le_refl ⊥) a) =
        Q.incl (le_refl ⊥) a
      rw [Q.incl_id]
      exact Q.conj_eq_id g ⟨⊥, hbot⟩ h (fun x hx => by
        rw [Subgroup.mem_bot.mp hx]; simp) a
    · change Q.incl (le_refl ⊥) a = a
      exact Q.incl_id ⟨⊥, hbot⟩ a
  constructor
  · intro hQ
    constructor
    · intro x hx
      apply hQ.1 x
      apply heval_inj
      simpa [evalBot, quillenRes] using hx
    · intro y
      rcases heval_surj y with ⟨f, rfl⟩
      rcases hQ.2 f with ⟨n, x, hx⟩
      refine ⟨n, x, ?_⟩
      have h := congrArg evalBot hx
      simpa [evalBot, quillenRes, map_pow] using h
  · intro hbotIso
    constructor
    · intro x hx
      apply hbotIso.1 x
      have h := congrArg evalBot hx
      simpa [evalBot, quillenRes] using h
    · intro f
      rcases hbotIso.2 (evalBot f) with ⟨n, x, hx⟩
      refine ⟨n, x, ?_⟩
      apply heval_inj
      simpa [evalBot, quillenRes, map_pow] using hx

private lemma X_dvd_sub_C_coeff_zero {R : Type} [CommRing R] (f : Polynomial R) :
    Polynomial.X ∣ f - Polynomial.C (f.coeff 0) := by
  induction f using Polynomial.induction_on' with
  | add a b iha ihb =>
    have hsub : a + b - Polynomial.C ((a + b).coeff 0) =
        (a - Polynomial.C (a.coeff 0)) + (b - Polynomial.C (b.coeff 0)) := by
      rw [Polynomial.coeff_add, map_add]
      abel
    rw [hsub]
    exact dvd_add iha ihb
  | monomial k a =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : (Polynomial.monomial (k + 1) a).coeff 0 = 0 := by
        simp [Polynomial.coeff_monomial]
      rw [h0, map_zero, sub_zero]
      refine ⟨Polynomial.monomial k a, ?_⟩
      rw [Polynomial.X_mul_monomial, Nat.add_comm]

private lemma X_dvd_of_coeff_zero {R : Type} [CommRing R] (f : Polynomial R)
    (hf : f.coeff 0 = 0) : Polynomial.X ∣ f := by
  have h := X_dvd_sub_C_coeff_zero f
  simpa [hf] using h

private lemma evalZero_eq_coeff_zero {R : Type} [CommRing R] (f : Polynomial R) :
    Polynomial.eval₂RingHom (RingHom.id R) 0 f = f.coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, ihp, ihq]
  | monomial k a =>
    cases k with
    | zero => simp [Polynomial.eval₂RingHom]
    | succ k => simp [Polynomial.eval₂RingHom, Polynomial.coeff_monomial]

/-- Part 4: Counterexample 1 — unbounded nilpotency exponent in infinite product. -/
private lemma counterexample_nilpotency (p : ℕ) (hp : p.Prime) :
    (∀ n : ℕ, IsFIsomorphism p (evalZeroQuot p n hp)) ∧
    ¬ IsFIsomorphism p
      (RingHom.pi (fun n => (evalZeroQuot p n hp).comp (Pi.evalRingHom (truncPolyQuot p) n))) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n
    constructor
    · intro x hx
      rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
      have hf0 : f.coeff 0 = 0 := by
        simpa [evalZeroQuot, evalZero_eq_coeff_zero] using hx
      rcases X_dvd_of_coeff_zero f hf0 with ⟨g, rfl⟩
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨g ^ (p ^ (n + 1)), ?_⟩
      rw [mul_pow]
    · intro c
      refine ⟨0, Ideal.Quotient.mk _ (Polynomial.C c), ?_⟩
      simp [evalZeroQuot, Polynomial.eval₂RingHom]
  · intro hInf
    let x : ∀ n : ℕ, truncPolyQuot p n := fun _ => Ideal.Quotient.mk _ Polynomial.X
    have hx0 : RingHom.pi
        (fun n => (evalZeroQuot p n hp).comp (Pi.evalRingHom (truncPolyQuot p) n)) x = 0 := by
      funext n
      change evalZeroQuot p n hp (Ideal.Quotient.mk _ Polynomial.X) = 0
      simp [evalZeroQuot, Polynomial.eval₂RingHom]
    rcases hInf.1 x hx0 with ⟨k, hk⟩
    have hkk : (x k) ^ (p ^ k) = 0 := congrFun hk k
    change (Ideal.Quotient.mk _ Polynomial.X) ^ (p ^ k) = 0 at hkk
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hkk
    rcases hkk with ⟨q, hq⟩
    have hcoeff := congrArg (fun r : Polynomial (ZMod p) => r.coeff (p ^ k)) hq
    rw [Polynomial.coeff_X_pow, if_pos rfl, Polynomial.coeff_X_pow_mul'] at hcoeff
    have hlt : p ^ k < p ^ (k + 1) :=
      Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    rw [if_neg (not_le_of_gt hlt)] at hcoeff
    exact one_ne_zero hcoeff

private lemma powSubHom_monomial (p n j : ℕ) (c : ZMod p) :
    powSubHom p n (Polynomial.monomial j c) =
      Polynomial.C c * (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1) * j) := by
  change Polynomial.eval₂ Polynomial.C
      ((Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1))) (Polynomial.monomial j c) = _
  rw [Polynomial.eval₂_monomial, ← pow_mul]

private lemma coeff_powSubHom_mul {p n : ℕ} (hp : p.Prime) (f : Polynomial (ZMod p)) (k : ℕ) :
    (powSubHom p n f).coeff (p ^ (n + 1) * k) = f.coeff k := by
  have hm : 0 < p ^ (n + 1) := pow_pos hp.pos _
  induction f using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, iha, ihb]
  | monomial j c =>
    rw [powSubHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : p ^ (n + 1) * k ≠ p ^ (n + 1) * j := by
        intro heq
        exact hjk (Nat.eq_of_mul_eq_mul_left hm heq).symm
      rw [if_neg hne, if_neg hjk, mul_zero]

private lemma coeff_powSubHom_not_dvd {p n : ℕ} (f : Polynomial (ZMod p)) {j : ℕ}
    (hj : ¬ p ^ (n + 1) ∣ j) : (powSubHom p n f).coeff j = 0 := by
  induction f using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [map_add, Polynomial.coeff_add, iha, ihb, add_zero]
  | monomial k c =>
    rw [powSubHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : j ≠ p ^ (n + 1) * k := by
      intro heq
      exact hj ⟨k, heq⟩
    rw [if_neg hne, mul_zero]

/-- Part 5: Counterexample 2 — unbounded `p`-power surjectivity exponent in infinite product. -/
private lemma counterexample_surjectivity (p : ℕ) (hp : p.Prime) :
    (∀ n : ℕ, IsFIsomorphism p (powSubHom p n)) ∧
    ¬ IsFIsomorphism p
      (RingHom.pi (fun n =>
        (powSubHom p n).comp (Pi.evalRingHom (fun _ => Polynomial (ZMod p)) n))) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n
    constructor
    · intro f hf
      refine ⟨0, ?_⟩
      rw [pow_zero, pow_one]
      ext k
      rw [← coeff_powSubHom_mul hp f k, hf]
      exact Polynomial.coeff_zero _
    · intro f
      refine ⟨n + 1, ?_⟩
      induction f using Polynomial.induction_on with
      | C a =>
        refine ⟨Polynomial.C (a ^ (p ^ (n + 1))), ?_⟩
        have hC : powSubHom p n (Polynomial.C (a ^ (p ^ (n + 1)))) =
            Polynomial.C (a ^ (p ^ (n + 1))) := by
          change Polynomial.eval₂ Polynomial.C _ (Polynomial.C _) = _
          rw [Polynomial.eval₂_C]
        rw [hC, map_pow]
      | add a b iha ihb =>
        rcases iha with ⟨ga, hga⟩
        rcases ihb with ⟨gb, hgb⟩
        refine ⟨ga + gb, ?_⟩
        rw [map_add, hga, hgb, add_pow_char_pow]
      | monomial k a _ =>
        refine ⟨Polynomial.C (a ^ (p ^ (n + 1))) * Polynomial.X ^ (k + 1), ?_⟩
        have hC : powSubHom p n (Polynomial.C (a ^ (p ^ (n + 1)))) =
            Polynomial.C (a ^ (p ^ (n + 1))) := by
          change Polynomial.eval₂ Polynomial.C _ (Polynomial.C _) = _
          rw [Polynomial.eval₂_C]
        have hX : powSubHom p n Polynomial.X =
            (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ (n + 1)) := by
          change Polynomial.eval₂ Polynomial.C _ Polynomial.X = _
          rw [Polynomial.eval₂_X]
        rw [map_mul, hC, map_pow (powSubHom p n), hX, mul_pow, map_pow Polynomial.C,
          ← pow_mul, ← pow_mul, mul_comm (p ^ (n + 1))]
  · intro hInf
    let y : ℕ → Polynomial (ZMod p) := fun _ => Polynomial.X
    rcases hInf.2 y with ⟨k, g, hg⟩
    have hgk : powSubHom p k (g k) = (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) :=
      congrFun hg k
    have hndvd : ¬ p ^ (k + 1) ∣ p ^ k := by
      intro hdvd
      have hle : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos k) hdvd
      exact not_lt_of_ge hle (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k))
    have hcoeff := congrArg (fun r : Polynomial (ZMod p) => r.coeff (p ^ k)) hgk
    rw [coeff_powSubHom_not_dvd (g k) hndvd, Polynomial.coeff_X_pow, if_pos rfl] at hcoeff
    exact zero_ne_one hcoeff

end OMA.P_mo_125329

open OMA.S_mo_125329 OMA.P_mo_125329 in
theorem OMA.solution : type_of% @OMA.S_mo_125329.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R S _ _ _ _ φ hφ
    exact ⟨fun P hP => exists_unique_prime_of_fIso hp φ hφ P hP,
      fun Q₁ Q₂ _ hQ₂ => comap_le_iff_of_fIso hp φ hφ Q₁ Q₂ hQ₂⟩
  · intro p R S T _ _ _ φ ψ hφ hψ
    exact fIso_comp φ ψ hφ hψ
  · intro p hp n R S _ _ φ hφ
    exact fIso_fin_pi hp n R S φ hφ
  · intro p G _ Q
    exact ⟨fun htop hbij => quillenRes_bijective_of_elemAbelian Q htop hbij,
      fun htf hbot => quillenRes_fIso_iff_of_torsionFree Q htf hbot⟩
  · intro p hp
    exact counterexample_nilpotency p hp
  · intro p hp
    exact counterexample_surjectivity p hp
