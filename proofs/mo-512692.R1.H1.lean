import OMAReductions.R_mo_512692_R1

/-! Completing the square via the invertible change of the weighted coordinate
Y′ = 2Y + H. The two chart derivatives are checked over the algebraic closure. -/

open OMA.S_mo_512692

private lemma normalized_form {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) : ∃ f : BinaryForm K 6, ∀ x z : L,
    evalForm ι f x z = 4 * evalForm ι M.f x z + (evalForm ι M.h x z)^2 ∧
    derivativeX ι f x z = 4 * derivativeX ι M.f x z +
        2 * evalForm ι M.h x z * derivativeX ι M.h x z ∧
    derivativeZ ι f x z = 4 * derivativeZ ι M.f x z +
        2 * evalForm ι M.h x z * derivativeZ ι M.h x z := by
  have m2 : ι 2 = 2 := map_ofNat ι 2
  have m4 : ι 4 = 4 := map_ofNat ι 4
  have idx : Fin.succ (2 : Fin 3) = 3 := rfl
  let h := M.h
  let g : BinaryForm K 6 := ![h 0 ^ 2, 2 * h 0 * h 1, 2 * h 0 * h 2 + h 1 ^ 2,
    2 * h 0 * h 3 + 2 * h 1 * h 2, 2 * h 1 * h 3 + h 2 ^ 2, 2 * h 2 * h 3, h 3 ^ 2]
  refine ⟨fun i => 4 * M.f i + g i, ?_⟩
  intro x z
  constructor
  · norm_num [evalForm, Fin.sum_univ_succ, g, h, m2, m4, idx]
    ring
  constructor
  · norm_num [derivativeX, evalForm, Fin.sum_univ_succ, g, h, m2, m4, idx]
    ring
  · norm_num [derivativeZ, evalForm, Fin.sum_univ_succ, g, h, m2, m4, idx]
    ring

private lemma normalize_chart {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (h f dh df y : K) (eqn : y ^ 2 = 4 * f + h ^ 2)
    (old : ∀ s : K, s ^ 2 + h * s - f = 0 → 2 * s + h ≠ 0 ∨ dh * s - df ≠ 0) :
    2 * y ≠ 0 ∨ 0 - (4 * df + 2 * h * dh) ≠ 0 := by
  by_cases hy : y = 0
  · subst y
    right
    have hg : (-h / 2) ^ 2 + h * (-h / 2) - f = 0 := by
      field_simp
      linear_combination eqn
    rcases old _ hg with hv | hx
    · exfalso
      apply hv
      field_simp
      ring
    · intro he
      apply hx
      field_simp
      linear_combination (norm := (field_simp; ring)) he / 2
  · exact Or.inl (mul_ne_zero two hy)

theorem OMA.solution : OMA.R_mo_512692_R1.H1 := by
  intro p hp ho M hs
  let ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have two : (2 : ZMod p) ≠ 0 := by
    intro ht
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast ht)
    exact ho ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left (Nat.Prime.ne_one (Fact.out : Nat.Prime p)))
  have two' : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact (map_ne_zero ι).mpr two
  obtain ⟨f, specs⟩ := normalized_form ι M
  refine ⟨f, ?_, ?_⟩
  · have zeroForm {d : ℕ} (x z : AlgebraicClosure (ZMod p)) :
        evalForm ι (0 : BinaryForm (ZMod p) d) x z = 0 := by simp [evalForm]
    constructor
    · intro x y he
      obtain ⟨hval, hd, _⟩ := specs x 1
      have hh := hs.1 x
      simp only [equation] at hh he
      change y ^ 2 + evalForm ι 0 x 1 * y - evalForm ι f x 1 = 0 at he
      rw [zeroForm, zero_mul, add_zero, sub_eq_zero, hval] at he
      have hc := normalize_chart two' _ _ _ _ y he hh
      change 2 * y + evalForm ι 0 x 1 ≠ 0 ∨ derivativeX ι 0 x 1 * y - derivativeX ι f x 1 ≠ 0
      have hzero : derivativeX ι (0 : BinaryForm (ZMod p) 3) x 1 = 0 := by simp [derivativeX]
      rwa [zeroForm, add_zero, hzero, zero_mul, hd]
    · intro z y he
      obtain ⟨hval, _, hd⟩ := specs 1 z
      have hh := hs.2 z
      simp only [equation] at hh he
      change y ^ 2 + evalForm ι 0 1 z * y - evalForm ι f 1 z = 0 at he
      rw [zeroForm, zero_mul, add_zero, sub_eq_zero, hval] at he
      have hc := normalize_chart two' _ _ _ _ y he hh
      change 2 * y + evalForm ι 0 1 z ≠ 0 ∨ derivativeZ ι 0 1 z * y - derivativeZ ι f 1 z ≠ 0
      have hzero : derivativeZ ι (0 : BinaryForm (ZMod p) 3) 1 z = 0 := by simp [derivativeZ]
      rwa [zeroForm, add_zero, hzero, zero_mul, hd]
  · refine ⟨1, 0, 0, 1, 2, by simp, two, M.h, ?_⟩
    intro x z
    obtain ⟨hf, _, _⟩ := specs x z
    dsimp only
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add]
    change evalForm ι 0 x z = ι 2 * evalForm ι M.h x z - 2 * evalForm ι M.h x z ∧ _
    have hz : evalForm ι (0 : BinaryForm (ZMod p) 3) x z = 0 := by simp [evalForm]
    change _ ∧ evalForm ι f x z = (ι 2)^2 * evalForm ι M.f x z + (evalForm ι M.h x z)^2 + evalForm ι 0 x z * evalForm ι M.h x z
    rw [hz, hf, map_ofNat ι 2]
    constructor <;> ring
