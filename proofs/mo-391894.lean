import OMAStatements.S_mo_391894

-- Problem: Positive integers m with 2m^2 - 1 = x^4 + y^4, |x - y| > 1
-- Upstream: statements/mo-391894.lean (declaration OMA.S_mo_391894.main)
-- Credit: @EmircanEsen


noncomputable def P : ℕ → ℕ × ℕ
  | 0 => (3, 10)
  | n + 1 =>
    let p := P n
    (8 * p.1 + 3 * p.2 + 5, 21 * p.1 + 8 * p.2 + 15)

lemma pellPair_eq (n : ℕ) :
    (P n).2 ^ 2 = 7 * (P n).1 ^ 2 + 10 * (P n).1 + 7 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [P]
    have h1 : (21 * (P n).1 + 8 * (P n).2 + 15) ^ 2 =
        64 * (P n).2 ^ 2 + 441 * (P n).1 ^ 2 +
          336 * (P n).1 * (P n).2 + 630 * (P n).1 +
          240 * (P n).2 + 225 := by ring
    have h2 : 7 * (8 * (P n).1 + 3 * (P n).2 + 5) ^ 2 +
        10 * (8 * (P n).1 + 3 * (P n).2 + 5) + 7 =
        63 * (P n).2 ^ 2 + 448 * (P n).1 ^ 2 +
          336 * (P n).1 * (P n).2 + 640 * (P n).1 +
          240 * (P n).2 + 232 := by ring
    rw [h1, h2, ih]
    ring

lemma pellPair_fst_strictMono : StrictMono (fun n => (P n).1) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  simp only [P]
  omega

noncomputable def seqM (n : ℕ) : ℕ :=
  let x := (P n).1
  5 * x ^ 2 + 7 * x + 5

lemma seqM_strictMono : StrictMono seqM := by
  intro a b hab
  have hx : (P a).1 < (P b).1 := pellPair_fst_strictMono hab
  dsimp only [seqM]
  nlinarith

lemma seqM_mem (n : ℕ) :
    seqM n ∈ {m : ℕ | 0 < m ∧
      ∃ x y : ℕ, 2 * m ^ 2 = x ^ 4 + y ^ 4 + 1 ∧ (x + 1 < y ∨ y + 1 < x)} := by
  refine ⟨by dsimp only [seqM]; omega, (P n).1, (P n).2, ?_, Or.inl ?_⟩
  · have h := pellPair_eq n
    dsimp only [seqM]
    have h4 : (P n).2 ^ 4 = ((P n).2 ^ 2) ^ 2 := by ring
    rw [h4, h]
    ring
  · have h := pellPair_eq n
    nlinarith


theorem OMA.solution : type_of% @OMA.S_mo_391894.main := Set.infinite_of_injective_forall_mem
    seqM_strictMono.injective
    seqM_mem

