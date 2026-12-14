import OMAStatements.S_mo_185585
import Mathlib

open OMA.S_mo_185585

namespace OMA.P_mo_185585

theorem existsPotential (K : CompactKahlerDolbeault) (X : HolVecField K)
    (h : ∃ p, X.vanishesAt p) : HasComplexPotential K X := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨a, f, ha, hf⟩ := K.hodge_decomp_01 _ X.contractOmega_closed
  obtain ⟨c, hc⟩ := K.holomorphic_const _ (X.pair10_holomorphic _ (K.kahler_conj_harmonic _ ha))
  have hz := X.pair10_vanish (K.conj01 a) p hp
  rw [hc, K.eval_constFun] at hz
  have hi := X.l2_contract_identity a
  rw [hc, hz, K.constFun_zero, K.intFun_zero, hf, K.l2Inner_add_right,
    K.l2Inner_harmonic_exact _ _ ha, add_zero] at hi
  refine ⟨K.smulFun (-(1 / 2 : ℂ)) f, ?_⟩
  rw [K.dbar_smul, hf, K.l2Inner_self_eq_zero _ hi, K.zero01_add]

theorem obstruction (K : CompactKahlerDolbeault) (X : HolVecField K)
    (h : HasComplexPotential K X) (a : K.Form01) (ha : K.isHarmonic01 a) :
    X.pair10 (K.conj01 a) = K.zeroFun := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨c, hc⟩ := K.holomorphic_const _ (X.pair10_holomorphic _ (K.kahler_conj_harmonic _ ha))
  have hi := K.l2Inner_harmonic_exact a f ha
  rw [hf, K.l2Inner_smul_right, X.l2_contract_identity, hc] at hi
  rw [hc, K.intFun_const_eq_zero c ((mul_eq_zero.mp hi).resolve_left (by norm_num)),
    K.constFun_zero]

theorem lieIdentity (K : CompactKahlerDolbeault) (X : HolVecField K) (f : K.Fun)
    (hf : K.dbar f = K.smul01 (-(1 / 2 : ℂ)) X.contractOmega) :
    lieReOmega K X = K.smul11 (-2 * Complex.I) (K.ddbar (imPart K f)) := by
  have hd : K.ddbar f = K.smul11 (-(1 / 2 : ℂ)) (K.del01 X.contractOmega) := by
    rw [← K.del01_dbar, hf, K.del01_smul]
  have hdc := K.conj11_ddbar f
  rw [hd, K.conj11_smul] at hdc
  have hs : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    simp [show starRingEnd ℂ (2 : ℂ) = 2 from Complex.conj_natCast 2]
  unfold lieReOmega imPart
  rw [K.ddbar_smul, K.smul11_smul, show (-2 * Complex.I) * -(Complex.I / 2) = (-1 : ℂ) by
    calc
      _ = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I, K.ddbar_add, K.ddbar_neg, hd, ← hdc, hs,
    K.smul11_add, K.smul11_smul, K.smul11_smul]
  norm_num

theorem realCriterion (K : CompactKahlerDolbeault) (X : HolVecField K)
    (h : ∃ p, X.vanishesAt p) : HasRealPotential K X ↔ lieReOmega K X = K.zero11 := by
  constructor
  · rintro ⟨f, hr, hf⟩
    rw [lieIdentity K X f hf, imPart, hr, K.addFun_neg, ← K.constFun_zero,
      K.smulFun_const, mul_zero]
    have hn := K.ddbar_add (K.constFun 0) (K.constFun 0)
    rw [← K.constFun_add, add_zero] at hn
    have hz : K.ddbar (K.constFun 0) = K.zero11 := by
      calc
        _ = K.add11 (K.add11 (K.ddbar (K.constFun 0)) (K.ddbar (K.constFun 0)))
            (K.neg11 (K.ddbar (K.constFun 0))) := by
          rw [K.add11_assoc, K.add11_neg, K.add11_comm _ K.zero11, K.zero11_add]
        _ = K.zero11 := by rw [← hn, K.add11_neg]
    rw [hz, K.smul11_zero]
  · intro hl
    obtain ⟨f, hf⟩ := existsPotential K X h
    have hc : K.conjFun (imPart K f) = imPart K f := by
      unfold imPart
      rw [K.conjFun_smul, K.conjFun_add, K.conjFun_neg, K.conjFun_conjFun,
        show starRingEnd ℂ (-(Complex.I / 2)) = -(-(Complex.I / 2)) by
          simp [neg_div, show starRingEnd ℂ (2 : ℂ) = 2 from Complex.conj_natCast 2],
        K.neg_smulFun, ← K.smulFun_neg]
      have hinv (g : K.Fun) : K.negFun (K.negFun g) = g := by
        calc
          _ = K.addFun K.zeroFun (K.negFun (K.negFun g)) := (K.zeroFun_add _).symm
          _ = g := by rw [← K.addFun_neg g, K.addFun_assoc, K.addFun_neg,
            K.addFun_comm, K.zeroFun_add]
      have hneg (g k : K.Fun) : K.negFun (K.addFun g k) =
          K.addFun (K.negFun g) (K.negFun k) := by
        simpa only [K.neg_smulFun, K.one_smulFun] using K.smulFun_add (-1) g k
      rw [hneg, hinv, K.addFun_comm]
    have hd := (lieIdentity K X f hf).symm.trans hl
    have hn : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hd' := congrArg (K.smul11 ((-2 * Complex.I)⁻¹)) hd
    rw [K.smul11_zero, K.smul11_smul, inv_mul_cancel₀ hn, K.one_smul11] at hd'
    obtain ⟨c, hc'⟩ := K.pluriharmonic_real_const _ hc hd'
    have he := congrArg (K.smulFun (2 * Complex.I)) hc'
    change K.smulFun (2 * Complex.I) (K.smulFun (-(Complex.I / 2)) (K.addFun f (K.negFun (K.conjFun f)))) = _ at he
    rw [K.smulFun_smul, show (2 * Complex.I) * -(Complex.I / 2) = (1 : ℂ) by
      calc
        _ = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I, neg_neg], K.one_smulFun, K.smulFun_const] at he
    have he' : f = K.addFun (K.constFun ((2 * Complex.I) * (c : ℂ))) (K.conjFun f) := by
      rw [← he, K.addFun_assoc, K.addFun_comm (K.negFun _) _, K.addFun_neg,
        K.addFun_comm, K.zeroFun_add]
    refine ⟨K.addFun f (K.constFun (-(Complex.I * (c : ℂ)))), ?_, ?_⟩
    · rw [K.conjFun_add, K.conjFun_const, show
        starRingEnd ℂ (-(Complex.I * (c : ℂ))) = Complex.I * (c : ℂ) by simp]
      conv_rhs => rw [he']
      rw [K.addFun_comm (K.constFun _) (K.conjFun f), K.addFun_assoc, ← K.constFun_add]
      congr 1
      ring
    · rw [K.dbar_add, K.dbar_const, K.add01_zero, hf]

noncomputable def model : CompactKahlerDolbeault where
  Pt := Unit
  Fun := ℂ × ℂ
  zeroFun := 0
  addFun := (· + ·)
  negFun := Neg.neg
  smulFun := (· • ·)
  Form01 := ℂ × ℂ
  zero01 := 0
  add01 := (· + ·)
  neg01 := Neg.neg
  smul01 := (· • ·)
  Form10 := ℂ × ℂ
  Form11 := ℂ
  zero11 := 0
  add11 := (· + ·)
  neg11 := Neg.neg
  smul11 := (· * ·)
  eval f _ := f.1
  constFun c := (c, 0)
  conjFun f := (starRingEnd ℂ f.1, starRingEnd ℂ f.2)
  dbar f := (f.2, 0)
  del01 a := a.1
  ddbar f := f.2
  conj11 a := -(starRingEnd ℂ a)
  isDbarClosed01 _ := True
  isHarmonic01 a := a.1 = 0
  isHolomorphic10 a := a.1 = 0
  conj01 := id
  l2Inner a b := starRingEnd ℂ a.1 * b.1 + starRingEnd ℂ a.2 * b.2
  intFun f := f.1 + f.2
  hodge_decomp_01 := by
    rintro ⟨x, y⟩ -
    exact ⟨(0, y), (0, x), rfl, by simp⟩
  l2Inner_self_eq_zero := by
    rintro ⟨x, y⟩ h
    change starRingEnd ℂ x * x + starRingEnd ℂ y * y = 0 at h
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at h
    have hr := congrArg Complex.re h
    simp at hr
    have hx : x = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg y, Complex.normSq_nonneg x])
    have hy : y = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg x, Complex.normSq_nonneg y])
    simp [hx, hy]
  holomorphic_const := by
    rintro ⟨x, y⟩ h
    exact ⟨x, by rw [show y = 0 from congrArg Prod.fst h]⟩
  pluriharmonic_real_const := by
    rintro ⟨x, y⟩ h hy
    have hx : starRingEnd ℂ x = x := congrArg Prod.fst h
    refine ⟨x.re, ?_⟩
    change (x, y) = ((x.re : ℂ), 0)
    have hi := congrArg Complex.im hx
    simp at hi
    have hz : x.im = 0 := by linarith
    rw [show y = 0 from hy]
    congr 1
    exact Complex.ext rfl (by simpa using hz)
  l2Inner_harmonic_exact := by
    intro a f ha
    change a.1 = 0 at ha
    simp [ha]
  addFun_comm := add_comm
  addFun_assoc := add_assoc
  zeroFun_add := zero_add
  addFun_neg := add_neg_cancel
  smulFun_add := smul_add
  smulFun_neg := smul_neg
  neg_smulFun := neg_smul
  smulFun_smul := fun a b f => (mul_smul a b f).symm
  one_smulFun := one_smul ℂ
  zero01_add := zero_add
  add01_zero := add_zero
  smul01_smul := fun a b f => (mul_smul a b f).symm
  one_smul01 := one_smul ℂ
  add11_comm := add_comm
  add11_assoc := add_assoc
  zero11_add := zero_add
  add11_neg := add_neg_cancel
  smul11_add := mul_add
  smul11_neg := mul_neg
  neg_smul11 := neg_mul
  smul11_smul := fun a b c => (mul_assoc a b c).symm
  one_smul11 := one_mul
  smul11_zero := mul_zero
  eval_constFun := fun _ _ => rfl
  constFun_add := by intros; apply Prod.ext <;> simp
  constFun_zero := rfl
  smulFun_const := by intros; apply Prod.ext <;> simp [smul_eq_mul]
  conjFun_conjFun := by intros; apply Prod.ext <;> simp
  conjFun_add := by intros; apply Prod.ext <;> simp
  conjFun_neg := by intros; apply Prod.ext <;> simp
  conjFun_smul := by intros; apply Prod.ext <;> simp [smul_eq_mul]
  conjFun_const := by intros; simp
  dbar_add := by intros; simp
  dbar_neg := by intros; simp
  dbar_smul := by intros; simp
  dbar_const := fun _ => rfl
  del01_smul := fun _ _ => rfl
  del01_dbar := fun _ => rfl
  ddbar_add := fun _ _ => rfl
  ddbar_neg := fun _ => rfl
  ddbar_smul := fun _ _ => rfl
  conj11_smul := by intros; simp
  conj11_ddbar := fun _ => rfl
  kahler_conj_harmonic := fun _ h => h
  l2Inner_add_right := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring
  l2Inner_smul_right := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  intFun_zero := by simp
  intFun_const_eq_zero := by intro c h; simpa using h

noncomputable def field (t : ℂ × ℂ) : HolVecField model where
  vanishesAt _ := t.2 = 0
  contractOmega := t
  contractOmega_closed := trivial
  pair10 a := (starRingEnd ℂ a.2 * t.2, starRingEnd ℂ a.1 * t.1)
  pair10_holomorphic := by
    intro a ha
    change a.1 = 0 at ha
    change (starRingEnd ℂ a.1 * t.1, 0) = (0, 0)
    simp [ha]
  pair10_vanish := by
    intro a p hp
    change t.2 = 0 at hp
    change starRingEnd ℂ a.2 * t.2 = 0
    simp [hp]
  l2_contract_identity := by
    intro a
    exact add_comm _ _

theorem nonzeroLie : lieReOmega model (field (Complex.I, 0)) ≠ model.zero11 := by
  change (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * -(starRingEnd ℂ Complex.I) ≠ 0
  simp only [Complex.conj_I, neg_neg]
  convert Complex.I_ne_zero using 1 <;> ring

end OMA.P_mo_185585

open OMA.P_mo_185585

theorem OMA.solution : type_of% @OMA.S_mo_185585.main := by
  let h₀ : ∃ p, (field (0, 0)).vanishesAt p := ⟨(), rfl⟩
  let hε : ∃ p, (field (Complex.I, 0)).vanishesAt p := ⟨(), rfl⟩
  have hl₀ : lieReOmega model (field (0, 0)) = model.zero11 := by
    change (1 / 2 : ℂ) * 0 + (1 / 2 : ℂ) * -(starRingEnd ℂ 0) = 0
    simp
  refine ⟨existsPotential, obstruction, lieIdentity, realCriterion,
    model, (0, 1), field (0, 0), field (Complex.I, 0), field (0, 1), rfl, ?_,
    h₀, hl₀, (realCriterion _ _ h₀).mpr hl₀, hε, nonzeroLie, existsPotential _ _ hε,
    fun hr => nonzeroLie ((realCriterion _ _ hε).mp hr), ?_, ?_⟩
  · intro h
    have hh : (1 : ℂ) = 0 := congrArg Prod.snd h
    exact one_ne_zero hh
  · intro p h
    exact one_ne_zero (show (1 : ℂ) = 0 from h)
  · intro h
    have hh := obstruction model (field (0, 1)) h (0, 1) rfl
    exact one_ne_zero (show (1 : ℂ) = 0 by
      simpa using (show starRingEnd ℂ (1 : ℂ) * 1 = 0 from congrArg Prod.fst hh))
