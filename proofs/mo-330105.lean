import OMAStatements.S_mo_330105
import Mathlib.Init

namespace OMA.P_mo_330105

open OMA.S_mo_330105

/-! ## Section 1: Abelian group, mixed complex, and degree-cast helpers -/

section Basic
variable {M N : MixedComplexData}

private lemma castObj_rfl {n : Int} (x : M.obj n) : castObj M rfl x = x := rfl

private lemma castObj_trans {a b c : Int} (h1 : a = b) (h2 : b = c) (x : M.obj a) :
    castObj M h2 (castObj M h1 x) = castObj M (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma castObj_zero {a b : Int} (h : a = b) :
    castObj M h (M.zero a) = M.zero b := by
  subst h; rfl

private lemma castObj_add {a b : Int} (h : a = b) (x y : M.obj a) :
    castObj M h (M.add a x y) = M.add b (castObj M h x) (castObj M h y) := by
  subst h; rfl

private lemma castObj_neg {a b : Int} (h : a = b) (x : M.obj a) :
    castObj M h (M.neg a x) = M.neg b (castObj M h x) := by
  subst h; rfl

private lemma castObj_b {a b : Int} (h : a = b) (x : M.obj (a + 1)) :
    castObj M h (M.b a x) = M.b b (castObj M (congrArg (· + 1) h) x) := by
  subst h; rfl

private lemma castObj_B {a b : Int} (h : a = b) (x : M.obj a) :
    castObj M (congrArg (· + 1) h) (M.B a x) = M.B b (castObj M h x) := by
  subst h; rfl

private lemma castObj_hom (f : ∀ n : Int, M.obj n → N.obj n) {a b : Int} (h : a = b) (x : M.obj a) :
    f b (castObj M h x) = castObj N h (f a x) := by
  subst h; rfl

private lemma castObj_inj {a b : Int} (h : a = b) {x y : M.obj a}
    (hxy : castObj M h x = castObj M h y) : x = y := by
  subst h; exact hxy

private lemma castChain_cyclicPi {a b : Int} (h : a = b) (z : (cyclicPiChain M).obj a) (p : Nat) :
    castChain (cyclicPiChain M) h z p =
      castObj M (congrArg (fun k => k - 2 * (p : Int)) h) (z p) := by
  subst h; rfl

private lemma castChain_negCyclic {a b : Int} (h : a = b) (z : (negCyclicChain M).obj a) (p : Nat) :
    castChain (negCyclicChain M) h z p =
      castObj M (congrArg (fun k => k + 2 * (p : Int)) h) (z p) := by
  subst h; rfl

private lemma castChain_perCyclic {a b : Int} (h : a = b) (z : (perCyclicChain M).obj a) (p : Int) :
    castChain (perCyclicChain M) h z p =
      castObj M (congrArg (fun k => k - 2 * p) h) (z p) := by
  subst h; rfl

private lemma castChain_rfl {C : ChainData} {a : Int} (x : C.obj a) :
    castChain C rfl x = x := rfl

private lemma castChain_trans {C : ChainData} {a b c : Int} (h1 : a = b) (h2 : b = c) (x : C.obj a) :
    castChain C h2 (castChain C h1 x) = castChain C (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma castChain_zero {C : ChainData} {a b : Int} (h : a = b) :
    castChain C h (C.zero a) = C.zero b := by
  subst h; rfl

private lemma castChain_add {C : ChainData} {a b : Int} (h : a = b) (x y : C.obj a) :
    castChain C h (C.add a x y) = C.add b (castChain C h x) (castChain C h y) := by
  subst h; rfl

private lemma castChain_neg {C : ChainData} {a b : Int} (h : a = b) (x : C.obj a) :
    castChain C h (C.neg a x) = C.neg b (castChain C h x) := by
  subst h; rfl

private lemma castChain_d {C : ChainData} {a b : Int} (h : a = b) (x : C.obj (a + 1)) :
    castChain C h (C.d a x) = C.d b (castChain C (congrArg (· + 1) h) x) := by
  subst h; rfl

private lemma cyclicPi_zero_at (n : Int) (p : Nat) :
    (cyclicPiChain M).zero n p = M.zero (n - 2 * (p : Int)) := rfl

private lemma cyclicPi_add_at (n : Int) (x y : (cyclicPiChain M).obj n) (p : Nat) :
    (cyclicPiChain M).add n x y p = M.add (n - 2 * (p : Int)) (x p) (y p) := rfl

private lemma cyclicPi_neg_at (n : Int) (x : (cyclicPiChain M).obj n) (p : Nat) :
    (cyclicPiChain M).neg n x p = M.neg (n - 2 * (p : Int)) (x p) := rfl

-- Abelian group laws from IsMixedComplex M
private lemma m_add_assoc (hM : IsMixedComplex M) (n : Int) (x y z : M.obj n) :
    M.add n (M.add n x y) z = M.add n x (M.add n y z) := hM.1 n x y z

private lemma m_zero_add (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.add n (M.zero n) x = x := hM.2.1 n x

private lemma m_neg_add (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.add n (M.neg n x) x = M.zero n := hM.2.2.1 n x

private lemma m_add_comm (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.add n x y = M.add n y x := hM.2.2.2.1 n x y

private lemma m_add_zero (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.add n x (M.zero n) = x := by
  rw [m_add_comm hM, m_zero_add hM]

private lemma m_add_neg (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.add n x (M.neg n x) = M.zero n := by
  rw [m_add_comm hM, m_neg_add hM]

private lemma m_add_left_cancel (hM : IsMixedComplex M) (n : Int) {x y z : M.obj n}
    (h : M.add n x y = M.add n x z) : y = z := by
  have h1 := congrArg (M.add n (M.neg n x)) h
  rw [← m_add_assoc hM, ← m_add_assoc hM, m_neg_add hM, m_zero_add hM, m_zero_add hM] at h1
  exact h1

private lemma m_neg_eq_of_add_eq_zero (hM : IsMixedComplex M) (n : Int) {x y : M.obj n}
    (h : M.add n x y = M.zero n) : y = M.neg n x := by
  apply m_add_left_cancel hM n (x := x)
  rw [h, m_add_neg hM]

private lemma m_neg_zero (hM : IsMixedComplex M) (n : Int) :
    M.neg n (M.zero n) = M.zero n :=
  (m_neg_eq_of_add_eq_zero hM n (m_zero_add hM n (M.zero n))).symm

private lemma m_neg_neg (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.neg n (M.neg n x) = x :=
  (m_neg_eq_of_add_eq_zero hM n (m_neg_add hM n x)).symm

private lemma m_neg_add_distrib (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.neg n (M.add n x y) = M.add n (M.neg n x) (M.neg n y) := by
  symm
  apply m_neg_eq_of_add_eq_zero hM n
  calc M.add n (M.add n x y) (M.add n (M.neg n x) (M.neg n y))
      = M.add n x (M.add n y (M.add n (M.neg n x) (M.neg n y))) := m_add_assoc hM _ _ _ _
    _ = M.add n x (M.add n (M.neg n x) (M.add n y (M.neg n y))) := by
        congr 1; rw [← m_add_assoc hM, m_add_comm hM n y (M.neg n x), m_add_assoc hM]
    _ = M.add n (M.add n x (M.neg n x)) (M.add n y (M.neg n y)) := (m_add_assoc hM _ _ _ _).symm
    _ = M.zero n := by rw [m_add_neg hM, m_add_neg hM, m_zero_add hM]

private lemma m_sub_eq_zero_iff (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.add n x (M.neg n y) = M.zero n ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => M.add n t y) h
    rw [m_add_assoc hM, m_neg_add hM, m_add_zero hM, m_zero_add hM] at h1
    exact h1
  · intro h; rw [h, m_add_neg hM]

private lemma m_add_sub_cancel (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.add n (M.add n x y) (M.neg n y) = x := by
  rw [m_add_assoc hM, m_add_neg hM, m_add_zero hM]

private lemma m_sub_add_cancel (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.add n (M.add n x (M.neg n y)) y = x := by
  rw [m_add_assoc hM, m_neg_add hM, m_add_zero hM]

private lemma m_b_add (hM : IsMixedComplex M) (n : Int) (x y : M.obj (n + 1)) :
    M.b n (M.add (n + 1) x y) = M.add n (M.b n x) (M.b n y) := hM.2.2.2.2.1 n x y

private lemma m_B_add (hM : IsMixedComplex M) (n : Int) (x y : M.obj n) :
    M.B n (M.add n x y) = M.add (n + 1) (M.B n x) (M.B n y) := hM.2.2.2.2.2.1 n x y

private lemma m_b_b (hM : IsMixedComplex M) (n : Int) (x : M.obj (n + 1 + 1)) :
    M.b n (M.b (n + 1) x) = M.zero n := hM.2.2.2.2.2.2.1 n x

private lemma m_B_B (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.B (n + 1) (M.B n x) = M.zero (n + 1 + 1) := hM.2.2.2.2.2.2.2.1 n x

private lemma m_bB_Bb (hM : IsMixedComplex M) (n : Int) (x : M.obj (n + 1)) :
    M.add (n + 1) (M.b (n + 1) (M.B (n + 1) x)) (M.B n (M.b n x)) = M.zero (n + 1) :=
  hM.2.2.2.2.2.2.2.2 n x

private lemma m_b_zero (hM : IsMixedComplex M) (n : Int) :
    M.b n (M.zero (n + 1)) = M.zero n := by
  have h := m_b_add hM n (M.zero (n + 1)) (M.zero (n + 1))
  rw [m_zero_add hM] at h
  exact m_add_left_cancel hM n (x := M.b n (M.zero (n + 1))) (by rw [m_add_zero hM]; exact h.symm)

private lemma m_B_zero (hM : IsMixedComplex M) (n : Int) :
    M.B n (M.zero n) = M.zero (n + 1) := by
  have h := m_B_add hM n (M.zero n) (M.zero n)
  rw [m_zero_add hM] at h
  exact m_add_left_cancel hM (n + 1) (x := M.B n (M.zero n)) (by rw [m_add_zero hM]; exact h.symm)

private lemma m_b_neg (hM : IsMixedComplex M) (n : Int) (x : M.obj (n + 1)) :
    M.b n (M.neg (n + 1) x) = M.neg n (M.b n x) := by
  apply m_neg_eq_of_add_eq_zero hM n
  rw [← m_b_add hM, m_add_neg hM, m_b_zero hM]

private lemma m_B_neg (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.B n (M.neg n x) = M.neg (n + 1) (M.B n x) := by
  apply m_neg_eq_of_add_eq_zero hM (n + 1)
  rw [← m_B_add hM, m_add_neg hM, m_B_zero hM]

private lemma m_hom_zero (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) (n : Int) :
    f n (M.zero n) = N.zero n := by
  have h := hf.1 n (M.zero n) (M.zero n)
  rw [m_zero_add hM] at h
  exact m_add_left_cancel hN n (x := f n (M.zero n)) (by rw [m_add_zero hN]; exact h.symm)

private lemma m_hom_neg (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) (n : Int) (x : M.obj n) :
    f n (M.neg n x) = N.neg n (f n x) := by
  apply m_neg_eq_of_add_eq_zero hN n
  rw [← hf.1, m_add_neg hM, m_hom_zero hM hN hf]

private lemma hh_b_zero_of_im (hM : IsMixedComplex M) (n : Int) (u : M.obj (n + 1)) :
    M.b (n - 1) (castObj M (by omega) (M.b n u)) = M.zero (n - 1) := by
  have h1 : castObj M (by omega) (M.b n u) =
      M.b (n - 1 + 1) (castObj M (by omega) u) := by
    rw [castObj_b (a := n) (b := n - 1 + 1) (by omega) u]
  rw [h1, m_b_b hM]

private lemma hh_b_B (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    M.add n (M.b n (M.B n x))
      (castObj M (by omega) (M.B (n - 1) (M.b (n - 1) (castObj M (by omega) x)))) = M.zero n := by
  have h := m_bB_Bb hM (n - 1) (castObj M (by omega) x)
  have h2 := congrArg (castObj M (n := n - 1 + 1) (m := n) (by omega)) h
  rw [castObj_zero, castObj_add] at h2
  have hleft : castObj M (by omega) (M.b (n - 1 + 1) (M.B (n - 1 + 1) (castObj M (by omega) x))) =
      M.b n (M.B n x) := by
    rw [castObj_b (a := n - 1 + 1) (b := n) (by omega)]
    congr 1
    rw [castObj_B (a := n - 1 + 1) (b := n) (by omega), castObj_trans, castObj_rfl]
  rw [hleft] at h2
  exact h2

private lemma hh_inj {f : ∀ n : Int, M.obj n → N.obj n}
    (hHH : ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) (n : Int)
    (x : M.obj n) (hbx : M.b (n - 1) (castObj M (by omega) x) = M.zero (n - 1))
    (y : N.obj (n + 1)) (hby : N.b n y = f n x) :
    ∃ u : M.obj (n + 1), M.b n u = x :=
  (hHH n).1 x hbx ⟨y, hby⟩

private lemma hh_surj {f : ∀ n : Int, M.obj n → N.obj n}
    (hHH : ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) (n : Int)
    (z : N.obj n) (hbz : N.b (n - 1) (castObj N (by omega) z) = N.zero (n - 1)) :
    ∃ x : M.obj n, M.b (n - 1) (castObj M (by omega) x) = M.zero (n - 1) ∧
      ∃ y : N.obj (n + 1), N.add n (f n x) (N.neg n z) = N.b n y :=
  (hHH n).2 z hbz

/-! ## Section 2: Cyclic total complex CC^Pi basic identities -/

private lemma cyclicPi_add_assoc (hM : IsMixedComplex M) (n : Int)
    (x y z : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n ((cyclicPiChain M).add n x y) z =
      (cyclicPiChain M).add n x ((cyclicPiChain M).add n y z) := by
  funext p; exact m_add_assoc hM _ _ _ _

private lemma cyclicPi_zero_add (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n ((cyclicPiChain M).zero n) x = x := by
  funext p; exact m_zero_add hM _ _

private lemma cyclicPi_add_zero (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n x ((cyclicPiChain M).zero n) = x := by
  funext p; exact m_add_zero hM _ _

private lemma cyclicPi_add_comm (hM : IsMixedComplex M) (n : Int)
    (x y : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n x y = (cyclicPiChain M).add n y x := by
  funext p; exact m_add_comm hM _ _ _

private lemma cyclicPi_neg_add (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n ((cyclicPiChain M).neg n x) x = (cyclicPiChain M).zero n := by
  funext p; exact m_neg_add hM _ _

private lemma cyclicPi_add_neg (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).add n x ((cyclicPiChain M).neg n x) = (cyclicPiChain M).zero n := by
  funext p; exact m_add_neg hM _ _

private lemma cyclicPi_neg_add_distrib (hM : IsMixedComplex M) (n : Int)
    (x y : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).neg n ((cyclicPiChain M).add n x y) =
      (cyclicPiChain M).add n ((cyclicPiChain M).neg n x) ((cyclicPiChain M).neg n y) := by
  funext p; exact m_neg_add_distrib hM _ _ _

private lemma cyclicPi_neg_neg (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).neg n ((cyclicPiChain M).neg n x) = x := by
  funext p; exact m_neg_neg hM _ _

private lemma cyclicPi_d_add (hM : IsMixedComplex M) (n : Int)
    (x y : (cyclicPiChain M).obj (n + 1)) :
    (cyclicPiChain M).d n ((cyclicPiChain M).add (n + 1) x y) =
      (cyclicPiChain M).add n ((cyclicPiChain M).d n x) ((cyclicPiChain M).d n y) := by
  funext p
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [castObj_add, castObj_add, m_b_add hM, m_B_add hM, castObj_add]
  calc M.add _ (M.add _ (M.b _ _) (M.b _ _)) (M.add _ (castObj M _ _) (castObj M _ _))
      = M.add _ (M.b _ _) (M.add _ (M.b _ _) (M.add _ (castObj M _ _) (castObj M _ _))) :=
        m_add_assoc hM _ _ _ _
    _ = M.add _ (M.b _ _) (M.add _ (castObj M _ _) (M.add _ (M.b _ _) (castObj M _ _))) := by
        congr 1; rw [← m_add_assoc hM, m_add_comm hM _ (M.b _ _) (castObj M _ _), m_add_assoc hM]
    _ = M.add _ (M.add _ (M.b _ _) (castObj M _ _)) (M.add _ (M.b _ _) (castObj M _ _)) :=
        (m_add_assoc hM _ _ _ _).symm

private lemma cyclicPi_d_zero (hM : IsMixedComplex M) (n : Int) :
    (cyclicPiChain M).d n ((cyclicPiChain M).zero (n + 1)) = (cyclicPiChain M).zero n := by
  funext p
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [castObj_zero, castObj_zero, m_b_zero hM, m_B_zero hM, castObj_zero, m_zero_add hM]

private lemma cyclicPi_d_neg (hM : IsMixedComplex M) (n : Int)
    (x : (cyclicPiChain M).obj (n + 1)) :
    (cyclicPiChain M).d n ((cyclicPiChain M).neg (n + 1) x) =
      (cyclicPiChain M).neg n ((cyclicPiChain M).d n x) := by
  funext p
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [castObj_neg, castObj_neg, m_b_neg hM, m_B_neg hM, castObj_neg, m_neg_add_distrib hM]

private lemma cyclicPi_d_comp (hM : IsMixedComplex M) (n : Int)
    (z : (cyclicPiChain M).obj (n + 1 + 1)) :
    (cyclicPiChain M).d n ((cyclicPiChain M).d (n + 1) z) = (cyclicPiChain M).zero n := by
  funext p
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [castObj_add, castObj_add, m_b_add hM, m_B_add hM, castObj_add]
  have h1 : M.b (n - 2 * (p : Int))
      (castObj M (by omega)
        (M.b (n + 1 - 2 * (p : Int)) (castObj M (by omega) (z p)))) = M.zero _ := by
    rw [castObj_b (a := n + 1 - 2 * (p : Int)) (b := n - 2 * (p : Int) + 1) (by omega),
        m_b_b hM]
  have h4 : castObj M (by omega)
      (M.B (n - 2 * (p : Int) - 1)
        (castObj M (n := n + 1 - 2 * ((p + 1 : Nat) : Int)) (m := n - 2 * (p : Int) - 1) (by omega)
          (castObj M (by omega)
            (M.B (n + 1 - 2 * ((p + 1 : Nat) : Int) - 1)
              (castObj M (by omega) (z (p + 1 + 1))))))) = M.zero (n - 2 * (p : Int)) := by
    rw [castObj_trans]
    let k0 : Int := n + 1 - 2 * ((p + 1 : Nat) : Int) - 1
    let v0 : M.obj k0 := castObj M (by omega) (z (p + 1 + 1))
    have hB2 : M.B (n - 2 * (p : Int) - 1) (castObj M (by omega) (M.B k0 v0)) =
        castObj M (n := k0 + 1 + 1) (m := n - 2 * (p : Int) - 1 + 1) (by omega) (M.B (k0 + 1) (M.B k0 v0)) := by
      symm; exact castObj_B (a := k0 + 1) (b := n - 2 * (p : Int) - 1) (by omega) (M.B k0 v0)
    rw [hB2, m_B_B hM, castObj_zero, castObj_zero]
  rw [h1, h4, m_zero_add hM, m_add_zero hM]
  -- Middle two terms: b(B(z_{p+1})) + B(b(z_{p+1})) = 0
  let m0 : Int := n - 2 * (p : Int) - 1
  let w : M.obj (m0 + 1) := castObj M (by omega) (z (p + 1))
  have hm2 : M.b (n - 2 * (p : Int))
      (castObj M (n := n + 1 - 2 * (p : Int)) (m := n - 2 * (p : Int) + 1) (by omega)
        (castObj M (n := n + 1 - 2 * (p : Int) - 1 + 1) (m := n + 1 - 2 * (p : Int)) (by omega)
          (M.B (n + 1 - 2 * (p : Int) - 1) (castObj M (by omega) (z (p + 1)))))) =
      castObj M (n := m0 + 1) (m := n - 2 * (p : Int)) (by omega) (M.b (m0 + 1) (M.B (m0 + 1) w)) := by
    rw [castObj_trans]
    rw [castObj_b (a := m0 + 1) (b := n - 2 * (p : Int)) (by omega)]
    congr 1
    rw [castObj_B (a := n + 1 - 2 * (p : Int) - 1) (b := n - 2 * (p : Int)) (by omega)]
    rw [castObj_B (a := m0 + 1) (b := n - 2 * (p : Int)) (by omega)]
    congr 1
    simp only [w]
    rw [castObj_trans, castObj_trans]
  have hm3 : castObj M (n := n - 2 * (p : Int) - 1 + 1) (m := n - 2 * (p : Int)) (by omega)
      (M.B (n - 2 * (p : Int) - 1)
        (castObj M (n := n + 1 - 2 * ((p + 1 : Nat) : Int)) (m := n - 2 * (p : Int) - 1) (by omega)
          (M.b (n + 1 - 2 * ((p + 1 : Nat) : Int)) (castObj M (by omega) (z (p + 1)))))) =
      castObj M (n := m0 + 1) (m := n - 2 * (p : Int)) (by omega) (M.B m0 (M.b m0 w)) := by
    congr 1
    congr 1
    rw [castObj_b (a := n + 1 - 2 * ((p + 1 : Nat) : Int)) (b := m0) (by omega)]
    simp only [w]
    rw [castObj_trans]
  rw [hm2, hm3, ← castObj_add, m_bB_Bb hM m0 w, castObj_zero]

private lemma cyclicPi_d_cast_comp (hM : IsMixedComplex M) (n : Int)
    (u : (cyclicPiChain M).obj (n + 1)) :
    (cyclicPiChain M).d (n - 1)
      (castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).d n u)) =
      (cyclicPiChain M).zero (n - 1) := by
  have h := cyclicPi_d_comp hM (n - 1) (castChain (cyclicPiChain M) (by omega) u)
  have hcast : (cyclicPiChain M).d (n - 1 + 1) (castChain (cyclicPiChain M) (by omega) u) =
      castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).d n u) := by
    funext p
    have hu1 := castChain_cyclicPi (M := M) (a := n + 1) (b := n - 1 + 1 + 1) (by omega) u p
    have hu2 := castChain_cyclicPi (M := M) (a := n + 1) (b := n - 1 + 1 + 1) (by omega) u (p + 1)
    rw [castChain_cyclicPi]
    change cyclicPiDiff M (n - 1 + 1) (castChain (cyclicPiChain M) (by omega) u) p =
      castObj M _ (cyclicPiDiff M n u p)
    simp only [cyclicPiDiff]
    rw [hu1, hu2, castObj_add]
    congr 1
    · rw [castObj_b (a := n - 2 * (p : Int)) (b := n - 1 + 1 - 2 * (p : Int)) (by omega), castObj_trans, castObj_trans]
    · rw [castObj_trans, castObj_trans]
      have hB := castObj_B (M := M) (a := n - 2 * (p : Int) - 1) (b := n - 1 + 1 - 2 * (p : Int) - 1) (by omega)
        (castObj M (by omega) (u (p + 1)))
      rw [castObj_trans] at hB
      rw [← hB, castObj_trans]
  rw [hcast] at h
  exact h

private lemma mapCyclicPi_add {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (n : Int) (x y : (cyclicPiChain M).obj n) :
    mapCyclicPi f n ((cyclicPiChain M).add n x y) =
      (cyclicPiChain N).add n (mapCyclicPi f n x) (mapCyclicPi f n y) := by
  funext p; exact hf.1 _ _ _

private lemma mapCyclicPi_zero (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) (n : Int) :
    mapCyclicPi f n ((cyclicPiChain M).zero n) = (cyclicPiChain N).zero n := by
  funext p; exact m_hom_zero hM hN hf _

private lemma mapCyclicPi_neg (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) (n : Int)
    (x : (cyclicPiChain M).obj n) :
    mapCyclicPi f n ((cyclicPiChain M).neg n x) =
      (cyclicPiChain N).neg n (mapCyclicPi f n x) := by
  funext p; exact m_hom_neg hM hN hf _ _

private lemma mapCyclicPi_d {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (n : Int) (z : (cyclicPiChain M).obj (n + 1)) :
    mapCyclicPi f n ((cyclicPiChain M).d n z) =
      (cyclicPiChain N).d n (mapCyclicPi f (n + 1) z) := by
  funext p
  simp only [mapCyclicPi, cyclicPiChain, cyclicPiDiff]
  rw [hf.1, hf.2.1, castObj_hom f, castObj_hom f, hf.2.2, castObj_hom f]

private lemma mapCyclicPi_cast {f : ∀ n : Int, M.obj n → N.obj n} {a b : Int} (h : a = b)
    (z : (cyclicPiChain M).obj a) :
    mapCyclicPi f b (castChain (cyclicPiChain M) h z) =
      castChain (cyclicPiChain N) h (mapCyclicPi f a z) := by
  subst h; rfl

/-! ## Section 3: Support bounds, single-coordinate injection, and shift S -/

private def HasSupportLe (M : MixedComplexData) (K : Nat) (n : Int)
    (z : (cyclicPiChain M).obj n) : Prop :=
  ∀ p : Nat, K ≤ p → z p = M.zero (n - 2 * (p : Int))

private lemma supportLe_mono {K1 K2 : Nat} (hK : K1 ≤ K2) {n : Int}
    {z : (cyclicPiChain M).obj n} (hz : HasSupportLe M K1 n z) :
    HasSupportLe M K2 n z :=
  fun p hp => hz p (Nat.le_trans hK hp)

private lemma supportLe_zero (K : Nat) (n : Int) :
    HasSupportLe M K n ((cyclicPiChain M).zero n) :=
  fun _ _ => rfl

private lemma supportLe_add (hM : IsMixedComplex M) {K : Nat} {n : Int}
    {x y : (cyclicPiChain M).obj n}
    (hx : HasSupportLe M K n x) (hy : HasSupportLe M K n y) :
    HasSupportLe M K n ((cyclicPiChain M).add n x y) := by
  intro p hp
  simp only [cyclicPiChain, hx p hp, hy p hp, m_zero_add hM]

private lemma supportLe_neg (hM : IsMixedComplex M) {K : Nat} {n : Int}
    {x : (cyclicPiChain M).obj n} (hx : HasSupportLe M K n x) :
    HasSupportLe M K n ((cyclicPiChain M).neg n x) := by
  intro p hp
  simp only [cyclicPiChain, hx p hp, m_neg_zero hM]

private lemma supportLe_d (hM : IsMixedComplex M) {K : Nat} {n : Int}
    {z : (cyclicPiChain M).obj (n + 1)} (hz : HasSupportLe M K (n + 1) z) :
    HasSupportLe M K n ((cyclicPiChain M).d n z) := by
  intro p hp
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [hz p hp, hz (p + 1) (Nat.le_trans hp (Nat.le_succ p)),
      castObj_zero, castObj_zero, m_b_zero hM, m_B_zero hM, castObj_zero, m_zero_add hM]

private lemma supportLe_map (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    {K : Nat} {n : Int} {z : (cyclicPiChain M).obj n} (hz : HasSupportLe M K n z) :
    HasSupportLe N K n (mapCyclicPi f n z) := by
  intro p hp
  simp only [mapCyclicPi, hz p hp, m_hom_zero hM hN hf]

private lemma finSupport_add (hM : IsMixedComplex M) {n : Int}
    {x y : (cyclicPiChain M).obj n} (hx : HasFinSupport M n x) (hy : HasFinSupport M n y) :
    HasFinSupport M n ((cyclicPiChain M).add n x y) := by
  rcases hx with ⟨Kx, hKx⟩
  rcases hy with ⟨Ky, hKy⟩
  exact ⟨max Kx Ky, supportLe_add hM (supportLe_mono (Nat.le_max_left _ _) hKx)
    (supportLe_mono (Nat.le_max_right _ _) hKy)⟩

private lemma finSupport_neg (hM : IsMixedComplex M) {n : Int}
    {x : (cyclicPiChain M).obj n} (hx : HasFinSupport M n x) :
    HasFinSupport M n ((cyclicPiChain M).neg n x) := by
  rcases hx with ⟨K, hK⟩
  exact ⟨K, supportLe_neg hM hK⟩

private lemma finSupport_d (hM : IsMixedComplex M) {n : Int}
    {z : (cyclicPiChain M).obj (n + 1)} (hz : HasFinSupport M (n + 1) z) :
    HasFinSupport M n ((cyclicPiChain M).d n z) := by
  rcases hz with ⟨K, hK⟩
  exact ⟨K, supportLe_d hM hK⟩

private lemma finSupport_map (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    {n : Int} {z : (cyclicPiChain M).obj n} (hz : HasFinSupport M n z) :
    HasFinSupport N n (mapCyclicPi f n z) := by
  rcases hz with ⟨K, hK⟩
  exact ⟨K, supportLe_map hM hN hf hK⟩

/-- Single-coordinate embedding into CC^Pi_n(M) at index K. -/
private def singleAt (M : MixedComplexData) (K : Nat) (n : Int)
    (x : M.obj (n - 2 * (K : Int))) : (cyclicPiChain M).obj n :=
  fun p =>
    if h : p = K then
      castObj M (congrArg (fun q : Nat => n - 2 * (q : Int)) h.symm) x
    else
      M.zero (n - 2 * (p : Int))

private lemma singleAt_at (K : Nat) (n : Int) (x : M.obj (n - 2 * (K : Int))) :
    singleAt M K n x K = x := by
  simp only [singleAt, ↓reduceDIte, castObj_rfl]

private lemma singleAt_ne {K p : Nat} (h : p ≠ K) (n : Int) (x : M.obj (n - 2 * (K : Int))) :
    singleAt M K n x p = M.zero (n - 2 * (p : Int)) := by
  simp only [singleAt, h, ↓reduceDIte]

private lemma singleAt_supportLe (K : Nat) (n : Int) (x : M.obj (n - 2 * (K : Int))) :
    HasSupportLe M (K + 1) n (singleAt M K n x) := by
  intro p hp
  exact singleAt_ne (by omega) n x

private lemma mapCyclicPi_singleAt (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (K : Nat) (n : Int) (x : M.obj (n - 2 * (K : Int))) :
    mapCyclicPi f n (singleAt M K n x) = singleAt N K n (f (n - 2 * (K : Int)) x) := by
  funext p
  simp only [mapCyclicPi, singleAt]
  by_cases h : p = K
  · subst h; simp only [↓reduceDIte, castObj_rfl]
  · simp only [h, ↓reduceDIte, m_hom_zero hM hN hf]

/-- At the top coordinate K of a sequence supported in < K + 1, (D z)_K = b(z_K). -/
private lemma cyclicPi_d_top (hM : IsMixedComplex M) {K : Nat} {n : Int}
    {z : (cyclicPiChain M).obj (n + 1)} (hz : HasSupportLe M (K + 1) (n + 1) z) :
    (cyclicPiChain M).d n z K =
      M.b (n - 2 * (K : Int)) (castObj M (by omega) (z K)) := by
  simp only [cyclicPiChain, cyclicPiDiff]
  rw [hz (K + 1) (Nat.le_refl _), castObj_zero, m_B_zero hM, castObj_zero, m_add_zero hM]

private lemma cyclicPi_d_cast_top (hM : IsMixedComplex M) {K : Nat} {n : Int}
    {z : (cyclicPiChain M).obj n} (hz : HasSupportLe M (K + 1) n z) :
    (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z) K =
      M.b (n - 1 - 2 * (K : Int)) (castObj M (by omega) (z K)) := by
  have hcast : HasSupportLe M (K + 1) (n - 1 + 1) (castChain (cyclicPiChain M) (by omega) z) := by
    intro p hp
    rw [castChain_cyclicPi, hz p hp, castObj_zero]
  rw [cyclicPi_d_top hM hcast, castChain_cyclicPi, castObj_trans]

/-- If z is supported in < K + 1 and z K = 0, then z is supported in < K. -/
private lemma supportLe_pred_of_top_zero {K : Nat} {n : Int}
    {z : (cyclicPiChain M).obj n} (hz : HasSupportLe M (K + 1) n z)
    (htop : z K = M.zero (n - 2 * (K : Int))) :
    HasSupportLe M K n z := by
  intro p hp
  by_cases h : p = K
  · subst h; exact htop
  · exact hz p (by omega)

/-! ## Section 4: Part 1 (=>): HH_* iso => HC^oplus_* iso via finite support induction -/

private def IsTruncIso (M N : MixedComplexData) (f : ∀ n : Int, M.obj n → N.obj n)
    (K : Nat) : Prop :=
  ∀ n : Int,
    (∀ z : (cyclicPiChain M).obj n,
      HasSupportLe M K n z →
      (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z) =
        (cyclicPiChain M).zero (n - 1) →
      (∃ y : (cyclicPiChain N).obj (n + 1),
        HasSupportLe N K (n + 1) y ∧ (cyclicPiChain N).d n y = mapCyclicPi f n z) →
      ∃ u : (cyclicPiChain M).obj (n + 1),
        HasSupportLe M K (n + 1) u ∧ (cyclicPiChain M).d n u = z) ∧
    (∀ w : (cyclicPiChain N).obj n,
      HasSupportLe N K n w →
      (cyclicPiChain N).d (n - 1) (castChain (cyclicPiChain N) (by omega) w) =
        (cyclicPiChain N).zero (n - 1) →
      ∃ z : (cyclicPiChain M).obj n,
        HasSupportLe M K n z ∧
        (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z) =
          (cyclicPiChain M).zero (n - 1) ∧
        ∃ y : (cyclicPiChain N).obj (n + 1),
          HasSupportLe N K (n + 1) y ∧
          (cyclicPiChain N).add n (mapCyclicPi f n z) ((cyclicPiChain N).neg n w) =
            (cyclicPiChain N).d n y)

private lemma truncIso_zero (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) :
    IsTruncIso M N f 0 := by
  intro n
  constructor
  · intro z hz _ _
    refine ⟨(cyclicPiChain M).zero (n + 1), supportLe_zero 0 (n + 1), ?_⟩
    rw [cyclicPi_d_zero hM]
    funext p; exact (hz p (Nat.zero_le p)).symm
  · intro w hw _
    refine ⟨(cyclicPiChain M).zero n, supportLe_zero 0 n, ?_,
      (cyclicPiChain N).zero (n + 1), supportLe_zero 0 (n + 1), ?_⟩
    · have h0 : castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).zero n) =
          (cyclicPiChain M).zero (n - 1 + 1) := by
        funext p; rw [castChain_cyclicPi]; exact castObj_zero _
      rw [h0, cyclicPi_d_zero hM]
    · have hw0 : w = (cyclicPiChain N).zero n := by
        funext p; exact hw p (Nat.zero_le p)
      rw [hw0, mapCyclicPi_zero hM hN hf, cyclicPi_d_zero hN]
      funext p; simp only [cyclicPiChain, m_neg_zero hN, m_zero_add hN]

private lemma truncIso_succ (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (hHH : ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n)
    {K : Nat} (ih : IsTruncIso M N f K) :
    IsTruncIso M N f (K + 1) := by
  intro n
  constructor
  · -- Injectivity at support level K + 1
    intro z hz hdz ⟨y, hy, hdy⟩
    let dK : Int := n - 2 * (K : Int)
    -- Step 1: z K is a b-cycle in degree dK, and f (z K) = b (castObj y K)
    have hbzK : M.b (dK - 1) (castObj M (by omega) (z K)) = M.zero (dK - 1) := by
      have htop := congrFun hdz K
      rw [cyclicPi_d_cast_top hM hz, cyclicPi_zero_at] at htop
      have hcast := congrArg (castObj M (n := n - 1 - 2 * (K : Int)) (m := dK - 1) (by omega)) htop
      rw [castObj_zero, castObj_b (a := n - 1 - 2 * (K : Int)) (b := dK - 1) (by omega),
          castObj_trans] at hcast
      exact hcast
    have hfyK : N.b dK (castObj N (by omega) (y K)) = f dK (z K) := by
      have htop := congrFun hdy K
      rw [cyclicPi_d_top hN hy] at htop
      exact htop
    -- Step 2: HH-Inj gives uK in M_{dK + 1} with b uK = z K
    rcases hh_inj hHH dK (z K) hbzK (castObj N (by omega) (y K)) hfyK with ⟨uK, hbuK⟩
    -- Step 3: f uK - castObj (y K) is a b-cycle in N_{dK + 1}
    let rem : N.obj (dK + 1) := N.add (dK + 1) (castObj N (by omega) (y K)) (N.neg (dK + 1) (f (dK + 1) uK))
    have hbrem : N.b (dK + 1 - 1) (castObj N (by omega) rem) = N.zero (dK + 1 - 1) := by
      change N.b (dK + 1 - 1) (castObj N (by omega) rem) = N.zero (dK + 1 - 1)
      have h := congrArg (castObj N (n := dK) (m := dK + 1 - 1) (by omega)) (by
        show N.b dK rem = N.zero dK
        simp only [rem]
        rw [m_b_add hN, m_b_neg hN, hfyK, ← hf.2.1, hbuK, m_add_neg hN])
      rw [castObj_b (a := dK) (b := dK + 1 - 1) (by omega), castObj_zero] at h
      exact h
    -- Step 4: HH-Surj gives cK in M_{dK+1} (b cK = 0) and vK in N_{dK+2} with f cK - rem = b vK
    rcases hh_surj hHH (dK + 1) rem hbrem with ⟨cK, hbcK, vK, hbvK⟩
    -- Set uTopK := uK + cK (cast to (n + 1) - 2K)
    let uTopVal : M.obj ((n + 1) - 2 * (K : Int)) :=
      castObj M (by omega) (M.add (dK + 1) uK cK)
    let uTop : (cyclicPiChain M).obj (n + 1) := singleAt M K (n + 1) uTopVal
    let vTop : (cyclicPiChain N).obj (n + 1 + 1) :=
      singleAt N K (n + 1 + 1) (castObj N (by omega) vK)
    let z' : (cyclicPiChain M).obj n :=
      (cyclicPiChain M).add n z ((cyclicPiChain M).neg n ((cyclicPiChain M).d n uTop))
    let y' : (cyclicPiChain N).obj (n + 1) :=
      (cyclicPiChain N).add (n + 1)
        ((cyclicPiChain N).add (n + 1) y ((cyclicPiChain N).neg (n + 1) (mapCyclicPi f (n + 1) uTop)))
        ((cyclicPiChain N).d (n + 1) vTop)
    -- Verify b cK = 0 at degree dK
    have hbcK' : M.b dK cK = M.zero dK := by
      have h := congrArg (castObj M (n := dK + 1 - 1) (m := dK) (by omega)) hbcK
      rw [castObj_zero, castObj_b (a := dK + 1 - 1) (b := dK) (by omega),
          castObj_trans, castObj_rfl] at h
      exact h
    -- Verify z' has support < K
    have hz'_sup : HasSupportLe M K n z' := by
      apply supportLe_pred_of_top_zero
        (supportLe_add hM hz (supportLe_neg hM (supportLe_d hM (singleAt_supportLe K (n + 1) uTopVal))))
      change M.add _ (z K) (M.neg _ ((cyclicPiChain M).d n uTop K)) = M.zero _
      rw [cyclicPi_d_top hM (singleAt_supportLe K (n + 1) uTopVal)]
      simp only [singleAt_at]
      simp only [uTopVal]
      rw [castObj_trans, castObj_rfl, m_b_add hM, hbuK, hbcK', m_add_zero hM, m_add_neg hM]
    -- Verify D z' = 0
    have hdz' : (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z') =
        (cyclicPiChain M).zero (n - 1) := by
      have hcast : castChain (cyclicPiChain M) (by omega) z' =
          (cyclicPiChain M).add (n - 1 + 1)
            (castChain (cyclicPiChain M) (by omega) z)
            ((cyclicPiChain M).neg (n - 1 + 1)
              (castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).d n uTop))) := by
        simp only [z']; rw [castChain_add, castChain_neg]
      rw [hcast, cyclicPi_d_add hM, cyclicPi_d_neg hM, hdz, cyclicPi_d_cast_comp hM,
          cyclicPi_zero_add hM]
      funext p; exact m_neg_zero hM _
    -- Verify y' has support < K
    have hy'_sup : HasSupportLe N K (n + 1) y' := by
      apply supportLe_pred_of_top_zero
        (supportLe_add hN
          (supportLe_add hN hy (supportLe_neg hN (supportLe_map hM hN hf (singleAt_supportLe K (n + 1) uTopVal))))
          (supportLe_d hN (singleAt_supportLe K (n + 1 + 1) _)))
      change N.add _ (N.add _ (y K) (N.neg _ (mapCyclicPi f (n + 1) uTop K))) ((cyclicPiChain N).d (n + 1) vTop K) = N.zero _
      rw [cyclicPi_d_top hN (singleAt_supportLe K (n + 1 + 1) _)]
      simp only [mapCyclicPi, singleAt_at]
      apply castObj_inj (a := (n + 1) - 2 * (K : Int)) (b := dK + 1) (by omega)
      rw [castObj_zero, castObj_add, castObj_add, castObj_neg]
      have h1 : castObj N (by omega) (f ((n + 1) - 2 * (K : Int)) uTopVal) =
          f (dK + 1) (M.add (dK + 1) uK cK) := by
        simp only [uTopVal]; rw [castObj_hom f, castObj_trans, castObj_rfl]
      have h2 : castObj N (by omega)
          (N.b ((n + 1) - 2 * (K : Int))
            (castObj N (n := (n + 1 + 1) - 2 * (K : Int)) (by omega) (castObj N (by omega) vK))) =
          N.b (dK + 1) vK := by
        rw [castObj_b (a := (n + 1) - 2 * (K : Int)) (b := dK + 1) (by omega),
            castObj_trans, castObj_trans, castObj_rfl]
      have huTopK : uTop K = uTopVal := singleAt_at K (n + 1) uTopVal
      rw [huTopK, h1, h2, hf.1, m_neg_add_distrib hN, ← hbvK]
      -- Goal: (yK + (-f uK + -f cK)) + (f cK + -rem) = 0, where rem = yK + -f uK
      rw [← m_add_assoc hN (dK + 1) (castObj N _ (y K))]
      change N.add (dK + 1)
        (N.add (dK + 1) rem (N.neg (dK + 1) (f (dK + 1) cK)))
        (N.add (dK + 1) (f (dK + 1) cK) (N.neg (dK + 1) rem)) = N.zero (dK + 1)
      rw [m_add_assoc hN, ← m_add_assoc hN (dK + 1) (N.neg (dK + 1) (f (dK + 1) cK)),
          m_neg_add hN, m_zero_add hN, m_add_neg hN]
    -- Verify D y' = map f z'
    have hdy' : (cyclicPiChain N).d n y' = mapCyclicPi f n z' := by
      simp only [y', z']
      rw [cyclicPi_d_add hN, cyclicPi_d_add hN, cyclicPi_d_neg hN, cyclicPi_d_comp hN,
          cyclicPi_add_zero hN, hdy, ← mapCyclicPi_d hf,
          mapCyclicPi_add hf, mapCyclicPi_neg hM hN hf]
    -- Apply IH at K
    rcases (ih n).1 z' hz'_sup hdz' ⟨y', hy'_sup, hdy'⟩ with ⟨u', hu'_sup, hdu'⟩
    refine ⟨(cyclicPiChain M).add (n + 1) u' uTop,
      supportLe_add hM (supportLe_mono (Nat.le_succ K) hu'_sup) (singleAt_supportLe K (n + 1) uTopVal), ?_⟩
    rw [cyclicPi_d_add hM, hdu']
    simp only [z']
    rw [cyclicPi_add_assoc hM, cyclicPi_neg_add hM, cyclicPi_add_zero hM]
  · -- Surjectivity at support level K + 1
    intro w hw hdw
    let dK : Int := n - 2 * (K : Int)
    -- Step 1: w K is a b-cycle in N_{dK}
    have hbwK : N.b (dK - 1) (castObj N (by omega) (w K)) = N.zero (dK - 1) := by
      have htop := congrFun hdw K
      rw [cyclicPi_d_cast_top hN hw, cyclicPi_zero_at] at htop
      have hcast := congrArg (castObj N (n := n - 1 - 2 * (K : Int)) (m := dK - 1) (by omega)) htop
      rw [castObj_zero, castObj_b (a := n - 1 - 2 * (K : Int)) (b := dK - 1) (by omega),
          castObj_trans] at hcast
      exact hcast
    -- Step 2: HH-Surj gives zK in M_{dK} (b zK = 0) and yK in N_{dK+1} with f zK - w K = b yK
    rcases hh_surj hHH dK (w K) hbwK with ⟨zK, hbzK, yK, hbyK⟩
    let zTop : (cyclicPiChain M).obj n := singleAt M K n zK
    let yTop : (cyclicPiChain N).obj (n + 1) :=
      singleAt N K (n + 1) (castObj N (by omega) yK)
    -- Step 3: D(zTop) has support < K (since (D zTop)_K = b zK = 0) and is a D-cycle
    let dzTop : (cyclicPiChain M).obj (n - 1) :=
      (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) zTop)
    have hdzTop_sup : HasSupportLe M K (n - 1) dzTop := by
      apply supportLe_pred_of_top_zero
      · apply supportLe_d hM
        intro p hp
        rw [castChain_cyclicPi]; simp only [zTop]; rw [singleAt_supportLe K n zK p hp, castObj_zero]
      · simp only [dzTop]
        rw [cyclicPi_d_cast_top hM (singleAt_supportLe K n zK), singleAt_at]
        have h := congrArg (castObj M (n := dK - 1) (m := n - 1 - 2 * (K : Int)) (by omega)) hbzK
        rw [castObj_zero, castObj_b (a := dK - 1) (b := n - 1 - 2 * (K : Int)) (by omega),
            castObj_trans] at h
        exact h
    have hddzTop : (cyclicPiChain M).d (n - 1 - 1)
        (castChain (cyclicPiChain M) (by omega) dzTop) = (cyclicPiChain M).zero (n - 1 - 1) :=
      cyclicPi_d_cast_comp hM (n - 1) (castChain (cyclicPiChain M) (by omega) zTop)
    -- Step 4: w' := map f zTop - w - D yTop has support < K and D(cast w') = map f dzTop
    let w' : (cyclicPiChain N).obj n :=
      (cyclicPiChain N).add n
        ((cyclicPiChain N).add n (mapCyclicPi f n zTop) ((cyclicPiChain N).neg n w))
        ((cyclicPiChain N).neg n ((cyclicPiChain N).d n yTop))
    have hw'_sup : HasSupportLe N K n w' := by
      apply supportLe_pred_of_top_zero
        (supportLe_add hN
          (supportLe_add hN (supportLe_map hM hN hf (singleAt_supportLe K n zK)) (supportLe_neg hN hw))
          (supportLe_neg hN (supportLe_d hN (singleAt_supportLe K (n + 1) _))))
      change N.add _ (N.add _ (mapCyclicPi f n zTop K) (N.neg _ (w K))) (N.neg _ ((cyclicPiChain N).d n yTop K)) = N.zero _
      rw [cyclicPi_d_top hN (singleAt_supportLe K (n + 1) _)]
      have hzTopK : zTop K = zK := singleAt_at K n zK
      simp only [mapCyclicPi, singleAt_at, hzTopK]
      rw [castObj_trans, castObj_rfl, ← hbyK, m_add_neg hN]
    have hdw' : (cyclicPiChain N).d (n - 1) (castChain (cyclicPiChain N) (by omega) w') =
        mapCyclicPi f (n - 1) dzTop := by
      have hcast : castChain (cyclicPiChain N) (by omega) w' =
          (cyclicPiChain N).add (n - 1 + 1)
            ((cyclicPiChain N).add (n - 1 + 1)
              (castChain (cyclicPiChain N) (by omega) (mapCyclicPi f n zTop))
              ((cyclicPiChain N).neg (n - 1 + 1) (castChain (cyclicPiChain N) (by omega) w)))
            ((cyclicPiChain N).neg (n - 1 + 1)
              (castChain (cyclicPiChain N) (by omega) ((cyclicPiChain N).d n yTop))) := by
        simp only [w']; rw [castChain_add, castChain_add, castChain_neg, castChain_neg]
      rw [hcast, cyclicPi_d_add hN, cyclicPi_d_add hN, cyclicPi_d_neg hN, cyclicPi_d_neg hN,
          hdw, cyclicPi_d_cast_comp hN]
      have hneg0 : (cyclicPiChain N).neg (n - 1) ((cyclicPiChain N).zero (n - 1)) =
          (cyclicPiChain N).zero (n - 1) := by funext p; exact m_neg_zero hN _
      rw [hneg0, cyclicPi_add_zero hN, cyclicPi_add_zero hN, ← mapCyclicPi_cast, ← mapCyclicPi_d hf]
    -- Step 5: IH-Inj in degree n - 1 gives z' with support < K and D z' = dzTop
    have hw'_cast_sup : HasSupportLe N K (n - 1 + 1) (castChain (cyclicPiChain N) (by omega) w') := by
      intro p hp; rw [castChain_cyclicPi, hw'_sup p hp, castObj_zero]
    rcases (ih (n - 1)).1 dzTop hdzTop_sup hddzTop ⟨castChain (cyclicPiChain N) (by omega) w', hw'_cast_sup, hdw'⟩
      with ⟨z'c, hz'c_sup, hdz'c⟩
    let z' : (cyclicPiChain M).obj n := castChain (cyclicPiChain M) (by omega) z'c
    have hz'_sup : HasSupportLe M K n z' := by
      intro p hp; simp only [z']; rw [castChain_cyclicPi, hz'c_sup p hp, castObj_zero]
    -- Set z1 := zTop - z', which is a D-cycle with support < K + 1
    let z1 : (cyclicPiChain M).obj n := (cyclicPiChain M).add n zTop ((cyclicPiChain M).neg n z')
    have hdz1 : (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z1) =
        (cyclicPiChain M).zero (n - 1) := by
      have hcast : castChain (cyclicPiChain M) (by omega) z1 =
          (cyclicPiChain M).add (n - 1 + 1)
            (castChain (cyclicPiChain M) (by omega) zTop)
            ((cyclicPiChain M).neg (n - 1 + 1) z'c) := by
        simp only [z1, z']; rw [castChain_add, castChain_neg, castChain_trans, castChain_rfl]
      rw [hcast, cyclicPi_d_add hM, cyclicPi_d_neg hM, hdz'c]
      exact cyclicPi_add_neg hM (n - 1) dzTop
    -- Step 6: w2 := map f z1 - w - D yTop has support < K and is a D-cycle
    let w2 : (cyclicPiChain N).obj n :=
      (cyclicPiChain N).add n
        ((cyclicPiChain N).add n (mapCyclicPi f n z1) ((cyclicPiChain N).neg n w))
        ((cyclicPiChain N).neg n ((cyclicPiChain N).d n yTop))
    have hw2_eq : w2 = (cyclicPiChain N).add n w' ((cyclicPiChain N).neg n (mapCyclicPi f n z')) := by
      simp only [w2, w', z1]
      rw [mapCyclicPi_add hf, mapCyclicPi_neg hM hN hf]
      funext p; simp only [cyclicPiChain]
      calc N.add _ (N.add _ (N.add _ (f _ (zTop p)) (N.neg _ (f _ (z' p)))) (N.neg _ (w p)))
            (N.neg _ ((cyclicPiChain N).d n yTop p))
          = N.add _ (N.add _ (N.add _ (f _ (zTop p)) (N.neg _ (w p))) (N.neg _ (f _ (z' p))))
            (N.neg _ ((cyclicPiChain N).d n yTop p)) := by
              congr 1
              rw [m_add_assoc hN, m_add_comm hN _ (N.neg _ (f _ (z' p))), ← m_add_assoc hN]
        _ = N.add _ (N.add _ (N.add _ (f _ (zTop p)) (N.neg _ (w p)))
            (N.neg _ ((cyclicPiChain N).d n yTop p))) (N.neg _ (f _ (z' p))) := by
              rw [m_add_assoc hN, m_add_comm hN _ (N.neg _ (f _ (z' p))), ← m_add_assoc hN]
    have hw2_sup : HasSupportLe N K n w2 := by
      rw [hw2_eq]
      exact supportLe_add hN hw'_sup (supportLe_neg hN (supportLe_map hM hN hf hz'_sup))
    have hdw2 : (cyclicPiChain N).d (n - 1) (castChain (cyclicPiChain N) (by omega) w2) =
        (cyclicPiChain N).zero (n - 1) := by
      have hcast : castChain (cyclicPiChain N) (by omega) w2 =
          (cyclicPiChain N).add (n - 1 + 1)
            ((cyclicPiChain N).add (n - 1 + 1)
              (mapCyclicPi f (n - 1 + 1) (castChain (cyclicPiChain M) (by omega) z1))
              ((cyclicPiChain N).neg (n - 1 + 1) (castChain (cyclicPiChain N) (by omega) w)))
            ((cyclicPiChain N).neg (n - 1 + 1)
              (castChain (cyclicPiChain N) (by omega) ((cyclicPiChain N).d n yTop))) := by
        simp only [w2]; rw [castChain_add, castChain_add, castChain_neg, castChain_neg, ← mapCyclicPi_cast]
      rw [hcast, cyclicPi_d_add hN, cyclicPi_d_add hN, cyclicPi_d_neg hN, cyclicPi_d_neg hN,
          ← mapCyclicPi_d hf, hdz1, mapCyclicPi_zero hM hN hf, hdw, cyclicPi_d_cast_comp hN]
      funext p; simp only [cyclicPiChain, m_neg_zero hN, m_zero_add hN]
    -- Step 7: IH-Surj in degree n gives z2 (support < K, D z2 = 0) and y2 (support < K)
    --         with map f z2 - w2 = D y2
    rcases (ih n).2 w2 hw2_sup hdw2 with ⟨z2, hz2_sup, hdz2, y2, hy2_sup, hdy2⟩
    -- Final witnesses: z := z1 - z2, y := yTop - y2
    let zFin : (cyclicPiChain M).obj n := (cyclicPiChain M).add n z1 ((cyclicPiChain M).neg n z2)
    let yFin : (cyclicPiChain N).obj (n + 1) :=
      (cyclicPiChain N).add (n + 1) yTop ((cyclicPiChain N).neg (n + 1) y2)
    refine ⟨zFin,
      supportLe_add hM
        (supportLe_add hM (singleAt_supportLe K n zK)
          (supportLe_neg hM (supportLe_mono (Nat.le_succ K) hz'_sup)))
        (supportLe_neg hM (supportLe_mono (Nat.le_succ K) hz2_sup)),
      ?_, yFin,
      supportLe_add hN (singleAt_supportLe K (n + 1) _)
        (supportLe_neg hN (supportLe_mono (Nat.le_succ K) hy2_sup)), ?_⟩
    · have hcast : castChain (cyclicPiChain M) (by omega) zFin =
          (cyclicPiChain M).add (n - 1 + 1)
            (castChain (cyclicPiChain M) (by omega) z1)
            ((cyclicPiChain M).neg (n - 1 + 1) (castChain (cyclicPiChain M) (by omega) z2)) := by
        simp only [zFin]; rw [castChain_add, castChain_neg]
      rw [hcast, cyclicPi_d_add hM, cyclicPi_d_neg hM, hdz1, hdz2]
      funext p; simp only [cyclicPiChain, m_neg_zero hM, m_zero_add hM]
    · simp only [zFin, yFin]
      rw [mapCyclicPi_add hf, mapCyclicPi_neg hM hN hf, cyclicPi_d_add hN, cyclicPi_d_neg hN, ← hdy2]
      simp only [w2]
      funext p; simp only [cyclicPiChain]
      -- Goal: (f z1 + -f z2) + -w = D yTop + -(f z2 + -((f z1 + -w) + -D yTop))
      let A := f (n - 2 * (p : Int)) (z1 p)
      let B := f (n - 2 * (p : Int)) (z2 p)
      let C := w p
      let D := (cyclicPiChain N).d n yTop p
      change N.add _ (N.add _ A (N.neg _ B)) (N.neg _ C) =
        N.add _ D (N.neg _ (N.add _ B (N.neg _ (N.add _ (N.add _ A (N.neg _ C)) (N.neg _ D)))))
      rw [m_neg_add_distrib hN, m_neg_neg hN, m_add_comm hN _ D,
          m_add_assoc hN _ (N.neg _ B), m_sub_add_cancel hN]
      rw [← m_add_assoc hN, m_add_comm hN _ A (N.neg _ B), m_add_assoc hN]

theorem hh_iso_implies_cyclicSum_iso (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (hHH : ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) :
    ∀ n : Int, IsCyclicSumIso M N f n := by
  have hTrunc : ∀ K : Nat, IsTruncIso M N f K := by
    intro K
    induction K with
    | zero => exact truncIso_zero hM hN hf
    | succ K ih => exact truncIso_succ hM hN hf hHH ih
  intro n
  constructor
  · intro z ⟨Kz, hKz⟩ hdz ⟨y, ⟨Ky, hKy⟩, hdy⟩
    let K := max Kz Ky
    rcases (hTrunc K n).1 z (supportLe_mono (Nat.le_max_left _ _) hKz) hdz
      ⟨y, supportLe_mono (Nat.le_max_right _ _) hKy, hdy⟩ with ⟨u, hu, hdu⟩
    exact ⟨u, ⟨K, hu⟩, hdu⟩
  · intro w ⟨Kw, hKw⟩ hdw
    rcases (hTrunc Kw n).2 w hKw hdw with ⟨z, hz, hdz, y, hy, hdy⟩
    exact ⟨z, ⟨Kw, hz⟩, hdz, y, ⟨Kw, hy⟩, hdy⟩

/-! ## Section 5: Part 1 (<=): HC^oplus_* iso => HH_* iso via Connes' SBI exact sequence -/

/-- Inclusion I : M_n -> CC^oplus_n(M) putting x at coordinate p = 0. -/
private def mapI (M : MixedComplexData) (n : Int) (x : M.obj n) : (cyclicPiChain M).obj n :=
  singleAt M 0 n (castObj M (by omega) x)

/-- Periodicity shift S : CC^Pi_n(M) -> CC^Pi_{n-2}(M), (S z)_p = z_{p+1}. -/
private def mapS (M : MixedComplexData) (n : Int) (z : (cyclicPiChain M).obj n) :
    (cyclicPiChain M).obj (n - 2) :=
  fun p => castObj M (by omega) (z (p + 1))

/-- Section of S: unS : CC^Pi_{n-2}(M) -> CC^Pi_n(M) putting 0 at p = 0 and w_p at p + 1. -/
private def unS (M : MixedComplexData) (n : Int) (w : (cyclicPiChain M).obj (n - 2)) :
    (cyclicPiChain M).obj n :=
  fun p =>
    match p with
    | 0 => M.zero (n - 2 * (0 : Int))
    | p + 1 => castObj M (by omega) (w p)

private lemma mapI_zero_coord (n : Int) (x : M.obj n) :
    castObj M (by omega) (mapI M n x 0) = x := by
  simp only [mapI, singleAt_at, castObj_trans, castObj_rfl]

private lemma mapI_finSupport (n : Int) (x : M.obj n) : HasFinSupport M n (mapI M n x) :=
  ⟨1, singleAt_supportLe 0 n _⟩

private lemma mapI_d (hM : IsMixedComplex M) (n : Int) (x : M.obj (n + 1)) :
    (cyclicPiChain M).d n (mapI M (n + 1) x) = mapI M n (M.b n x) := by
  funext p
  cases p with
  | zero =>
    simp only [mapI]
    rw [cyclicPi_d_top hM (singleAt_supportLe 0 (n + 1) _), singleAt_at, singleAt_at, castObj_trans]
    symm; exact castObj_b (a := n) (b := n - 2 * (0 : Int)) (by omega) x
  | succ p =>
    simp only [mapI]
    rw [supportLe_d hM (singleAt_supportLe 0 (n + 1) (castObj M (by omega) x)) (p + 1) (Nat.succ_le_succ (Nat.zero_le p)),
        singleAt_ne (Nat.succ_ne_zero p)]

private lemma mapI_d_cast (hM : IsMixedComplex M) (n : Int) (x : M.obj n) :
    (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) (mapI M n x)) =
      mapI M (n - 1) (M.b (n - 1) (castObj M (by omega) x)) := by
  have hcast : castChain (cyclicPiChain M) (by omega) (mapI M n x) =
      mapI M (n - 1 + 1) (castObj M (by omega) x) := by
    funext p
    rw [castChain_cyclicPi]
    cases p with
    | zero => simp only [mapI, singleAt_at, castObj_trans]
    | succ p => simp only [mapI, singleAt_ne (Nat.succ_ne_zero p), castObj_zero]
  rw [hcast, mapI_d hM]

private lemma mapCyclicPi_mapI (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f) (n : Int) (x : M.obj n) :
    mapCyclicPi f n (mapI M n x) = mapI N n (f n x) := by
  simp only [mapI, mapCyclicPi_singleAt hM hN hf, castObj_hom f]

private lemma mapI_inj {n : Int} {x y : M.obj n} (h : mapI M n x = mapI M n y) : x = y := by
  have h0 := congrArg (fun z => castObj M (n := n - 2 * (0 : Int)) (m := n) (by omega) (z 0)) h
  rw [mapI_zero_coord, mapI_zero_coord] at h0
  exact h0

private lemma mapS_finSupport {n : Int} {z : (cyclicPiChain M).obj n}
    (hz : HasFinSupport M n z) : HasFinSupport M (n - 2) (mapS M n z) := by
  rcases hz with ⟨K, hK⟩
  refine ⟨K, fun p hp => ?_⟩
  simp only [mapS]
  rw [hK (p + 1) (Nat.le_trans hp (Nat.le_succ p)), castObj_zero]

private lemma mapS_add (n : Int) (x y : (cyclicPiChain M).obj n) :
    mapS M n ((cyclicPiChain M).add n x y) =
      (cyclicPiChain M).add (n - 2) (mapS M n x) (mapS M n y) := by
  funext p; simp only [mapS, cyclicPiChain, castObj_add]

private lemma mapS_neg (n : Int) (x : (cyclicPiChain M).obj n) :
    mapS M n ((cyclicPiChain M).neg n x) =
      (cyclicPiChain M).neg (n - 2) (mapS M n x) := by
  funext p; simp only [mapS, cyclicPiChain, castObj_neg]

private lemma mapS_zero (n : Int) :
    mapS M n ((cyclicPiChain M).zero n) = (cyclicPiChain M).zero (n - 2) := by
  funext p; simp only [mapS, cyclicPiChain, castObj_zero]

private lemma mapS_mapI (n : Int) (x : M.obj n) :
    mapS M n (mapI M n x) = (cyclicPiChain M).zero (n - 2) := by
  funext p; simp only [mapS, mapI, singleAt_ne (Nat.succ_ne_zero p), castObj_zero, cyclicPiChain]

private lemma mapS_d (n : Int) (z : (cyclicPiChain M).obj (n + 1)) :
    mapS M n ((cyclicPiChain M).d n z) =
      (cyclicPiChain M).d (n - 2) (castChain (cyclicPiChain M) (by omega) (mapS M (n + 1) z)) := by
  funext p
  have hc1 := castChain_cyclicPi (M := M) (a := n + 1 - 2) (b := n - 2 + 1) (by omega) (mapS M (n + 1) z) p
  have hc2 := castChain_cyclicPi (M := M) (a := n + 1 - 2) (b := n - 2 + 1) (by omega) (mapS M (n + 1) z) (p + 1)
  change castObj M _ (cyclicPiDiff M n z (p + 1)) =
    cyclicPiDiff M (n - 2) (castChain (cyclicPiChain M) (by omega) (mapS M (n + 1) z)) p
  simp only [cyclicPiDiff]
  rw [hc1, hc2, castObj_add]
  congr 1
  · rw [castObj_b (a := n - 2 * ((p + 1 : Nat) : Int)) (b := n - 2 - 2 * (p : Int)) (by omega)]
    simp only [mapS, castObj_trans]
  · rw [castObj_trans]
    simp only [mapS, castObj_trans]
    have hB := castObj_B (M := M) (a := n - 2 * ((p + 1 : Nat) : Int) - 1) (b := n - 2 - 2 * (p : Int) - 1) (by omega)
      (castObj M (by omega) (z (p + 1 + 1)))
    rw [castObj_trans] at hB
    rw [← hB, castObj_trans]

private lemma mapS_d_cast (n : Int) (z : (cyclicPiChain M).obj n) :
    castChain (cyclicPiChain M) (by omega)
      (mapS M (n - 1) ((cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z))) =
      (cyclicPiChain M).d (n - 2 - 1)
        (castChain (cyclicPiChain M) (by omega) (mapS M n z)) := by
  funext p
  have hcz1 := castChain_cyclicPi (M := M) (a := n) (b := n - 1 + 1) (by omega) z (p + 1)
  have hcz2 := castChain_cyclicPi (M := M) (a := n) (b := n - 1 + 1) (by omega) z (p + 1 + 1)
  have hcs1 := castChain_cyclicPi (M := M) (a := n - 2) (b := n - 2 - 1 + 1) (by omega) (mapS M n z) p
  have hcs2 := castChain_cyclicPi (M := M) (a := n - 2) (b := n - 2 - 1 + 1) (by omega) (mapS M n z) (p + 1)
  rw [castChain_cyclicPi]
  change castObj M _ (castObj M _ (cyclicPiDiff M (n - 1) (castChain (cyclicPiChain M) (by omega) z) (p + 1))) =
    cyclicPiDiff M (n - 2 - 1) (castChain (cyclicPiChain M) (by omega) (mapS M n z)) p
  simp only [cyclicPiDiff]
  rw [hcz1, hcz2, hcs1, hcs2, castObj_trans, castObj_add]
  congr 1
  · rw [castObj_b (a := n - 1 - 2 * ((p + 1 : Nat) : Int)) (b := n - 2 - 1 - 2 * (p : Int)) (by omega)]
    simp only [mapS, castObj_trans]
  · simp only [mapS, castObj_trans]
    have hB := castObj_B (M := M) (a := n - 1 - 2 * ((p + 1 : Nat) : Int) - 1) (b := n - 2 - 1 - 2 * (p : Int) - 1) (by omega)
      (castObj M (by omega) (z (p + 1 + 1)))
    rw [castObj_trans] at hB
    rw [← hB, castObj_trans]

private lemma mapS_mapCyclicPi {f : ∀ n : Int, M.obj n → N.obj n}
    (n : Int) (z : (cyclicPiChain M).obj n) :
    mapS N n (mapCyclicPi f n z) = mapCyclicPi f (n - 2) (mapS M n z) := by
  funext p; simp only [mapS, mapCyclicPi, castObj_hom f]

private lemma eq_mapI_of_mapS_zero {n : Int} {z : (cyclicPiChain M).obj n}
    (hS : mapS M n z = (cyclicPiChain M).zero (n - 2)) :
    z = mapI M n (castObj M (by omega) (z 0)) := by
  funext p
  cases p with
  | zero => simp only [mapI, singleAt_at, castObj_trans, castObj_rfl]
  | succ p =>
    simp only [mapI, singleAt_ne (Nat.succ_ne_zero p)]
    have hp := congrFun hS p
    simp only [mapS, cyclicPiChain] at hp
    have h2 := congrArg (castObj M (n := n - 2 - 2 * (p : Int)) (m := n - 2 * ((p + 1 : Nat) : Int)) (by omega)) hp
    rw [castObj_trans, castObj_rfl, castObj_zero] at h2
    exact h2

private lemma unS_finSupport {n : Int} {w : (cyclicPiChain M).obj (n - 2)}
    (hw : HasFinSupport M (n - 2) w) : HasFinSupport M n (unS M n w) := by
  rcases hw with ⟨K, hK⟩
  refine ⟨K + 1, fun p hp => ?_⟩
  cases p with
  | zero => omega
  | succ p =>
    simp only [unS]
    rw [hK p (by omega), castObj_zero]

private lemma mapS_unS (n : Int) (w : (cyclicPiChain M).obj (n - 2)) :
    mapS M n (unS M n w) = w := by
  funext p; simp only [mapS, unS, castObj_trans, castObj_rfl]

private lemma mapCyclicPi_unS (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (n : Int) (w : (cyclicPiChain M).obj (n - 2)) :
    mapCyclicPi f n (unS M n w) = unS N n (mapCyclicPi f (n - 2) w) := by
  funext p
  cases p with
  | zero => exact m_hom_zero hM hN hf (n - 2 * (0 : Int))
  | succ p => simp only [mapCyclicPi, unS, castObj_hom f]

theorem cyclicSum_iso_implies_hh_iso (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (hHC : ∀ n : Int, IsCyclicSumIso M N f n) :
    ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n := by
  intro n
  constructor
  · -- HH-Inj in degree n
    intro (x : M.obj n) hbx ⟨(y : N.obj (n + 1)), hby⟩
    change M.b (n - 1) (castObj M (by omega) x) = M.zero (n - 1) at hbx
    change N.b n y = f n x at hby
    have hdIx : (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) (mapI M n x)) =
        (cyclicPiChain M).zero (n - 1) := by
      rw [mapI_d_cast hM, hbx]
      funext p; cases p with
      | zero => simp only [mapI, singleAt_at, castObj_zero, cyclicPiChain]
      | succ p => simp only [mapI, singleAt_ne (Nat.succ_ne_zero p), cyclicPiChain]
    have hdIy : (cyclicPiChain N).d n (mapI N (n + 1) y) = mapCyclicPi f n (mapI M n x) := by
      rw [mapI_d hN, hby, mapCyclicPi_mapI hM hN hf]
    -- HC-Inj in degree n gives u with D u = I x
    rcases (hHC n).1 (mapI M n x) (mapI_finSupport n x) hdIx
      ⟨mapI N (n + 1) y, mapI_finSupport (n + 1) y, hdIy⟩ with ⟨u, hu_sup, hdu⟩
    -- w1 := map f u - I y is a D-cycle in CC^oplus_{n+1}(N)
    let w1 : (cyclicPiChain N).obj (n + 1) :=
      (cyclicPiChain N).add (n + 1) (mapCyclicPi f (n + 1) u)
        ((cyclicPiChain N).neg (n + 1) (mapI N (n + 1) y))
    have hw1_sup : HasFinSupport N (n + 1) w1 :=
      finSupport_add hN (finSupport_map hM hN hf hu_sup) (finSupport_neg hN (mapI_finSupport (n + 1) y))
    have hdw1 : (cyclicPiChain N).d (n + 1 - 1)
        (castChain (cyclicPiChain N) (by omega) w1) = (cyclicPiChain N).zero (n + 1 - 1) := by
      have hd_eq : (cyclicPiChain N).d (n + 1 - 1) (castChain (cyclicPiChain N) (by omega) w1) =
          castChain (cyclicPiChain N) (by omega) ((cyclicPiChain N).d n w1) :=
        (castChain_d (C := cyclicPiChain N) (a := n) (b := n + 1 - 1) (by omega) w1).symm
      rw [hd_eq]
      have hdw1' : (cyclicPiChain N).d n w1 = (cyclicPiChain N).zero n := by
        simp only [w1]
        rw [cyclicPi_d_add hN, cyclicPi_d_neg hN, ← mapCyclicPi_d hf, hdu, hdIy,
            cyclicPi_add_neg hN]
      rw [hdw1']
      funext p; rw [castChain_cyclicPi]; exact castObj_zero _
    -- HC-Surj in degree n + 1 gives c (D c = 0) and v with map f c - w1 = D v
    rcases (hHC (n + 1)).2 w1 hw1_sup hdw1 with ⟨c, hc_sup, hdc, v, hv_sup, hdv⟩
    -- Consider S (c - u) in degree n - 1: D-cycle, and map f (S (c - u)) = D (S v)
    let cu : (cyclicPiChain M).obj (n + 1) :=
      (cyclicPiChain M).add (n + 1) c ((cyclicPiChain M).neg (n + 1) u)
    let Scu : (cyclicPiChain M).obj (n - 1) :=
      castChain (cyclicPiChain M) (by omega) (mapS M (n + 1) cu)
    have hScu_sup : HasFinSupport M (n - 1) Scu := by
      rcases mapS_finSupport (finSupport_add hM hc_sup (finSupport_neg hM hu_sup)) with ⟨K, hK⟩
      exact ⟨K, fun p hp => by simp only [Scu]; rw [castChain_cyclicPi, hK p hp, castObj_zero]⟩
    have hdScu : (cyclicPiChain M).d (n - 1 - 1) (castChain (cyclicPiChain M) (by omega) Scu) =
        (cyclicPiChain M).zero (n - 1 - 1) := by
      have h1 : (cyclicPiChain M).d (n - 1 - 1) (castChain (cyclicPiChain M) (by omega) Scu) =
          castChain (cyclicPiChain M) (by omega)
            (mapS M n ((cyclicPiChain M).d n cu)) := by
        rw [mapS_d, castChain_d (C := cyclicPiChain M) (a := n - 2) (b := n - 1 - 1) (by omega)]
        simp only [Scu]; rw [castChain_trans, castChain_trans]
      rw [h1]
      have hdcu : (cyclicPiChain M).d n cu = (cyclicPiChain M).neg n (mapI M n x) := by
        have hdc' : (cyclicPiChain M).d n c = (cyclicPiChain M).zero n := by
          have h := congrArg (castChain (cyclicPiChain M) (n := n + 1 - 1) (m := n) (by omega)) hdc
          have h0 : castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).zero (n + 1 - 1)) =
              (cyclicPiChain M).zero n := by funext p; rw [castChain_cyclicPi]; exact castObj_zero _
          have hl : castChain (cyclicPiChain M) (by omega)
              ((cyclicPiChain M).d (n + 1 - 1) (castChain (cyclicPiChain M) (by omega) c)) =
              (cyclicPiChain M).d n c := by
            rw [castChain_d (C := cyclicPiChain M) (a := n + 1 - 1) (b := n) (by omega),
                castChain_trans, castChain_rfl]
          rw [hl, h0] at h; exact h
        simp only [cu]
        rw [cyclicPi_d_add hM, cyclicPi_d_neg hM, hdc', hdu, cyclicPi_zero_add hM]
      rw [hdcu, mapS_neg, mapS_mapI]
      funext p; rw [castChain_cyclicPi]; simp only [cyclicPiChain, m_neg_zero hM, castObj_zero]
    let Sv : (cyclicPiChain N).obj (n - 1 + 1) :=
      castChain (cyclicPiChain N) (by omega) (mapS N (n + 1 + 1) v)
    have hSv_sup : HasFinSupport N (n - 1 + 1) Sv := by
      rcases mapS_finSupport hv_sup with ⟨K, hK⟩
      exact ⟨K, fun p hp => by simp only [Sv]; rw [castChain_cyclicPi, hK p hp, castObj_zero]⟩
    have hdSv : (cyclicPiChain N).d (n - 1) Sv = mapCyclicPi f (n - 1) Scu := by
      have hSdv : mapS N (n + 1) ((cyclicPiChain N).d (n + 1) v) =
          mapS N (n + 1) ((cyclicPiChain N).add (n + 1) (mapCyclicPi f (n + 1) c)
            ((cyclicPiChain N).neg (n + 1) w1)) := congrArg (mapS N (n + 1)) hdv.symm
      rw [mapS_d, mapS_add, mapS_neg] at hSdv
      have hSw1 : mapS N (n + 1) w1 = mapCyclicPi f (n + 1 - 2) (mapS M (n + 1) u) := by
        simp only [w1]
        rw [mapS_add, mapS_neg, mapS_mapI]
        have hneg0 : (cyclicPiChain N).neg (n + 1 - 2) ((cyclicPiChain N).zero (n + 1 - 2)) =
            (cyclicPiChain N).zero (n + 1 - 2) := by funext p; exact m_neg_zero hN _
        rw [hneg0, cyclicPi_add_zero hN, mapS_mapCyclicPi]
      rw [hSw1, mapS_mapCyclicPi, ← mapCyclicPi_neg hM hN hf, ← mapCyclicPi_add hf,
          ← mapS_neg, ← mapS_add] at hSdv
      have hcast := congrArg (castChain (cyclicPiChain N) (n := n + 1 - 2) (m := n - 1) (by omega)) hSdv
      rw [← mapCyclicPi_cast] at hcast
      have hl : castChain (cyclicPiChain N) (by omega)
          ((cyclicPiChain N).d (n + 1 - 2) (castChain (cyclicPiChain N) (by omega) (mapS N (n + 1 + 1) v))) =
          (cyclicPiChain N).d (n - 1) Sv := by
        rw [castChain_d (C := cyclicPiChain N) (a := n + 1 - 2) (b := n - 1) (by omega),
            castChain_trans]
      rw [hl] at hcast
      exact hcast
    -- HC-Inj in degree n - 1 gives r with D r = Scu
    rcases (hHC (n - 1)).1 Scu hScu_sup hdScu ⟨Sv, hSv_sup, hdSv⟩ with ⟨r, _, hdr⟩
    -- Lift r to unS r in degree n + 2, set u' := u - c + D (unS r)
    let r' : (cyclicPiChain M).obj (n + 1 + 1 - 2) := castChain (cyclicPiChain M) (by omega) r
    let u' : (cyclicPiChain M).obj (n + 1) :=
      (cyclicPiChain M).add (n + 1)
        ((cyclicPiChain M).add (n + 1) u ((cyclicPiChain M).neg (n + 1) c))
        ((cyclicPiChain M).d (n + 1) (unS M (n + 1 + 1) r'))
    have hdu' : (cyclicPiChain M).d n u' = mapI M n x := by
      have hdc' : (cyclicPiChain M).d n c = (cyclicPiChain M).zero n := by
        have h := congrArg (castChain (cyclicPiChain M) (n := n + 1 - 1) (m := n) (by omega)) hdc
        rw [castChain_d (C := cyclicPiChain M) (a := n + 1 - 1) (b := n) (by omega),
            castChain_trans, castChain_rfl, castChain_zero] at h
        exact h
      simp only [u']
      rw [cyclicPi_d_add hM, cyclicPi_d_add hM, cyclicPi_d_neg hM, cyclicPi_d_comp hM,
          cyclicPi_add_zero hM, hdu, hdc']
      funext p; simp only [cyclicPiChain, m_neg_zero hM, m_add_zero hM]
    have hSu' : mapS M (n + 1) u' = (cyclicPiChain M).zero (n + 1 - 2) := by
      simp only [u']
      rw [mapS_add, mapS_add, mapS_neg, mapS_d]
      have hSunS : castChain (cyclicPiChain M) (m := n + 1 - 2 + 1) (by omega)
          (mapS M (n + 1 + 1) (unS M (n + 1 + 1) r')) =
          castChain (cyclicPiChain M) (m := n + 1 - 2 + 1) (by omega) r := by
        rw [mapS_unS]; simp only [r']; rw [castChain_trans]
      rw [hSunS]
      have hdr' : (cyclicPiChain M).d (n + 1 - 2) (castChain (cyclicPiChain M) (by omega) r) =
          mapS M (n + 1) cu := by
        have h := congrArg (castChain (cyclicPiChain M) (n := n - 1) (m := n + 1 - 2) (by omega)) hdr
        rw [castChain_d (C := cyclicPiChain M) (a := n - 1) (b := n + 1 - 2) (by omega)] at h
        simp only [Scu] at h
        rw [castChain_trans, castChain_rfl] at h
        exact h
      rw [hdr']
      simp only [cu]
      rw [mapS_add, mapS_neg]
      funext p; simp only [cyclicPiChain]
      rw [m_add_comm hM _ (mapS M (n + 1) u p) (M.neg _ (mapS M (n + 1) c p)),
          m_add_assoc hM, m_add_comm hM _ (mapS M (n + 1) u p),
          m_sub_add_cancel hM, m_neg_add hM]
    -- Since S u' = 0, u' = I (u' 0), so b (u' 0) = x!
    have hu'_eq : u' = mapI M (n + 1) (castObj M (by omega) (u' 0)) := eq_mapI_of_mapS_zero hSu'
    rw [hu'_eq, mapI_d hM] at hdu'
    exact ⟨castObj M (by omega) (u' 0), mapI_inj hdu'⟩
  · -- HH-Surj in degree n
    intro (w : N.obj n) hbw
    change N.b (n - 1) (castObj N (by omega) w) = N.zero (n - 1) at hbw
    have hdIw : (cyclicPiChain N).d (n - 1) (castChain (cyclicPiChain N) (by omega) (mapI N n w)) =
        (cyclicPiChain N).zero (n - 1) := by
      rw [mapI_d_cast hN, hbw]
      funext p; cases p with
      | zero => simp only [mapI, singleAt_at, castObj_zero, cyclicPiChain]
      | succ p => simp only [mapI, singleAt_ne (Nat.succ_ne_zero p), cyclicPiChain]
    -- Step 1: HC-Surj in degree n gives z (D z = 0) and y with map f z - I w = D y
    rcases (hHC n).2 (mapI N n w) (mapI_finSupport n w) hdIw with ⟨z, hz_sup, hdz, y, hy_sup, hdy⟩
    -- Step 2: S z is a D-cycle in degree n - 2 with map f (S z) = D (S y)
    have hdSz : (cyclicPiChain M).d (n - 2 - 1) (castChain (cyclicPiChain M) (by omega) (mapS M n z)) =
        (cyclicPiChain M).zero (n - 2 - 1) := by
      rw [← mapS_d_cast, hdz, mapS_zero, castChain_zero]
    have hdSy : (cyclicPiChain N).d (n - 2)
        (castChain (cyclicPiChain N) (by omega) (mapS N (n + 1) y)) =
        mapCyclicPi f (n - 2) (mapS M n z) := by
      rw [← mapS_d, ← hdy, mapS_add, mapS_neg, mapS_mapI]
      have hneg0 : (cyclicPiChain N).neg (n - 2) ((cyclicPiChain N).zero (n - 2)) =
          (cyclicPiChain N).zero (n - 2) := by funext p; exact m_neg_zero hN _
      rw [hneg0, cyclicPi_add_zero hN, mapS_mapCyclicPi]
    have hSy_sup : HasFinSupport N (n - 2 + 1)
        (castChain (cyclicPiChain N) (by omega) (mapS N (n + 1) y)) := by
      rcases mapS_finSupport hy_sup with ⟨K, hK⟩
      exact ⟨K, fun p hp => by rw [castChain_cyclicPi, hK p hp, castObj_zero]⟩
    -- HC-Inj in degree n - 2 gives r with D r = S z
    rcases (hHC (n - 2)).1 (mapS M n z) (mapS_finSupport hz_sup) hdSz
      ⟨castChain (cyclicPiChain N) (by omega) (mapS N (n + 1) y), hSy_sup, hdSy⟩ with ⟨r, hr_sup, hdr⟩
    -- Step 3: Lift r to unS r in degree n + 1; set z' := z - D (unS r), y1 := y - map f (unS r)
    let rc : (cyclicPiChain M).obj (n + 1 - 2) := castChain (cyclicPiChain M) (by omega) r
    have hrc_sup : HasFinSupport M (n + 1 - 2) rc := by
      rcases hr_sup with ⟨K, hK⟩
      exact ⟨K, fun p hp => by simp only [rc]; rw [castChain_cyclicPi, hK p hp, castObj_zero]⟩
    let z' : (cyclicPiChain M).obj n :=
      (cyclicPiChain M).add n z ((cyclicPiChain M).neg n ((cyclicPiChain M).d n (unS M (n + 1) rc)))
    let y1 : (cyclicPiChain N).obj (n + 1) :=
      (cyclicPiChain N).add (n + 1) y
        ((cyclicPiChain N).neg (n + 1) (mapCyclicPi f (n + 1) (unS M (n + 1) rc)))
    have hSz' : mapS M n z' = (cyclicPiChain M).zero (n - 2) := by
      simp only [z']
      rw [mapS_add, mapS_neg, mapS_d]
      have h1 : castChain (cyclicPiChain M) (by omega) (mapS M (n + 1) (unS M (n + 1) rc)) = r := by
        rw [mapS_unS]; simp only [rc]
        funext p; rw [castChain_cyclicPi, castChain_cyclicPi, castObj_trans, castObj_rfl]
      rw [h1, hdr, cyclicPi_add_neg hM]
    have hdy1 : (cyclicPiChain N).d n y1 =
        (cyclicPiChain N).add n (mapCyclicPi f n z') ((cyclicPiChain N).neg n (mapI N n w)) := by
      simp only [y1, z']
      rw [cyclicPi_d_add hN, cyclicPi_d_neg hN, ← mapCyclicPi_d hf, ← hdy,
          mapCyclicPi_add hf, mapCyclicPi_neg hM hN hf]
      funext p; simp only [cyclicPiChain]
      rw [m_add_assoc hN, m_add_comm hN _ (N.neg _ (mapI N n w p)), ← m_add_assoc hN]
    -- Step 4: S y1 is a D-cycle in degree n - 1
    let Sy1 : (cyclicPiChain N).obj (n - 1) :=
      castChain (cyclicPiChain N) (by omega) (mapS N (n + 1) y1)
    have hSy1_sup : HasFinSupport N (n - 1) Sy1 := by
      have hy1_sup : HasFinSupport N (n + 1) y1 :=
        finSupport_add hN hy_sup (finSupport_neg hN (finSupport_map hM hN hf (unS_finSupport hrc_sup)))
      rcases mapS_finSupport hy1_sup with ⟨K, hK⟩
      exact ⟨K, fun p hp => by simp only [Sy1]; rw [castChain_cyclicPi, hK p hp, castObj_zero]⟩
    have hdSy1 : (cyclicPiChain N).d (n - 1 - 1) (castChain (cyclicPiChain N) (by omega) Sy1) =
        (cyclicPiChain N).zero (n - 1 - 1) := by
      have h1 : (cyclicPiChain N).d (n - 1 - 1) (castChain (cyclicPiChain N) (by omega) Sy1) =
          castChain (cyclicPiChain N) (by omega) (mapS N n ((cyclicPiChain N).d n y1)) := by
        rw [mapS_d, castChain_d (C := cyclicPiChain N) (a := n - 2) (b := n - 1 - 1) (by omega)]
        simp only [Sy1]; rw [castChain_trans, castChain_trans]
      rw [h1, hdy1, mapS_add, mapS_neg, mapS_mapCyclicPi, hSz', mapCyclicPi_zero hM hN hf, mapS_mapI]
      funext p; rw [castChain_cyclicPi]; simp only [cyclicPiChain, m_neg_zero hN, m_zero_add hN, castObj_zero]
    -- Step 5: HC-Surj in degree n - 1 gives t (D t = 0) and v with map f t - Sy1 = D v
    rcases (hHC (n - 1)).2 Sy1 hSy1_sup hdSy1 with ⟨t, _, hdt, v, _, hdv⟩
    -- Lift t to unS t in degree n + 1 and v to unS v in degree n + 2
    let tc : (cyclicPiChain M).obj (n + 1 - 2) := castChain (cyclicPiChain M) (by omega) t
    let vc : (cyclicPiChain N).obj (n + 1 + 1 - 2) := castChain (cyclicPiChain N) (by omega) v
    let z2 : (cyclicPiChain M).obj n :=
      (cyclicPiChain M).add n z' ((cyclicPiChain M).neg n ((cyclicPiChain M).d n (unS M (n + 1) tc)))
    let y2 : (cyclicPiChain N).obj (n + 1) :=
      (cyclicPiChain N).add (n + 1)
        ((cyclicPiChain N).add (n + 1) y1
          ((cyclicPiChain N).neg (n + 1) (mapCyclicPi f (n + 1) (unS M (n + 1) tc))))
        ((cyclicPiChain N).d (n + 1) (unS N (n + 1 + 1) vc))
    -- Check S z2 = 0 (so z2 = I x) and D z2 = 0 (so b x = 0)
    have hSz2 : mapS M n z2 = (cyclicPiChain M).zero (n - 2) := by
      simp only [z2]
      rw [mapS_add, mapS_neg, hSz', mapS_d]
      have h1 : castChain (cyclicPiChain M) (m := n - 2 + 1) (by omega)
          (mapS M (n + 1) (unS M (n + 1) tc)) =
          castChain (cyclicPiChain M) (m := n - 2 + 1) (by omega) t := by
        rw [mapS_unS]; simp only [tc]; rw [castChain_trans]
      rw [h1]
      have hdt' : (cyclicPiChain M).d (n - 2) (castChain (cyclicPiChain M) (by omega) t) =
          (cyclicPiChain M).zero (n - 2) := by
        have h := congrArg (castChain (cyclicPiChain M) (n := n - 1 - 1) (m := n - 2) (by omega)) hdt
        rw [castChain_d (C := cyclicPiChain M) (a := n - 1 - 1) (b := n - 2) (by omega),
            castChain_trans, castChain_zero] at h
        exact h
      rw [hdt']
      funext p; simp only [cyclicPiChain, m_neg_zero hM, m_zero_add hM]
    have hdz2 : (cyclicPiChain M).d (n - 1) (castChain (cyclicPiChain M) (by omega) z2) =
        (cyclicPiChain M).zero (n - 1) := by
      have hcast : castChain (cyclicPiChain M) (by omega) z2 =
          (cyclicPiChain M).add (n - 1 + 1)
            ((cyclicPiChain M).add (n - 1 + 1)
              (castChain (cyclicPiChain M) (by omega) z)
              ((cyclicPiChain M).neg (n - 1 + 1)
                (castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).d n (unS M (n + 1) rc)))))
            ((cyclicPiChain M).neg (n - 1 + 1)
              (castChain (cyclicPiChain M) (by omega) ((cyclicPiChain M).d n (unS M (n + 1) tc)))) := by
        simp only [z2, z']; rw [castChain_add, castChain_add, castChain_neg, castChain_neg]
      rw [hcast, cyclicPi_d_add hM, cyclicPi_d_add hM, cyclicPi_d_neg hM, cyclicPi_d_neg hM,
          hdz, cyclicPi_d_cast_comp hM, cyclicPi_d_cast_comp hM]
      funext p; simp only [cyclicPiChain, m_neg_zero hM, m_zero_add hM]
    -- Check S y2 = 0 (so y2 = I y0)
    have hSy2 : mapS N (n + 1) y2 = (cyclicPiChain N).zero (n + 1 - 2) := by
      simp only [y2]
      rw [mapS_add, mapS_add, mapS_neg, mapS_mapCyclicPi, mapS_unS, mapS_d]
      have h1 : castChain (cyclicPiChain N) (m := n + 1 - 2 + 1) (by omega)
          (mapS N (n + 1 + 1) (unS N (n + 1 + 1) vc)) =
          castChain (cyclicPiChain N) (m := n + 1 - 2 + 1) (by omega) v := by
        rw [mapS_unS]; simp only [vc]; rw [castChain_trans]
      rw [h1]
      have hdv' : (cyclicPiChain N).d (n + 1 - 2) (castChain (cyclicPiChain N) (by omega) v) =
          (cyclicPiChain N).add (n + 1 - 2) (mapCyclicPi f (n + 1 - 2) tc)
            ((cyclicPiChain N).neg (n + 1 - 2) (mapS N (n + 1) y1)) := by
        have h := congrArg (castChain (cyclicPiChain N) (n := n - 1) (m := n + 1 - 2) (by omega)) hdv
        rw [castChain_add, castChain_neg, ← mapCyclicPi_cast,
            castChain_d (C := cyclicPiChain N) (a := n - 1) (b := n + 1 - 2) (by omega)] at h
        simp only [Sy1] at h
        rw [castChain_trans, castChain_rfl] at h
        exact h.symm
      rw [hdv']
      funext p; simp only [cyclicPiChain]
      rw [m_add_assoc hN, ← m_add_assoc hN _ (N.neg _ (mapCyclicPi f _ tc p)),
          m_neg_add hN, m_zero_add hN, m_add_neg hN]
    -- Check D y2 = map f z2 - I w
    have hdy2 : (cyclicPiChain N).d n y2 =
        (cyclicPiChain N).add n (mapCyclicPi f n z2) ((cyclicPiChain N).neg n (mapI N n w)) := by
      simp only [y2, z2]
      rw [cyclicPi_d_add hN, cyclicPi_d_add hN, cyclicPi_d_neg hN, cyclicPi_d_comp hN,
          cyclicPi_add_zero hN, hdy1, ← mapCyclicPi_d hf, mapCyclicPi_add hf, mapCyclicPi_neg hM hN hf]
      funext p; simp only [cyclicPiChain]
      rw [m_add_assoc hN, m_add_comm hN _ (N.neg _ (mapI N n w p)), ← m_add_assoc hN]
      congr 1
      simp only [mapCyclicPi, z', cyclicPiChain]
      rw [hf.1, m_hom_neg hM hN hf, hf.1, m_hom_neg hM hN hf]
    -- Extract x := z2 0 and y0 := y2 0
    let x : M.obj n := castObj M (by omega) (z2 0)
    let y0 : N.obj (n + 1) := castObj N (by omega) (y2 0)
    have hz2_eq : z2 = mapI M n x := eq_mapI_of_mapS_zero hSz2
    have hy2_eq : y2 = mapI N (n + 1) y0 := eq_mapI_of_mapS_zero hSy2
    refine ⟨x, ?_, y0, ?_⟩
    · rw [hz2_eq, mapI_d_cast hM] at hdz2
      have h0 : mapI M (n - 1) (M.b (n - 1) (castObj M (by omega) x)) =
          mapI M (n - 1) (M.zero (n - 1)) := by
        rw [hdz2]; funext p; cases p with
        | zero => simp only [mapI, singleAt_at, castObj_zero, cyclicPiChain]
        | succ p => simp only [mapI, singleAt_ne (Nat.succ_ne_zero p), cyclicPiChain]
      exact mapI_inj h0
    · rw [hz2_eq, hy2_eq, mapI_d hN, mapCyclicPi_mapI hM hN hf] at hdy2
      have hcomb : (cyclicPiChain N).add n (mapI N n (f n x)) ((cyclicPiChain N).neg n (mapI N n w)) =
          mapI N n (N.add n (f n x) (N.neg n w)) := by
        funext p; cases p with
        | zero => simp only [cyclicPiChain, mapI, singleAt_at, castObj_add, castObj_neg]
        | succ p => simp only [cyclicPiChain, mapI, singleAt_ne (Nat.succ_ne_zero p),
            m_neg_zero hN, m_zero_add hN]
      rw [hcomb] at hdy2
      exact (mapI_inj hdy2).symm

/-! ## Section 6: Part 2 (Bounded-below mixed complexes: HC^Pi = HC^oplus) -/

private lemma boundedBelow_finSupport (hB : IsBoundedBelow M) (n : Int)
    (z : (cyclicPiChain M).obj n) : HasFinSupport M n z := by
  rcases hB with ⟨n0, hn0⟩
  refine ⟨Int.toNat (n - n0 + 1), fun p hp => ?_⟩
  apply hn0 (n - 2 * (p : Int))
  omega

theorem boundedBelow_cyclicPi_iff (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (hBM : IsBoundedBelow M) (hBN : IsBoundedBelow N) :
    (∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) ↔
      (∀ n : Int, IsHomologyIso (cyclicPiChain M) (cyclicPiChain N) (mapCyclicPi f) n) := by
  constructor
  · intro hHH n
    have hHC := hh_iso_implies_cyclicSum_iso hM hN hf hHH n
    constructor
    · intro z hdz ⟨y, hdy⟩
      rcases hHC.1 z (boundedBelow_finSupport hBM n z) hdz
        ⟨y, boundedBelow_finSupport hBN (n + 1) y, hdy⟩ with ⟨u, _, hdu⟩
      exact ⟨u, hdu⟩
    · intro w hdw
      rcases hHC.2 w (boundedBelow_finSupport hBN n w) hdw with ⟨z, _, hdz, y, _, hdy⟩
      exact ⟨z, hdz, y, hdy⟩
  · intro hPi
    apply cyclicSum_iso_implies_hh_iso hM hN hf
    intro n
    constructor
    · intro z _ hdz ⟨y, _, hdy⟩
      rcases (hPi n).1 z hdz ⟨y, hdy⟩ with ⟨u, hdu⟩
      exact ⟨u, boundedBelow_finSupport hBM (n + 1) u, hdu⟩
    · intro w _ hdw
      rcases (hPi n).2 w hdw with ⟨z, hdz, y, hdy⟩
      exact ⟨z, boundedBelow_finSupport hBM n z, hdz, y, boundedBelow_finSupport hBN (n + 1) y, hdy⟩

/-! ## Section 7: Part 3 (Negative cyclic homology HN_*: HH_* iso => HN_* iso unconditionally) -/

private lemma negCyclic_cycle_0 {n : Int} {z : (negCyclicChain M).obj n}
    (hdz : (negCyclicChain M).d (n - 1) (castChain (negCyclicChain M) (by omega) z) =
      (negCyclicChain M).zero (n - 1)) :
    M.b (n - 1) (castObj M (by omega) (z 0)) = M.zero (n - 1) := by
  have h0 := congrFun hdz 0
  change castObj M (by omega)
      (M.b (n - 1) (castObj M (by omega) (castChain (negCyclicChain M) (by omega) z 0))) =
      M.zero _ at h0
  rw [castChain_negCyclic, castObj_trans] at h0
  have h1 := congrArg (castObj M (n := n - 1 + 2 * ((0 : Nat) : Int)) (m := n - 1) (by omega)) h0
  rw [castObj_trans, castObj_rfl, castObj_zero] at h1
  exact h1

private lemma negCyclic_cycle_succ {n : Int} {z : (negCyclicChain M).obj n}
    (hdz : (negCyclicChain M).d (n - 1) (castChain (negCyclicChain M) (by omega) z) =
      (negCyclicChain M).zero (n - 1)) (p : Nat) :
    M.add (n - 1 + 2 * ((p + 1 : Nat) : Int))
      (M.b (n - 1 + 2 * ((p + 1 : Nat) : Int)) (castObj M (by omega) (z (p + 1))))
      (castObj M (by omega)
        (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) (z p)))) =
      M.zero (n - 1 + 2 * ((p + 1 : Nat) : Int)) := by
  have hp := congrFun hdz (p + 1)
  change M.add (n - 1 + 2 * ((p + 1 : Nat) : Int))
      (M.b (n - 1 + 2 * ((p + 1 : Nat) : Int))
        (castObj M (by omega) (castChain (negCyclicChain M) (by omega) z (p + 1))))
      (castObj M (by omega)
        (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1)
          (castObj M (by omega) (castChain (negCyclicChain M) (by omega) z p)))) =
      M.zero _ at hp
  rw [castChain_negCyclic, castChain_negCyclic, castObj_trans, castObj_trans] at hp
  exact hp

theorem hh_iso_implies_negCyclic_iso (hM : IsMixedComplex M) (hN : IsMixedComplex N)
    {f : ∀ n : Int, M.obj n → N.obj n} (hf : IsMixedHom M N f)
    (hHH : ∀ n : Int, IsHomologyIso (hochschildChain M) (hochschildChain N) f n) :
    ∀ n : Int, IsHomologyIso (negCyclicChain M) (negCyclicChain N) (mapNegCyclic f) n := by
  intro n
  constructor
  · -- HN-Inj in degree n: construct (u_p, w_p) by recursion on p : Nat
    intro z hdz ⟨y, hdy⟩
    -- Define the inductive invariant P p u w:
    --   u : M.obj ((n + 1) + 2p), w : N.obj ((n + 1) + 2p + 1)
    --   (1) b(u_p) + B(u_{p-1}) = z_p (for p = 0: b(u_0) = z_0)
    --   (2) f(u_p) - y_p = b(w_p) + B(w_{p-1}) (for p = 0: f(u_0) - y_0 = b(w_0))
    let StepType (p : Nat) : Type :=
      M.obj ((n + 1) + 2 * (p : Int)) × N.obj ((n + 1) + 2 * (p : Int) + 1)
    have hbase : ∃ uw : StepType 0,
        castObj M (by omega) (M.b n (castObj M (by omega) uw.1)) = z 0 ∧
        N.add ((n + 1) + 2 * (0 : Int)) (f _ uw.1) (N.neg _ (y 0)) =
          N.b ((n + 1) + 2 * (0 : Int)) uw.2 := by
      have hbz0 : M.b (n - 1) (castObj M (n := n) (m := n - 1 + 1) (by omega) (castObj M (by omega) (z 0))) = M.zero (n - 1) := by
        rw [castObj_trans]
        exact negCyclic_cycle_0 hdz
      have hfy0 : N.b n (castObj N (by omega) (y 0)) = f n (castObj M (by omega) (z 0)) := by
        have h0 := congrFun hdy 0
        simp only [negCyclicChain, negCyclicDiff, mapNegCyclic] at h0
        have h1 := congrArg (castObj N (n := n + 2 * ((0 : Nat) : Int)) (m := n) (by omega)) h0
        rw [castObj_trans, castObj_rfl, ← castObj_hom f] at h1
        exact h1
      rcases hh_inj hHH n (castObj M (by omega) (z 0)) hbz0 (castObj N (by omega) (y 0)) hfy0
        with ⟨u0', hbu0'⟩
      let rem0 : N.obj (n + 1) :=
        N.add (n + 1) (f (n + 1) u0') (N.neg (n + 1) (castObj N (by omega) (y 0)))
      have hbrem0 : N.b (n + 1 - 1) (castObj N (by omega) rem0) = N.zero (n + 1 - 1) := by
        have h := congrArg (castObj N (n := n) (m := n + 1 - 1) (by omega)) (by
          show N.b n rem0 = N.zero n
          simp only [rem0]
          rw [m_b_add hN, m_b_neg hN, ← hf.2.1, hbu0', hfy0, m_add_neg hN])
        rw [castObj_b (a := n) (b := n + 1 - 1) (by omega), castObj_zero] at h
        exact h
      rcases hh_surj hHH (n + 1) rem0 hbrem0 with ⟨c0, hbc0, w0, hbw0⟩
      have hbc0' : M.b n c0 = M.zero n := by
        have h := congrArg (castObj M (n := n + 1 - 1) (m := n) (by omega)) hbc0
        rw [castObj_b (a := n + 1 - 1) (b := n) (by omega), castObj_trans, castObj_rfl, castObj_zero] at h
        exact h
      let u0 : M.obj ((n + 1) + 2 * (0 : Int)) :=
        castObj M (by omega) (M.add (n + 1) u0' (M.neg (n + 1) c0))
      let w0' : N.obj ((n + 1) + 2 * (0 : Int) + 1) :=
        castObj N (by omega) (N.neg (n + 1 + 1) w0)
      refine ⟨(u0, w0'), ?_, ?_⟩
      · simp only [u0]
        rw [castObj_trans, castObj_rfl, m_b_add hM, m_b_neg hM, hbu0', hbc0', m_neg_zero hM,
            m_add_zero hM, castObj_trans, castObj_rfl]
      · apply castObj_inj (a := (n + 1) + 2 * (0 : Int)) (b := n + 1) (by omega)
        simp only [u0, w0']
        rw [castObj_add, castObj_neg, castObj_hom f, castObj_trans, castObj_rfl,
            castObj_b (a := (n + 1) + 2 * (0 : Int)) (b := n + 1) (by omega),
            castObj_trans, castObj_rfl, m_b_neg hN, ← hbw0]
        rw [hf.1, m_hom_neg hM hN hf, m_neg_add_distrib hN, m_neg_neg hN]
        simp only [rem0]
        rw [← m_add_assoc hN, m_add_comm hN (n + 1) (N.neg _ (f _ c0)), m_add_assoc hN]
    -- Inductive step: given (u_p, w_p) satisfying the two equations at p, produce (u_{p+1}, w_{p+1})
    have hstep : ∀ (p : Nat) (up : M.obj ((n + 1) + 2 * (p : Int)))
        (wp : N.obj ((n + 1) + 2 * (p : Int) + 1)),
        (M.B (n + 2 * (p : Int)) (M.b (n + 2 * (p : Int)) (castObj M (by omega) up)) =
          M.B (n + 2 * (p : Int)) (z p)) →
        (N.B ((n + 1) + 2 * (p : Int))
          (N.add ((n + 1) + 2 * (p : Int)) (f _ up) (N.neg _ (y p))) =
          N.B ((n + 1) + 2 * (p : Int)) (N.b ((n + 1) + 2 * (p : Int)) wp)) →
        ∃ uw : StepType (p + 1),
          M.add (n + 2 * ((p + 1 : Nat) : Int))
            (M.b (n + 2 * ((p + 1 : Nat) : Int)) (castObj M (by omega) uw.1))
            (castObj M (by omega)
              (M.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) up))) =
            z (p + 1) ∧
          N.add ((n + 1) + 2 * ((p + 1 : Nat) : Int)) (f _ uw.1) (N.neg _ (y (p + 1))) =
            N.add ((n + 1) + 2 * ((p + 1 : Nat) : Int))
              (N.b ((n + 1) + 2 * ((p + 1 : Nat) : Int)) uw.2)
              (castObj N (by omega) (N.B ((n + 1) + 2 * (p : Int) + 1) wp)) := by
      intro p up wp hBu hBw
      let dp : Int := n + 2 * ((p + 1 : Nat) : Int)
      let target : M.obj dp :=
        M.add dp (z (p + 1))
          (M.neg dp (castObj M (by omega) (M.B (dp - 1) (castObj M (by omega) up))))
      -- Step A: target is a b-cycle in M_{dp}
      have hbtarget : M.b (dp - 1) (castObj M (by omega) target) = M.zero (dp - 1) := by
        change M.b (dp - 1) (castObj M (by omega) target) = M.zero (dp - 1)
        simp only [target]
        rw [castObj_add, castObj_neg, m_b_add hM, m_b_neg hM]
        -- b(z_{p+1}) = - B(z_p) from hdz
        have hdzp := negCyclic_cycle_succ hdz p
        have hdzp' := congrArg (castObj M (n := n - 1 + 2 * ((p + 1 : Nat) : Int)) (m := dp - 1) (by omega)) hdzp
        rw [castObj_zero, castObj_add,
            castObj_b (a := n - 1 + 2 * ((p + 1 : Nat) : Int)) (b := dp - 1) (by omega),
            castObj_trans, castObj_trans] at hdzp'
        -- b(B(up)) = - B(b(up)) = - B(z_p)
        have hbB : M.b (dp - 1) (castObj M (n := dp) (m := dp - 1 + 1) (by omega)
            (castObj M (n := dp - 1 + 1) (m := dp) (by omega)
              (M.B (dp - 1) (castObj M (by omega) up)))) =
            M.neg (dp - 1) (castObj M (by omega) (M.B (n + 2 * (p : Int)) (z p))) := by
          rw [castObj_trans, castObj_rfl]
          have h2 := hh_b_B hM (dp - 1) (castObj M (by omega) up)
          have h3 := m_neg_eq_of_add_eq_zero hM (dp - 1) (m_add_comm hM _ _ _ ▸ h2)
          rw [h3]
          congr 1
          rw [← hBu]
          have hB' := castObj_B (M := M) (a := n + 2 * (p : Int)) (b := dp - 1 - 1) (by omega)
            (M.b (n + 2 * (p : Int)) (castObj M (by omega) up))
          symm
          rw [← castObj_trans (a := n + 2 * (p : Int) + 1) (b := dp - 1 - 1 + 1) (c := dp - 1) (by omega) (by omega)]
          rw [hB', castObj_b (a := n + 2 * (p : Int)) (b := dp - 1 - 1) (by omega),
              castObj_trans, castObj_trans]
        rw [hbB, m_neg_neg hM]
        have hBzp : castObj M (n := n + 2 * (p : Int) + 1) (m := dp - 1) (by omega)
              (M.B (n + 2 * (p : Int)) (z p)) =
            castObj M (n := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1 + 1) (m := dp - 1) (by omega)
              (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) (z p))) := by
          have h := castObj_B (M := M) (a := n + 2 * (p : Int))
            (b := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (by omega) (z p)
          rw [← h, castObj_trans]
        rw [hBzp]
        exact hdzp'
      -- Step B: f target = b (y_{p+1} + B wp)
      let yLift : N.obj (dp + 1) :=
        N.add (dp + 1) (castObj N (by omega) (y (p + 1)))
          (castObj N (by omega) (N.B ((n + 1) + 2 * (p : Int) + 1) wp))
      have hfyLift : N.b dp yLift = f dp target := by
        simp only [yLift, target]
        rw [m_b_add hN, hf.1, m_hom_neg hM hN hf, castObj_hom f, hf.2.2, castObj_hom f]
        -- From hdy at p + 1: b(y_{p+1}) + B(y_p) = f(z_{p+1})
        have hdyp := congrFun hdy (p + 1)
        simp only [negCyclicChain, negCyclicDiff, mapNegCyclic] at hdyp
        -- Rewrite f(z_{p+1}) = b(y_{p+1}) + B(y_p)
        rw [← hdyp]
        -- Goal: b(y_{p+1}) + b(B wp) = (b(y_{p+1}) + B(y_p)) + (- B(f up))
        rw [m_add_assoc hN]
        congr 1
        -- Show b(B wp) = B(y_p) - B(f up) = - B(f up - y_p) = - B(b wp)
        have h1 : N.add dp (castObj N (by omega) (N.B (dp - 1) (castObj N (by omega) (y p))))
            (N.neg dp (castObj N (by omega) (N.B (dp - 1) (castObj N (by omega) (f _ up))))) =
            N.neg dp (castObj N (by omega) (N.B ((n + 1) + 2 * (p : Int))
              (N.add ((n + 1) + 2 * (p : Int)) (f _ up) (N.neg _ (y p))))) := by
          rw [m_B_add hN, m_B_neg hN, castObj_add, castObj_neg, m_neg_add_distrib hN, m_neg_neg hN,
              m_add_comm hN]
          congr 1
          · congr 1
            have h := castObj_B (M := N) (a := (n + 1) + 2 * (p : Int)) (b := dp - 1) (by omega) (f _ up)
            rw [← h, castObj_trans]
          · have h := castObj_B (M := N) (a := (n + 1) + 2 * (p : Int)) (b := dp - 1) (by omega) (y p)
            rw [← h, castObj_trans]
        rw [h1, hBw]
        -- Now show N.b dp (castObj N _ (N.B _ wp)) = N.neg dp (castObj N _ (N.B _ (N.b _ wp)))
        have h2 := hh_b_B hN dp (castObj N (by omega) wp)
        have h3 := m_neg_eq_of_add_eq_zero hN dp (m_add_comm hN _ _ _ ▸ h2)
        have hL : N.b dp (castObj N (by omega) (N.B ((n + 1) + 2 * (p : Int) + 1) wp)) =
            N.b dp (N.B dp (castObj N (by omega) wp)) := by
          congr 1
          rw [castObj_B (a := (n + 1) + 2 * (p : Int) + 1) (b := dp) (by omega)]
        have hR : castObj N (n := dp - 1 + 1) (m := dp) (by omega)
              (N.B (dp - 1) (N.b (dp - 1)
                (castObj N (n := dp) (m := dp - 1 + 1) (by omega)
                  (castObj N (n := (n + 1) + 2 * (p : Int) + 1) (m := dp) (by omega) wp)))) =
            castObj N (n := (n + 1) + 2 * (p : Int) + 1) (m := dp) (by omega)
              (N.B ((n + 1) + 2 * (p : Int)) (N.b ((n + 1) + 2 * (p : Int)) wp)) := by
          rw [castObj_trans]
          symm
          have hB' := castObj_B (M := N) (a := (n + 1) + 2 * (p : Int)) (b := dp - 1) (by omega)
            (N.b ((n + 1) + 2 * (p : Int)) wp)
          rw [← castObj_trans (a := (n + 1) + 2 * (p : Int) + 1) (b := dp - 1 + 1) (c := dp) (by omega) (by omega),
              hB', castObj_b (a := (n + 1) + 2 * (p : Int)) (b := dp - 1) (by omega)]
        rw [hL, h3, hR]
      -- Step C: HH-Inj in degree dp gives u'_{p+1} with b u'_{p+1} = target
      rcases hh_inj hHH dp target hbtarget yLift hfyLift with ⟨u1', hbu1'⟩
      -- Step D: rem1 := f u1' - yLift is a b-cycle in degree dp + 1
      let rem1 : N.obj (dp + 1) := N.add (dp + 1) (f (dp + 1) u1') (N.neg (dp + 1) yLift)
      have hbrem1 : N.b (dp + 1 - 1) (castObj N (by omega) rem1) = N.zero (dp + 1 - 1) := by
        have h := congrArg (castObj N (n := dp) (m := dp + 1 - 1) (by omega)) (by
          show N.b dp rem1 = N.zero dp
          simp only [rem1]
          rw [m_b_add hN, m_b_neg hN, ← hf.2.1, hbu1', hfyLift, m_add_neg hN])
        rw [castObj_b (a := dp) (b := dp + 1 - 1) (by omega), castObj_zero] at h
        exact h
      rcases hh_surj hHH (dp + 1) rem1 hbrem1 with ⟨c1, hbc1, w1, hbw1⟩
      have hbc1' : M.b dp c1 = M.zero dp := by
        have h := congrArg (castObj M (n := dp + 1 - 1) (m := dp) (by omega)) hbc1
        rw [castObj_b (a := dp + 1 - 1) (b := dp) (by omega), castObj_trans, castObj_rfl, castObj_zero] at h
        exact h
      let u1 : M.obj ((n + 1) + 2 * ((p + 1 : Nat) : Int)) :=
        castObj M (by omega) (M.add (dp + 1) u1' (M.neg (dp + 1) c1))
      let w1' : N.obj ((n + 1) + 2 * ((p + 1 : Nat) : Int) + 1) :=
        castObj N (by omega) (N.neg (dp + 1 + 1) w1)
      refine ⟨(u1, w1'), ?_, ?_⟩
      · simp only [u1]
        rw [castObj_trans, castObj_rfl, m_b_add hM, m_b_neg hM, hbu1', hbc1', m_neg_zero hM,
            m_add_zero hM]
        simp only [target]
        exact m_sub_add_cancel hM dp _ _
      · apply castObj_inj (a := (n + 1) + 2 * ((p + 1 : Nat) : Int)) (b := dp + 1) (by omega)
        simp only [u1, w1']
        rw [castObj_add, castObj_neg, castObj_hom f, castObj_trans, castObj_rfl,
            castObj_add,
            castObj_b (a := (n + 1) + 2 * ((p + 1 : Nat) : Int)) (b := dp + 1) (by omega),
            castObj_trans, castObj_rfl, castObj_trans, m_b_neg hN, ← hbw1]
        rw [hf.1, m_hom_neg hM hN hf, m_neg_add_distrib hN, m_neg_neg hN]
        simp only [rem1, yLift]
        rw [m_neg_add_distrib hN]
        rw [m_add_assoc hN (dp + 1) (f (dp + 1) u1'), m_add_assoc hN (dp + 1) (N.neg _ (f _ c1)),
            m_add_assoc hN (dp + 1) (f (dp + 1) u1'), m_sub_add_cancel hN]
        rw [m_add_comm hN (dp + 1) (N.neg _ (f _ c1)), ← m_add_assoc hN,
            m_add_comm hN (dp + 1) _ (N.neg _ (f _ c1))]
    -- Build the infinite sequence by Nat.rec using Classical.choose!
    let Inv (p : Nat) (uw : StepType p) : Prop :=
      (M.B (n + 2 * (p : Int)) (M.b (n + 2 * (p : Int)) (castObj M (by omega) uw.1)) =
        M.B (n + 2 * (p : Int)) (z p)) ∧
      (N.B ((n + 1) + 2 * (p : Int))
        (N.add ((n + 1) + 2 * (p : Int)) (f _ uw.1) (N.neg _ (y p))) =
        N.B ((n + 1) + 2 * (p : Int)) (N.b ((n + 1) + 2 * (p : Int)) uw.2))
    let seq : ∀ p : Nat, { uw : StepType p // Inv p uw } := fun p =>
      Nat.rec
        (⟨Classical.choose hbase, by
          have h := Classical.choose_spec hbase
          constructor
          · have h1 := congrArg (M.B (n + 2 * ((Nat.zero : Nat) : Int))) h.1
            rw [← h1]
            congr 1
            rw [castObj_b (a := n) (b := n + 2 * (0 : Int)) (by omega), castObj_trans]
            rfl
          · exact congrArg (N.B ((n + 1) + 2 * (0 : Int))) h.2⟩)
        (fun p prev =>
          let hex := hstep p prev.1.1 prev.1.2 prev.2.1 prev.2.2
          ⟨Classical.choose hex, by
            have h := Classical.choose_spec hex
            constructor
            · have h1 := congrArg (M.B (n + 2 * ((p + 1 : Nat) : Int))) h.1
              rw [← h1, m_B_add hM]
              have hB2 : M.B (n + 2 * ((p + 1 : Nat) : Int))
                  (castObj M (by omega)
                    (M.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) prev.1.1))) =
                  M.zero _ := by
                have h2 := castObj_B (M := M) (a := n + 2 * ((p + 1 : Nat) : Int) - 1 + 1)
                  (b := n + 2 * ((p + 1 : Nat) : Int)) (by omega)
                  (M.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) prev.1.1))
                rw [← h2, m_B_B hM, castObj_zero]
              rw [hB2, m_add_zero hM]
            · have h2 := congrArg (N.B ((n + 1) + 2 * ((p + 1 : Nat) : Int))) h.2
              rw [h2, m_B_add hN]
              have hB2 : N.B ((n + 1) + 2 * ((p + 1 : Nat) : Int))
                  (castObj N (by omega) (N.B ((n + 1) + 2 * (p : Int) + 1) prev.1.2)) =
                  N.zero _ := by
                have h3 := castObj_B (M := N) (a := (n + 1) + 2 * (p : Int) + 1 + 1)
                  (b := (n + 1) + 2 * ((p + 1 : Nat) : Int)) (by omega)
                  (N.B ((n + 1) + 2 * (p : Int) + 1) prev.1.2)
                rw [← h3, m_B_B hN, castObj_zero]
              rw [hB2, m_add_zero hN]⟩)
        p
    refine ⟨fun p => (seq p).1.1, ?_⟩
    funext p
    cases p with
    | zero =>
      simp only [negCyclicChain, negCyclicDiff, seq]
      exact (Classical.choose_spec hbase).1
    | succ p =>
      simp only [negCyclicChain, negCyclicDiff]
      exact (Classical.choose_spec (hstep p (seq p).1.1 (seq p).1.2 (seq p).2.1 (seq p).2.2)).1
  · -- HN-Surj in degree n: construct (z_p, y_p) by recursion on p : Nat
    intro w hdw
    let StepType (p : Nat) : Type :=
      M.obj (n + 2 * (p : Int)) × N.obj ((n + 1) + 2 * (p : Int))
    have hbase : ∃ zy : StepType 0,
        M.b (n - 1) (castObj M (by omega) zy.1) = M.zero (n - 1) ∧
        N.add (n + 2 * (0 : Int)) (f _ zy.1) (N.neg _ (w 0)) =
          castObj N (by omega) (N.b n (castObj N (by omega) zy.2)) := by
      have hbw0 : N.b (n - 1) (castObj N (n := n) (m := n - 1 + 1) (by omega) (castObj N (by omega) (w 0))) = N.zero (n - 1) := by
        rw [castObj_trans]
        exact negCyclic_cycle_0 hdw
      rcases hh_surj hHH n (castObj N (by omega) (w 0)) hbw0 with ⟨z0, hbz0, y0, hby0⟩
      refine ⟨(castObj M (by omega) z0, castObj N (by omega) y0), ?_, ?_⟩
      · rw [castObj_trans]; exact hbz0
      · apply castObj_inj (a := n + 2 * (0 : Int)) (b := n) (by omega)
        rw [castObj_add, castObj_neg, castObj_hom f, castObj_trans, castObj_rfl,
            castObj_trans, castObj_rfl, castObj_trans, castObj_rfl]
        exact hby0
    have hstep : ∀ (p : Nat) (zp : M.obj (n + 2 * (p : Int)))
        (yp : N.obj ((n + 1) + 2 * (p : Int))),
        (M.B (n - 1 + 2 * (p : Int)) (M.b (n - 1 + 2 * (p : Int)) (castObj M (by omega) zp)) =
          M.zero (n - 1 + 2 * (p : Int) + 1)) →
        (N.B (n + 2 * (p : Int))
          (N.add (n + 2 * (p : Int)) (f _ zp) (N.neg _ (w p))) =
          N.B (n + 2 * (p : Int)) (N.b (n + 2 * (p : Int)) (castObj N (by omega) yp))) →
        ∃ zy : StepType (p + 1),
          M.add (n - 1 + 2 * ((p + 1 : Nat) : Int))
            (M.b (n - 1 + 2 * ((p + 1 : Nat) : Int)) (castObj M (by omega) zy.1))
            (castObj M (by omega)
              (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) zp))) =
            M.zero (n - 1 + 2 * ((p + 1 : Nat) : Int)) ∧
          N.add (n + 2 * ((p + 1 : Nat) : Int)) (f _ zy.1) (N.neg _ (w (p + 1))) =
            N.add (n + 2 * ((p + 1 : Nat) : Int))
              (N.b (n + 2 * ((p + 1 : Nat) : Int)) (castObj N (by omega) zy.2))
              (castObj N (by omega)
                (N.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj N (by omega) yp))) := by
      intro p zp yp hBz hBy
      let dp : Int := n + 2 * ((p + 1 : Nat) : Int)
      let negBzp : M.obj (dp - 1) :=
        M.neg (dp - 1) (castObj M (by omega) (M.B (n + 2 * (p : Int)) zp))
      -- Step A: negBzp is a b-cycle in degree dp - 1
      have hbnegBzp : M.b (dp - 1 - 1) (castObj M (by omega) negBzp) = M.zero (dp - 1 - 1) := by
        change M.b (dp - 1 - 1) (castObj M (by omega) negBzp) = M.zero (dp - 1 - 1)
        simp only [negBzp]
        rw [castObj_neg, m_b_neg hM]
        have h1 : M.b (dp - 1 - 1) (castObj M (n := dp - 1) (m := dp - 1 - 1 + 1) (by omega)
            (castObj M (n := n + 2 * (p : Int) + 1) (m := dp - 1) (by omega) (M.B (n + 2 * (p : Int)) zp))) =
            M.zero (dp - 1 - 1) := by
          rw [castObj_trans]
          have h2 := hh_b_B hM (dp - 1 - 1) (castObj M (by omega) zp)
          have hB0 : castObj M (n := dp - 1 - 1 - 1 + 1) (m := dp - 1 - 1) (by omega)
              (M.B (dp - 1 - 1 - 1) (M.b (dp - 1 - 1 - 1)
                (castObj M (n := dp - 1 - 1) (m := dp - 1 - 1 - 1 + 1) (by omega)
                  (castObj M (n := n + 2 * (p : Int)) (m := dp - 1 - 1) (by omega) zp)))) =
              M.zero (dp - 1 - 1) := by
            rw [castObj_trans]
            have h3 := congrArg (castObj M (n := n - 1 + 2 * (p : Int) + 1) (m := dp - 1 - 1) (by omega)) hBz
            rw [castObj_zero] at h3
            rw [← h3]
            symm
            have hB' := castObj_B (M := M) (a := n - 1 + 2 * (p : Int)) (b := dp - 1 - 1 - 1) (by omega)
              (M.b (n - 1 + 2 * (p : Int)) (castObj M (by omega) zp))
            rw [← castObj_trans (a := n - 1 + 2 * (p : Int) + 1) (b := dp - 1 - 1 - 1 + 1) (c := dp - 1 - 1) (by omega) (by omega),
                hB', castObj_b (a := n - 1 + 2 * (p : Int)) (b := dp - 1 - 1 - 1) (by omega),
                castObj_trans]
          rw [hB0, m_add_zero hM] at h2
          have hL : castObj M (by omega) (M.B (n + 2 * (p : Int)) zp) =
              M.B (dp - 1 - 1) (castObj M (by omega) zp) := by
            rw [castObj_B (a := n + 2 * (p : Int)) (b := dp - 1 - 1) (by omega)]
          rw [hL]
          exact h2
        rw [h1, m_neg_zero hM]
      -- Step B: wLift := w_{p+1} + B yp satisfies b(wLift) = f(negBzp)
      let wLift : N.obj dp :=
        N.add dp (w (p + 1))
          (castObj N (by omega) (N.B (dp - 1) (castObj N (by omega) yp)))
      have hfwLift : N.b (dp - 1) (castObj N (by omega) wLift) = f (dp - 1) negBzp := by
        change N.b (dp - 1) (castObj N (by omega) wLift) = f (dp - 1) negBzp
        simp only [wLift, negBzp]
        rw [castObj_add, m_b_add hN, m_hom_neg hM hN hf, castObj_hom f, hf.2.2]
        -- From hdw at p + 1: b(w_{p+1}) = - B(w_p)
        have hdwp := negCyclic_cycle_succ hdw p
        have hdwp' := congrArg (castObj N (n := n - 1 + 2 * ((p + 1 : Nat) : Int)) (m := dp - 1) (by omega)) hdwp
        rw [castObj_zero, castObj_add,
            castObj_b (a := n - 1 + 2 * ((p + 1 : Nat) : Int)) (b := dp - 1) (by omega),
            castObj_trans, castObj_trans] at hdwp'
        have hbw1 : N.b (dp - 1) (castObj N (by omega) (w (p + 1))) =
            N.neg (dp - 1) (castObj N (by omega) (N.B (n + 2 * (p : Int)) (w p))) := by
          have h := m_neg_eq_of_add_eq_zero hN (dp - 1) (m_add_comm hN _ _ _ ▸ hdwp')
          rw [h]
          congr 1
          have hB' := castObj_B (M := N) (a := n + 2 * (p : Int))
            (b := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (by omega) (w p)
          rw [← hB', castObj_trans]
        -- b(B yp) = - B(b yp) = - B(f zp - w_p) = B(w_p) - B(f zp)
        have hbB : N.b (dp - 1) (castObj N (n := dp) (m := dp - 1 + 1) (by omega)
            (castObj N (n := dp - 1 + 1) (m := dp) (by omega) (N.B (dp - 1) (castObj N (by omega) yp)))) =
            N.neg (dp - 1) (castObj N (by omega) (N.B (n + 2 * (p : Int))
              (N.add (n + 2 * (p : Int)) (f _ zp) (N.neg _ (w p))))) := by
          rw [castObj_trans, castObj_rfl, hBy]
          have h2 := hh_b_B hN (dp - 1) (castObj N (by omega) yp)
          have h3 := m_neg_eq_of_add_eq_zero hN (dp - 1) (m_add_comm hN _ _ _ ▸ h2)
          rw [h3]
          congr 1
          symm
          have hB' := castObj_B (M := N) (a := n + 2 * (p : Int)) (b := dp - 1 - 1) (by omega)
            (N.b (n + 2 * (p : Int)) (castObj N (by omega) yp))
          rw [← castObj_trans (a := n + 2 * (p : Int) + 1) (b := dp - 1 - 1 + 1) (c := dp - 1) (by omega) (by omega),
              hB', castObj_b (a := n + 2 * (p : Int)) (b := dp - 1 - 1) (by omega),
              castObj_trans, castObj_trans]
        rw [hbw1, hbB, m_B_add hN, m_B_neg hN, castObj_add, castObj_neg,
            m_neg_add_distrib hN, m_neg_neg hN, m_add_comm hN (dp - 1) (N.neg _ (castObj N _ (N.B _ (f _ zp)))),
            ← m_add_assoc hN, m_neg_add hN, m_zero_add hN]
      -- Step C: HH-Inj in degree dp - 1 gives z1' with b z1' = negBzp
      rcases hh_inj hHH (dp - 1) negBzp hbnegBzp (castObj N (by omega) wLift) hfwLift with ⟨z1'c, hbz1'c⟩
      let z1' : M.obj dp := castObj M (by omega) z1'c
      have hbz1' : M.b (dp - 1) (castObj M (by omega) z1') = negBzp := by
        simp only [z1']; rw [castObj_trans, castObj_rfl]; exact hbz1'c
      -- Step D: rem1 := f z1' - wLift is a b-cycle in degree dp
      let rem1 : N.obj dp := N.add dp (f dp z1') (N.neg dp wLift)
      have hbrem1 : N.b (dp - 1) (castObj N (by omega) rem1) = N.zero (dp - 1) := by
        change N.b (dp - 1) (castObj N (by omega) rem1) = N.zero (dp - 1)
        simp only [rem1]
        rw [castObj_add, castObj_neg, m_b_add hN, m_b_neg hN, ← castObj_hom f, ← hf.2.1,
            hbz1', hfwLift, m_add_neg hN]
      rcases hh_surj hHH dp rem1 hbrem1 with ⟨c1, hbc1, y1, hby1⟩
      let z1 : M.obj dp := M.add dp z1' (M.neg dp c1)
      let y1' : N.obj ((n + 1) + 2 * ((p + 1 : Nat) : Int)) :=
        castObj N (by omega) (N.neg (dp + 1) y1)
      refine ⟨(z1, y1'), ?_, ?_⟩
      · apply castObj_inj (a := n - 1 + 2 * ((p + 1 : Nat) : Int)) (b := dp - 1) (by omega)
        rw [castObj_zero, castObj_add,
            castObj_b (a := n - 1 + 2 * ((p + 1 : Nat) : Int)) (b := dp - 1) (by omega),
            castObj_trans, castObj_trans]
        simp only [z1]
        rw [castObj_add, castObj_neg, m_b_add hM, m_b_neg hM, hbz1', hbc1, m_neg_zero hM,
            m_add_zero hM]
        simp only [negBzp]
        have hB' : castObj M (n := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1 + 1) (m := dp - 1) (by omega)
              (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) zp)) =
            castObj M (n := n + 2 * (p : Int) + 1) (m := dp - 1) (by omega) (M.B (n + 2 * (p : Int)) zp) := by
          have h := castObj_B (M := M) (a := n + 2 * (p : Int))
            (b := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (by omega) zp
          rw [← h, castObj_trans]
        rw [hB', m_neg_add hM]
      · simp only [z1, y1']
        rw [hf.1, m_hom_neg hM hN hf, castObj_trans, castObj_rfl, m_b_neg hN, ← hby1]
        rw [m_neg_add_distrib hN, m_neg_neg hN]
        simp only [rem1, wLift]
        rw [m_neg_add_distrib hN]
        -- Goal: (f z1' + -f c1) + -w_{p+1} = (-f c1 + (f z1' + (-w_{p+1} + -B yp))) + B yp
        rw [m_add_assoc hN dp (f dp z1'), m_add_assoc hN dp (N.neg dp (f dp c1)),
            m_add_assoc hN dp (f dp z1'), m_sub_add_cancel hN]
        rw [m_add_comm hN dp (N.neg dp (f dp c1)), ← m_add_assoc hN,
            m_add_comm hN dp _ (N.neg dp (f dp c1))]
    let Inv (p : Nat) (zy : StepType p) : Prop :=
      (M.B (n - 1 + 2 * (p : Int)) (M.b (n - 1 + 2 * (p : Int)) (castObj M (by omega) zy.1)) =
        M.zero (n - 1 + 2 * (p : Int) + 1)) ∧
      (N.B (n + 2 * (p : Int))
        (N.add (n + 2 * (p : Int)) (f _ zy.1) (N.neg _ (w p))) =
        N.B (n + 2 * (p : Int)) (N.b (n + 2 * (p : Int)) (castObj N (by omega) zy.2)))
    let seq : ∀ p : Nat, { zy : StepType p // Inv p zy } := fun p =>
      Nat.rec
        (⟨Classical.choose hbase, by
          have h := Classical.choose_spec hbase
          constructor
          · show M.B (n - 1 + 2 * (0 : Int)) (M.b (n - 1 + 2 * (0 : Int)) (castObj M (by omega) (Classical.choose hbase).1)) =
                M.zero (n - 1 + 2 * (0 : Int) + 1)
            have h1 := congrArg (castObj M (n := n - 1) (m := n - 1 + 2 * (0 : Int)) (by omega)) h.1
            rw [castObj_zero, castObj_b (a := n - 1) (b := n - 1 + 2 * (0 : Int)) (by omega),
                castObj_trans] at h1
            rw [h1, m_B_zero hM]
          · show N.B (n + 2 * (0 : Int)) (N.add (n + 2 * (0 : Int)) (f _ (Classical.choose hbase).1) (N.neg _ (w 0))) =
                N.B (n + 2 * (0 : Int)) (N.b (n + 2 * (0 : Int)) (castObj N (by omega) (Classical.choose hbase).2))
            have h2 := congrArg (N.B (n + 2 * (0 : Int))) h.2
            rw [h2]
            congr 1
            rw [castObj_b (a := n) (b := n + 2 * (0 : Int)) (by omega), castObj_trans]⟩)
        (fun p prev =>
          let hex := hstep p prev.1.1 prev.1.2 prev.2.1 prev.2.2
          ⟨Classical.choose hex, by
            have h := Classical.choose_spec hex
            constructor
            · have h1 := congrArg (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int))) h.1
              rw [m_B_add hM, m_B_zero hM] at h1
              have hB2 : M.B (n - 1 + 2 * ((p + 1 : Nat) : Int))
                  (castObj M (by omega)
                    (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) prev.1.1))) =
                  M.zero _ := by
                have h2 := castObj_B (M := M) (a := n - 1 + 2 * ((p + 1 : Nat) : Int) - 1 + 1)
                  (b := n - 1 + 2 * ((p + 1 : Nat) : Int)) (by omega)
                  (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1) (castObj M (by omega) prev.1.1))
                rw [← h2, m_B_B hM, castObj_zero]
              rw [hB2, m_add_zero hM] at h1
              exact h1
            · have h2 := congrArg (N.B (n + 2 * ((p + 1 : Nat) : Int))) h.2
              rw [h2, m_B_add hN]
              have hB2 : N.B (n + 2 * ((p + 1 : Nat) : Int))
                  (castObj N (by omega)
                    (N.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj N (by omega) prev.1.2))) =
                  N.zero _ := by
                have h3 := castObj_B (M := N) (a := n + 2 * ((p + 1 : Nat) : Int) - 1 + 1)
                  (b := n + 2 * ((p + 1 : Nat) : Int)) (by omega)
                  (N.B (n + 2 * ((p + 1 : Nat) : Int) - 1) (castObj N (by omega) prev.1.2))
                rw [← h3, m_B_B hN, castObj_zero]
              rw [hB2, m_add_zero hN]⟩)
        p
    let zSeq : (negCyclicChain M).obj n := fun p => (seq p).1.1
    refine ⟨zSeq, ?_, fun p => (seq p).1.2, ?_⟩
    · funext p
      cases p with
      | zero =>
        change castObj M (by omega)
          (M.b (n - 1) (castObj M (by omega) (castChain (negCyclicChain M) (by omega) zSeq 0))) =
          M.zero _
        rw [castChain_negCyclic, castObj_trans]
        have h0 : zSeq 0 = (Classical.choose hbase).1 := rfl
        rw [h0, (Classical.choose_spec hbase).1, castObj_zero]
      | succ p =>
        change M.add (n - 1 + 2 * ((p + 1 : Nat) : Int))
          (M.b (n - 1 + 2 * ((p + 1 : Nat) : Int))
            (castObj M (by omega) (castChain (negCyclicChain M) (by omega) zSeq (p + 1))))
          (castObj M (by omega)
            (M.B (n - 1 + 2 * ((p + 1 : Nat) : Int) - 1)
              (castObj M (by omega) (castChain (negCyclicChain M) (by omega) zSeq p)))) =
          M.zero _
        rw [castChain_negCyclic, castChain_negCyclic, castObj_trans, castObj_trans]
        exact (Classical.choose_spec (hstep p (seq p).1.1 (seq p).1.2 (seq p).2.1 (seq p).2.2)).1
    · funext p
      cases p with
      | zero =>
        simp only [negCyclicChain, negCyclicDiff, mapNegCyclic, seq]
        exact (Classical.choose_spec hbase).2
      | succ p =>
        simp only [negCyclicChain, negCyclicDiff, mapNegCyclic]
        exact (Classical.choose_spec (hstep p (seq p).1.1 (seq p).1.2 (seq p).2.1 (seq p).2.2)).2

end Basic

/-! ## Section 8: Part 4 (Explicit counterexample zeroMixed -> exMixed) -/

lemma zeroMixed_isMixed : IsMixedComplex zeroMixed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

lemma exMixed_isMixed : IsMixedComplex exMixed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ x y z; simp only [exMixed, Int.add_assoc]
  · intro _ ⟨x1, x2⟩; simp only [exMixed, Int.zero_add]
  · intro _ x; simp only [exMixed, Int.add_left_neg]
  · intro _ x y; simp only [exMixed, Int.add_comm]
  · intro _ x y; simp only [exMixed, Int.add_zero]
  · intro _ x y; simp only [exMixed, Int.add_zero]
  · intro _ x; rfl
  · intro _ x; rfl
  · intro _ x; rfl

lemma zeroToEx_isHom : IsMixedHom zeroMixed exMixed zeroToEx := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rfl

private lemma exMixed_castObj {a b : Int} (h : a = b) (x : exMixed.obj a) :
    castObj exMixed h x = x := by
  subst h; rfl

lemma zeroToEx_hh_iso :
    ∀ n : Int, IsHomologyIso (hochschildChain zeroMixed) (hochschildChain exMixed) zeroToEx n := by
  intro n
  constructor
  · intro _ _ _; exact ⟨(), rfl⟩
  · intro z hz
    have h1 : (0, z.1) = ((0, 0) : Int × Int) := by
      have hz' : exMixed.b (n - 1) (castObj exMixed (n := n) (m := n - 1 + 1) (by omega) z) = (0, 0) := hz
      have hc : castObj exMixed (n := n) (m := n - 1 + 1) (by omega) z = z :=
        exMixed_castObj (by omega) z
      rw [hc] at hz'
      exact hz'
    have hz1 : z.1 = 0 := congrArg Prod.snd h1
    refine ⟨(), rfl, (-z.2, 0), ?_⟩
    simp only [hochschildChain, exMixed, zeroToEx, Int.zero_add]
    ext
    · simp only [hz1, Int.neg_zero]
    · rfl

lemma zeroToEx_not_cyclicPi_iso (n : Int) :
    ¬ IsHomologyIso (cyclicPiChain zeroMixed) (cyclicPiChain exMixed) (mapCyclicPi zeroToEx) n := by
  intro hIso
  -- Explicit alternating cycle z_p = (if p % 2 = 0 then 1 else -1, 0)
  let z : (cyclicPiChain exMixed).obj n := fun p => (if p % 2 = 0 then 1 else -1, 0)
  have hdz : (cyclicPiChain exMixed).d (n - 1)
      (castChain (cyclicPiChain exMixed) (by omega) z) = (cyclicPiChain exMixed).zero (n - 1) := by
    funext p
    change exMixed.add _
      (exMixed.b _ (castObj exMixed (by omega) (castChain (cyclicPiChain exMixed) (by omega) z p)))
      (castObj exMixed (by omega)
        (exMixed.B _ (castObj exMixed (by omega) (castChain (cyclicPiChain exMixed) (by omega) z (p + 1))))) =
      exMixed.zero _
    rw [castChain_cyclicPi, castChain_cyclicPi, exMixed_castObj, exMixed_castObj,
        exMixed_castObj, exMixed_castObj, exMixed_castObj]
    simp only [exMixed, z]
    by_cases hp : p % 2 = 0
    · have hp1 : (p + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ↓reduceIte]; rfl
    · have hp1 : (p + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte]; rfl
  rcases hIso.2 z hdz with ⟨x, _, y, hdy⟩
  have h0 := congrFun hdy 0
  change exMixed.add _ (zeroToEx _ (x 0)) (exMixed.neg _ (z 0)) =
    exMixed.add _
      (exMixed.b _ (castObj exMixed (by omega) (y 0)))
      (castObj exMixed (by omega) (exMixed.B _ (castObj exMixed (by omega) (y 1)))) at h0
  rw [exMixed_castObj, exMixed_castObj, exMixed_castObj] at h0
  simp only [exMixed, zeroToEx, z, Nat.zero_mod, ↓reduceIte] at h0
  have hfst := congrArg Prod.fst h0
  dsimp only at hfst
  omega

lemma zeroToEx_not_perCyclic_iso (n : Int) :
    ¬ IsHomologyIso (perCyclicChain zeroMixed) (perCyclicChain exMixed) (mapPerCyclic zeroToEx) n := by
  intro hIso
  let z : (perCyclicChain exMixed).obj n := fun p => (if p % 2 = 0 then 1 else -1, 0)
  have hdz : (perCyclicChain exMixed).d (n - 1)
      (castChain (perCyclicChain exMixed) (by omega) z) = (perCyclicChain exMixed).zero (n - 1) := by
    funext p
    change exMixed.add _
      (exMixed.b _ (castObj exMixed (by omega) (castChain (perCyclicChain exMixed) (by omega) z p)))
      (castObj exMixed (by omega)
        (exMixed.B _ (castObj exMixed (by omega) (castChain (perCyclicChain exMixed) (by omega) z (p + 1))))) =
      exMixed.zero _
    rw [castChain_perCyclic, castChain_perCyclic, exMixed_castObj, exMixed_castObj,
        exMixed_castObj, exMixed_castObj, exMixed_castObj]
    simp only [exMixed, z]
    by_cases hp : p % 2 = 0
    · have hp1 : (p + 1) % 2 ≠ 0 := by omega
      simp only [hp, hp1, ↓reduceIte]; rfl
    · have hp1 : (p + 1) % 2 = 0 := by omega
      simp only [hp, hp1, ↓reduceIte]; rfl
  rcases hIso.2 z hdz with ⟨x, _, y, hdy⟩
  have h0 := congrFun hdy 0
  change exMixed.add _ (zeroToEx _ (x 0)) (exMixed.neg _ (z 0)) =
    exMixed.add _
      (exMixed.b _ (castObj exMixed (by omega) (y 0)))
      (castObj exMixed (by omega) (exMixed.B _ (castObj exMixed (by omega) (y 1)))) at h0
  rw [exMixed_castObj, exMixed_castObj, exMixed_castObj] at h0
  simp only [exMixed, zeroToEx, z, Int.zero_emod, ↓reduceIte] at h0
  have hfst := congrArg Prod.fst h0
  dsimp only at hfst
  omega

/-! ## Section 9: Main theorem assembly -/

end OMA.P_mo_330105

theorem OMA.solution : type_of% @OMA.S_mo_330105.main := by
  open OMA.P_mo_330105 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N f hM hN hf
    exact ⟨hh_iso_implies_cyclicSum_iso hM hN hf, cyclicSum_iso_implies_hh_iso hM hN hf⟩
  · intro M N f hM hN hf hBM hBN
    exact boundedBelow_cyclicPi_iff hM hN hf hBM hBN
  · intro M N f hM hN hf hHH
    exact hh_iso_implies_negCyclic_iso hM hN hf hHH
  · refine ⟨zeroMixed_isMixed, exMixed_isMixed, zeroToEx_isHom,
      zeroToEx_hh_iso,
      hh_iso_implies_cyclicSum_iso zeroMixed_isMixed exMixed_isMixed zeroToEx_isHom zeroToEx_hh_iso,
      hh_iso_implies_negCyclic_iso zeroMixed_isMixed exMixed_isMixed zeroToEx_isHom zeroToEx_hh_iso,
      zeroToEx_not_cyclicPi_iso,
      zeroToEx_not_perCyclic_iso⟩
