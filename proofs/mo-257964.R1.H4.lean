import OMAReductions.R_mo_257964_R1
import Mathlib

-- Step mo-257964.R1.H4: hypothesis H4 of reduction mo-257964.R1.
-- Vendors the merged root proof proofs/mo-257964.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_mo_257964_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
-- Crux: For every n : ℕ and every a b c : Dihedral n, write
-- S(g) = 1 - 2 * (if g.refl then 1 else 0) : ℤ and
-- F(g,h) = S(g) * ((wClass g h).val : ℤ). Then
-- S(a) * F(b,c) - F(mulD a b,c) + F(a,mulD b c) - F(a,b) = 0.

open OMA.S_mo_257964

namespace OMA
namespace DihedralProof

private def rotI {n : ℕ} (g : Dihedral n) : ℤ := g.rot.val

private def flipI {n : ℕ} (g : Dihedral n) : ℤ := if g.refl then 1 else 0

private def signI {n : ℕ} (g : Dihedral n) : ℤ := 1 - 2 * flipI g

private def wI {n : ℕ} (g h : Dihedral n) : ℤ := (wClass g h).val

private def carry {n : ℕ} (g h : Dihedral n) : ℤ := signI g * wI g h

private theorem val_one_two : (1 : ZMod 2).val = 1 := by decide

private theorem dihedral_ext {n : ℕ} {g h : Dihedral n}
    (hr : g.rot.val = h.rot.val) (hf : g.refl = h.refl) : g = h := by
  cases g
  cases h
  cases hf
  cases Fin.ext hr
  rfl

private theorem refl_mul {n : ℕ} (g h : Dihedral n) :
    (mulD g h).refl = (g.refl ^^ h.refl) := by
  cases hg : g.refl <;> cases hh : h.refl <;> simp [mulD, hg, hh]

private theorem sign_mul {n : ℕ} (g h : Dihedral n) :
    signI (mulD g h) = signI g * signI h := by
  cases hg : g.refl <;> cases hh : h.refl <;>
    norm_num [signI, flipI, refl_mul, hg, hh]

private theorem rot_formula {n : ℕ} (g h : Dihedral n) :
    rotI (mulD g h) = rotI g + signI g * rotI h - (n : ℤ) * carry g h := by
  have hg := g.rot.isLt
  have hh := h.rot.isLt
  cases hf : g.refl
  · by_cases hc : n ≤ g.rot.val + h.rot.val
    · have hm : (g.rot.val + h.rot.val) % n = g.rot.val + h.rot.val - n := by
        rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
      simp only [rotI, signI, flipI, carry, wI, wClass, mulD, hf, hc, hm,
        Bool.false_eq_true, if_false, if_true, val_one_two]
      omega
    · have hm : (g.rot.val + h.rot.val) % n = g.rot.val + h.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [rotI, signI, flipI, carry, wI, wClass, mulD, hf, hc, hm,
        Bool.false_eq_true, if_false, if_true, ZMod.val_zero]
      omega
  · by_cases hc : g.rot.val < h.rot.val
    · have hm : (g.rot.val + (n - h.rot.val)) % n = g.rot.val + (n - h.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [rotI, signI, flipI, carry, wI, wClass, mulD, hf, hc,
        if_true, hm, val_one_two]
      omega
    · have hs : n ≤ g.rot.val + (n - h.rot.val) := by omega
      have hm : (g.rot.val + (n - h.rot.val)) % n = g.rot.val + (n - h.rot.val) - n := by
        rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
      simp only [rotI, signI, flipI, carry, wI, wClass, mulD, hf, hc,
        if_true, if_false, hm, ZMod.val_zero]
      omega

private theorem ext_mod {n : ℕ} {g h : Dihedral n}
    (hr : (g.rot.val : ZMod n) = (h.rot.val : ZMod n)) (hf : g.refl = h.refl) :
    g = h :=
  dihedral_ext (by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt g.rot.isLt, Nat.mod_eq_of_lt h.rot.isLt] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hr) hf

private theorem rot_cast {n m : ℕ} (hm : m ∣ n) (g h : Dihedral n) :
    ((mulD g h).rot.val : ZMod m) =
      (g.rot.val : ZMod m) + (signI g : ZMod m) * (h.rot.val : ZMod m) := by
  have hn : (n : ZMod m) = 0 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (fun x : ℤ => (x : ZMod m)) (rot_formula g h)
  simpa [rotI, hn, Int.cast_sub, Int.cast_add, Int.cast_mul] using he

private theorem assocD {n : ℕ} (a b c : Dihedral n) :
    mulD (mulD a b) c = mulD a (mulD b c) := by
  apply ext_mod
  · simp only [rot_cast (dvd_refl n), sign_mul, Int.cast_mul]
    ring
  · simp only [refl_mul, Bool.xor_assoc]

private theorem twisted_carry {n : ℕ} (a b c : Dihedral n) :
    signI a * carry b c - carry (mulD a b) c + carry a (mulD b c) - carry a b = 0 := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a.rot.isLt.pos)
  apply mul_left_cancel₀ hn
  calc
    _ = rotI (mulD (mulD a b) c) - rotI (mulD a (mulD b c)) := by
      simp only [rot_formula, sign_mul]
      ring
    _ = _ := by rw [assocD, sub_self, mul_zero]


private theorem ztwo : (2 : ZMod 2) = 0 := by decide

private theorem sign_cast_two {n : ℕ} (a : Dihedral n) :
    (signI a : ZMod 2) = 1 := by
  simp [signI, Int.cast_sub, Int.cast_mul, ztwo]

private theorem flip_cast {n : ℕ} (a : Dihedral n) :
    (flipI a : ZMod 2) = yClass a := by
  cases ha : a.refl <;> simp [flipI, yClass, ha]

private theorem w_cast {n : ℕ} (a b : Dihedral n) :
    (wI a b : ZMod 2) = wClass a b := by
  simp [wI, ZMod.natCast_zmod_val]

private theorem y_add {n : ℕ} (a b : Dihedral n) :
    yClass (mulD a b) = yClass a + yClass b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  cases ha : a.refl <;> cases hb : b.refl <;> simp [yClass, refl_mul, ha, hb, h]

private theorem x_add {n : ℕ} (hn : 2 ∣ n) (a b : Dihedral n) :
    xClass (mulD a b) = xClass a + xClass b := by
  simpa only [xClass, sign_cast_two, one_mul] using rot_cast hn a b

private def deltaI {n : ℕ} (f : Dihedral n → Dihedral n → ℤ)
    (a b c : Dihedral n) : ℤ :=
  f b c - f (mulD a b) c + f a (mulD b c) - f a b

private def uI {n : ℕ} (a b : Dihedral n) : ℤ := flipI a * wI a b

private theorem integral_bockstein {n : ℕ} (a b c : Dihedral n) :
    d2Int (@mulD n) wClass a b c =
      2 * (flipI a * carry b c + deltaI uI a b c) := by
  change deltaI wI a b c = _
  have h := twisted_carry a b c
  unfold deltaI uI carry signI at *
  linear_combination h

private theorem bockstein_even {n : ℕ} (a b c : Dihedral n) :
    2 ∣ d2Int (@mulD n) wClass a b c :=
  ⟨_, integral_bockstein a b c⟩

private theorem cast_delta {n : ℕ} (f : Dihedral n → Dihedral n → ℤ)
    (a b c : Dihedral n) :
    (deltaI f a b c : ZMod 2) =
      d2 mulD (fun g h => (f g h : ZMod 2)) a b c := by
  simp [deltaI, d2, Int.cast_sub, Int.cast_add]

private theorem w_cocycle {n : ℕ} : IsCocycle2 (@mulD n) wClass := by
  intro a b c
  have h := congrArg (fun t : ℤ => (t : ZMod 2)) (integral_bockstein a b c)
  change (deltaI wI a b c : ZMod 2) = _ at h
  simpa [cast_delta, w_cast, Int.cast_mul, ztwo] using h

private def u {n : ℕ} (a b : Dihedral n) : ZMod 2 := yClass a * wClass a b

private theorem sq_formula {n : ℕ} (a b c : Dihedral n) :
    sq1 (@mulD n) wClass a b c =
      cup12 yClass wClass a b c + d2 mulD u a b c := by
  have h := integral_bockstein a b c
  rw [mul_comm] at h
  unfold sq1
  rw [Int.ediv_eq_of_eq_mul_left (by decide : (2 : ℤ) ≠ 0) h]
  simp [cast_delta, Int.cast_add, Int.cast_mul, flip_cast, carry, sign_cast_two,
    w_cast, uI, u, cup12]
  rfl

private theorem sq_cocycle {n : ℕ} : IsCocycle3 (@mulD n) (sq1 mulD wClass) := by
  intro a b c d
  have h := @w_cocycle n b c d
  unfold d2 at h
  simp only [d3, sq_formula, cup12, y_add, d2]
  rw [assocD a b c, assocD b c d]
  linear_combination - yClass a * h

private theorem cup_swap {n : ℕ} (a b c : Dihedral n) :
    cup12 yClass wClass a b c - cup21 wClass yClass a b c =
      d2 mulD (fun g h => -(wClass g h * (yClass g + yClass h))) a b c := by
  have h := @w_cocycle n a b c
  unfold d2 at h
  simp only [cup12, cup21, d2, y_add]
  linear_combination (yClass a + yClass b + yClass c) * h

private theorem sq_cohom12 {n : ℕ} :
    Cohom3 (@mulD n) (sq1 mulD wClass) (cup12 yClass wClass) := by
  refine ⟨u, fun a b c => ?_⟩
  rw [sq_formula]
  ring

private theorem sq_cohom21 {n : ℕ} :
    Cohom3 (@mulD n) (sq1 mulD wClass) (cup21 wClass yClass) := by
  refine ⟨fun g h => u g h - wClass g h * (yClass g + yClass h), fun a b c => ?_⟩
  rw [sq_formula]
  have h := cup_swap a b c
  unfold d2 at h ⊢
  linear_combination h


private theorem identity_inverse {n : ℕ} (hn : 0 < n) (g : Dihedral n) :
    mulD (oneD hn) g = g ∧ mulD g (oneD hn) = g ∧
      mulD (invD g) g = oneD hn ∧ mulD g (invD g) = oneD hn := by
  refine ⟨?_, ?_, ?_⟩
  · apply ext_mod <;> simp [rot_cast (dvd_refl n), refl_mul, oneD, signI, flipI]
  · apply ext_mod <;> simp [rot_cast (dvd_refl n), refl_mul, oneD]
  · cases hf : g.refl
    · have hi : ((invD g).rot.val : ZMod n) = -(g.rot.val : ZMod n) := by
        have he := congrArg (fun k : ℕ => (k : ZMod n))
          (Nat.sub_add_cancel g.rot.isLt.le)
        simp only [Nat.cast_add, ZMod.natCast_self] at he
        simpa [invD, hf, ZMod.natCast_mod] using eq_neg_of_add_eq_zero_left he
      have hif : (invD g).refl = false := by simp [invD, hf]
      constructor <;> apply ext_mod <;>
        simp [rot_cast (dvd_refl n), refl_mul, oneD, signI, flipI, hf, hi, hif]
    · have hi : invD g = g := by simp [invD, hf]
      have he : mulD g g = oneD hn := by
        apply ext_mod <;>
          simp [rot_cast (dvd_refl n), refl_mul, oneD, signI, flipI, hf]
      simpa [hi] using And.intro he he

private theorem generators {n : ℕ} (hn : 0 < n) :
    powD hn (genR hn) n = oneD hn ∧
    mulD (genS hn) (genS hn) = oneD hn ∧
    mulD (mulD (genR hn) (genS hn)) (genR hn) = genS hn := by
  have hp (k : ℕ) :
      powD hn (genR hn) k = ⟨⟨k % n, Nat.mod_lt _ hn⟩, false⟩ := by
    induction k with
    | zero =>
      apply dihedral_ext <;> simp [powD, oneD]
    | succ k ih =>
      rw [powD, ih]
      apply ext_mod <;>
        simp [rot_cast (dvd_refl n), refl_mul, signI, flipI, genR,
          ZMod.natCast_mod, Nat.cast_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    apply dihedral_ext <;> simp [oneD]
  · apply ext_mod <;>
      simp [rot_cast (dvd_refl n), refl_mul, signI, flipI, genS, oneD]
  · apply ext_mod <;>
      simp [rot_cast (dvd_refl n), refl_mul, signI, flipI, genR, genS,
        ZMod.natCast_mod]

private theorem project_mul {n : ℕ} (hn : 0 < n) (g h : Dihedral (2 * n)) :
    projD hn (mulD g h) = mulD (projD hn g) (projD hn h) := by
  have hd : n ∣ 2 * n := ⟨2, Nat.mul_comm _ _⟩
  apply ext_mod
  · simp [projD, rot_cast hd, rot_cast (dvd_refl n), signI, flipI, ZMod.natCast_mod]
  · simp [projD, refl_mul]

private theorem twice_half (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  rw [← Nat.cast_add]
  exact (congrArg (fun k : ℕ => (k : ZMod (2 * n))) (two_mul n).symm).trans
    (ZMod.natCast_self (2 * n))

private theorem sign_mul_half {m : ℕ} (n : ℕ) (g : Dihedral m) :
    (signI g : ZMod (2 * n)) * (n : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
  cases hf : g.refl
  · simp [signI, flipI, hf]
  · have he : -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) :=
      (eq_neg_of_add_eq_zero_left (twice_half n)).symm
    simpa [signI, flipI, hf] using he

private theorem central_kernel {n : ℕ} (hn : 0 < n) (a : ZMod 2)
    (g : Dihedral (2 * n)) :
    mulD (inclD hn a) g = mulD g (inclD hn a) ∧ projD hn (inclD hn a) = oneD hn := by
  constructor
  · apply ext_mod
    · rw [rot_cast (dvd_refl (2 * n)), rot_cast (dvd_refl (2 * n))]
      have hs : signI (inclD hn a) = 1 := rfl
      rw [hs]
      simp only [Int.cast_one, one_mul]
      change (↑(a.val * n) : ZMod (2 * n)) + (g.rot.val : ZMod (2 * n)) =
        (g.rot.val : ZMod (2 * n)) + (signI g : ZMod (2 * n)) * ↑(a.val * n)
      simp only [Nat.cast_mul]
      rw [mul_left_comm (signI g : ZMod (2 * n)), sign_mul_half, add_comm]
    · simp [refl_mul, inclD]
  · apply ext_mod
    · simp [projD, inclD, oneD, ZMod.natCast_mod, Nat.cast_mul]
    · rfl

private theorem project_section {n : ℕ} (hn : 0 < n) (g : Dihedral n) :
    projD hn (secD g) = g :=
  dihedral_ext (Nat.mod_eq_of_lt g.rot.isLt) rfl

private theorem section_mul {n : ℕ} (hn : 0 < n) (g h : Dihedral n) :
    mulD (secD g) (secD h) =
      mulD (inclD hn (wClass g h)) (secD (mulD g h)) := by
  apply ext_mod
  · have he := congrArg (fun x : ℤ => (x : ZMod (2 * n))) (rot_formula g h)
    simp only [rotI, carry, wI, Int.cast_natCast, Int.cast_add, Int.cast_sub,
      Int.cast_mul] at he
    rw [← mul_assoc, mul_comm (n : ZMod (2 * n)), sign_mul_half] at he
    have hs : signI (inclD hn (wClass g h)) = 1 := rfl
    have hss : signI (secD g) = signI g := rfl
    rw [rot_cast (dvd_refl (2 * n)), rot_cast (dvd_refl (2 * n)), hs, hss]
    simp only [Int.cast_one, one_mul]
    change (g.rot.val : ZMod (2 * n)) + (signI g : ZMod (2 * n)) * (h.rot.val : ZMod (2 * n)) =
      (↑((wClass g h).val * n) : ZMod (2 * n)) + ((mulD g h).rot.val : ZMod (2 * n))
    simp only [Nat.cast_mul]
    rw [he]
    ring
  · simp [refl_mul, inclD, secD]


private theorem half_integer (a b m : ℤ) (r : Bool) :
    a / 2 + b / 2 - (a + (if r then -b else b) - 2 * m) / 2 =
      -((a % 2) * (b % 2)) + (if r then 1 else 0) * (b % 2) +
        2 * (if r then 1 else 0) * (b / 2) + m := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  cases r <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [Bool.false_eq_true, if_false, if_true, ha, hb, mul_zero, zero_mul, one_mul,
      mul_one, add_zero, neg_zero] <;> omega

private theorem parity_cast {n : ℕ} (g : Dihedral n) :
    ((rotI g % 2 : ℤ) : ZMod 2) = xClass g := by
  have h : rotI g % 2 = rotI g - 2 * (rotI g / 2) := by omega
  rw [h]
  simp [Int.cast_sub, Int.cast_mul, ztwo, rotI, xClass]

private def halfZ {n : ℕ} (g : Dihedral n) : ZMod 2 := ((rotI g / 2 : ℤ) : ZMod 2)

private theorem half_delta {n : ℕ} (hn : 4 ∣ n) (a b : Dihedral n) :
    halfZ a + halfZ b - halfZ (mulD a b) =
      xClass a * xClass b + yClass a * xClass b := by
  obtain ⟨k, hk⟩ := hn
  have hki : (n : ℤ) = 4 * (k : ℤ) := by exact_mod_cast hk
  have hm : (n : ℤ) * carry a b = 2 * (2 * (k : ℤ) * carry a b) := by
    rw [hki]
    ring
  have hs : signI a * rotI b = if a.refl then -rotI b else rotI b := by
    cases h : a.refl <;> simp [signI, flipI, h]
  have he := half_integer (rotI a) (rotI b) (2 * (k : ℤ) * carry a b) a.refl
  rw [← hs, ← hm, ← rot_formula] at he
  change _ = -((rotI a % 2) * (rotI b % 2)) + flipI a * (rotI b % 2) +
    2 * flipI a * (rotI b / 2) + 2 * (k : ℤ) * carry a b at he
  have hc := congrArg (fun x : ℤ => (x : ZMod 2)) he
  simpa [halfZ, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, parity_cast, flip_cast,
    ztwo, ZMod.neg_eq_self_mod_two] using hc

private theorem cup11_cohom {n : ℕ} (hn : 4 ∣ n) (hn2 : 2 ∣ n) :
    Cohom2 (@mulD n) (fun a b => cup11 xClass yClass a b + cup11 xClass xClass a b)
      (fun _ _ => 0) := by
  refine ⟨fun g => halfZ g + xClass g * yClass g, fun a b => ?_⟩
  simp only [cup11, sub_zero, d1, x_add hn2, y_add]
  linear_combination -(half_delta hn a b) + (xClass a * yClass b) * ztwo

private theorem x_generator {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (h2 : 2 ∣ n) :
    IsCocycle1 (@mulD n) xClass ∧ xClass (genR hn) = 1 ∧ xClass (genS hn) = 0 := by
  have hn1 : 1 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [d1, x_add h2]
    ring
  · simp [xClass, genR, Nat.mod_eq_of_lt hn1]
  · simp [xClass, genS]

private theorem y_generator {n : ℕ} (hn : 0 < n) :
    IsCocycle1 (@mulD n) yClass ∧ yClass (genR hn) = 0 ∧ yClass (genS hn) = 1 := by
  refine ⟨?_, rfl, rfl⟩
  intro a b
  rw [d1, y_add]
  ring


private theorem cup_y_nontrivial {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (cup21 wClass yClass) (fun _ _ _ => 0) := by
  rintro ⟨η, hη⟩
  let e := oneD hn
  let a : Dihedral n := ⟨⟨n / 2, by omega⟩, false⟩
  let b := genS hn
  have hadd : n / 2 + n / 2 = n := by omega
  have hsub : n - n / 2 = n / 2 := by omega
  have haa : mulD a a = e := by
    apply dihedral_ext <;> simp [a, e, mulD, oneD, hadd]
  have hab : mulD a b = mulD b a := by
    apply dihedral_ext <;> simp [a, b, genS, mulD, hsub]
  have hl (g : Dihedral n) : mulD e g = g := (identity_inverse hn g).1
  have hr (g : Dihedral n) : mulD g e = g := (identity_inverse hn g).2.1
  have hval : cup21 wClass yClass a a b = 1 := by
    simp [cup21, wClass, yClass, a, b, genS, hadd]
  have hya : yClass a = 0 := rfl
  have hye : yClass e = 0 := rfl
  have hee : wClass e e = 0 := by simp [wClass, e, oneD, hn.not_ge]
  -- Evaluate on the three shuffles of (a,a) and (b).
  -- The last two triples cancel the terms involving the identity.
  have h₁ := hη a a b
  have h₂ := hη a b a
  have h₃ := hη b a a
  have h₄ := hη b e e
  have h₅ := hη e e b
  simp only [sub_zero, hval, d2, haa, hab] at h₁
  simp only [sub_zero, cup21, hya, mul_zero, d2, hab] at h₂
  simp only [sub_zero, cup21, hya, mul_zero, d2, haa] at h₃
  simp only [sub_zero, cup21, hye, mul_zero, d2, hl, hr] at h₄
  simp only [sub_zero, cup21, hee, zero_mul, d2, hl, hr] at h₅
  have he : (1 : ZMod 2) = 0 := by
    linear_combination h₁ - h₂ + h₃ + h₄ + h₅ + (η a b - η b a) * ztwo
  exact one_ne_zero he

private theorem cup_x_nontrivial {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (cup21 wClass xClass) (fun _ _ _ => 0) := by
  rintro ⟨η, hη⟩
  let R (i : ℕ) : Dihedral n := ⟨⟨i % n, Nat.mod_lt _ hn⟩, false⟩
  let r := R 1
  have hn1 : 1 < n := by omega
  have hstep (i : ℕ) : mulD r (R i) = R (i + 1) ∧ mulD (R i) r = R (i + 1) := by
    constructor <;> apply ext_mod <;>
      simp [rot_cast (dvd_refl n), refl_mul, R, r, signI, flipI, Nat.cast_add, add_comm]
  have hr : xClass r = 1 := by simp [xClass, r, R, Nat.mod_eq_of_lt hn1]
  have hw (i : ℕ) (hi : i < n) : wClass r (R i) = if n ≤ i + 1 then 1 else 0 := by
    simp [wClass, r, R, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hi, add_comm]
  let f (i : ℕ) := η (R i) r - η r (R i)
  -- Each triple (r, R i, r) gives a successive difference of f.
  -- These differences vanish up to the final wrap, which has value one.
  have hstep_eval (i : ℕ) (hi : i < n) :
      (if n ≤ i + 1 then (1 : ZMod 2) else 0) = f i - f (i + 1) := by
    have he := hη r (R i) r
    simp only [sub_zero, cup21, hr, mul_one, hw i hi, d2, (hstep i).1, (hstep i).2] at he
    dsimp [f]
    linear_combination he
  have hflat (i : ℕ) (hi : i < n) : f i = f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := hstep_eval i (by omega)
      rw [if_neg (by omega)] at he
      exact (sub_eq_zero.mp he.symm).symm.trans (ih (by omega))
  have hRn : R n = R 0 := by
    apply dihedral_ext <;> simp [R]
  have hfn : f n = f 0 := by dsimp [f]; rw [hRn]
  have hlast := hstep_eval (n - 1) (by omega)
  have hsum : n - 1 + 1 = n := by omega
  rw [hsum, if_pos le_rfl, hflat (n - 1) (by omega), hfn, sub_self] at hlast
  exact one_ne_zero hlast

private theorem sq_nontrivial {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (¬ Cohom3 (@mulD n) (sq1 mulD wClass) (fun _ _ _ => 0)) ∧
    (¬ Cohom3 (@mulD n) (sq1 mulD wClass)
      (fun a b c => cup21 wClass xClass a b c + cup21 wClass yClass a b c)) := by
  rcases @sq_cohom21 n with ⟨ξ, hξ⟩
  constructor
  · rintro ⟨η, hη⟩
    apply cup_y_nontrivial hn h4
    refine ⟨fun a b => η a b - ξ a b, fun a b c => ?_⟩
    have h₁ := hη a b c
    have h₂ := hξ a b c
    simp only [sub_zero, d2] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  · rintro ⟨η, hη⟩
    apply cup_x_nontrivial hn h4
    refine ⟨fun a b => ξ a b - η a b, fun a b c => ?_⟩
    have h₁ := hξ a b c
    have h₂ := hη a b c
    simp only [sub_zero, d2] at h₁ h₂ ⊢
    linear_combination h₁ - h₂

end DihedralProof
end OMA

open OMA.DihedralProof

theorem OMA.root : type_of% @OMA.S_mo_257964.main := by
  intro n hn h4
  have h2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
  refine ⟨assocD, identity_inverse hn, generators hn, project_mul hn, central_kernel hn,
    project_section hn, section_mul hn, x_generator hn h4 h2, y_generator hn,
    ⟨w_cocycle, sq_cocycle⟩, bockstein_even, cup11_cohom h4 h2, sq_cohom21, sq_cohom12,
    sq_nontrivial hn h4⟩


/-- Step H4: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_mo_257964_R1.H4 :=
  by intro n hn h4; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d1, d2, d3, d4⟩ := OMA.root n hn h4; exact ⟨d1, d2, d3, d4⟩
