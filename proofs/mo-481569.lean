import OMAStatements.S_mo_481569
import Mathlib

open OMA.S_mo_481569
open scoped BigOperators
open Matrix

namespace OMA.P_mo_481569

lemma support (k p : ℕ) (hp : 2 ≤ p) (R : Type) [CommRing R]
    (f : SiegelQExp R) (hf : SupportedOnHalfInt f) :
    SupportedOnHalfInt (siegelHeckeP k p f) := by
  rintro ⟨a,b,c⟩ hn
  let q : ℤ := p
  have hq : 0 < q := by dsimp [q]; omega
  change ¬ (0 ≤ a ∧ 0 ≤ c ∧ b*b ≤ 4*a*c) at hn
  have hs : f (q*a,q*b,q*c) = 0 := by
    apply hf
    rintro ⟨ha,hc,hd⟩
    change 0 ≤ q*a at ha
    change 0 ≤ q*c at hc
    change (q*b)*(q*b) ≤ 4*(q*a)*(q*c) at hd
    apply hn
    refine ⟨nonneg_of_mul_nonneg_right ha hq, nonneg_of_mul_nonneg_right hc hq, ?_⟩
    by_contra! h
    have := mul_pos (mul_pos hq hq) (sub_pos.mpr h)
    nlinarith
  have hi : (if q ∣ c then f (q*a,b,c/q) else 0) = 0 := by
    split
    next h =>
      apply hf
      rintro ⟨ha,hc,hd⟩
      change 0 ≤ q*a at ha
      change 0 ≤ c/q at hc
      change b*b ≤ 4*(q*a)*(c/q) at hd
      have he := Int.ediv_mul_cancel h
      apply hn
      refine ⟨nonneg_of_mul_nonneg_right ha hq, ?_, ?_⟩
      · rw [← he]; positivity
      · calc b*b ≤ 4*(q*a)*(c/q) := hd
             _ = 4*a*((c/q)*q) := by ring
             _ = 4*a*c := by rw [he]
    next => rfl
  have hj (j : Fin p) :
      (if q ∣ a+b*(j.val:ℤ)+c*(j.val:ℤ)*(j.val:ℤ) then
        f ((a+b*(j.val:ℤ)+c*(j.val:ℤ)*(j.val:ℤ))/q,
          b+2*c*(j.val:ℤ),q*c) else 0) = 0 := by
    let z : ℤ := j.val
    change (if q ∣ a+b*z+c*z*z then f ((a+b*z+c*z*z)/q,b+2*c*z,q*c) else 0) = 0
    split
    next h =>
      apply hf
      rintro ⟨ha,hc,hd⟩
      change 0 ≤ (a+b*z+c*z*z)/q at ha
      change 0 ≤ q*c at hc
      change (b+2*c*z)*(b+2*c*z) ≤ 4*((a+b*z+c*z*z)/q)*(q*c) at hd
      have he := Int.ediv_mul_cancel h
      have hc' := nonneg_of_mul_nonneg_right hc hq
      have hd' : b*b ≤ 4*a*c := by
        calc b*b = (b+2*c*z)*(b+2*c*z)-4*(b*z+c*z*z)*c := by ring
             _ ≤ 4*((a+b*z+c*z*z)/q)*(q*c)-4*(b*z+c*z*z)*c := by omega
             _ = 4*a*c := by
               calc _ = 4*(((a+b*z+c*z*z)/q)*q)*c-4*(b*z+c*z*z)*c := by ring
                    _ = _ := by rw [he]; ring
      apply hn
      refine ⟨?_,hc',hd'⟩
      rcases hc'.eq_or_lt with hzero | hpos
      · have hb : b = 0 := by
          rw [← hzero, mul_zero] at hd'
          exact mul_self_eq_zero.mp (le_antisymm hd' (mul_self_nonneg _))
        have hx : 0 ≤ ((a+b*z+c*z*z)/q)*q := by positivity
        rw [he, hb, ← hzero] at hx
        simpa using hx
      · by_contra! hn
        have := mul_neg_of_neg_of_pos hn hpos
        nlinarith [sq_nonneg b]
    next => rfl
  have hd : (if q ∣ a ∧ q ∣ b ∧ q ∣ c then f (a/q,b/q,c/q) else 0) = 0 := by
    split
    next h =>
      apply hf
      rintro ⟨ha,hc,hdisc⟩
      change 0 ≤ a/q at ha
      change 0 ≤ c/q at hc
      change (b/q)*(b/q) ≤ 4*(a/q)*(c/q) at hdisc
      have ea := Int.ediv_mul_cancel h.1
      have eb := Int.ediv_mul_cancel h.2.1
      have ec := Int.ediv_mul_cancel h.2.2
      apply hn
      refine ⟨?_,?_,?_⟩
      · rw [← ea]; positivity
      · rw [← ec]; positivity
      · calc b*b = ((b/q)*q)*((b/q)*q) := by rw [eb]
             _ = q*q*((b/q)*(b/q)) := by ring
             _ ≤ q*q*(4*(a/q)*(c/q)) := mul_le_mul_of_nonneg_left hdisc (by positivity)
             _ = 4*((a/q)*q)*((c/q)*q) := by ring
             _ = 4*a*c := by rw [ea,ec]
    next => rfl
  dsimp [q] at hs hi hj hd
  simp only [siegelHeckeP, hs, hi, hj, hd, Finset.sum_const_zero, add_zero, mul_zero]

lemma commutes (k p : ℕ) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (f : SiegelQExp R) :
    siegelHeckeP k p (mapQExp φ f) = mapQExp φ (siegelHeckeP k p f) := by
  funext t
  simp only [siegelHeckeP, mapQExp, map_add, map_mul, map_pow, map_natCast, map_sum, apply_ite, map_zero]
  split <;> rename_i h <;> simp only [h, if_true, if_false]

lemma hecke_linear (k p : ℕ) : IsCLinearOp (siegelHeckeP (R := ℂ) k p) := by
  constructor
  · intro f g
    funext t
    simp only [siegelHeckeP, Pi.add_apply]
    have h (P : Prop) [Decidable P] (x y : ℂ) :
        (if P then x+y else 0) = (if P then x else 0)+(if P then y else 0) := by
      split <;> simp_all
    simp only [h, Finset.sum_add_distrib]
    ring
  · intro a f
    funext t
    simp only [siegelHeckeP, Pi.smul_apply, smul_eq_mul]
    have h (P : Prop) [Decidable P] (x : ℂ) :
        (if P then a*x else 0) = a*(if P then x else 0) := by
      split <;> simp_all
    simp only [h, ← Finset.mul_sum]
    ring

lemma mix (k : ℕ) (f : SiegelQExp ℂ) :
    siegelHeckeP k 2 f (1,0,1) = f (2,0,2) + (2:ℂ)^(k-2)*f (1,2,2) := by
  norm_num [siegelHeckeP, Fin.sum_univ_two]

def combL {d : ℕ} (B : Fin d → SiegelQExp ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] SiegelQExp ℂ where
  toFun := linCombC B
  map_add' x y := by
    funext t
    simp [linCombC, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp [linCombC, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma comb_inj {d : ℕ} (B : Fin d → SiegelQExp ℂ)
    (h : ∀ c, linCombC B c = 0 → ∀ i, c i = 0) :
    Function.Injective (combL B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc
  funext i
  exact h c hc i

lemma eigen {R : Type} [CommRing R] [Nontrivial R] {d : ℕ}
    (φ : R →+* ℂ) (B : Fin d → SiegelQExp ℂ)
    (h : ∀ c, linCombC B c = 0 → ∀ i, c i = 0)
    (T : SiegelQExp ℂ → SiegelQExp ℂ) (hl : IsCLinearOp T)
    (A : Matrix (Fin d) (Fin d) R)
    (hA : ∀ i, T (B i) = linCombC B (fun j => φ (A j i)))
    (c : Fin d → ℂ) (hc : linCombC B c ≠ 0) (lam : ℂ)
    (he : T (linCombC B c) = lam • linCombC B c) :
    A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
      Polynomial.eval₂ φ lam A.charpoly = 0 := by
  let L : SiegelQExp ℂ →ₗ[ℂ] SiegelQExp ℂ :=
    ⟨⟨T, hl.1⟩, hl.2⟩
  have hcomb (x : Fin d → ℂ) : linCombC B x = ∑ i, x i • B i := by
    funext t
    simp [linCombC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hT : T (linCombC B c) = combL B ((A.map φ) *ᵥ c) := by
    rw [hcomb]
    change L (∑ i, c i • B i) = _
    rw [map_sum]
    funext t
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ i, c i * T (B i) t) = _
    simp only [hA, linCombC, combL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    ring
  have hv : (A.map φ) *ᵥ c = lam • c := by
    apply comb_inj B h
    rw [← hT, he, map_smul]
    rfl
  have hz : (Matrix.scalar (Fin d) lam - A.map φ) *ᵥ c = 0 := by
    rw [Matrix.sub_mulVec, hv]
    ext i
    simp [Matrix.scalar, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply]
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! hh
    apply hc
    funext t
    simp [linCombC, hh]
  obtain ⟨i,hi⟩ := hn
  refine ⟨A.charpoly_monic, by simp, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi)

lemma rational_comb {d : ℕ} (b : Fin d → SiegelQExp ℚ) (c : Fin d → ℂ)
    (g : SiegelQExp ℚ)
    (hg : mapQExp (Rat.castHom ℂ) g = linCombC (fun i => mapQExp (Rat.castHom ℂ) (b i)) c) :
    ∃ a : Fin d → ℚ, mapQExp (Rat.castHom ℂ) g =
      linCombC (fun i => mapQExp (Rat.castHom ℂ) (b i)) (fun i => (a i : ℂ)) := by
  obtain ⟨r, _, hr⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule ℚ ℂ) →ₗ[ℚ] ℚ) (show (1:ℂ) ∉ (⊥ : Submodule ℚ ℂ) by simp) 1
  have hrmul (q : ℚ) (x : ℂ) : r ((q:ℂ)*x) = q * r x := by
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have hrcast (q : ℚ) : r (q:ℂ) = q := by
    simpa [hr] using hrmul q 1
  refine ⟨fun i => r (c i), ?_⟩
  funext t
  have ht := congrFun hg t
  change (g t:ℂ) = ∑ i, c i * (b i t:ℂ) at ht
  have hrt := congrArg r ht
  simp only [map_sum, hrcast, mul_comm (c _) _, hrmul] at hrt
  change (g t:ℂ) = ∑ i, (r (c i):ℂ) * (b i t:ℂ)
  exact_mod_cast (show g t = ∑ i, r (c i) * b i t by simpa [mul_comm] using hrt)

lemma ratPart (d : ℕ) (b : Fin d → SiegelQExp ℚ) (V : SiegelQExp ℂ → Prop)
    (hb : HasRatBasis d b V) (T : SiegelQExp ℂ → SiegelQExp ℂ)
    (hl : IsCLinearOp T) (hv : ∀ f, V f → V (T f))
    (hr : ∀ f, V f → HasRatCoeffs f → HasRatCoeffs (T f)) :
    ∃ A : Matrix (Fin d) (Fin d) ℚ,
      (∀ i, T (mapQExp (Rat.castHom ℂ) (b i)) =
        linCombC (fun j => mapQExp (Rat.castHom ℂ) (b j)) (fun j => (A j i : ℂ))) ∧
      (∀ F lam, V F → F ≠ 0 → T F = lam • F →
        A.charpoly.Monic ∧ A.charpoly.natDegree = d ∧
        Polynomial.eval₂ (Rat.castHom ℂ) lam A.charpoly = 0) := by
  classical
  let B := fun i => mapQExp (Rat.castHom ℂ) (b i)
  have hbV (i : Fin d) : V (B i) := by
    apply (hb.1 _).2
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext t
    simp [linCombC, B, ite_mul]
  have hcol (i : Fin d) : ∃ a : Fin d → ℚ, T (B i) =
      linCombC B (fun j => (a j : ℂ)) := by
    obtain ⟨g,hg⟩ := hr _ (hbV i) ⟨b i,rfl⟩
    obtain ⟨c,hc⟩ := (hb.1 _).1 (hv _ (hbV i))
    rw [hg] at hc
    simpa [B, hg] using rational_comb b c g hc
  choose a ha using hcol
  let A : Matrix (Fin d) (Fin d) ℚ := fun j i => a i j
  refine ⟨A,ha,?_⟩
  intro F lam hF hn he
  obtain ⟨c,rfl⟩ := (hb.1 F).1 hF
  exact eigen (Rat.castHom ℂ) B hb.2 T hl A ha c hn lam he

end OMA.P_mo_481569

open OMA.P_mo_481569

theorem OMA.solution : type_of% @OMA.S_mo_481569.main := by
  refine ⟨fun k p hp => ⟨support k p hp, commutes k p, hecke_linear k p⟩, mix, ?_, ?_, ?_⟩
  · intro d b V hb
    refine ⟨ratPart d b V hb, ?_⟩
    intro k p hp hv F lam hF hn he
    have hr (f : SiegelQExp ℂ) (_ : V f) (hf : HasRatCoeffs f) :
        HasRatCoeffs (siegelHeckeP k p f) := by
      obtain ⟨g,rfl⟩ := hf
      exact ⟨siegelHeckeP k p g, commutes k p ℚ ℂ (Rat.castHom ℂ) g⟩
    obtain ⟨A,_,hA⟩ := ratPart d b V hb _ (hecke_linear k p) hv hr
    exact ⟨A.charpoly,hA F lam hF hn he⟩
  · intro d b V hb T hl hcol F lam hF hn he
    choose a ha using hcol
    let A : Matrix (Fin d) (Fin d) ℤ := fun j i => a i j
    obtain ⟨c,rfl⟩ := (hb.1 F).1 hF
    exact ⟨A.charpoly, eigen (Int.castRingHom ℂ) _ hb.2 T hl A ha c hn lam he⟩
  · intro d b V H Ts F lams hb hF hn hl hv hr hs he n
    obtain ⟨A,_,hA⟩ := ratPart d b V hb (Ts n) (hl n) (hv n) (hr n)
    refine ⟨?_, A.charpoly, hA F (lams n) hF hn (he n)⟩
    have h1 := H.map_smul_left (lams n) F F hF hF
    have h2 := H.conj_symm F (Ts n F) hF (hv n F hF)
    have h3 := H.conj_symm F F hF hF
    have h4 := hs n F F hF hF
    rw [he n, h1] at h2 h4
    rw [← h4, map_mul, ← h3] at h2
    exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (H.pos_def F hF hn) h2.symm)
