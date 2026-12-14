import OMAStatements.S_mo_431908
import Mathlib

open OMA.S_mo_431908
open scoped BigOperators

namespace OMA.P_mo_431908

lemma sum_eq {K : Type} [AddCommMonoid K] {m : Nat} (v : Fin m → K) :
    finSumK v = ∑ j, v j := by
  induction m with
  | zero => simp [finSumK]
  | succ m ih => rw [finSumK, Fin.sum_univ_succ, ih] <;> rfl

lemma app {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) (v : Fin m → K) :
    linApply f v = Matrix.toLin' f v := by
  funext i
  change finSumK (fun j => f i j * v j) = ∑ j, f i j * v j
  exact sum_eq _

lemma appmat {K : Type} [Field K] {m n : Nat} (f : (Fin m → K) →ₗ[K] (Fin n → K)) (v : Fin m → K) :
    linApply (LinearMap.toMatrix' f) v = f v := by
  exact (app (LinearMap.toMatrix' f) v).trans (congrArg (fun l : (Fin m → K) →ₗ[K] (Fin n → K) => l v) (Matrix.toLin'_toMatrix' f))

lemma comp_eq {K : Type} [Field K] {a b c : Nat} (g : LinMap K b c) (f : LinMap K a b) :
    linComp g f = (@HMul.hMul (Matrix (Fin c) (Fin b) K) (Matrix (Fin b) (Fin a) K) (Matrix (Fin c) (Fin a) K) inferInstance g f) := by
  funext i k
  change finSumK (fun j => g i j * f j k) = ∑ j, g i j * f j k
  exact sum_eq _

lemma rank_factor {K : Type} [Field K] {m n : Nat} (f : LinMap K m n) :
    HasRank f (Module.finrank K (LinearMap.range (Matrix.toLin' f))) := by
  let A := Matrix.toLin' f
  let E := (Module.finBasis K (LinearMap.range A)).equivFun
  let P := E.toLinearMap.comp A.rangeRestrict
  let I := A.range.subtype.comp E.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' P, LinearMap.toMatrix' I, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨u, hu⟩ := (E.surjective.comp A.surjective_rangeRestrict) w
    exact ⟨u, (appmat P u).trans hu⟩
  · intro u v h
    apply (Submodule.subtype_injective A.range).comp E.symm.injective
    exact (appmat I u).symm.trans (h.trans (appmat I v))
  · have hcomp := comp_eq (LinearMap.toMatrix' I) (LinearMap.toMatrix' P)
    rw [hcomp]
    apply (Matrix.toLin' : Matrix (Fin n) (Fin m) K ≃ₗ[K] ((Fin m → K) →ₗ[K] (Fin n → K))).injective
    rw [Matrix.toLin'_mul (LinearMap.toMatrix' I) (LinearMap.toMatrix' P), Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    ext v j
    simp [P, I, E, A]

lemma exact_range {K : Type} [Field K] {a b c : Nat} (f : LinMap K a b) (g : LinMap K b c)
    (h : ExactAt f g) : LinearMap.range (Matrix.toLin' f) = LinearMap.ker (Matrix.toLin' g) := by
  ext v
  simpa only [LinearMap.mem_range, LinearMap.mem_ker, app, Pi.zero_def] using (h v).symm

lemma les_result {K : Type} [Field K] (les : DivisorCohomologyLES K) :
    les.h0O ≤ les.h0L ∧
      (∃ k : Nat, k ≤ les.h1O ∧
        HasRank les.alpha (les.h1O - k) ∧
        les.h0LD = (les.h0L - les.h0O) + k ∧
        (k = 0 ↔ IsSurjective les.res) ∧
        (k = 0 ↔ IsInjective les.alpha)) ∧
      (les.h1L < les.h1O → les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
      (les.h1O = 0 → les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res) := by
  let I := Matrix.toLin' les.iota
  let R := Matrix.toLin' les.res
  let D := Matrix.toLin' les.delta
  let A := Matrix.toLin' les.alpha
  let k := Module.finrank K A.ker
  have hi : Function.Injective I := by
    intro u v h
    exact les.iota_inj u v ((app _ _).trans (h.trans (app _ _).symm))
  have hI := LinearMap.finrank_range_of_inj hi
  have hR := R.finrank_range_add_finrank_ker
  have hD := D.finrank_range_add_finrank_ker
  have hA := A.finrank_range_add_finrank_ker
  have heR : I.range = R.ker := exact_range _ _ les.exact_h0L
  have heD : R.range = D.ker := exact_range _ _ les.exact_h0LD
  have heA : D.range = A.ker := exact_range _ _ les.exact_h1O
  rw [heR] at hI
  rw [← heD, heA] at hD
  simp only [Module.finrank_fin_fun] at hI hR hD hA
  change Module.finrank K A.range + k = les.h1O at hA
  change k + Module.finrank K R.range = les.h0LD at hD
  have hb := Submodule.finrank_le A.range
  rw [Module.finrank_fin_fun] at hb
  have hk : k = 0 ↔ IsSurjective les.res := by
    have hs : IsSurjective les.res ↔ Function.Surjective R := by
      unfold IsSurjective Function.Surjective
      simp only [app, R]
    rw [hs]
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq, Module.finrank_fin_fun]
    omega
  have ha : k = 0 ↔ IsInjective les.alpha := by
    have hs : IsInjective les.alpha ↔ Function.Injective A := by
      unfold IsInjective Function.Injective
      simp only [app, A]
    rw [hs]
    change Module.finrank K A.ker = 0 ↔ Function.Injective A
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  have hr : HasRank les.alpha (les.h1O - k) := by
    rw [show les.h1O - k = Module.finrank K A.range by omega]
    exact rank_factor _
  exact ⟨by omega, ⟨k, by omega, hr, by omega, hk, ha⟩,
    fun h => ⟨by omega, fun hs => by have := hk.mpr hs; omega⟩,
    fun h => ⟨by omega, hk.mp (by omega)⟩⟩

lemma enriques (m : Nat) :
    ∃ les : DivisorCohomologyLES F2,
      les.h0O = 1 ∧ les.h0L = m + 1 ∧ les.h1O = 1 ∧ les.h1L = 0 ∧
      les.h0LD = m + 1 ∧ les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res := by
  let I : (Fin 1 → F2) →ₗ[F2] (Fin (m+1) → F2) :=
    LinearMap.pi fun i => if i = 0 then LinearMap.proj 0 else 0
  let R : (Fin (m+1) → F2) →ₗ[F2] (Fin (m+1) → F2) :=
    LinearMap.pi fun i => if i = 0 then 0 else LinearMap.proj i
  let D : (Fin (m+1) → F2) →ₗ[F2] (Fin 1 → F2) :=
    LinearMap.pi fun _ => LinearMap.proj 0
  let A : (Fin 1 → F2) →ₗ[F2] (Fin 0 → F2) := 0
  have hi : ∀ u v, I u = I v → u = v := by
    intro u v h
    funext j
    have h0 := congrFun h 0
    simpa [I, Fin.eq_zero j] using h0
  have hI : ∀ v i, I v i = if i = 0 then v 0 else 0 := by
    intro v i; by_cases h : i = 0 <;> simp [I, h]
  have hR : ∀ v i, R v i = if i = 0 then 0 else v i := by
    intro v i; by_cases h : i = 0 <;> simp [R, h]
  let les : DivisorCohomologyLES F2 := {
    h0O := 1, h0L := m+1, h0LD := m+1, h1O := 1, h1L := 0
    iota := LinearMap.toMatrix' I, res := LinearMap.toMatrix' R
    delta := LinearMap.toMatrix' D, alpha := LinearMap.toMatrix' A
    iota_inj := by intro u v h; exact hi u v ((appmat I u).symm.trans (h.trans (appmat I v)))
    exact_h0L := by
      intro v
      simp only [appmat]
      constructor
      · intro hv
        refine ⟨fun _ => v 0, ?_⟩
        funext i
        have hh := congrFun hv i
        rw [hR] at hh
        rw [hI]
        split_ifs with h
        · simp [h]
        · simpa [h] using hh.symm
      · rintro ⟨u, rfl⟩
        funext i
        by_cases h : i = 0 <;> simp [hR, hI, h]
    exact_h0LD := by
      intro v
      simp only [appmat]
      constructor
      · intro hv
        refine ⟨v, ?_⟩
        funext i
        have hh := congrFun hv 0
        rw [hR]
        split_ifs with h
        · simpa [D, h] using hh.symm
        · rfl
      · rintro ⟨u, rfl⟩
        funext i
        simp [D, hR]
    exact_h1O := by
      intro v
      simp only [appmat]
      constructor
      · intro _
        exact ⟨fun _ => v 0, by funext i; simp [D, Fin.eq_zero i]⟩
      · intro _
        funext i
        exact Fin.elim0 i }
  exact ⟨les, rfl, rfl, rfl, rfl, rfl, (les_result les).2.2.1 (by change 0 < 1; omega)⟩

lemma binom_eq (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k <;> simp [binom, Nat.choose_succ_succ, ih]

lemma step (n e t : Nat) (hn : 1 ≤ n) (he : 1 ≤ e) (ht : e ≤ t) :
    hypHilbPoly n e t + (t+n).choose (n-1) ≤ hypHilbPoly n e (t+1) := by
  simp only [hypHilbPoly, binom_eq]
  have h₁ := Nat.choose_succ_succ (t+n+1) n
  have h₂ := Nat.choose_succ_succ (t+n+1-e) n
  have h₃ := Nat.choose_succ_succ (t+n) (n-1)
  have h₄ := Nat.choose_le_choose n (show t+n+1-e ≤ t+n by omega)
  have h₅ := Nat.choose_le_choose (n+1) (show t+n+1-e ≤ t+n+1 by omega)
  rw [show t+1+n+1=t+n+1+1 by omega, show t+n+1+1-e=t+n+1-e+1 by omega]
  simp only [Nat.succ_eq_add_one] at h₁ h₂ h₃
  rw [show n-1+1=n by omega] at h₃
  omega

lemma monoH (n e x y : Nat) (hn : 1 ≤ n) (he : 1 ≤ e) (hx : e ≤ x) (hxy : x ≤ y) :
    hypHilbPoly n e x ≤ hypHilbPoly n e y := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y h ih => have := step n e y hn he (by omega); omega

lemma gap (n e a b t : Nat) (hn : 1 ≤ n) (he : 1 ≤ e) (hab : a < b) (ht : e+b ≤ t) :
    hypDivHilbPoly n e a t + (t-b+n).choose (n-1) ≤ hypDivHilbPoly n e b t := by
  have h := step n e (t-b) hn he (by omega)
  have h' := monoH n e (t-b+1) (t-a) hn he (by omega) (by omega)
  have h'' := monoH n e (t-a) t hn he (by omega) (by omega)
  unfold hypDivHilbPoly
  omega

lemma huge (n C b T : Nat) (hn : 2 ≤ n) :
    ∃ t ≥ T, C * (t+1)^(n-2) < (t-b+n).choose (n-1) := by
  let d := n-2
  let s := T+b+(d+1).factorial*C*2^d+1
  refine ⟨2*s, by dsimp [s]; omega, ?_⟩
  have h₁ : s+1 ≤ 2*s-b+n+1-(n-1) := by dsimp [s]; omega
  have h₂ := Nat.pow_sub_le_descFactorial (2*s-b+n) (n-1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h₂
  have h₃ : n-1 = d+1 := by dsimp [d]; omega
  rw [h₃] at h₂ h₁
  have h₄ := (Nat.pow_le_pow_left h₁ (d+1)).trans h₂
  have h₅ : (d+1).factorial*C*2^d < s+1 := by dsimp [s]; omega
  have h₆ : 0 < (s+1)^d := by positivity
  have h₇ := Nat.mul_lt_mul_of_pos_right h₅ h₆
  have h₈ : (2*s+1)^d ≤ (2*(s+1))^d := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at h₈
  have h₉ := Nat.mul_le_mul_left ((d+1).factorial*C) h₈
  rw [pow_succ'] at h₄
  rw [h₃]
  change C * (2*s+1)^d < (2*s-b+n).choose (d+1)
  by_contra! hh
  have h₁₀ := Nat.mul_le_mul_left ((d+1).factorial) hh
  rw [← Nat.mul_assoc] at h₁₀
  rw [← Nat.mul_assoc] at h₉
  omega

end OMA.P_mo_431908

open OMA.P_mo_431908

theorem OMA.solution : type_of% @OMA.S_mo_431908.main := by
  refine ⟨fun K _ _ les => les_result les, ⟨rfl, fun m _ => enriques m⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a b
      refine ⟨-(a*(a+1)/2) + a*b-b, ?_⟩
      have h : a*(a+1) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one a with h0 | h0 <;>
          rw [Int.mul_emod, Int.add_emod, h0] <;> norm_num
      have h' := Int.emod_add_mul_ediv (a*(a+1)) 2
      rw [h, zero_add] at h' 
      unfold f1Inter
      nlinarith
    · intro a b hab h
      rcases hab with ⟨ha,hb⟩
      have h0 := h 0
      have h1 := h 1
      simp [f1HilbPoly, f1Inter] at h0 h1
      have hab : a+b=2 := by linarith
      have hau : a ≤ 2 := by omega
      have hs : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases hs with rfl | rfl | rfl
      · exact ⟨rfl, by omega⟩
      · have : b = 1 := by omega
        subst b
        norm_num at h0
      · have : b = 0 := by omega
        subst b
        norm_num at h0
    · intro t
      norm_num [f1HilbPoly, f1Inter]
      ring
  · intro K _ _ les f g h
    have hz : les.h1O = 0 := by
      by_contra hz
      let v : Fin les.h1O → K := fun _ => 1
      obtain ⟨u, hu⟩ := (h v).mp (funext fun j => Fin.elim0 j)
      let i : Fin les.h1O := ⟨0, by omega⟩
      have hv := congrFun hu i
      change (0 : K) = 1 at hv
      exact zero_ne_one hv
    exact ⟨hz, (les_result les).2.2.2 hz⟩
  · constructor
    · intro n e a b hn he ha hb h
      obtain ⟨T,hT⟩ := h
      let t := T+e+a+b
      have ht := hT t (by dsimp [t]; omega)
      rcases lt_trichotomy a b with hlt | heq | hgt
      · have hh := gap n e a b t hn he hlt (by dsimp [t]; omega)
        have hp := Nat.choose_pos (show n-1 ≤ t-b+n by omega)
        omega
      · exact heq
      · have hh := gap n e b a t hn he hgt (by dsimp [t]; omega)
        have hp := Nat.choose_pos (show n-1 ≤ t-a+n by omega)
        omega
    · intro n e m b p hn he hm hb h₁ h₂
      obtain ⟨C,T1,hT1⟩ := h₁
      obtain ⟨T0,hT0⟩ := h₂
      have heq : b = m := by
        rcases lt_trichotomy b m with hlt | heq | hgt
        · obtain ⟨t,ht,hbig⟩ := huge n C m (T0+T1+e+m+b) hn
          have hgap := gap n e b m t (by omega) he hlt (by omega)
          have hlow := hT0 t (by omega)
          have hu := hT1 t (by omega)
          omega
        · exact heq
        · let t := T0+T1+e+m+b
          have hgap := gap n e m b t (by omega) he hgt (by dsimp [t]; omega)
          have hp := Nat.choose_pos (show n-1 ≤ t-b+n by omega)
          have hh := hT0 t (by dsimp [t]; omega)
          omega
      refine ⟨heq, T0, fun t ht => ?_⟩
      have hh := hT0 t ht
      rw [heq] at hh
      omega
