import OMAStatements.S_mo_356846
import Mathlib

open OMA.S_mo_356846

namespace OMA.P_mo_356846

open scoped BigOperators

variable {L : Type} [LieRing L] [LieAlgebra ℝ L]

theorem decomp (H : LieSubalgebra ℝ L) (f : L →ₗ[ℝ] ℝ)
    (hf : f.ker = H.toSubmodule) (v : L) (hv : f v ≠ 0) (x : L) :
    ∃ h ∈ H, ∃ c : ℝ, x = h + c • v := by
  refine ⟨x - (f x / f v) • v, ?_, f x / f v, by abel⟩
  change _ ∈ H.toSubmodule
  rw [← hf, LinearMap.mem_ker]
  simp [div_mul_cancel₀ _ hv]

theorem compl (H : LieSubalgebra ℝ L) (f : L →ₗ[ℝ] ℝ)
    (hf : f.ker = H.toSubmodule) (v : L) (hv : f v ≠ 0) :
    IsCompl H.toSubmodule (Submodule.span ℝ {v}) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← hf, LinearMap.mem_ker, map_smul, smul_eq_mul] at hx
    have hc : c = 0 := (mul_eq_zero.mp hx).resolve_right hv
    simp [hc]
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    obtain ⟨h, hh, c, rfl⟩ := decomp H f hf v hv x
    exact Submodule.add_mem_sup hh (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

theorem self_ne (I : AdInvariantInnerProduct L) {x : L} (h : I.B x x = 0) : x = 0 := by
  by_contra hn
  have := I.pos_def x hn
  linarith

theorem orth_span (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L)
    (f : L →ₗ[ℝ] ℝ) (hf : f.ker = H.toSubmodule)
    (v : L) (hv : f v ≠ 0) (ho : v ∈ orthComp I H) :
    orthComp I H = Submodule.span ℝ {v} := by
  have hs : Submodule.span ℝ {v} ≤ orthComp I H := (Submodule.span_singleton_le_iff_mem _ _).mpr ho
  apply le_antisymm _ hs
  intro x hx
  obtain ⟨h, hh, c, rfl⟩ := decomp H f hf v hv x
  have hc : c • v ∈ orthComp I H := (orthComp I H).smul_mem c ho
  have hn : h ∈ orthComp I H := by simpa using (orthComp I H).sub_mem hx hc
  have he : h = 0 := self_ne I (hn h hh)
  simpa [he] using (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • v ∈ Submodule.span ℝ {v})

theorem first [Module.Finite ℝ L] (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L)
    (f : L →ₗ[ℝ] ℝ) (hf0 : f ≠ 0) (hf : f.ker = H.toSubmodule) :
    IsCompl H.toSubmodule (orthComp I H) ∧
    (∃ v ∈ orthComp I H, v ≠ 0 ∧ orthComp I H = Submodule.span ℝ {v}) ∧
    (∀ v ∈ orthComp I H, v ∈ LieAlgebra.center ℝ L) ∧
    (∀ x : L, ∀ h ∈ H, ⁅x,h⁆ ∈ H) ∧ (∀ x y : L, ⁅x,y⁆ ∈ H) := by
  have hinj : Function.Injective I.B := by
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply self_ne I
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := L)).symm).mp hinj f
  have hv0 : v ≠ 0 := by
    intro h
    apply hf0
    simpa [h] using hv.symm
  have hvf : f v ≠ 0 := by
    rw [← hv]
    exact ne_of_gt (I.pos_def v hv0)
  have ho : v ∈ orthComp I H := by
    intro x hx
    rw [I.symm, hv]
    exact LinearMap.mem_ker.mp (hf.symm ▸ (show x ∈ H.toSubmodule from hx))
  have hs := orth_span I H f hf v hvf ho
  have hc : ∀ h ∈ H, ⁅h,v⁆ = 0 := by
    intro h hh
    have hm : ⁅h,v⁆ ∈ orthComp I H := by
      intro x hx
      have he := I.ad_inv h x v
      rw [ho _ (H.lie_mem hh hx), zero_add] at he
      exact he
    rw [hs, Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    have he := I.ad_inv h v v
    rw [← hc, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] at he
    have hp := I.pos_def v hv0
    have hz : c = 0 := by nlinarith
    rw [← hc, hz, zero_smul]
  have hz : ∀ x : L, ⁅x,v⁆ = 0 := by
    intro x
    obtain ⟨h, hh, c, rfl⟩ := decomp H f hf v hvf x
    simp [add_lie, smul_lie, hc h hh]
  have hz' : ∀ x : L, ⁅v,x⁆ = 0 := by
    intro x
    rw [← lie_skew, hz, neg_zero]
  have hb : ∀ x y : L, ⁅x,y⁆ ∈ H := by
    intro x y
    obtain ⟨h, hh, c, rfl⟩ := decomp H f hf v hvf x
    obtain ⟨k, hk, d, rfl⟩ := decomp H f hf v hvf y
    simpa [add_lie, lie_add, smul_lie, lie_smul, hz, hz'] using H.lie_mem hh hk
  refine ⟨hs.symm ▸ compl H f hf v hvf, ⟨v, ho, hv0, hs⟩, ?_, fun x h _ => hb x h, hb⟩
  intro x hx
  rw [hs, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  exact (LieModule.mem_maxTrivSubmodule ℝ L L _).mpr (fun y => by simp [lie_smul, hz])

theorem change_product (I : AdInvariantInnerProduct L) (H : LieSubalgebra ℝ L)
    (f : L →ₗ[ℝ] ℝ) (hf : f.ker = H.toSubmodule) (w : L)
    (hw : f w ≠ 0) (hz : ∀ x : L, ⁅x,w⁆ = 0)
    (hb : ∀ x y : L, f ⁅x,y⁆ = 0) :
    ∃ I' : AdInvariantInnerProduct L, orthComp I' H = Submodule.span ℝ {w} := by
  let P : L →ₗ[ℝ] L := LinearMap.id - ((f w)⁻¹ • f).smulRight w
  have hP : ∀ x, P x = x - ((f w)⁻¹ * f x) • w := fun x => rfl
  have hPw : P w = 0 := by simp [hP, hw]
  have hPb : ∀ x y : L, P ⁅x,y⁆ = ⁅x,y⁆ := by simp [hP, hb]
  let B := I.B.compl₁₂ P P + (LinearMap.mul ℝ ℝ).compl₁₂ f f
  have hB : ∀ x y, B x y = I.B (P x) (P y) + f x * f y := fun x y => rfl
  have hpos : ∀ x : L, x ≠ 0 → 0 < B x x := by
    intro x hx
    rw [hB]
    by_cases hfx : f x = 0
    · simpa [hfx, hP] using I.pos_def x hx
    · have hh : 0 ≤ I.B (P x) (P x) := by
        by_cases hp : P x = 0
        · simp [hp]
        · exact (I.pos_def _ hp).le
      exact add_pos_of_nonneg_of_pos hh (mul_self_pos.mpr hfx)
  have had : ∀ x y z : L, B ⁅x,y⁆ z + B y ⁅x,z⁆ = 0 := by
    intro x y z
    simp only [hB, hb, hPb, zero_mul, mul_zero, add_zero]
    have hz' : ∀ a : L, ⁅w,a⁆ = 0 := fun a => by rw [← lie_skew, hz, neg_zero]
    have e₁ := I.ad_inv x y z
    have e₂ := I.ad_inv x y w
    have e₃ := I.ad_inv x w z
    simp only [hz, map_zero, add_zero] at e₂
    simp only [hz, map_zero, LinearMap.zero_apply, zero_add] at e₃
    simp [hP, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, e₂, e₃, e₁]
  let J : AdInvariantInnerProduct L := ⟨B, fun x y => by rw [hB, hB, I.symm, mul_comm (f x)], hpos, had⟩
  refine ⟨J, orth_span J H f hf w hw ?_⟩
  intro x hx
  have hfx : f x = 0 := LinearMap.mem_ker.mp (hf.symm ▸ (show x ∈ H.toSubmodule from hx))
  change B x w = 0
  simp [hB, hPw, hfx]

theorem gcd_coord {m : ℕ} (a : Fin m → ℤ) (i : Fin m) : (vecGcd a : ℤ) ∣ a i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (ih _ j)

theorem gcd_sum {m : ℕ} (a u : Fin m → ℤ) :
    (vecGcd a : ℤ) ∣ ∑ i, a i * u i :=
  Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (gcd_coord a i) _

theorem bezout {m : ℕ} (a : Fin m → ℤ) :
    ∃ w : Fin m → ℤ, ∑ i, a i * w i = (vecGcd a : ℤ) := by
  induction m with
  | zero => exact ⟨0, by simp [vecGcd]⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih (fun i => a i.succ)
    let b : ℤ := vecGcd (fun i => a i.succ)
    refine ⟨Fin.cons (Int.gcdA (a 0) b) (fun i => u i * Int.gcdB (a 0) b), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hu]
    exact (Int.gcd_eq_gcd_ab (a 0) b).symm

theorem primitive {m : ℕ} (a : Fin m → ℤ) (ha : a ≠ 0) :
    0 < vecGcd a ∧ ∃ w : Fin m → ℤ, (∑ i, a i * w i = (vecGcd a : ℤ)) ∧ vecGcd w = 1 := by
  have hp : 0 < vecGcd a := by
    apply Nat.pos_of_ne_zero
    intro h
    apply ha
    funext i
    have hd := gcd_coord a i
    simpa [h] using hd
  obtain ⟨w, hw⟩ := bezout a
  have hd : ∀ i, ∃ k : ℤ, w i = (vecGcd w : ℤ) * k := gcd_coord w
  choose u hu using hd
  obtain ⟨k, hk⟩ := gcd_sum a u
  have he : (vecGcd a : ℤ) = (vecGcd w : ℤ) * ((vecGcd a : ℤ) * k) := by
    rw [← hk, ← hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu]
    ring
  have hn : (vecGcd a : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : (vecGcd w : ℤ) * k = 1 := by
    apply mul_right_cancel₀ hn
    nlinarith only [he]
  have ed : (vecGcd w : ℤ) ∣ 1 := ⟨k, e.symm⟩
  exact ⟨hp, w, hw, Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ed)⟩

theorem product_exists (S : Type) [LieRing S] [LieAlgebra ℝ S]
    (IS : AdInvariantInnerProduct S) (m : ℕ) (a : Fin m → ℤ) (ha : a ≠ 0) :
    ∃ (w : Fin m → ℤ) (I : AdInvariantInnerProduct (CompactLieProduct S m)),
      vecGcd w = 1 ∧ (∑ i, a i * w i = (vecGcd a : ℤ)) ∧
      orthComp I (centralHyperplane S a) =
        Submodule.span ℝ {CompactLieProduct.mk (0 : S) (fun i => (w i : ℝ))} := by
  obtain ⟨hp, w, hw, hwg⟩ := primitive a ha
  let p : CompactLieProduct S m →ₗ[ℝ] S := ⟨⟨CompactLieProduct.semisimple, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let q (i : Fin m) : CompactLieProduct S m →ₗ[ℝ] ℝ :=
    ⟨⟨fun x => x.central i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let B := IS.B.compl₁₂ p p + ∑ i, (LinearMap.mul ℝ ℝ).compl₁₂ (q i) (q i)
  have hB : ∀ x y, B x y = IS.B x.semisimple y.semisimple + ∑ i, x.central i * y.central i := by
    intro x y
    simp [B, p, q, LinearMap.sum_apply, LinearMap.mul_apply']
  let I : AdInvariantInnerProduct (CompactLieProduct S m) := {
    B := B
    symm := fun x y => by simp [hB, IS.symm x.semisimple, mul_comm]
    pos_def := by
      intro x hx
      rw [hB]
      have h₁ : 0 ≤ IS.B x.semisimple x.semisimple := by
        by_cases h : x.semisimple = 0
        · simp [h]
        · exact (IS.pos_def _ h).le
      have h₂ : 0 ≤ ∑ i, x.central i * x.central i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      by_contra! hn
      have hs : x.semisimple = 0 := by
        by_contra h
        have := IS.pos_def _ h
        linarith
      have hc : x.central = 0 := by
        funext i
        have hz : ∑ i, x.central i * x.central i = 0 := by linarith
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x.central i))).mp hz i (Finset.mem_univ i)
        simpa using this
      apply hx
      cases x
      subst_vars
      rfl
    ad_inv := by
      intro x y z
      simp only [hB]
      change (IS.B ⁅x.semisimple, y.semisimple⁆ z.semisimple + ∑ i : Fin m, 0 * z.central i) + (IS.B y.semisimple ⁅x.semisimple, z.semisimple⁆ + ∑ i : Fin m, y.central i * 0) = 0
      simpa using IS.ad_inv x.semisimple y.semisimple z.semisimple }
  let f : CompactLieProduct S m →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • q i
  have hf : ∀ x, f x = ∑ i, (a i : ℝ) * x.central i := by
    intro x
    simp [f, q, LinearMap.sum_apply]
  let v : CompactLieProduct S m := ⟨0, fun i => (w i : ℝ)⟩
  have hv : f v ≠ 0 := by
    rw [hf]
    change (∑ i, (a i : ℝ) * (w i : ℝ)) ≠ 0
    have e : (∑ i, (a i : ℝ) * (w i : ℝ)) = (vecGcd a : ℝ) := by exact_mod_cast hw
    rw [e]
    exact_mod_cast hp.ne'
  obtain ⟨J, hJ⟩ := change_product I (centralHyperplane S a) f
    (by ext x; change f x = 0 ↔ _; rw [hf]; rfl) v hv
    (fun x => by change CompactLieProduct.mk ⁅x.semisimple, (0 : S)⁆ 0 = _; simp; rfl)
    (fun x y => by rw [hf]; change ∑ i : Fin m, (a i : ℝ) * 0 = 0; simp)
  exact ⟨w, J, hwg, hw, hJ⟩

end OMA.P_mo_356846

open OMA.P_mo_356846

theorem OMA.solution : type_of% @OMA.S_mo_356846.main := by
  refine ⟨?_, ?_, ?_, product_exists⟩
  · intro L _ _ _ I H ⟨f, hf0, hf⟩
    exact first I H f hf0 hf
  · intro L _ _ _ I H ⟨f, hf0, hf⟩ w hz hw
    have hfw : f w ≠ 0 := by
      intro he
      apply hw
      change w ∈ H.toSubmodule
      rw [← hf]
      exact LinearMap.mem_ker.mpr he
    refine ⟨compl H f hf w hfw, change_product I H f hf w hfw
      ((LieModule.mem_maxTrivSubmodule ℝ L L _).mp hz) ?_⟩
    intro x y
    apply LinearMap.mem_ker.mp
    rw [hf]
    exact (first I H f hf0 hf).2.2.2.2 x y
  · intro m a ha
    obtain ⟨hp, hw⟩ := primitive a ha
    refine ⟨hp, gcd_sum a, hw, ?_⟩
    intro _ w hw t ht
    have he : ∑ i, (a i : ℝ) * (w i : ℝ) = 1 := by exact_mod_cast hw
    convert ht using 1
    simp_rw [mul_left_comm _ t, ← Finset.mul_sum, he, mul_one]
