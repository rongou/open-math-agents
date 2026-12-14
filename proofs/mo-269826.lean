import OMAStatements.S_mo_269826
import Mathlib

namespace OMA.W2675

universe u

open OMA.S_mo_269826

theorem algClosed (k : Type u) [Field k] (h : OMA.S_mo_269826.IsAlgClosed k) :
    _root_.IsAlgClosed k := by
  apply IsAlgClosed.of_exists_root
  intro p hm hirr
  have hn : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hirr)
  obtain ⟨x, hx⟩ := h p.natDegree hn (fun i => p.coeff i.1) (by
    change p.coeff p.natDegree ≠ 0
    rw [Polynomial.coeff_natDegree, hm.leadingCoeff]; exact one_ne_zero)
  refine ⟨x, ?_⟩
  rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]
  exact hx

open Classical in
noncomputable def divUnits (k : Type u) [Field k] [_root_.IsAlgClosed k] :
    DivisibleBy (Additive kˣ) ℤ where
  div x n :=
    if h : n = 0 then 0
    else
      let r := Classical.choose (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : kˣ) : k)
        (Int.natAbs_pos.mpr h))
      if hr : r = 0 then 0
      else if 0 ≤ n then Additive.ofMul (Units.mk0 r hr)
      else -Additive.ofMul (Units.mk0 r hr)
  div_zero x := by simp
  div_cancel {n} x hn := by
    have hpos_nat : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    have hnat : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    set r := Classical.choose (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : kˣ) : k) hpos_nat)
    have hr_pow : r ^ n.natAbs = ((Additive.toMul x : kˣ) : k) :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : kˣ) : k) hpos_nat)
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow hnat] at hr_pow
      exact Units.ne_zero (Additive.toMul x) hr_pow.symm
    change n • (if h : n = 0 then (0 : Additive kˣ) else
      let r' := Classical.choose (IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : kˣ) : k)
        (Int.natAbs_pos.mpr h))
      if hr : r' = 0 then 0
      else if 0 ≤ n then Additive.ofMul (Units.mk0 r' hr)
      else -Additive.ofMul (Units.mk0 r' hr)) = x
    rw [dif_neg hn]
    change n • (if hr : r = 0 then (0 : Additive kˣ)
      else if 0 ≤ n then Additive.ofMul (Units.mk0 r hr)
      else -Additive.ofMul (Units.mk0 r hr)) = x
    rw [dif_neg hr0]
    by_cases hpos : 0 ≤ n
    · rw [if_pos hpos]
      apply Additive.toMul.injective
      apply Units.ext
      have hcast : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
      rw [hcast, natCast_zsmul]
      simpa using hr_pow
    · rw [if_neg hpos]
      apply Additive.toMul.injective
      apply Units.ext
      have hneg : n = -(n.natAbs : ℤ) := by omega
      rw [hneg, neg_zsmul, zsmul_neg, neg_neg, natCast_zsmul]
      simpa using hr_pow

open Classical in
theorem exists_t (k : Type u) [Field k] [_root_.IsAlgClosed k] (r l : ℕ)
    (alpha : Fin l → (Fin r → ℤ))
    (hα : ∀ c : Fin l → ℤ,
      (∀ s : Fin r, (Finset.univ.sum fun i => c i * alpha i s) = 0) → ∀ i, c i = 0)
    (d : Fin l → kˣ) : ∃ t : Fin r → kˣ, ∀ i, evalChar (alpha i) t = d i := by
  have hli : LinearIndependent ℤ alpha := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply hα
    intro s
    have := congrFun hg s
    simpa [Finset.sum_apply] using this
  let _ : DivisibleBy (Additive kˣ) ℤ := divUnits k
  let X := Fin r → ℤ
  let S : Submodule ℤ X := Submodule.span ℤ (Set.range alpha)
  let b : Module.Basis (Fin l) ℤ S := Module.Basis.span hli
  let f : S →ₗ[ℤ] Additive kˣ := b.constr ℤ (fun i => Additive.ofMul (d i))
  obtain ⟨g, hg'⟩ := Module.Baer.extension_property (Module.Baer.of_divisible (Additive kˣ))
    S.subtype S.injective_subtype f
  have hg : ∀ x : S, g x = f x := fun x => LinearMap.congr_fun hg' x
  refine ⟨fun s => Additive.toMul (g (fun j => if s = j then 1 else 0)), fun i => ?_⟩
  have h1 : g (alpha i) = f ⟨alpha i, Submodule.subset_span ⟨i, rfl⟩⟩ :=
    hg ⟨alpha i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h2 : f ⟨alpha i, Submodule.subset_span ⟨i, rfl⟩⟩ = Additive.ofMul (d i) := by
    have hb : b i = ⟨alpha i, Submodule.subset_span ⟨i, rfl⟩⟩ := Module.Basis.span_apply hli i
    rw [← hb]
    simp [f]
  have h3 : g (alpha i) = ∑ s, alpha i s • g (fun j => if s = j then 1 else 0) :=
    LinearMap.pi_apply_eq_sum_univ g (alpha i)
  have h4 : Additive.toMul (g (alpha i)) = d i := by rw [h1, h2]; rfl
  rw [← h4, h3]
  simp [evalChar, toMul_sum, toMul_zsmul]

section
variable {k : Type u} [Field k] {G G' : Type u} [Group G] [Group G'] {r r' l : ℕ}
  {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l} {φ : G →* G'}

theorem xPos_zero (D : ReductiveGroupData k G r l) (i : Fin l) : D.xPos i 0 = 1 := by
  have := D.xPos_add i 0 0
  rw [add_zero] at this
  exact (mul_eq_left.mp this.symm)

theorem xNeg_zero (D : ReductiveGroupData k G r l) (i : Fin l) : D.xNeg i 0 = 1 := by
  have := D.xNeg_add i 0 0
  rw [add_zero] at this
  exact (mul_eq_left.mp this.symm)

theorem pos_lin [_root_.IsAlgClosed k] (hI : CentralIsogeny D D' φ) (i : Fin l) :
    ∃ c : k, c ≠ 0 ∧ ∀ u, φ (D.xPos i u) = D'.xPos i (c * u) := by
  choose a ha using hI.maps_xPos i
  have key : ∀ (x : kˣ) (u : k), a (x.val * u) = x.val * a u := by
    intro x u
    obtain ⟨t, ht⟩ := exists_t k r l D.alpha D.alpha_linIndep (fun _ => x)
    have h1 := congrArg φ (D.torus_conj_xPos i t u)
    rw [map_mul, map_mul, map_inv, hI.map_torus, ha, ha, D'.torus_conj_xPos, hI.root_compat,
      ht i] at h1
    exact (D'.xPos_inj i _ _ h1).symm
  have h0 : a 0 = 0 := by
    apply D'.xPos_inj i
    rw [← ha, xPos_zero, xPos_zero, map_one]
  have hlin : ∀ u, a u = a 1 * u := by
    intro u
    by_cases hu : u = 0
    · rw [hu, h0, mul_zero]
    · have := key (Units.mk0 u hu) 1
      simp only [Units.val_mk0, mul_one] at this
      rw [this, mul_comm]
  refine ⟨a 1, ?_, fun u => by rw [ha, hlin]⟩
  intro h
  have : (1 : k) = 0 := by
    apply hI.inj_xPos i
    rw [ha, ha, h, h0]
  exact one_ne_zero this

theorem neg_lin [_root_.IsAlgClosed k] (hI : CentralIsogeny D D' φ) (i : Fin l) :
    ∃ c : k, c ≠ 0 ∧ ∀ u, φ (D.xNeg i u) = D'.xNeg i (c * u) := by
  choose a ha using hI.maps_xNeg i
  have key : ∀ (x : kˣ) (u : k), a (x.val * u) = x.val * a u := by
    intro x u
    obtain ⟨t, ht⟩ := exists_t k r l D.alpha D.alpha_linIndep (fun _ => x⁻¹)
    have h1 := congrArg φ (D.torus_conj_xNeg i t u)
    rw [map_mul, map_mul, map_inv, hI.map_torus, ha, ha, D'.torus_conj_xNeg, hI.root_compat,
      ht i, inv_inv] at h1
    exact (D'.xNeg_inj i _ _ h1).symm
  have h0 : a 0 = 0 := by
    apply D'.xNeg_inj i
    rw [← ha, xNeg_zero, xNeg_zero, map_one]
  have hlin : ∀ u, a u = a 1 * u := by
    intro u
    by_cases hu : u = 0
    · rw [hu, h0, mul_zero]
    · have := key (Units.mk0 u hu) 1
      simp only [Units.val_mk0, mul_one] at this
      rw [this, mul_comm]
  refine ⟨a 1, ?_, fun u => by rw [ha, hlin]⟩
  intro h
  have : (1 : k) = 0 := by
    apply hI.inj_xNeg i
    rw [ha, ha, h, h0]
  exact one_ne_zero this

open Classical in
theorem gauss_rel [_root_.IsAlgClosed k] (hI : CentralIsogeny D D' φ) (i : Fin l) (c e : k)
    (hc0 : c ≠ 0) (he0 : e ≠ 0)
    (hc : ∀ u, φ (D.xPos i u) = D'.xPos i (c * u))
    (he : ∀ u, φ (D.xNeg i u) = D'.xNeg i (e * u)) : c * e = 1 := by
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({0, -1, -(c * e)⁻¹} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  obtain ⟨hv0, hv1, hv2⟩ := hv
  have hce : c * e ≠ 0 := mul_ne_zero hc0 he0
  have h : (1 : k) + 1 * v ≠ 0 := by
    intro h; apply hv1; linear_combination h
  have h' : (1 : k) + (c * 1) * (e * v) ≠ 0 := by
    intro h; apply hv2
    field_simp
    linear_combination h
  have h1 := congrArg φ (D.sl2_gauss i 1 v h)
  simp only [map_mul, hc, he, hI.map_torus] at h1
  have h2 := D'.sl2_gauss i (c * 1) (e * v) h'
  simp only at h2
  have h3 := D'.bigCell_pos_inj _ _ _ _ _ _ _ (h1.symm.trans h2)
  simp only [one_mul, mul_one] at h3
  have h4 := inv_injective (mul_left_cancel₀ hc0 h3)
  have : v * (c * e - 1) = 0 := by linear_combination (-1 : k) * h4
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hv0
  · linear_combination h

theorem part2 [_root_.IsAlgClosed k] {φ' : G →* G'} (hI : CentralIsogeny D D' φ)
    (hI' : CentralIsogeny D D' φ') (ht : ∀ t, φ (D.torus t) = φ' (D.torus t))
    (hp : ∀ i u, φ (D.xPos i u) = φ' (D.xPos i u)) :
    (∀ i v, φ (D.xNeg i v) = φ' (D.xNeg i v)) ∧ (∀ g : G, φ' g = φ g) := by
  have hn : ∀ i v, φ (D.xNeg i v) = φ' (D.xNeg i v) := by
    intro i v
    obtain ⟨c, hc0, hc⟩ := pos_lin hI i
    obtain ⟨e, he0, he⟩ := neg_lin hI i
    obtain ⟨e', he0', he'⟩ := neg_lin hI' i
    have r1 := gauss_rel hI i c e hc0 he0 hc he
    have r2 := gauss_rel hI' i c e' hc0 he0' (fun u => by rw [← hp, hc]) he'
    have : e = e' := by
      apply mul_left_cancel₀ hc0; rw [r1, r2]
    rw [he, he', this]
  refine ⟨hn, fun g => ?_⟩
  have hg := D.generated g
  induction hg with
  | of hs =>
    rcases hs with ⟨t, rfl⟩ | ⟨i, u, rfl⟩ | ⟨i, u, rfl⟩
    · exact (ht t).symm
    · exact (hp i u).symm
    · exact (hn i u).symm
  | one => rw [map_one, map_one]
  | mul _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | inv _ ih => rw [map_inv, map_inv, ih]

theorem torus_comm (D : ReductiveGroupData k G r l) (t s : Fin r → kˣ) :
    D.torus t * D.torus s = D.torus s * D.torus t := by
  rw [← D.torus_mul, ← D.torus_mul]
  congr 1
  funext j
  exact mul_comm _ _

end

theorem aux.{v} :
    ∀ (k : Type v) [Field k], OMA.S_mo_269826.IsAlgClosed k →
    ∀ (G G' : Type v) [Group G] [Group G'] (r r' l : ℕ)
      (D : ReductiveGroupData k G r l) (D' : ReductiveGroupData k G' r' l)
      (φ φ' : G →* G'),
      CentralIsogeny D D' φ →
      CentralIsogeny D D' φ' →
      (∀ t, φ (D.torus t) = φ' (D.torus t)) →
      (∃ t : Fin r → kˣ, ∀ g : G, φ' g = φ (D.torus t * g * (D.torus t)⁻¹)) ∧
      ((∀ i u, φ (D.xPos i u) = φ' (D.xPos i u)) →
        (∀ i v, φ (D.xNeg i v) = φ' (D.xNeg i v)) ∧ (∀ g : G, φ' g = φ g)) := by
  intro k _ hk G G' _ _ r r' l D D' φ φ' hI hI' ht
  have : _root_.IsAlgClosed k := algClosed k hk
  refine ⟨?_, fun hp => part2 hI hI' ht hp⟩
  choose c hc0 hc using pos_lin hI
  choose c' hc0' hc' using pos_lin hI'
  obtain ⟨t, htt⟩ := exists_t k r l D.alpha D.alpha_linIndep
    (fun i => Units.mk0 (c' i) (hc0' i) / Units.mk0 (c i) (hc0 i))
  refine ⟨t, ?_⟩
  let ψ : G →* G' := φ.comp (MulAut.conj (D.torus t)).toMonoidHom
  have hψ : ∀ g, ψ g = φ (D.torus t * g * (D.torus t)⁻¹) := fun g => rfl
  have hψt : ∀ s, ψ (D.torus s) = φ (D.torus s) := by
    intro s
    rw [hψ, torus_comm D t s, mul_assoc, mul_inv_cancel, mul_one]
  have hψp : ∀ i u, ψ (D.xPos i u) = φ (D.xPos i ((evalChar (D.alpha i) t).val * u)) := by
    intro i u; rw [hψ, D.torus_conj_xPos]
  have hψn : ∀ i u, ψ (D.xNeg i u) = φ (D.xNeg i (((evalChar (D.alpha i) t)⁻¹).val * u)) := by
    intro i u; rw [hψ, D.torus_conj_xNeg]
  have hJ : CentralIsogeny D D' ψ :=
    { torusMap := hI.torusMap
      map_torus := fun s => by rw [hψt, hI.map_torus]
      root_compat := hI.root_compat
      maps_xPos := fun i u => by rw [hψp]; exact hI.maps_xPos i _
      maps_xNeg := fun i u => by rw [hψn]; exact hI.maps_xNeg i _
      inj_xPos := fun i u₁ u₂ h => by
        rw [hψp, hψp] at h
        exact mul_left_cancel₀ (Units.ne_zero _) (hI.inj_xPos i _ _ h)
      inj_xNeg := fun i u₁ u₂ h => by
        rw [hψn, hψn] at h
        exact mul_left_cancel₀ (Units.ne_zero _) (hI.inj_xNeg i _ _ h) }
  have := part2 hJ hI' (fun s => by rw [hψt, ht]) (fun i u => by
    rw [hψp, hc, hc', htt i]
    congr 1
    simp only [Units.val_div_eq_div_val, Units.val_mk0]
    field_simp [hc0 i])
  intro g
  rw [this.2 g, hψ]

end OMA.W2675

theorem OMA.solution : type_of% @OMA.S_mo_269826.main := OMA.W2675.aux
