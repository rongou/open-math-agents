import OMAReductions.R_mo_130089_R2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Trace.Basic

/-! # Prime-index orders at unramified primes

Credit: @bigdegenenergy

We prove `OMA.R_mo_130089_R2.H1`: at an unramified prime `p` (`¬ (p : ℤ) ∣ discr K`),
a degree-`n` number field `K` has at most `n.choose 2` unital subrings of additive index `p`
in its ring of integers `𝓞 K`.

Proof overview:
1. Base-changing `𝓞 K` to `A := ZMod p ⊗[ℤ] 𝓞 K` gives an `n`-dimensional `ZMod p`-algebra.
   Since every index-`p` subring `S ⊆ 𝓞 K` contains `p • 𝓞 K` (and hence the kernel of the
   surjective map `x ↦ 1 ⊗ₜ x`), `S ↦ S.map φ` embeds index-`p` subrings of `𝓞 K` injectively
   into codimension-1 `ZMod p`-subalgebras of `A`.
2. Using `LinearMap.trace_baseChange` on an integral basis `b` of `𝓞 K`, the trace matrix of
   `b.baseChange (ZMod p)` has determinant `(NumberField.discr K : ZMod p) ≠ 0`. Since nilpotent
   endomorphisms have nilpotent (hence zero) trace in `ZMod p`, `A` is reduced (`IsReduced A`).
3. As a finite-dimensional reduced commutative `ZMod p`-algebra, `A` is Artinian, so
   `IsArtinianRing.equivPi` yields `A ≃ₐ[ZMod p] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal`,
   a finite product of finite field extensions `F_i / ZMod p` with `∑ finrank F_i = n`.
4. Any codimension-1 `ZMod p`-subalgebra `B` of `∀ i, F i` decomposes via CRT along the distinct
   kernels `ker (π_i)` of its coordinate projections. Comparing `ZMod p`-dimensions shows that
   either two degree-1 factors share the same kernel (giving `B = diagSubalg {i₀, i₁}`), or a
   single degree-2 factor has image `ZMod p` (giving `B = diagSubalg {i₀}`). Thus the count is
   bounded by `m₁.choose 2 + m₂ ≤ (m₁ + 2 * m₂).choose 2 ≤ n.choose 2`.
-/

namespace OMA.P_mo_130089_R2_H1

open scoped TensorProduct
open NumberField OMA.S_mo_130089

private theorem choose_two_add_le_choose_two (m₁ m₂ n : ℕ) (h : m₁ + 2 * m₂ ≤ n) :
    m₁.choose 2 + m₂ ≤ n.choose 2 := by
  have h1 : m₁.choose 2 + m₂ ≤ (m₁ + 2 * m₂).choose 2 := by
    rcases m₂ with _ | m₂
    · simp
    · have h2 : 2 * (m₁.choose 2 + (m₂ + 1)) ≤ 2 * (m₁ + 2 * (m₂ + 1)).choose 2 := by
        rw [mul_add, Nat.choose_two_right, Nat.choose_two_right]
        have heven1 : 2 ∣ m₁ * (m₁ - 1) := Nat.even_mul_pred_self m₁ |>.two_dvd
        have heven2 : 2 ∣ (m₁ + 2 * (m₂ + 1)) * (m₁ + 2 * (m₂ + 1) - 1) :=
          Nat.even_mul_pred_self _ |>.two_dvd
        rw [Nat.mul_div_cancel' heven1, Nat.mul_div_cancel' heven2]
        have hsub : m₁ + 2 * (m₂ + 1) - 1 = m₁ + 2 * m₂ + 1 := by omega
        rw [hsub]
        have hpred : m₁ * (m₁ - 1) ≤ m₁ * m₁ := Nat.mul_le_mul_left m₁ (Nat.sub_le m₁ 1)
        nlinarith
      omega
  exact h1.trans (Nat.choose_le_choose 2 h)

/-- The subalgebra of `∀ i, F i` consisting of tuples that take a common scalar value from
`ZMod p` on all coordinates in `s`. -/
private def diagSubalg {p : ℕ} [Fact p.Prime] {ι : Type*} (F : ι → Type*)
    [∀ i, Field (F i)] [∀ i, Algebra (ZMod p) (F i)] (s : Finset ι) :
    Subalgebra (ZMod p) (∀ i, F i) where
  carrier := {f | ∃ c : ZMod p, ∀ i ∈ s, f i = algebraMap (ZMod p) (F i) c}
  mul_mem' := by
    rintro f g ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ * c₂, fun i hi => by simp [h₁ i hi, h₂ i hi]⟩
  one_mem' := ⟨1, fun i _ => by simp⟩
  add_mem' := by
    rintro f g ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, fun i hi => by simp [h₁ i hi, h₂ i hi]⟩
  zero_mem' := ⟨0, fun i _ => by simp⟩
  algebraMap_mem' := fun r => ⟨r, fun _ _ => rfl⟩

private lemma diagSubalg_pair_ne_top {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Algebra (ZMod p) (F i)]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    diagSubalg (p := p) F {i₀, i₁} ≠ ⊤ := by
  intro htop
  have hmem : Pi.single i₀ (1 : F i₀) ∈ diagSubalg (p := p) F {i₀, i₁} := by
    rw [htop]; trivial
  rcases hmem with ⟨c, hc⟩
  have h0 : (1 : F i₀) = algebraMap (ZMod p) (F i₀) c := by
    simpa using hc i₀ (Finset.mem_insert_self i₀ {i₁})
  have h1 : (0 : F i₁) = algebraMap (ZMod p) (F i₁) c := by
    simpa [Pi.single_eq_of_ne hne.symm] using
      hc i₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))
  have hc0 : c = 0 := (algebraMap (ZMod p) (F i₁)).injective (by simpa using h1.symm)
  rw [hc0, map_zero] at h0
  exact one_ne_zero h0

private lemma diagSubalg_singleton_ne_top {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Algebra (ZMod p) (F i)]
    [∀ i, Module.Finite (ZMod p) (F i)]
    {i₀ : ι} (h2 : Module.finrank (ZMod p) (F i₀) = 2) :
    diagSubalg (p := p) F {i₀} ≠ ⊤ := by
  intro htop
  have hsurj : Function.Surjective (Algebra.linearMap (ZMod p) (F i₀)) := by
    intro y
    have hmem : Pi.single i₀ y ∈ diagSubalg (p := p) F {i₀} := by
      rw [htop]; trivial
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, by simpa using (hc i₀ (Finset.mem_singleton_self i₀)).symm⟩
  have hlin : LinearMap.range (Algebra.linearMap (ZMod p) (F i₀)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hle := LinearMap.finrank_range_le (Algebra.linearMap (ZMod p) (F i₀))
  rw [hlin, finrank_top, h2, Module.finrank_self] at hle
  omega

private lemma algebraMap_surjective_of_finrank_eq_one {p : ℕ} [Fact p.Prime]
    (E : Type*) [Ring E] [Nontrivial E] [Algebra (ZMod p) E] [Module.Finite (ZMod p) E]
    (h1 : Module.finrank (ZMod p) E = 1) :
    Function.Surjective (algebraMap (ZMod p) E) := by
  let f : ZMod p →ₗ[ZMod p] E := Algebra.linearMap (ZMod p) E
  have hinj : Function.Injective f := (algebraMap (ZMod p) E).injective
  have hrange : LinearMap.range f = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
  exact LinearMap.range_eq_top.mp hrange

private theorem card_codim_one_subalgebras_pi {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] (F : ι → Type*)
    [∀ i, Field (F i)] [∀ i, Algebra (ZMod p) (F i)] [∀ i, Module.Finite (ZMod p) (F i)] :
    {B : Subalgebra (ZMod p) (∀ i, F i) |
      Module.finrank (ZMod p) B + 1 = ∑ i, Module.finrank (ZMod p) (F i)}.encard ≤
      ((∑ i, Module.finrank (ZMod p) (F i)).choose 2 : ℕ∞) := by
  classical
  have hp : p.Prime := Fact.out
  let A := ∀ i, F i
  have hfinA : Module.finrank (ZMod p) A = ∑ i, Module.finrank (ZMod p) (F i) :=
    Module.finrank_pi_fintype (ZMod p)
  let I₁ : Finset ι := Finset.univ.filter (fun i => Module.finrank (ZMod p) (F i) = 1)
  let I₂ : Finset ι := Finset.univ.filter (fun i => Module.finrank (ZMod p) (F i) = 2)
  let U : Finset (Finset ι) := I₁.powersetCard 2 ∪ I₂.image (fun i => {i})
  have hsub :
      {B : Subalgebra (ZMod p) A |
        Module.finrank (ZMod p) B + 1 = ∑ i, Module.finrank (ZMod p) (F i)} ⊆
      diagSubalg (p := p) F '' (U : Set (Finset ι)) := by
    intro B hB
    simp only [Set.mem_ofPred_eq] at hB
    let π : ∀ i, B →ₐ[ZMod p] F i := fun i => (Pi.evalAlgHom (ZMod p) F i).comp B.val
    let P : ι → Ideal B := fun i => RingHom.ker (π i).rangeRestrict
    have hrange_fin : ∀ i, Finite (π i).range := fun i =>
      Module.finite_of_finite (ZMod p)
    have hrange_field : ∀ i, IsField (π i).range := fun i =>
      Finite.isField_of_domain (π i).range
    have hquot_equiv : ∀ i, (B ⧸ P i) ≃ₐ[ZMod p] (π i).range := fun i =>
      Ideal.quotientKerAlgEquivOfSurjective (f := (π i).rangeRestrict) (fun y => by
        rcases y.2 with ⟨b, hb⟩
        exact ⟨b, Subtype.ext hb⟩)
    have hP_max : ∀ i, (P i).IsMaximal := fun i => by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (hquot_equiv i).toRingEquiv.toMulEquiv.isField (hrange_field i)
    have hfin_quot : ∀ i, Module.finrank (ZMod p) (B ⧸ P i) =
        Module.finrank (ZMod p) (π i).range := fun i =>
      (hquot_equiv i).toLinearEquiv.finrank_eq
    have hdiv_fin : ∀ i, Module.finrank (ZMod p) (π i).range ∣ Module.finrank (ZMod p) (F i) := by
      intro i
      let : Field (π i).range := (hrange_field i).toField
      refine ⟨Module.finrank (π i).range (F i), ?_⟩
      exact (Module.finrank_mul_finrank (ZMod p) (π i).range (F i)).symm
    have hle_fin : ∀ i, Module.finrank (ZMod p) (B ⧸ P i) ≤ Module.finrank (ZMod p) (F i) := by
      intro i
      rw [hfin_quot i]
      exact Nat.le_of_dvd Module.finrank_pos (hdiv_fin i)
    let S : Finset (Ideal B) := Finset.univ.image P
    have hS_max : ∀ q ∈ S, q.IsMaximal := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact hP_max i
    have hinf_bot : (⨅ q : S, q.1) = ⊥ := by
      rw [eq_bot_iff]
      intro b hb
      rw [Ideal.mem_iInf] at hb
      ext i
      have hmem : b ∈ P i := hb ⟨P i, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      exact congrArg Subtype.val hmem
    have hcoprime : Pairwise (Function.onFun IsCoprime (fun q : S => q.1)) := by
      intro q₁ q₂ hne
      have hne' : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
      exact Ideal.isCoprime_iff_sup_eq.mpr
        ((hS_max q₁.1 q₁.2).coprime_of_ne (hS_max q₂.1 q₂.2) hne')
    have hcrt : B ≃+* ∀ q : S, B ⧸ q.1 :=
      (RingEquiv.quotientBot B).symm.trans <|
        (Ideal.quotEquivOfEq hinf_bot.symm).trans <|
          Ideal.quotientInfRingEquivPiQuotient (fun q : S => q.1) hcoprime
    have hfinB_eq : Module.finrank (ZMod p) B =
        ∑ q ∈ S, Module.finrank (ZMod p) (B ⧸ q) := by
      have hcard_eq : Nat.card B = Nat.card (∀ q : S, B ⧸ q.1) :=
        Nat.card_congr hcrt.toEquiv
      have : Finite B := Module.finite_of_finite (ZMod p)
      have : ∀ q : S, Finite (B ⧸ q.1) := fun q =>
        Finite.of_surjective _ Ideal.Quotient.mk_surjective
      rw [← FiniteField.pow_finrank_eq_natCard p B] at hcard_eq
      rw [Nat.card_pi] at hcard_eq
      have hprod : (∏ q : S, Nat.card (B ⧸ q.1)) =
          p ^ (∑ q : S, Module.finrank (ZMod p) (B ⧸ q.1)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun q _ => ?_
        exact (FiniteField.pow_finrank_eq_natCard p (B ⧸ q.1)).symm
      rw [hprod] at hcard_eq
      have hfin_sub := Nat.pow_right_injective hp.one_lt hcard_eq
      rwa [Finset.sum_coe_sort S (fun q => Module.finrank (ZMod p) (B ⧸ q))] at hfin_sub
    let fib : Ideal B → Finset ι := fun q => Finset.univ.filter (fun i => P i = q)
    have hsum_fib : (∑ i : ι, Module.finrank (ZMod p) (F i)) =
        ∑ q ∈ S, ∑ i ∈ fib q, Module.finrank (ZMod p) (F i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i _ => Finset.mem_image_of_mem P (Finset.mem_univ i)) _
    have hfib_le : ∀ q ∈ S,
        Module.finrank (ZMod p) (B ⧸ q) ≤ ∑ i ∈ fib q, Module.finrank (ZMod p) (F i) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      have hi : i ∈ fib (P i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      exact (hle_fin i).trans
        (Finset.single_le_sum (f := fun j => Module.finrank (ZMod p) (F j))
          (fun _ _ => Nat.zero_le _) hi)
    have hsum_eq : (∑ q ∈ S, Module.finrank (ZMod p) (B ⧸ q)) + 1 =
        ∑ q ∈ S, ∑ i ∈ fib q, Module.finrank (ZMod p) (F i) := by
      rw [← hfinB_eq, ← hsum_fib, hB]
    have hex_q0 : ∃ q₀ ∈ S,
        Module.finrank (ZMod p) (B ⧸ q₀) + 1 = ∑ i ∈ fib q₀, Module.finrank (ZMod p) (F i) := by
      by_contra hall
      push Not at hall
      have hlt : ∃ q₀ ∈ S,
          Module.finrank (ZMod p) (B ⧸ q₀) < ∑ i ∈ fib q₀, Module.finrank (ZMod p) (F i) := by
        by_contra hno
        push Not at hno
        have heq : (∑ q ∈ S, Module.finrank (ZMod p) (B ⧸ q)) =
            ∑ q ∈ S, ∑ i ∈ fib q, Module.finrank (ZMod p) (F i) :=
          Finset.sum_congr rfl fun q hq => le_antisymm (hfib_le q hq) (hno q hq)
        omega
      rcases hlt with ⟨q₀, hq₀, hlt₀⟩
      have hge2 : Module.finrank (ZMod p) (B ⧸ q₀) + 2 ≤
          ∑ i ∈ fib q₀, Module.finrank (ZMod p) (F i) := by
        have hne := hall q₀ hq₀
        omega
      have hrest : (∑ q ∈ S.erase q₀, Module.finrank (ZMod p) (B ⧸ q)) ≤
          ∑ q ∈ S.erase q₀, ∑ i ∈ fib q, Module.finrank (ZMod p) (F i) :=
        Finset.sum_le_sum fun q hq => hfib_le q (Finset.mem_of_mem_erase hq)
      have hsplit1 := (Finset.add_sum_erase S (fun q => Module.finrank (ZMod p) (B ⧸ q)) hq₀).symm
      have hsplit2 := (Finset.add_sum_erase S
        (fun q => ∑ i ∈ fib q, Module.finrank (ZMod p) (F i)) hq₀).symm
      omega
    rcases hex_q0 with ⟨q₀, hq₀, hq₀_eq⟩
    have hfib_nonempty : (fib q₀).Nonempty := by
      rcases Finset.mem_image.mp hq₀ with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    rcases hfib_nonempty with ⟨i₀, hi₀⟩
    have hPi₀ : P i₀ = q₀ := (Finset.mem_filter.mp hi₀).2
    have hB_eq_of_le : ∀ C : Subalgebra (ZMod p) A, B ≤ C → C ≠ ⊤ → B = C := by
      intro C hBC hCtop
      have hClt : Module.finrank (ZMod p) C < Module.finrank (ZMod p) A := by
        have hsub_top : C.toSubmodule ≠ ⊤ := by
          intro h
          apply hCtop
          ext x
          have : x ∈ C.toSubmodule := by rw [h]; trivial
          exact ⟨fun _ => trivial, fun _ => this⟩
        exact Submodule.finrank_lt hsub_top
      have hB_le_C : B.toSubmodule ≤ C.toSubmodule := hBC
      have hfin_eq : Module.finrank (ZMod p) B.toSubmodule =
          Module.finrank (ZMod p) C.toSubmodule := by
        have hle := Submodule.finrank_mono hB_le_C
        change Module.finrank (ZMod p) B ≤ Module.finrank (ZMod p) C at hle
        change Module.finrank (ZMod p) B = Module.finrank (ZMod p) C
        omega
      have hsub_eq := Submodule.eq_of_le_of_finrank_eq hB_le_C hfin_eq
      ext x
      exact SetLike.ext_iff.mp hsub_eq x
    by_cases hcard : 2 ≤ (fib q₀).card
    · obtain ⟨i₁, hi₁, hne⟩ : ∃ i₁ ∈ fib q₀, i₁ ≠ i₀ := by
        have hne' : ((fib q₀).erase i₀).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hcard' := Finset.card_erase_of_mem hi₀
          rw [hempty, Finset.card_empty] at hcard'
          omega
        rcases hne' with ⟨i₁, hi₁'⟩
        exact ⟨i₁, Finset.mem_of_mem_erase hi₁', Finset.ne_of_mem_erase hi₁'⟩
      have hPi₁ : P i₁ = q₀ := (Finset.mem_filter.mp hi₁).2
      have hsub_pair : ({i₀, i₁} : Finset ι) ⊆ fib q₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi₀
        · rw [Finset.mem_singleton.mp hx']; exact hi₁
      have hsum_pair : Module.finrank (ZMod p) (F i₀) + Module.finrank (ZMod p) (F i₁) ≤
          ∑ i ∈ fib q₀, Module.finrank (ZMod p) (F i) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => Module.finrank (ZMod p) (F i)) hsub_pair
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne.symm] at h1
        exact h1
      have hq_le0 : Module.finrank (ZMod p) (B ⧸ q₀) ≤ Module.finrank (ZMod p) (F i₀) := by
        rw [← hPi₀]; exact hle_fin i₀
      have hq_le1 : Module.finrank (ZMod p) (B ⧸ q₀) ≤ Module.finrank (ZMod p) (F i₁) := by
        rw [← hPi₁]; exact hle_fin i₁
      have hq_pos : 1 ≤ Module.finrank (ZMod p) (B ⧸ q₀) := by
        have : q₀.IsMaximal := hS_max q₀ hq₀
        let : Field (B ⧸ q₀) := Ideal.Quotient.field q₀
        exact Module.finrank_pos
      have hf0_pos : 1 ≤ Module.finrank (ZMod p) (F i₀) := Module.finrank_pos
      have hf1_pos : 1 ≤ Module.finrank (ZMod p) (F i₁) := Module.finrank_pos
      have hf0_eq1 : Module.finrank (ZMod p) (F i₀) = 1 := by omega
      have hf1_eq1 : Module.finrank (ZMod p) (F i₁) = 1 := by omega
      have hB_le : B ≤ diagSubalg (p := p) F {i₀, i₁} := by
        intro x hx
        have hsurj := algebraMap_surjective_of_finrank_eq_one (F i₀) hf0_eq1
        rcases hsurj (x i₀) with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hc.symm
        · rw [Finset.mem_singleton.mp hi']
          let b : B := ⟨x, hx⟩ - algebraMap (ZMod p) B c
          have hb0 : b ∈ P i₀ := by
            change (π i₀).rangeRestrict b = 0
            apply Subtype.ext
            change x i₀ - algebraMap (ZMod p) (F i₀) c = 0
            exact sub_eq_zero.mpr hc.symm
          have hb1 : b ∈ P i₁ := by
            rwa [hPi₀, ← hPi₁] at hb0
          have hzero : x i₁ - algebraMap (ZMod p) (F i₁) c = 0 := by
            change (π i₁).rangeRestrict b = 0 at hb1
            exact congrArg Subtype.val hb1
          exact sub_eq_zero.mp hzero
      have hB_eq : B = diagSubalg (p := p) F {i₀, i₁} :=
        hB_eq_of_le _ hB_le (diagSubalg_pair_ne_top F hne.symm)
      refine ⟨{i₀, i₁}, ?_, hB_eq.symm⟩
      simp only [Finset.mem_coe, U, Finset.mem_union, Finset.mem_powersetCard]
      left
      refine ⟨?_, Finset.card_pair hne.symm⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_eq1⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1_eq1⟩
    · have hcard1 : (fib q₀).card = 1 := by
        have hpos : 0 < (fib q₀).card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      have hfib_eq : fib q₀ = {i₀} :=
        Finset.card_eq_one.mp hcard1 |> fun ⟨j, hj⟩ => by
          have : i₀ = j := Finset.mem_singleton.mp (hj ▸ hi₀)
          subst this; exact hj
      rw [hfib_eq, Finset.sum_singleton, ← hPi₀, hfin_quot i₀] at hq₀_eq
      have hdvd := hdiv_fin i₀
      rw [← hq₀_eq] at hdvd
      have hdvd1 : Module.finrank (ZMod p) (π i₀).range ∣ 1 := by
        have hself : Module.finrank (ZMod p) (π i₀).range ∣
            Module.finrank (ZMod p) (π i₀).range := dvd_refl _
        exact (Nat.dvd_add_right hself).mp hdvd
      have hdim1 : Module.finrank (ZMod p) (π i₀).range = 1 := Nat.eq_one_of_dvd_one hdvd1
      have hdim2 : Module.finrank (ZMod p) (F i₀) = 2 := by omega
      have hB_le : B ≤ diagSubalg (p := p) F {i₀} := by
        intro x hx
        have hsurj := algebraMap_surjective_of_finrank_eq_one (π i₀).range hdim1
        have hmem_range : x i₀ ∈ (π i₀).range := ⟨⟨x, hx⟩, rfl⟩
        rcases hsurj ⟨x i₀, hmem_range⟩ with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact (congrArg Subtype.val hc).symm
      have hB_eq : B = diagSubalg (p := p) F {i₀} :=
        hB_eq_of_le _ hB_le (diagSubalg_singleton_ne_top F hdim2)
      refine ⟨{i₀}, ?_, hB_eq.symm⟩
      simp only [Finset.mem_coe, U, Finset.mem_union, Finset.mem_image]
      right
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim2⟩, rfl⟩
  have hsum_le : I₁.card + 2 * I₂.card ≤ ∑ i : ι, Module.finrank (ZMod p) (F i) := by
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    have h1 : I₁.card = ∑ i ∈ I₁, Module.finrank (ZMod p) (F i) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun i hi => ((Finset.mem_filter.mp hi).2).symm
    have h2 : 2 * I₂.card = ∑ i ∈ I₂, Module.finrank (ZMod p) (F i) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => ((Finset.mem_filter.mp hi).2).symm
    rw [h1, h2, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hU_card : U.card ≤ (∑ i : ι, Module.finrank (ZMod p) (F i)).choose 2 := by
    calc
      U.card ≤ (I₁.powersetCard 2).card + (I₂.image (fun i => ({i} : Finset ι))).card :=
        Finset.card_union_le _ _
      _ ≤ I₁.card.choose 2 + I₂.card := by
        rw [Finset.card_powersetCard]
        exact Nat.add_le_add_left Finset.card_image_le _
      _ ≤ (∑ i : ι, Module.finrank (ZMod p) (F i)).choose 2 :=
        choose_two_add_le_choose_two I₁.card I₂.card _ hsum_le
  calc
    {B : Subalgebra (ZMod p) A |
        Module.finrank (ZMod p) B + 1 = ∑ i, Module.finrank (ZMod p) (F i)}.encard
      ≤ (diagSubalg (p := p) F '' (U : Set (Finset ι))).encard := Set.encard_le_encard hsub
    _ ≤ (U : Set (Finset ι)).encard := Set.encard_image_le _ _
    _ = (U.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard U
    _ ≤ ((∑ i : ι, Module.finrank (ZMod p) (F i)).choose 2 : ℕ∞) := Nat.cast_le.mpr hU_card

private theorem isReduced_baseChange_of_not_dvd_discr (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (hu : ¬ ((p : ℤ) ∣ NumberField.discr K)) :
    IsReduced (ZMod p ⊗[ℤ] 𝓞 K) := by
  let A := ZMod p ⊗[ℤ] 𝓞 K
  let b := RingOfIntegers.basis K
  let bA := b.baseChange (ZMod p)
  have hlmul : ∀ x : 𝓞 K,
      Algebra.lmul (ZMod p) A (1 ⊗ₜ[ℤ] x) = (Algebra.lmul ℤ (𝓞 K) x).baseChange (ZMod p) := by
    intro x
    ext r
    change (1 ⊗ₜ[ℤ] x : A) * (1 ⊗ₜ[ℤ] r : A) = 1 ⊗ₜ[ℤ] (x * r)
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have htrace : ∀ x : 𝓞 K,
      Algebra.trace (ZMod p) A (1 ⊗ₜ[ℤ] x) = ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ZMod p) := by
    intro x
    change LinearMap.trace (ZMod p) A (Algebra.lmul (ZMod p) A (1 ⊗ₜ[ℤ] x)) = _
    rw [hlmul x, LinearMap.trace_baseChange]
    rfl
  have hmat : Algebra.traceMatrix (ZMod p) bA =
      (Algebra.traceMatrix ℤ b).map (Int.castRingHom (ZMod p)) := by
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    have hmul : bA i * bA j = 1 ⊗ₜ[ℤ] (b i * b j) := by
      simp [bA, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, htrace]
  have hdet_ne : (Algebra.traceMatrix (ZMod p) bA).det ≠ 0 := by
    rw [hmat]
    change ((Int.castRingHom (ZMod p)).mapMatrix (Algebra.traceMatrix ℤ b)).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom, ← Algebra.discr_def,
      NumberField.discr_eq_discr K b]
    intro hzero
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd (NumberField.discr K) p).mp hzero)
  refine ⟨fun a ha => ?_⟩
  have htr_zero : ∀ y : A, Algebra.trace (ZMod p) A (a * y) = 0 := by
    intro y
    have hnil_ay : IsNilpotent (a * y) := by
      rcases ha with ⟨m, hm⟩
      exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩
    have hnil_lmul : IsNilpotent (Algebra.lmul (ZMod p) A (a * y)) := by
      rcases hnil_ay with ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil_lmul).eq_zero
  have hmulVec : (Algebra.traceMatrix (ZMod p) bA).mulVec (bA.repr a) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Pi.zero_apply]
    have hsum : (∑ j, Algebra.trace (ZMod p) A (bA i * bA j) * bA.repr a j) =
        Algebra.trace (ZMod p) A (a * bA i) := by
      have ha_eq : a = ∑ j, bA.repr a j • bA j := (bA.sum_repr a).symm
      conv_rhs => rw [ha_eq]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm, mul_comm (bA i)]
    rw [hsum, htr_zero (bA i)]
  have hinj := Matrix.mulVec_injective_of_det_ne_zero hdet_ne
  have hrepr : (bA.repr a : _ → ZMod p) = 0 := hinj (hmulVec.trans (Matrix.mulVec_zero _).symm)
  exact bA.repr.injective (Finsupp.ext fun i => congrFun hrepr i)

private theorem subringCount_le_codim_one_subalgebras (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    subringCount (𝓞 K) p ≤
      {B : Subalgebra (ZMod p) (ZMod p ⊗[ℤ] 𝓞 K) |
        Module.finrank (ZMod p) B + 1 = Module.finrank ℚ K}.encard := by
  have hp : p.Prime := Fact.out
  let A := ZMod p ⊗[ℤ] 𝓞 K
  let b := RingOfIntegers.basis K
  let bA := b.baseChange (ZMod p)
  have hfinA : Module.finrank (ZMod p) A = Module.finrank ℚ K := by
    rw [Module.finrank_eq_card_basis bA, Module.finrank_eq_card_basis (NumberField.integralBasis K)]
  let φ : 𝓞 K →+* A := (Algebra.TensorProduct.includeRight : 𝓞 K →ₐ[ℤ] A).toRingHom
  have hφ_surj : Function.Surjective φ := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | tmul c x =>
      refine ⟨(c.val : ℤ) • x, ?_⟩
      change 1 ⊗ₜ[ℤ] ((c.val : ℤ) • x) = c ⊗ₜ[ℤ] x
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    | add x y hx hy =>
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact ⟨a + b, map_add φ a b⟩
  have hker_sub : ∀ S : Subring (𝓞 K), S.toAddSubgroup.index = p →
      ∀ x : 𝓞 K, φ x = 0 → x ∈ S := by
    intro S hS x hx
    have hcoeff : ∀ i, (p : ℤ) ∣ b.repr x i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h0 : bA.repr (φ x) i = 0 := by rw [hx, map_zero]; rfl
      simpa [bA, φ, Algebra.TensorProduct.includeRight_apply, zsmul_eq_mul] using h0
    choose c hc using hcoeff
    let y : 𝓞 K := ∑ i, c i • b i
    have hxy : x = p • y := by
      apply b.repr.injective
      ext i
      rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
      simp only [y, map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hc i
    rw [hxy, ← hS]
    exact AddSubgroup.nsmul_index_mem S.toAddSubgroup y
  let toSubalg : Subring (𝓞 K) → Subalgebra (ZMod p) A := fun S =>
    { carrier := (S.map φ : Set A)
      mul_mem' := fun ha hb => (S.map φ).mul_mem ha hb
      one_mem' := (S.map φ).one_mem
      add_mem' := fun ha hb => (S.map φ).add_mem ha hb
      zero_mem' := (S.map φ).zero_mem
      algebraMap_mem' := fun r => by
        refine ⟨(r.val : 𝓞 K), natCast_mem S r.val, ?_⟩
        change 1 ⊗ₜ[ℤ] (r.val : 𝓞 K) = r ⊗ₜ[ℤ] (1 : 𝓞 K)
        have h1 : (r.val : 𝓞 K) = r.val • (1 : 𝓞 K) := by simp
        rw [h1, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] }
  have hcomap : ∀ S : Subring (𝓞 K), S.toAddSubgroup.index = p →
      (S.map φ).comap φ = S := by
    intro S hS
    ext x
    constructor
    · rintro ⟨s, hs, hxs⟩
      have hdiff : φ (x - s) = 0 := by rw [map_sub, hxs, sub_self]
      have hmem : x - s ∈ S := hker_sub S hS (x - s) hdiff
      simpa using S.add_mem hmem hs
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hinj : Set.InjOn toSubalg {S : Subring (𝓞 K) | S.toAddSubgroup.index = p} := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hring : S₁.map φ = S₂.map φ := by
      ext x
      exact SetLike.ext_iff.mp hEq x
    rw [← hcomap S₁ hS₁, ← hcomap S₂ hS₂, hring]
  have hmaps : Set.MapsTo toSubalg {S : Subring (𝓞 K) | S.toAddSubgroup.index = p}
      {B : Subalgebra (ZMod p) A | Module.finrank (ZMod p) B + 1 = Module.finrank ℚ K} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hidx : (toSubalg S).toSubring.toAddSubgroup.index = p := by
      have hcomap_add :
          ((toSubalg S).toSubring.toAddSubgroup).comap φ.toAddMonoidHom = S.toAddSubgroup := by
        ext x
        exact SetLike.ext_iff.mp (hcomap S hS) x
      calc
        (toSubalg S).toSubring.toAddSubgroup.index
          = (((toSubalg S).toSubring.toAddSubgroup).comap φ.toAddMonoidHom).index :=
            (AddSubgroup.index_comap_of_surjective _ hφ_surj).symm
        _ = S.toAddSubgroup.index := by rw [hcomap_add]
        _ = p := hS
    have hlag := AddSubgroup.card_mul_index (toSubalg S).toSubring.toAddSubgroup
    rw [hidx] at hlag
    have : Finite A := Module.finite_of_finite (ZMod p)
    have : Finite (toSubalg S) := Module.finite_of_finite (ZMod p)
    have hcardA := FiniteField.pow_finrank_eq_natCard p A
    have hcardB := FiniteField.pow_finrank_eq_natCard p (toSubalg S)
    have hpow : p ^ (Module.finrank (ZMod p) (toSubalg S) + 1) =
        p ^ Module.finrank (ZMod p) A := by
      rw [pow_succ, hcardB, hcardA]
      exact hlag
    rw [← hfinA]
    exact Nat.pow_right_injective hp.one_lt hpow
  unfold subringCount
  calc
    {S : Subring (𝓞 K) | S.toAddSubgroup.index = p}.encard
      = (toSubalg '' {S : Subring (𝓞 K) | S.toAddSubgroup.index = p}).encard :=
        (hinj.encard_image).symm
    _ ≤ {B : Subalgebra (ZMod p) A |
        Module.finrank (ZMod p) B + 1 = Module.finrank ℚ K}.encard :=
        Set.encard_le_encard hmaps.image_subset

private theorem main_aux : OMA.R_mo_130089_R2.H1 := by
  intro K _ _ p hp hu
  have : Fact p.Prime := ⟨hp⟩
  let A := ZMod p ⊗[ℤ] NumberField.RingOfIntegers K
  have : IsReduced A := isReduced_baseChange_of_not_dvd_discr K p hu
  have : IsArtinianRing A := IsArtinianRing.of_finite (ZMod p) A
  let e : A ≃ₐ[ZMod p] ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal :=
    (IsArtinianRing.equivPi (R := A)).restrictScalars (ZMod p)
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite (MaximalSpectrum A)
  let : ∀ I : MaximalSpectrum A, Field (A ⧸ I.asIdeal) :=
    fun I => Ideal.Quotient.field I.asIdeal
  have : ∀ I : MaximalSpectrum A, Module.Finite (ZMod p) (A ⧸ I.asIdeal) :=
    fun I => Module.Finite.of_surjective
      (IsScalarTower.toAlgHom (ZMod p) A (A ⧸ I.asIdeal)).toLinearMap
      Ideal.Quotient.mk_surjective
  let b := NumberField.RingOfIntegers.basis K
  have hfinA : Module.finrank (ZMod p) A = Module.finrank ℚ K := by
    rw [Module.finrank_eq_card_basis (b.baseChange (ZMod p)),
      Module.finrank_eq_card_basis (NumberField.integralBasis K)]
  have hfinPi : ∑ I : MaximalSpectrum A, Module.finrank (ZMod p) (A ⧸ I.asIdeal) =
      Module.finrank ℚ K := by
    rw [← Module.finrank_pi_fintype, ← e.toLinearEquiv.finrank_eq, hfinA]
  let E : Subalgebra (ZMod p) A ≃ Subalgebra (ZMod p) (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) :=
    { toFun := fun B => B.map e.toAlgHom
      invFun := fun B => B.map e.symm.toAlgHom
      left_inv := fun B => by ext x; simp
      right_inv := fun B => by ext x; simp }
  have htransport :
      {B : Subalgebra (ZMod p) A | Module.finrank (ZMod p) B + 1 = Module.finrank ℚ K}.encard =
      {B : Subalgebra (ZMod p) (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) |
        Module.finrank (ZMod p) B + 1 =
          ∑ I : MaximalSpectrum A, Module.finrank (ZMod p) (A ⧸ I.asIdeal)}.encard := by
    rw [← Set.encard_preimage_of_bijective E.bijective]
    congr 1
    ext B
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfinPi]
    have hlin : B ≃ₗ[ZMod p] E B :=
      (e.toLinearEquiv.submoduleMap B.toSubmodule)
    rw [hlin.finrank_eq]
  calc
    OMA.S_mo_130089.subringCount (NumberField.RingOfIntegers K) p
      ≤ {B : Subalgebra (ZMod p) A |
          Module.finrank (ZMod p) B + 1 = Module.finrank ℚ K}.encard :=
        subringCount_le_codim_one_subalgebras K p
    _ = {B : Subalgebra (ZMod p) (∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) |
          Module.finrank (ZMod p) B + 1 =
            ∑ I : MaximalSpectrum A, Module.finrank (ZMod p) (A ⧸ I.asIdeal)}.encard :=
        htransport
    _ ≤ ((∑ I : MaximalSpectrum A, Module.finrank (ZMod p) (A ⧸ I.asIdeal)).choose 2 : ℕ∞) :=
        card_codim_one_subalgebras_pi (p := p)
          (fun I : MaximalSpectrum A => A ⧸ I.asIdeal)
    _ = ((Module.finrank ℚ K).choose 2 : ℕ∞) := by rw [hfinPi]

end OMA.P_mo_130089_R2_H1

theorem OMA.solution : OMA.R_mo_130089_R2.H1 := OMA.P_mo_130089_R2_H1.main_aux
