import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H3_R1
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0

Target: SymbolLengthMilnorKTheory.symbol_length_problem.variants.bounded.R1.H3.R1.H1.

Source and credit for the Lang isotropy argument and the mod-two Milnor/Pfister
norm and slot lemmas: @hyprspacecoyote,
proofs/SymbolLengthMilnorKTheory.symbol_length_problem.variants.zero_mem_of_lt.R1.H2.R1.H1.lean
in lefttosolve2/open-math-agents, commit
80f021ac20907f3a7b76343467c1ab1943aa09ed.
Source SHA-256: bde78f586e3749cdb1961903c8e358351f8b4677767131fbf998fc85a51b1f37.
The source file has no separate copyright notice; its attribution is retained
here and its repository license is Apache License 2.0.

This adaptation retains the original algebraic lemmas and adds relative pure
forms, length-preserving relative slots, common values, and a linkage induction
which merges two top-degree symbols while preserving their common prefix.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0.
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied. See the License for the
specific language governing permissions and limitations under the License.
-/

namespace OMA.Artin2K

open MilnorK

variable {F : Type*} [Field F]

theorem add_self_eq_zero (x : MilnorK F 2) : x + x = 0 := by
  have h2 : (2 : MilnorK F 2) = 0 := by exact_mod_cast natCast_eq_zero (F := F) 2
  rw [← two_mul, h2, zero_mul]

theorem neg_eq_self (x : MilnorK F 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_eq_zero]

theorem of_sq (u : Fˣ) : of 2 (u ^ 2) = 0 := by
  rw [of_pow, two_smul, add_self_eq_zero]

theorem of_neg_one (hi : ∃ i : F, i * i = -1) : of 2 (-1 : Fˣ) = 0 := by
  obtain ⟨i, hi⟩ := hi
  have hi0 : i ≠ 0 := by
    rintro rfl; simp at hi
  have : (-1 : Fˣ) = (Units.mk0 i hi0) ^ 2 := by
    ext; simp [sq, hi]
  rw [this, of_sq]

theorem of_neg (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 (-a) = of 2 a := by
  rw [show -a = (-1) * a by simp, of_mul, of_neg_one hi, zero_add]

theorem of_mul_self (hi : ∃ i : F, i * i = -1) (a : Fˣ) : of 2 a * of 2 a = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have h1 : (1 : F) - a ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1; linear_combination -h
  have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
    intro h; apply ha; apply Units.ext; show (a : F) = 1
    have : ((a⁻¹ : Fˣ) : F) = 1 := by linear_combination -h
    simpa using congrArg (fun z : F ↦ z⁻¹) this
  set b := Units.mk0 _ h1
  set c := Units.mk0 _ h2
  have hb : of 2 a * of 2 b = 0 := of_mul_of_eq_zero 2 a b (by simp [b])
  have hc : of 2 a⁻¹ * of 2 c = 0 := of_mul_of_eq_zero 2 a⁻¹ c (by simp [c])
  have hc' : of 2 a * of 2 c = 0 := by
    rw [of_inv, neg_eq_self] at hc; exact hc
  have hneg : -a = b * c⁻¹ := by
    have ha0 : (a : F) ≠ 0 := a.ne_zero
    ext
    simp only [Units.val_neg, Units.val_mul, b, c, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
    have : (a : F) - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have : of 2 a * of 2 (-a) = 0 := by
    rw [hneg, of_mul, of_inv, neg_eq_self, mul_add, hb, hc', add_zero]
  rwa [of_neg hi] at this

theorem of_comm (hi : ∃ i : F, i * i = -1) (a b : Fˣ) : of 2 a * of 2 b = of 2 b * of 2 a := by
  have h := of_mul_self hi (a * b)
  rw [of_mul, add_mul, mul_add, mul_add, of_mul_self hi a, of_mul_self hi b, zero_add,
    add_zero] at h
  rw [← neg_eq_self (of 2 b * of 2 a)]
  exact eq_neg_of_add_eq_zero_left h

/-- `{s, t} = {e, s t}` when `s + t = e`. -/
theorem steinberg2 (hi : ∃ i : F, i * i = -1) (s t e : Fˣ) (h : (s : F) + t = e) :
    of 2 s * of 2 t = of 2 e * of 2 (s * t) := by
  have hst : of 2 (s * e⁻¹) * of 2 (t * e⁻¹) = 0 :=
    of_mul_of_eq_zero 2 _ _ (by
      have he : (e : F) ≠ 0 := e.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp; linear_combination h)
  simp only [of_mul, of_inv, neg_eq_self] at hst
  rw [add_mul, mul_add, mul_add, of_mul_self hi e, add_zero] at hst
  rw [of_mul, mul_add, of_comm hi e s]
  have h3 : of 2 s * of 2 t = -(of 2 s * of 2 e + of 2 e * of 2 t) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hst)
  rw [h3, neg_eq_self]

/-- If `e = a x² + b y²` then `{a, b} = {e, a b}`. -/
theorem slot2 (hi : ∃ i : F, i * i = -1) (a b e : Fˣ) (x y : F) (h : (e : F) = a * x ^ 2 + b * y ^ 2) :
    of 2 a * of 2 b = of 2 e * of 2 (a * b) := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by rintro rfl; subst hx; simp at h
    have he : e = b * (Units.mk0 y hy) ^ 2 := by ext; simp [h, hx]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, add_zero, of_comm hi]
  by_cases hy : y = 0
  · have he : e = a * (Units.mk0 x hx) ^ 2 := by ext; simp [h, hy]
    rw [he, of_mul, of_sq, add_zero, of_mul, mul_add, of_mul_self hi, zero_add]
  set s := a * (Units.mk0 x hx) ^ 2
  set t := b * (Units.mk0 y hy) ^ 2
  have hst := steinberg2 hi s t e (by simp [s, t, h])
  have e1 : of 2 s = of 2 a := by simp only [s, of_mul, of_sq, add_zero]
  have e2 : of 2 t = of 2 b := by simp only [t, of_mul, of_sq, add_zero]
  have e3 : of 2 (s * t) = of 2 (a * b) := by
    simp only [s, t, of_mul, of_sq, add_zero]
  rw [e1, e2, e3] at hst
  exact hst

/-- If `u = x² + b z² ≠ 0` then `{u, b} = 0`. -/
theorem norm_slot (hi : ∃ i : F, i * i = -1) (b u : Fˣ) (x z : F) (h : (u : F) = x ^ 2 + b * z ^ 2) :
    of 2 u * of 2 b = 0 := by
  have := slot2 hi b 1 u z x (by rw [h]; simp; ring)
  rw [of_one, mul_zero, mul_one] at this
  exact this.symm

end OMA.Artin2K

namespace OMA.PfK

open MilnorK OMA.Artin2K

variable {F : Type*} [Field F]

/-- The class `{a_1, ..., a_n}` of a list of units. -/
noncomputable def S (l : List Fˣ) : MilnorK F 2 := (l.map (of 2)).prod

@[simp] lemma S_nil : S ([] : List Fˣ) = 1 := rfl

@[simp] lemma S_cons (a : Fˣ) (l : List Fˣ) : S (a :: l) = of 2 a * S l := by
  simp [S]

lemma commute_S (hi : ∃ i : F, i * i = -1) (a : Fˣ) (l : List Fˣ) :
    Commute (of 2 a) (S l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons b l ih => rw [S_cons]; exact Commute.mul_right (of_comm hi a b) ih

/-- Values (including `0`) of the Pfister form `<<l>>`. -/
def Qv : List Fˣ → Set F
  | [] => {y | ∃ x, y = x ^ 2}
  | a :: l => {y | ∃ q₁ ∈ Qv l, ∃ q₂ ∈ Qv l, y = q₁ + a * q₂}

/-- Values (including `0`) of the pure part of `<<l>>`. -/
def Pv : List Fˣ → Set F
  | [] => {0}
  | a :: l => {y | ∃ p ∈ Pv l, ∃ q ∈ Qv l, y = p + a * q}

/-- Values of a Pfister form are norms: `{l, q} = 0`. -/
theorem norm_Qv (hi : ∃ i : F, i * i = -1) :
    ∀ (l : List Fˣ) (q : Fˣ), (q : F) ∈ Qv l → S l * of 2 q = 0 := by
  intro l
  induction l with
  | nil =>
    rintro q ⟨x, hx⟩
    have hx0 : x ≠ 0 := by rintro rfl; exact q.ne_zero (by simpa using hx)
    have : q = (Units.mk0 x hx0) ^ 2 := by ext; simp [hx]
    rw [this, of_sq, mul_zero]
  | cons a l ih =>
    rintro q ⟨q₁, h₁, q₂, h₂, hq⟩
    have hcomm := commute_S hi a l
    rw [S_cons]
    by_cases hq₂ : q₂ = 0
    · have hq₁ : q₁ ≠ 0 := by rintro rfl; apply q.ne_zero; rw [hq, hq₂]; simp
      have hu : ((Units.mk0 q₁ hq₁ : Fˣ) : F) ∈ Qv l := by simpa using h₁
      have : q = Units.mk0 q₁ hq₁ := by ext; simp [hq, hq₂]
      rw [this, mul_assoc, ih _ hu, mul_zero]
    by_cases hq₁ : q₁ = 0
    · have hu : ((Units.mk0 q₂ hq₂ : Fˣ) : F) ∈ Qv l := by simpa using h₂
      have : q = a * Units.mk0 q₂ hq₂ := by ext; simp [hq, hq₁]
      rw [this, of_mul, mul_add]
      have t1 : of 2 a * S l * of 2 a = 0 := by
        rw [mul_assoc, ← hcomm.eq, ← mul_assoc, of_mul_self hi, zero_mul]
      have t2 : of 2 a * S l * of 2 (Units.mk0 q₂ hq₂) = 0 := by
        rw [mul_assoc, ih _ hu, mul_zero]
      rw [t1, t2, add_zero]
    set u₁ := Units.mk0 q₁ hq₁ with hu₁def
    set u₂ := Units.mk0 q₂ hq₂ with hu₂def
    have hu1 : (u₁ : F) ∈ Qv l := by simpa [hu₁def] using h₁
    have hu2 : (u₂ : F) ∈ Qv l := by simpa [hu₂def] using h₂
    set c := a * u₂ * u₁⁻¹ with hcdef
    have hw : (1 : F) + c ≠ 0 := by
      intro h
      apply q.ne_zero
      rw [hq]
      have : (q₁ : F) + a * q₂ = q₁ * (1 + c) := by
        simp only [hcdef, hu₁def, hu₂def, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
        field_simp
      rw [this, h, mul_zero]
    set w := Units.mk0 _ hw with hwdef
    have hqw : q = u₁ * w := by
      ext
      simp only [hq, hwdef, hu₁def, hcdef, hu₂def, Units.val_mul, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      field_simp
    have ha : a = c * u₁ * u₂⁻¹ := by
      rw [hcdef]; group
    have hcw : of 2 c * of 2 w = 0 := by
      have := of_mul_of_eq_zero 2 (-c) w (by simp only [hwdef, Units.val_neg, Units.val_mk0]; ring)
      rwa [of_neg hi] at this
    rw [hqw, of_mul, mul_add]
    have t1 : of 2 a * S l * of 2 u₁ = 0 := by rw [mul_assoc, ih u₁ hu1, mul_zero]
    have t2 : of 2 a * S l * of 2 w = 0 := by
      rw [hcomm.eq, mul_assoc]
      have hsplit : of 2 a * of 2 w = of 2 u₁ * of 2 w + of 2 u₂ * of 2 w := by
        rw [ha, of_mul, of_mul, of_inv, OMA.Artin2K.neg_eq_self, add_mul, add_mul, hcw, zero_add]
      rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc, ih u₁ hu1, ih u₂ hu2, zero_mul, add_zero]
    rw [t1, t2, add_zero]

/-- Slot lemma: a nonzero value `e` of the pure part of `<<l>>` is a slot of `{l}`. -/
theorem slot_Pv (hi : ∃ i : F, i * i = -1) :
    ∀ (l : List Fˣ) (e : Fˣ), (e : F) ∈ Pv l → ∃ l' : List Fˣ, S l = of 2 e * S l' := by
  intro l
  induction l with
  | nil =>
    rintro e he
    exact absurd (show (e : F) = 0 from he) e.ne_zero
  | cons a l ih =>
    rintro e ⟨p, hp, q, hq, he⟩
    by_cases hq0 : q = 0
    · obtain ⟨l', hl'⟩ := ih e (by rw [he, hq0, mul_zero, add_zero]; exact hp)
      refine ⟨a :: l', ?_⟩
      rw [S_cons, hl', S_cons, ← mul_assoc, ← mul_assoc, of_comm hi a e]
    set uq := Units.mk0 q hq0 with huqdef
    have hnorm := norm_Qv hi l uq (by simpa [huqdef] using hq)
    have hSa : S (a :: l) = S l * of 2 (a * uq) := by
      rw [S_cons, (commute_S hi a l).eq, of_mul, mul_add, hnorm, add_zero]
    by_cases hp0 : p = 0
    · refine ⟨l, ?_⟩
      have : e = a * uq := by ext; simp [he, hp0, huqdef]
      rw [hSa, ← this, (commute_S hi e l).eq]
    set up := Units.mk0 p hp0 with hupdef
    obtain ⟨l', hl'⟩ := ih up (by simpa [hupdef] using hp)
    set c := a * uq
    have hst := steinberg2 hi up c e (by simp [hupdef, c, huqdef, he])
    refine ⟨(up * c) :: l', ?_⟩
    rw [hSa, hl', S_cons, mul_assoc, ← (commute_S hi c l').eq, ← mul_assoc, hst, mul_assoc]


end OMA.PfK

namespace OMA.Artin2

open MvPolynomial

variable {k : Type*} [Field k]

/-- Substitute `0` for the variables `X j` with `j < i`. -/
noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j ↦ if (j : ℕ) < i then 0 else X j

theorem kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs with h1 h2 <;> simp_all
  omega

theorem ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  erw [hf]
  simp

theorem height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := this

theorem mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

/-- Over an algebraically closed field, finitely many polynomials without constant term, fewer
than the number of variables, have a common nonzero zero. -/
theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  -- every common zero of `I` is `0`
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq hqM ↦ ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)

theorem exists_common_zero' [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

/-- The exponent of `x ^ j * y ^ l`. -/
noncomputable def mono (j l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 l

@[simp] lemma mono_zero (j l : ℕ) : mono j l 0 = j := by simp [mono]
@[simp] lemma mono_one (j l : ℕ) : mono j l 1 = l := by simp [mono]
/-- Exponent vector of the monomial `∏ x_i ^ e_i`. -/
noncomputable def expo {m : ℕ} (e : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm e

@[simp] lemma expo_apply {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : expo e i = e i := by
  simp [expo]

lemma expo_injective {m : ℕ} : Function.Injective (expo (m := m)) := by
  intro e e' h; funext i; simpa using congrArg (fun f ↦ f i) h

lemma degreeOf_map_le'' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) {m : ℕ}
    (n : Fin m) (p : MvPolynomial (Fin m) R) : degreeOf n (map f p) ≤ degreeOf n p := by
  rw [degreeOf_le_iff]
  intro d hd
  exact monomial_le_degreeOf n (support_map_subset f p hd)

/-- Lang's count over `C[x_1, ..., x_m]`, for a box of side `S`. -/
theorem lang_poly_gen {m : ℕ} {ι : Type*} [Fintype ι] (P : ι → MvPolynomial (Fin m) ℂ)
    (r S : ℕ) (hr : ∀ j n, degreeOf n (P j) ≤ r) (hS : 0 < S)
    (hcnt : (r + 2 * S - 1) ^ m < Fintype.card ι * S ^ m) :
    ∃ W : ι → MvPolynomial (Fin m) ℂ, W ≠ 0 ∧ ∑ j, P j * W j ^ 2 = 0 := by
  classical
  set E := r + 2 * S - 1 with hE
  let U := ι × (Fin m → Fin S)
  let V : ι → MvPolynomial (Fin m) (MvPolynomial U ℂ) := fun j ↦
    ∑ e : Fin m → Fin S, monomial (expo fun i ↦ (e i : ℕ)) (X (j, e))
  let Q : MvPolynomial (Fin m) (MvPolynomial U ℂ) := ∑ j, map C (P j) * V j ^ 2
  let eqs : Finset (MvPolynomial U ℂ) :=
    (Finset.univ : Finset (Fin m → Fin E)).image fun e ↦ coeff (expo fun i ↦ (e i : ℕ)) Q
  have hV : ∀ j n, degreeOf n (V j) ≤ S - 1 := by
    intro j n
    rw [degreeOf_le_iff]
    intro d hd
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    have := support_monomial_subset he
    rw [Finset.mem_singleton] at this
    subst this
    have := (e n).isLt
    simp only [expo_apply]
    omega
  have hQ : ∀ n, degreeOf n Q ≤ r + 2 * (S - 1) := by
    intro n
    refine (degreeOf_sum_le n _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine (degreeOf_mul_le n _ _).trans (add_le_add ((degreeOf_map_le'' C n _).trans (hr j n))
      ((degreeOf_pow_le n _ 2).trans ?_))
    exact Nat.mul_le_mul_left 2 (hV j n)
  have hcoeff : ∀ d : Fin m →₀ ℕ, (∃ n, E ≤ d n) → coeff d Q = 0 := by
    rintro d ⟨n, hn⟩
    by_contra hc
    have := (monomial_le_degreeOf n (mem_support_iff.mpr hc)).trans (hQ n)
    omega
  have hmap0 : map (constantCoeff : MvPolynomial U ℂ →+* ℂ) Q = 0 := by
    have : ∀ j, map (constantCoeff : MvPolynomial U ℂ →+* ℂ) (V j) = 0 := by
      intro j
      simp [V, map_sum, map_monomial]
    simp [Q, map_sum, this]
  have hcard : eqs.card < Fintype.card U := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, U]
    simpa using hcnt
  have h0 : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hf
    rw [← coeff_map, hmap0, coeff_zero]
  obtain ⟨t, ht0, ht⟩ := exists_common_zero' (k := ℂ) eqs hcard h0
  let W : ι → MvPolynomial (Fin m) ℂ := fun j ↦ map (eval t) (V j)
  have hmapQ : map (eval t) Q = ∑ j, P j * W j ^ 2 := by
    have hc : (eval t).comp (C : ℂ →+* MvPolynomial U ℂ) = RingHom.id ℂ := by
      ext; simp
    simp only [Q, W, map_sum, map_mul, map_pow, map_map, hc, map_id]
  have hQ0 : map (eval t) Q = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    by_cases hd : ∀ n, d n < E
    · apply ht
      refine Finset.mem_image.mpr ⟨fun n ↦ ⟨d n, hd n⟩, Finset.mem_univ _, ?_⟩
      congr 1
      ext n
      simp
    · push Not at hd
      rw [hcoeff d hd, map_zero]
  refine ⟨W, ?_, hmapQ ▸ hQ0⟩
  obtain ⟨⟨j, e⟩, hu⟩ := Function.ne_iff.mp ht0
  intro hW
  apply hu
  have hWj : W j = 0 := congrFun hW j
  have key : coeff (expo fun i ↦ (e i : ℕ)) (W j) = t (j, e) := by
    simp only [W, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      rw [if_neg]
      intro h
      apply hne
      funext i
      have := congrArg (fun f ↦ f i) (expo_injective h)
      exact Fin.ext (by simpa using this)
    · simp
  rw [← key, hWj, coeff_zero]
  rfl

/-- A box side that makes Lang's count work when there are more than `2 ^ m` variables. -/
theorem exists_side (m r N : ℕ) (hN : 2 ^ m < N) :
    ∃ S, 0 < S ∧ (r + 2 * S - 1) ^ m < N * S ^ m := by
  have hlim : Filter.Tendsto (fun S : ℕ ↦ ((r : ℝ) / S + 2) ^ m) Filter.atTop
      (nhds ((0 + 2) ^ m)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).add_const 2).pow m
  have hlt : ((0 : ℝ) + 2) ^ m < N := by
    rw [zero_add]; exact_mod_cast hN
  obtain ⟨S, hS1, hS⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds hlt))).exists
  refine ⟨S, hS1, ?_⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS1
  have h1 : ((r + 2 * S : ℕ) : ℝ) ^ m < N * (S : ℝ) ^ m := by
    have : ((r : ℝ) / S + 2) ^ m * (S : ℝ) ^ m = ((r + 2 * S : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_right hS (pow_pos hSpos m)
  have h2 : (r + 2 * S) ^ m < N * S ^ m := by exact_mod_cast h1
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ _) m) h2

/-- `C(x_1, ..., x_m)` has `u`-invariant at most `2 ^ m`. -/
theorem isotropic_gen {m : ℕ} {ι : Type*} [Fintype ι] (hι : 2 ^ m < Fintype.card ι)
    (q : ι → MvRatFunc (Fin m) ℂ) :
    ∃ v : ι → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ ∑ j, q j * v j ^ 2 = 0 := by
  classical
  have hex : ∀ j, ∃ nd : MvPolynomial (Fin m) ℂ × MvPolynomial (Fin m) ℂ, nd.2 ≠ 0 ∧
      q j = algebraMap _ (MvRatFunc (Fin m) ℂ) nd.1 / algebraMap _ (MvRatFunc (Fin m) ℂ) nd.2 := by
    intro j
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℂ) (q j)
    exact ⟨(n, d), nonZeroDivisors.ne_zero hd, h.symm⟩
  choose nd hd hq using hex
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) :=
    IsFractionRing.injective _ _
  let P : ι → MvPolynomial (Fin m) ℂ := fun j ↦
    (nd j).1 * ∏ k ∈ Finset.univ.erase j, (nd k).2
  set r := ∑ j, ∑ n, degreeOf n (P j)
  have hr : ∀ j n, degreeOf n (P j) ≤ r := by
    intro j n
    exact (Finset.single_le_sum (f := fun n ↦ degreeOf n (P j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ n)).trans (Finset.single_le_sum (f := fun j ↦ ∑ n, degreeOf n (P j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨S, hS, hcnt⟩ := exists_side m r (Fintype.card ι) hι
  obtain ⟨W, hW0, hW⟩ := lang_poly_gen P r S hr hS hcnt
  set Dn := ∏ k, (nd k).2
  have hDn : algebraMap _ (MvRatFunc (Fin m) ℂ) Dn ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k)
  have hP : ∀ j, algebraMap _ (MvRatFunc (Fin m) ℂ) (P j) =
      q j * algebraMap _ (MvRatFunc (Fin m) ℂ) Dn := by
    intro j
    have hdj : algebraMap _ (MvRatFunc (Fin m) ℂ) (nd j).2 ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hd j)
    simp only [P, Dn, map_mul, map_prod, hq j]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (nd k).2) (Finset.mem_univ j)]
    field_simp
  refine ⟨fun j ↦ algebraMap _ (MvRatFunc (Fin m) ℂ) (W j), ?_, ?_⟩
  · intro h
    apply hW0
    funext j
    have := congrFun h j
    simp only [Pi.zero_apply] at this ⊢
    exact (map_eq_zero_iff _ hinj).mp this
  · have := congrArg (algebraMap _ (MvRatFunc (Fin m) ℂ)) hW
    simp only [map_sum, map_mul, map_pow, map_zero, hP] at this
    have h2 : (∑ j, q j * algebraMap _ (MvRatFunc (Fin m) ℂ) (W j) ^ 2) *
        algebraMap _ (MvRatFunc (Fin m) ℂ) Dn = 0 := by
      rw [Finset.sum_mul, ← this]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact (mul_eq_zero.mp h2).resolve_right hDn

end OMA.Artin2

namespace OMA.PfK

open MilnorK

theorem sqrt_neg_one (m : ℕ) : ∃ i : MvRatFunc (Fin m) ℂ, i * i = -1 :=
  ⟨algebraMap (MvPolynomial (Fin m) ℂ) _ (MvPolynomial.C Complex.I), by
    rw [← map_mul, ← MvPolynomial.C_mul, Complex.I_mul_I, MvPolynomial.C_neg,
      MvPolynomial.C_1, map_neg, map_one]⟩

theorem two_ne_zero' (m : ℕ) : (2 : MvRatFunc (Fin m) ℂ) ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)
  have h : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin m) ℂ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; norm_num
  have h' := (map_ne_zero_iff _ hinj).mpr h
  have e : (algebraMap (MvPolynomial (Fin m) ℂ) (MvRatFunc (Fin m) ℂ)) (MvPolynomial.C 2) = 2 := by
    rw [show (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin m) ℂ) = 2 from map_ofNat _ 2, map_ofNat]
  rwa [e] at h'

end OMA.PfK

namespace OMA.PfK

open MilnorK OMA.Artin2K

variable {F : Type*} [Field F]

@[simp] theorem S_append (c l : List Fˣ) : S (c ++ l) = S c * S l := by
  simp [S, List.map_append, List.prod_append]

theorem commute_S_S (hi : ∃ i : F, i * i = -1) (c l : List Fˣ) :
    Commute (S c) (S l) := by
  induction c with
  | nil => simp
  | cons a c ih =>
    rw [S_cons]
    exact Commute.mul_left (commute_S hi a l) ih

theorem shift_head (hi : ∃ i : F, i * i = -1) (c : List Fˣ) (a : Fˣ)
    (l : List Fˣ) : S c * S (a :: l) = of 2 a * (S c * S l) := by
  rw [S_cons, ← mul_assoc, ← (commute_S hi a c).eq, mul_assoc]

def RPv (c : List Fˣ) : List Fˣ → Set F
  | [] => {0}
  | a :: l => {y | ∃ p ∈ RPv c l, ∃ q ∈ Qv (l ++ c), y = p + a * q}

theorem relative_slot (hi : ∃ i : F, i * i = -1) (c : List Fˣ) :
    ∀ (l : List Fˣ) (e : Fˣ), (e : F) ∈ RPv c l →
    ∃ l' : List Fˣ, l'.length + 1 = l.length ∧
      S c * S l = of 2 e * (S c * S l') := by
  intro l
  induction l with
  | nil =>
    rintro e he
    exact absurd (show (e : F) = 0 from he) e.ne_zero
  | cons a l ih =>
    rintro e ⟨p, hp, q, hq, he⟩
    by_cases hq0 : q = 0
    · obtain ⟨l', hlen, hl'⟩ := ih e (by rw [he, hq0, mul_zero, add_zero]; exact hp)
      refine ⟨a :: l', by simp only [List.length_cons]; omega, ?_⟩
      rw [shift_head hi, hl', shift_head hi, ← mul_assoc, ← mul_assoc, of_comm hi a e]
      simp only [mul_assoc]
    set uq := Units.mk0 q hq0 with huqdef
    have hnorm : (S c * S l) * of 2 uq = 0 := by
      have h := norm_Qv hi (l ++ c) uq (by simpa [huqdef] using hq)
      rw [S_append, (commute_S_S hi l c).eq] at h
      exact h
    have hSa : S c * S (a :: l) = (S c * S l) * of 2 (a * uq) := by
      rw [of_mul, mul_add, hnorm, add_zero, S_cons, (commute_S hi a l).eq, ← mul_assoc]
    by_cases hp0 : p = 0
    · refine ⟨l, by simp, ?_⟩
      have heq : e = a * uq := by ext; simp [he, hp0, huqdef]
      rw [hSa, ← heq]
      exact (show Commute (of 2 e) (S c * S l) from
        by simpa only [S_append] using commute_S hi e (c ++ l)).eq.symm
    set up := Units.mk0 p hp0 with hupdef
    obtain ⟨l', hlen, hl'⟩ := ih up (by simpa [hupdef] using hp)
    set d := a * uq
    have hst := steinberg2 hi up d e (by simp [hupdef, d, huqdef, he])
    have hcomm : Commute (of 2 d) (S c * S l') := by
      simpa only [S_append] using commute_S hi d (c ++ l')
    refine ⟨(up * d) :: l', by simp only [List.length_cons]; omega, ?_⟩
    rw [hSa, hl', mul_assoc, ← hcomm.eq, ← mul_assoc, hst, mul_assoc,
      ← shift_head hi]

end OMA.PfK

namespace OMA.PfK

open MilnorK
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Recursive coordinates for the full Pfister form. -/
def QIndex : List Fˣ → Type
  | [] => Unit
  | _ :: l => QIndex l ⊕ QIndex l

instance qIndexFintype (l : List Fˣ) : Fintype (QIndex l) := by
  induction l with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons a l ih =>
    letI : Fintype (QIndex l) := ih
    exact inferInstanceAs (Fintype (QIndex l ⊕ QIndex l))

/-- Coordinates of the pure part in the unshared slots, tensored with the shared form. -/
def PIndex (c : List Fˣ) : List Fˣ → Type
  | [] => Empty
  | _ :: l => PIndex c l ⊕ QIndex (l ++ c)

instance pIndexFintype (c l : List Fˣ) : Fintype (PIndex c l) := by
  induction l with
  | nil => exact inferInstanceAs (Fintype Empty)
  | cons a l ih =>
    letI : Fintype (PIndex c l) := ih
    exact inferInstanceAs (Fintype (PIndex c l ⊕ QIndex (l ++ c)))

def qCoeff : (l : List Fˣ) → QIndex l → Fˣ
  | [], _ => 1
  | a :: l, Sum.inl i => qCoeff l i
  | a :: l, Sum.inr i => a * qCoeff l i

def pCoeff (c : List Fˣ) : (l : List Fˣ) → PIndex c l → Fˣ
  | [], i => i.elim
  | a :: l, Sum.inl i => pCoeff c l i
  | a :: l, Sum.inr i => a * qCoeff (l ++ c) i

theorem card_QIndex (l : List Fˣ) : Fintype.card (QIndex l) = 2 ^ l.length := by
  induction l with
  | nil =>
    have h : Fintype.card (QIndex ([] : List Fˣ)) = Fintype.card Unit :=
      Fintype.card_congr (show QIndex ([] : List Fˣ) ≃ Unit from Equiv.refl _)
    exact h.trans Fintype.card_unit
  | cons a l ih =>
    change Fintype.card (QIndex l ⊕ QIndex l) = _
    rw [Fintype.card_sum, ih]
    simp only [List.length_cons, pow_succ]
    omega

theorem card_PIndex_add (c l : List Fˣ) :
    Fintype.card (PIndex c l) + 2 ^ c.length = 2 ^ (c.length + l.length) := by
  induction l with
  | nil =>
    have h : Fintype.card (PIndex c []) = 0 :=
      (Fintype.card_congr (show PIndex c [] ≃ Empty from Equiv.refl _)).trans Fintype.card_empty
    simp only [h, List.length_nil, Nat.add_zero, zero_add]
  | cons a l ih =>
    change Fintype.card (PIndex c l ⊕ QIndex (l ++ c)) + 2 ^ c.length = _
    rw [Fintype.card_sum, card_QIndex, List.length_append]
    have he : c.length + (a :: l).length = (c.length + l.length) + 1 := by
      simp [Nat.add_assoc]
    rw [he, pow_succ, Nat.add_comm l.length c.length]
    omega

theorem qdiag_mem : ∀ (l : List Fˣ) (v : QIndex l → F),
    (∑ i, (qCoeff l i : F) * v i ^ 2) ∈ Qv l := by
  intro l
  induction l with
  | nil =>
    intro v
    change (Unit → F) at v
    refine ⟨v (), ?_⟩
    change (∑ i : Unit, (1 : F) * v i ^ 2) = v () ^ 2
    simp
  | cons a l ih =>
    intro v
    let e : QIndex (a :: l) ≃ (QIndex l ⊕ QIndex l) := Equiv.refl _
    let w : (QIndex l ⊕ QIndex l) → F := fun i => v (e.symm i)
    refine ⟨_, ih (fun i => w (Sum.inl i)), _, ih (fun i => w (Sum.inr i)), ?_⟩
    calc
      (∑ i, (qCoeff (a :: l) i : F) * v i ^ 2) =
          ∑ i : QIndex l ⊕ QIndex l,
            ((Sum.elim (qCoeff l) (fun j => a * qCoeff l j) i : Fˣ) : F) * w i ^ 2 := by
        refine Fintype.sum_equiv e _ _ ?_
        intro i
        cases i <;> rfl
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Units.val_mul]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)

theorem pdiag_mem (c : List Fˣ) : ∀ (l : List Fˣ) (v : PIndex c l → F),
    (∑ i, (pCoeff c l i : F) * v i ^ 2) ∈ RPv c l := by
  intro l
  induction l with
  | nil =>
    intro v
    change _ = (0 : F)
    exact Finset.sum_empty
  | cons a l ih =>
    intro v
    let e : PIndex c (a :: l) ≃ (PIndex c l ⊕ QIndex (l ++ c)) := Equiv.refl _
    let w : (PIndex c l ⊕ QIndex (l ++ c)) → F := fun i => v (e.symm i)
    refine ⟨_, ih (fun i => w (Sum.inl i)), _, qdiag_mem (l ++ c) (fun i => w (Sum.inr i)), ?_⟩
    calc
      (∑ i, (pCoeff c (a :: l) i : F) * v i ^ 2) =
          ∑ i : PIndex c l ⊕ QIndex (l ++ c),
            ((Sum.elim (pCoeff c l) (fun j => a * qCoeff (l ++ c) j) i : Fˣ) : F) * w i ^ 2 := by
        refine Fintype.sum_equiv e _ _ ?_
        intro i
        cases i <;> rfl
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Units.val_mul]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by ring)

/-- A nonsingular diagonal quadratic form with a nonzero isotropic vector represents one. -/
theorem diag_one_of_isotropic {ι : Type*} [Fintype ι] (h2 : (2 : F) ≠ 0)
    (q : ι → Fˣ) (v : ι → F) (hv : v ≠ 0)
    (hz : ∑ i, (q i : F) * v i ^ 2 = 0) :
    ∃ w : ι → F, ∑ i, (q i : F) * w i ^ 2 = 1 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hk' : v k ≠ 0 := hk
  have hq : (q k : F) ≠ 0 := (q k).ne_zero
  let t : F := (1 - (q k : F)) / (2 * (q k : F) * v k)
  refine ⟨fun i => t * v i + if i = k then 1 else 0, ?_⟩
  have hterm : ∀ i, (q i : F) * (t * v i + if i = k then 1 else 0) ^ 2 =
      t ^ 2 * ((q i : F) * v i ^ 2) +
        (if i = k then 2 * t * (q k : F) * v k + (q k : F) else 0) := by
    intro i
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
    ← Finset.mul_sum, hz, mul_zero, zero_add, Finset.sum_ite_eq' Finset.univ k,
    if_pos (Finset.mem_univ k)]
  dsimp [t]
  field_simp
  ring

theorem pdiag_anisotropic (hi : ∃ i : F, i * i = -1) (h2 : (2 : F) ≠ 0)
    (c l : List Fˣ) (hne : S c * S l ≠ 0) (v : PIndex c l → F)
    (hz : ∑ i, (pCoeff c l i : F) * v i ^ 2 = 0) : v = 0 := by
  by_contra hv
  obtain ⟨w, hw⟩ := diag_one_of_isotropic h2 (pCoeff c l) v hv hz
  have hmem : ((1 : Fˣ) : F) ∈ RPv c l := by
    change (1 : F) ∈ RPv c l
    rw [← hw]
    exact pdiag_mem c l w
  obtain ⟨l', _, he⟩ := relative_slot hi c l 1 hmem
  exact hne (by simpa only [MilnorK.of_one, zero_mul] using he)

theorem common_dimension (m : ℕ) (c a b : List Fˣ)
    (ha : a.length = b.length) (hlen : c.length + a.length = m) (ht : 2 ≤ a.length) :
    2 ^ m < Fintype.card (PIndex c a ⊕ PIndex c b) := by
  have hA := card_PIndex_add c a
  have hB := card_PIndex_add c b
  rw [hlen] at hA
  rw [← ha, hlen] at hB
  have hp : 0 < 2 ^ c.length := by positivity
  have h4 : 4 * 2 ^ c.length ≤ 2 ^ m := by
    calc
      4 * 2 ^ c.length = 2 ^ (c.length + 2) := by rw [pow_add]; norm_num; omega
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Fintype.card_sum]
  omega

end OMA.PfK

namespace OMA.PfK

open MilnorK
open scoped BigOperators

variable {F : Type} [Field F]

theorem common_value (hi : ∃ i : F, i * i = -1) (h2 : (2 : F) ≠ 0) (m : ℕ)
    (hu : ∀ (ι : Type) [Fintype ι], 2 ^ m < Fintype.card ι → ∀ q : ι → F,
      ∃ v : ι → F, v ≠ 0 ∧ ∑ j, q j * v j ^ 2 = 0)
    (c a b : List Fˣ) (ha : a.length = b.length) (hlen : c.length + a.length = m)
    (ht : 2 ≤ a.length) (hA : S c * S a ≠ 0) (hB : S c * S b ≠ 0) :
    ∃ e : Fˣ, (e : F) ∈ RPv c a ∧ (e : F) ∈ RPv c b := by
  classical
  let q : (PIndex c a ⊕ PIndex c b) → F :=
    Sum.elim (fun i => (pCoeff c a i : F)) (fun i => -(pCoeff c b i : F))
  obtain ⟨v, hv, hz⟩ := hu (PIndex c a ⊕ PIndex c b) (common_dimension m c a b ha hlen ht) q
  let va : PIndex c a → F := fun i => v (Sum.inl i)
  let vb : PIndex c b → F := fun i => v (Sum.inr i)
  have heq : (∑ i, (pCoeff c a i : F) * va i ^ 2) = ∑ i, (pCoeff c b i : F) * vb i ^ 2 := by
    rw [Fintype.sum_sum_type] at hz
    simp only [q, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at hz
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg, va, vb] using hz)
  have hn : (∑ i, (pCoeff c a i : F) * va i ^ 2) ≠ 0 := by
    intro hzero
    have hva := pdiag_anisotropic hi h2 c a hA va hzero
    have hvb := pdiag_anisotropic hi h2 c b hB vb (heq.symm.trans hzero)
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun hva i
    | inr i => exact congrFun hvb i
  refine ⟨Units.mk0 _ hn, pdiag_mem c a va, ?_⟩
  change (∑ i, (pCoeff c a i : F) * va i ^ 2) ∈ RPv c b
  rw [heq]
  exact pdiag_mem c b vb

end OMA.PfK

namespace OMA.PfK

open MilnorK OMA.Artin2K

variable {F : Type*} [Field F]

theorem relative_merge (hi : ∃ i : F, i * i = -1) (m : ℕ)
    (hc : ∀ (c a b : List Fˣ), a.length = b.length → c.length + a.length = m →
      2 ≤ a.length → S c * S a ≠ 0 → S c * S b ≠ 0 →
      ∃ e : Fˣ, (e : F) ∈ RPv c a ∧ (e : F) ∈ RPv c b) :
    ∀ t : ℕ, 1 ≤ t → ∀ (c a b : List Fˣ), a.length = t → b.length = t →
      c.length + t = m → ∃ l : List Fˣ, l.length = t ∧
        S c * S l = S c * S a + S c * S b := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht c a b ha hb hlen
    by_cases ht0 : t = 0
    · subst t
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ha
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb
      refine ⟨[a * b], rfl, ?_⟩
      simp [S_cons, S_nil, of_mul, mul_add]
    by_cases hA : S c * S a = 0
    · exact ⟨b, hb, by rw [hA, zero_add]⟩
    by_cases hB : S c * S b = 0
    · exact ⟨a, ha, by rw [hB, add_zero]⟩
    obtain ⟨e, hea, heb⟩ := hc c a b (ha.trans hb.symm) (by omega)
      (by omega) hA hB
    obtain ⟨a', ha', hfactorA⟩ := relative_slot hi c a e hea
    obtain ⟨b', hb', hfactorB⟩ := relative_slot hi c b e heb
    let c' := c ++ [e]
    have hfactor (l : List Fˣ) : S c' * S l = of 2 e * (S c * S l) := by
      simp only [c', S_append, S_cons, S_nil, mul_one]
      rw [← (commute_S hi e c).eq, mul_assoc]
    have hlen' : c'.length + t = m := by
      simp only [c', List.length_append, List.length_singleton]
      omega
    obtain ⟨l, hl, hlS⟩ := ih (by omega) c' a' b' (by omega) (by omega) hlen'
    refine ⟨e :: l, by simp [hl], ?_⟩
    rw [shift_head hi, ← hfactor, hlS, hfactor, hfactor,
      ← hfactorA, ← hfactorB]

theorem one_mem_of_merge (m : ℕ) (hm : 0 < m)
    (hmerge : ∀ (a b : List Fˣ), a.length = m → b.length = m →
      ∃ l : List Fˣ, l.length = m ∧ S l = S a + S b) :
    1 ∈ symbolLengthBounds F 2 m := by
  intro x hx
  have hx' : ∃ l : List Fˣ, l.length = m ∧ x = S l := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      refine ⟨List.ofFn s, by simp, ?_⟩
      simp [symbol, S, List.map_ofFn, Function.comp_def]
    | zero =>
      refine ⟨1 :: List.replicate (m - 1) 1, by simp; omega, ?_⟩
      simp
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha, rfl⟩ := ihx
      obtain ⟨b, hb, rfl⟩ := ihy
      obtain ⟨l, hl, hS⟩ := hmerge a b ha hb
      exact ⟨l, hl, hS.symm⟩
    | neg x hx ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      exact ⟨l, hl, neg_eq_self _⟩
  obtain ⟨l, hl, rfl⟩ := hx'
  subst m
  refine ⟨1, le_rfl, fun _ => l.get, ?_⟩
  simp [symbol, S, ← List.map_ofFn, List.ofFn_get]

theorem one_mem_of_common (hi : ∃ i : F, i * i = -1) (m : ℕ) (hm : 0 < m)
    (hc : ∀ (c a b : List Fˣ), a.length = b.length → c.length + a.length = m →
      2 ≤ a.length → S c * S a ≠ 0 → S c * S b ≠ 0 →
      ∃ e : Fˣ, (e : F) ∈ RPv c a ∧ (e : F) ∈ RPv c b) :
    1 ∈ symbolLengthBounds F 2 m := by
  apply one_mem_of_merge m hm
  intro a b ha hb
  obtain ⟨l, hl, hS⟩ := relative_merge hi m hc m hm [] a b ha hb (by simp)
  exact ⟨l, hl, by simpa using hS⟩

end OMA.PfK

theorem OMA.solution :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R1_H3_R1.H1 := by
  intro m hm
  apply OMA.PfK.one_mem_of_common (OMA.PfK.sqrt_neg_one m) m (by omega)
  intro c a b ha hlen ht hA hB
  exact OMA.PfK.common_value (OMA.PfK.sqrt_neg_one m) (OMA.PfK.two_ne_zero' m) m
    (fun ι _ hι q => OMA.Artin2.isotropic_gen hι q) c a b ha hlen ht hA hB
