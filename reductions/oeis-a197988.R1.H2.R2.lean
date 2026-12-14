-- Credit: @MBimrose
import OMAReductions.R_oeis_a197988_R1
import Mathlib

-- Conditional bridge for step oeis-a197988.R1.H2: hypothesis H2 of reduction oeis-a197988.R1
--
-- This file is the step file `proofs/oeis-a197988.R1.H2.lean`, lifted into a reductions module
-- with its single
-- geometric obligation turned into an explicit HYPOTHESIS `Classification`.  Everything the
-- step file proved is proved here.  What it reduces the step to is the Brinkmann--Van Cleemput
-- reflection-strip classification in counting form:
--
--     Classification := for n > 0, canonical n = A n - A (n-1),
--
-- where `canonical n` counts isomorphism classes of 3-pentagon patches with boundary word
-- `boundary n` that admit a boundary reflection, and `A n` is the five-strip-family count.
-- The remaining mathematical content is a bijection between such classes and strip parameters
-- (peel the strip next to the reflection axis; glue two ordered strips along the axis).

namespace OMA.R_oeis_a197988_R1_H2_R2

open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise

private abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The boundary-symmetry subgroup appearing in the statement of H2. -/
private noncomputable def symm (n : ℕ) (c : Classes (boundary n)) : Subgroup S3 := by
  classical
  let M := c.out.val
  let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
      boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
  let corners (i : Fin 3) : Set (Fin M.size) :=
    let j := (2*n+1)*i.val
    let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
    let z := (face M ^ k) d
    {z,M.flip z}
  let D : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

variable {G : Type*} [Group G]

/-- Conjugation by `u` identifies the fixed cosets of `g` and `u*g*u⁻¹`. -/
private def fixedByConj (H : Subgroup G) (u g : G) :
    MulAction.fixedBy (G ⧸ H) g ≃ MulAction.fixedBy (G ⧸ H) (u * g * u⁻¹) where
  toFun x := ⟨u • (x : G ⧸ H), by
    have h : u • (x : G ⧸ H) ∈ u • MulAction.fixedBy (G ⧸ H) g :=
      Set.smul_mem_smul_set x.property
    rwa [MulAction.smul_fixedBy] at h⟩
  invFun x := ⟨u⁻¹ • (x : G ⧸ H), by
    have h : u⁻¹ • (x : G ⧸ H) ∈ u⁻¹ • MulAction.fixedBy (G ⧸ H) (u * g * u⁻¹) :=
      Set.smul_mem_smul_set x.property
    rw [MulAction.smul_fixedBy] at h
    have he : u⁻¹ * (u * g * u⁻¹) * (u⁻¹)⁻¹ = g := by group
    rwa [he] at h⟩
  left_inv x := by
    apply Subtype.ext
    simp [smul_smul]
  right_inv x := by
    apply Subtype.ext
    simp [smul_smul]

lemma transposition_eq (g : S3) (hg : g ≠ 1) (hgg : g * g = 1) :
    g = Equiv.swap (0 : Fin 3) 1 ∨ g = Equiv.swap (0 : Fin 3) 2 ∨
      g = Equiv.swap (1 : Fin 3) 2 := by
  revert g
  decide

/-- Any nonidentity involution of `S₃` has the same fixed-coset type as `(01)`. -/
private def fixedByReflection (H : Subgroup S3) (g : S3) (hg : g ≠ 1) (hgg : g * g = 1) :
    MulAction.fixedBy (S3 ⧸ H) g ≃
      MulAction.fixedBy (S3 ⧸ H) (Equiv.swap (0 : Fin 3) 1) := by
  classical
  by_cases h1 : g = Equiv.swap (0 : Fin 3) 1
  · subst g
    exact Equiv.refl _
  by_cases h2 : g = Equiv.swap (0 : Fin 3) 2
  · subst g
    have h := fixedByConj H (Equiv.swap (1 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1)
    have he : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap (0 : Fin 3) 2 := by decide
    rw [he] at h
    exact h.symm
  by_cases h3 : g = Equiv.swap (1 : Fin 3) 2
  · subst g
    have h := fixedByConj H (Equiv.swap (0 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1)
    have he : Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap (1 : Fin 3) 2 := by decide
    rw [he] at h
    exact h.symm
  · have hfalse : False := (transposition_eq g hg hgg).elim
      (fun h => h1 h) (fun h => h.elim (fun h => h2 h) (fun h => h3 h))
    exact hfalse.elim

/-- The reflection-fixed count is independent of the chosen reflection. -/
lemma card_sigma_fixed_reflection
    (S : (n : ℕ) → Classes (boundary n) → Subgroup S3)
    (n : ℕ) (g : S3) (hg : g ≠ 1) (hgg : g * g = 1) :
    Nat.card (Σ c, MulAction.fixedBy (S3 ⧸ S n c) g) =
      Nat.card (Σ c, MulAction.fixedBy (S3 ⧸ S n c) (Equiv.swap (0 : Fin 3) 1)) := by
  apply Nat.card_congr
  exact Equiv.sigmaCongrRight (fun c => fixedByReflection (S n c) g hg hgg)


namespace A197988W1

open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise

private abbrev S3 : Type := Equiv.Perm (Fin 3)

private noncomputable def symm (n : ℕ) (c : Classes (boundary n)) : Subgroup S3 := by
  classical
  let M := c.out.val
  let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
      boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
  let corners (i : Fin 3) : Set (Fin M.size) :=
    let j := (2*n+1)*i.val
    let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
    let z := (face M ^ k) d
    {z,M.flip z}
  let D : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

/-- The class has at least one reflection in its boundary symmetry group. -/
private def HasReflection (n : ℕ) (c : Classes (boundary n)) : Prop :=
  ∃ a ∈ symm n c, a ≠ 1 ∧ a * a = 1

private noncomputable def canonical (n : ℕ) : ℕ :=
  Nat.card {c : Classes (boundary n) // HasReflection n c}

private def w1_g : S3 := Equiv.swap (0 : Fin 3) 1

lemma w1_g_ne_one : w1_g ≠ 1 := by decide
lemma w1_g_mul_g : w1_g * w1_g = 1 := by decide
lemma w1_g_inv : w1_g⁻¹ = w1_g := by decide

private def w1HasInvolution (H : Subgroup S3) : Prop := ∃ a ∈ H, a ≠ 1 ∧ a * a = 1

lemma w1_conj_involution (a x : S3) (ha : a ≠ 1) (haa : a * a = 1) :
    x⁻¹ * a * x ≠ 1 ∧ (x⁻¹ * a * x) * (x⁻¹ * a * x) = 1 := by
  constructor
  · intro h
    apply ha
    calc a = x * (x⁻¹ * a * x) * x⁻¹ := by group
      _ = x * 1 * x⁻¹ := by rw [h]
      _ = 1 := by group
  · calc (x⁻¹ * a * x) * (x⁻¹ * a * x) = x⁻¹ * (a * a) * x := by group
      _ = x⁻¹ * 1 * x := by rw [haa]
      _ = 1 := by group

lemma w1_transposition_eq (a : S3) (ha : a ≠ 1) (haa : a * a = 1) :
    a = Equiv.swap (0 : Fin 3) 1 ∨ a = Equiv.swap (0 : Fin 3) 2 ∨
      a = Equiv.swap (1 : Fin 3) 2 := by
  revert a
  decide

lemma w1_centralizer_swap01 (u : S3) (hu : u * Equiv.swap (0 : Fin 3) 1 * u⁻¹ = Equiv.swap (0 : Fin 3) 1) :
    u = 1 ∨ u = Equiv.swap (0 : Fin 3) 1 := by
  revert u
  decide

lemma w1_centralizer_swap02 (u : S3) (hu : u * Equiv.swap (0 : Fin 3) 2 * u⁻¹ = Equiv.swap (0 : Fin 3) 2) :
    u = 1 ∨ u = Equiv.swap (0 : Fin 3) 2 := by
  revert u
  decide

lemma w1_centralizer_swap12 (u : S3) (hu : u * Equiv.swap (1 : Fin 3) 2 * u⁻¹ = Equiv.swap (1 : Fin 3) 2) :
    u = 1 ∨ u = Equiv.swap (1 : Fin 3) 2 := by
  revert u
  decide

lemma w1_centralizer_involution (t u : S3) (ht : t ≠ 1) (htt : t * t = 1)
    (hu : u * t * u⁻¹ = t) : u = 1 ∨ u = t := by
  rcases w1_transposition_eq t ht htt with rfl | rfl | rfl
  · exact w1_centralizer_swap01 u hu
  · exact w1_centralizer_swap02 u hu
  · exact w1_centralizer_swap12 u hu

lemma w1_fixed_iff (H : Subgroup S3) (x : S3) :
    w1_g • (x : S3 ⧸ H) = (x : S3 ⧸ H) ↔ x⁻¹ * w1_g * x ∈ H := by
  have hsm : (w1_g • (x : S3 ⧸ H)) = ((w1_g * x : S3) : S3 ⧸ H) := by
    simpa [smul_eq_mul] using (Quotient.smul_coe (H := H) w1_g x)
  rw [hsm, QuotientGroup.eq]
  simp [mul_inv_rev, w1_g_inv]

lemma w1_exists_conj (t : S3) (ht : t ≠ 1) (htt : t * t = 1) :
    ∃ u : S3, u⁻¹ * w1_g * u = t := by
  rcases w1_transposition_eq t ht htt with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap (1 : Fin 3) 2, by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩

lemma w1_card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma w1_hasInvolution_of_fixed (H : Subgroup S3) (q : fixedBy (S3 ⧸ H) w1_g) : w1HasInvolution H := by
  have hq0 : w1_g • (q : S3 ⧸ H) = (q : S3 ⧸ H) := by
    have := q.property
    rwa [MulAction.mem_fixedBy] at this
  have hq : w1_g • ((q.1.out : S3) : S3 ⧸ H) = ((q.1.out : S3) : S3 ⧸ H) := by
    calc w1_g • ((q.1.out : S3) : S3 ⧸ H) = w1_g • (q : S3 ⧸ H) := by rw [QuotientGroup.out_eq']
      _ = (q : S3 ⧸ H) := hq0
      _ = ((q.1.out : S3) : S3 ⧸ H) := by rw [QuotientGroup.out_eq']
  have hmem : q.1.out⁻¹ * w1_g * q.1.out ∈ H := (w1_fixed_iff H q.1.out).mp hq
  exact ⟨_, hmem, (w1_conj_involution w1_g q.1.out w1_g_ne_one w1_g_mul_g).1,
    (w1_conj_involution w1_g q.1.out w1_g_ne_one w1_g_mul_g).2⟩

lemma w1_fixedBy_nonempty_of_hasInvolution (H : Subgroup S3) (h : w1HasInvolution H) :
    Nonempty (fixedBy (S3 ⧸ H) w1_g) := by
  obtain ⟨t, htH, ht1, htt⟩ := h
  obtain ⟨u, hu⟩ := w1_exists_conj t ht1 htt
  refine ⟨⟨(u : S3 ⧸ H), ?_⟩⟩
  rw [MulAction.mem_fixedBy, w1_fixed_iff, hu]
  exact htH

lemma w1_two_dvd_card_of_involution {H : Subgroup S3} {t : S3}
    (ht : t ∈ H) (hne : t ≠ 1) (hsq : t * t = 1) : 2 ∣ Nat.card H := by
  have ho : orderOf t = 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    exact orderOf_eq_prime (p := 2) (by simpa [pow_two] using hsq) hne
  rw [← ho]
  exact H.orderOf_dvd_natCard ht

lemma w1_eq_of_involutions_of_card_two {H : Subgroup S3} (hH : Nat.card H = 2)
    {t1 t2 : S3} (h1 : t1 ∈ H) (h2 : t2 ∈ H)
    (hn1 : t1 ≠ 1) (hn2 : t2 ≠ 1) (hi1 : t1 * t1 = 1) (hi2 : t2 * t2 = 1) : t1 = t2 := by
  by_contra hne
  have hcard : 3 ≤ Nat.card H := by
    have hfin : (H : Set S3).Finite := Set.toFinite _
    have hsub : ({1, t1, t2} : Finset S3) ⊆ hfin.toFinset := by
      intro x hx
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact H.one_mem
      · exact h1
      · exact h2
    have hc1 : ({1, t1, t2} : Finset S3).card ≤ hfin.toFinset.card := Finset.card_le_card hsub
    have hc2 : hfin.toFinset.card = Nat.card H := by
      rw [← Nat.card_eq_card_finite_toFinset hfin]
      rfl
    have hc3 : ({1, t1, t2} : Finset S3).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨1, t1, t2, Ne.symm hn1, Ne.symm hn2, hne, rfl⟩
    omega
  omega

lemma w1_fixedBy_subsingleton (H : Subgroup S3) : Subsingleton (fixedBy (S3 ⧸ H) w1_g) := by
  constructor
  intro q1 q2
  apply Subtype.ext
  have hmem (q : fixedBy (S3 ⧸ H) w1_g) : q.1.out⁻¹ * w1_g * q.1.out ∈ H := by
    have hq : w1_g • ((q.1.out : S3) : S3 ⧸ H) = ((q.1.out : S3) : S3 ⧸ H) := by
      have hp := q.property
      rw [MulAction.mem_fixedBy] at hp
      calc w1_g • ((q.1.out : S3) : S3 ⧸ H) = w1_g • (q : S3 ⧸ H) := by rw [QuotientGroup.out_eq']
        _ = (q : S3 ⧸ H) := hp
        _ = ((q.1.out : S3) : S3 ⧸ H) := by rw [QuotientGroup.out_eq']
    exact (w1_fixed_iff H q.1.out).mp hq
  have h1 : q1.1.out⁻¹ * w1_g * q1.1.out ∈ H := hmem q1
  have h2 : q2.1.out⁻¹ * w1_g * q2.1.out ∈ H := hmem q2
  have hne1 : q1.1.out⁻¹ * w1_g * q1.1.out ≠ 1 := (w1_conj_involution w1_g q1.1.out w1_g_ne_one w1_g_mul_g).1
  have hne2 : q2.1.out⁻¹ * w1_g * q2.1.out ≠ 1 := (w1_conj_involution w1_g q2.1.out w1_g_ne_one w1_g_mul_g).1
  have hsq1 : (q1.1.out⁻¹ * w1_g * q1.1.out) * (q1.1.out⁻¹ * w1_g * q1.1.out) = 1 :=
    (w1_conj_involution w1_g q1.1.out w1_g_ne_one w1_g_mul_g).2
  have hsq2 : (q2.1.out⁻¹ * w1_g * q2.1.out) * (q2.1.out⁻¹ * w1_g * q2.1.out) = 1 :=
    (w1_conj_involution w1_g q2.1.out w1_g_ne_one w1_g_mul_g).2
  by_cases htop : H = ⊤
  · haveI : Subsingleton (S3 ⧸ H) := by
      rw [htop]
      exact QuotientGroup.subsingleton_quotient_top
    apply Subsingleton.elim
  · have hcard2 : Nat.card H = 2 := by
      have hdiv : Nat.card H ∣ 6 := by
        rw [← w1_card_S3]
        exact H.card_subgroup_dvd_card
      have h2d : 2 ∣ Nat.card H := w1_two_dvd_card_of_involution h1 hne1 hsq1
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hle : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
      have hne6 : Nat.card H ≠ 6 := by
        intro h6
        exact htop (by
          apply Subgroup.eq_top_of_card_eq
          rw [w1_card_S3, h6])
      interval_cases h : Nat.card H
      · norm_num at h2d
      · rfl
      · norm_num at h2d
      · norm_num at hdiv
      · norm_num at h2d
      · omega
    have ht_eq : q1.1.out⁻¹ * w1_g * q1.1.out = q2.1.out⁻¹ * w1_g * q2.1.out :=
      w1_eq_of_involutions_of_card_two hcard2 h1 h2 hne1 hne2 hsq1 hsq2
    have hu : (q2.1.out⁻¹ * q1.1.out) * (q1.1.out⁻¹ * w1_g * q1.1.out) *
        (q2.1.out⁻¹ * q1.1.out)⁻¹ = q1.1.out⁻¹ * w1_g * q1.1.out := by
      calc (q2.1.out⁻¹ * q1.1.out) * (q1.1.out⁻¹ * w1_g * q1.1.out) *
            (q2.1.out⁻¹ * q1.1.out)⁻¹ = q2.1.out⁻¹ * w1_g * q2.1.out := by group
        _ = q1.1.out⁻¹ * w1_g * q1.1.out := ht_eq.symm
    have hcentral := w1_centralizer_involution (q1.1.out⁻¹ * w1_g * q1.1.out) (q2.1.out⁻¹ * q1.1.out)
      hne1 hsq1 hu
    have huH : q2.1.out⁻¹ * q1.1.out ∈ H := by
      rcases hcentral with h | h
      · rw [h]; exact H.one_mem
      · rw [h]; exact h1
    have hinv : (q2.1.out⁻¹ * q1.1.out)⁻¹ ∈ H := H.inv_mem huH
    rw [show q1.1 = ((q1.1.out : S3) : S3 ⧸ H) from (QuotientGroup.out_eq' q1.1).symm,
        show q2.1 = ((q2.1.out : S3) : S3 ⧸ H) from (QuotientGroup.out_eq' q2.1).symm,
        QuotientGroup.eq]
    simpa [mul_assoc] using hinv

private noncomputable def w1_fixedBy_equiv_plift (H : Subgroup S3) :
    fixedBy (S3 ⧸ H) w1_g ≃ PLift (w1HasInvolution H) := by
  letI : Subsingleton (fixedBy (S3 ⧸ H) w1_g) := w1_fixedBy_subsingleton H
  exact equivOfSubsingletonOfSubsingleton
    (fun q => ⟨w1_hasInvolution_of_fixed H q⟩)
    (fun h => (w1_fixedBy_nonempty_of_hasInvolution H h.down).some)


theorem fixed_count (n : ℕ) :
    Nat.card (Σ c : Classes (boundary n),
      MulAction.fixedBy (S3 ⧸ symm n c) (Equiv.swap (0 : Fin 3) 1)) =
      canonical n := by
  apply Nat.card_congr
  exact (Equiv.sigmaCongrRight (fun c =>
      w1_fixedBy_equiv_plift (symm n c))).trans
    (Equiv.sigmaPLiftEquivSubtype (fun c => HasReflection n c))

end A197988W1

namespace A197988W2

open PowerSeries

/-- Candidate reflection count: values for n=1,...,12 are 1,3,2,7,5,10,7,15,8,19,11,22. -/
private def reflectionCount (n : ℕ) : ℕ :=
  match n % 6 with
  | 0 => 2*n - 2
  | 1 => n
  | 2 => 2*n - 1
  | 3 => n - 1
  | 4 => 2*n - 1
  | _ => n

theorem reflectionCount_zero : reflectionCount 0 = 0 := by
  decide

private def a (n : ℕ) : ℚ := (reflectionCount n : ℚ)

private def L (n : ℕ) : ℚ :=
  a n + a (n-1) - a (n-2) - 2 * a (n-3) - a (n-4) + a (n-5) + a (n-6)

lemma a_zero : a 0 = 0 := by
  unfold a
  rw [reflectionCount_zero]
  norm_num

lemma rc_shift_nat (n : ℕ) (hn : 1 ≤ n) :
    reflectionCount (n+6) = reflectionCount n + (if n % 2 = 0 then 12 else 6) := by
  have hm : (n+6) % 6 = n % 6 := Nat.add_mod_right n 6
  simp only [reflectionCount, hm]
  have hr : n % 6 < 6 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 6 <;> by_cases hp : n % 2 = 0 <;> simp [hp] <;> omega

lemma a_shift (n : ℕ) (hn : 1 ≤ n) :
    a (n+6) = a n + (if n % 2 = 0 then (12:ℚ) else 6) := by
  unfold a
  exact_mod_cast rc_shift_nat n hn

private def s (k : ℕ) : ℚ := if k % 2 = 0 then 12 else 6

lemma bracket (n : ℕ) (hn : 7 ≤ n) :
    s n + s (n-1) - s (n-2) - 2 * s (n-3) - s (n-4) + s (n-5) + s (n-6) = 0 := by
  unfold s
  by_cases hp : n % 2 = 0
  · have h0 : n % 2 = 0 := by omega
    have h1 : (n-1) % 2 = 1 := by omega
    have h2 : (n-2) % 2 = 0 := by omega
    have h3 : (n-3) % 2 = 1 := by omega
    have h4 : (n-4) % 2 = 0 := by omega
    have h5 : (n-5) % 2 = 1 := by omega
    have h6 : (n-6) % 2 = 0 := by omega
    simp only [h0,h1,h2,h3,h4,h5,h6]
    norm_num
  · have h0 : n % 2 = 1 := by omega
    have h1 : (n-1) % 2 = 0 := by omega
    have h2 : (n-2) % 2 = 1 := by omega
    have h3 : (n-3) % 2 = 0 := by omega
    have h4 : (n-4) % 2 = 1 := by omega
    have h5 : (n-5) % 2 = 0 := by omega
    have h6 : (n-6) % 2 = 1 := by omega
    simp only [h0,h1,h2,h3,h4,h5,h6]
    norm_num

lemma L_shift (n : ℕ) (hn : 7 ≤ n) : L (n+6) = L n := by
  have hkey : ∀ j : ℕ, j ≤ 6 → a ((n+6) - j) = a (n-j) + s (n-j) := by
    intro j hj
    have e : (n+6) - j = (n-j) + 6 := by omega
    rw [e, a_shift (n-j) (by omega)]
    rfl
  have h0 : a (n+6) = a n + s n := by
    have := hkey 0 (by norm_num)
    simpa using this
  unfold L
  rw [h0, hkey 1 (by norm_num), hkey 2 (by norm_num),
    hkey 3 (by norm_num), hkey 4 (by norm_num), hkey 5 (by norm_num), hkey 6 (by norm_num)]
  have hb := bracket n hn
  linear_combination hb

lemma sum_range_eq_of_zero (f : ℕ → ℚ) (n : ℕ)
    (h7 : ∀ j, 7 ≤ j → f j = 0) (hn : ∀ j, n < j → f j = 0) :
    ∑ j ∈ Finset.range (n+1), f j = ∑ j ∈ Finset.range 7, f j := by
  have h1 : ∑ j ∈ Finset.range (n+1), f j = ∑ j ∈ Finset.range (max (n+1) 7), f j := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))
    intro j hj hjnot
    exact hn j (by simp at hjnot; omega)
  have h2 : ∑ j ∈ Finset.range 7, f j = ∑ j ∈ Finset.range (max (n+1) 7), f j := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _))
    intro j hj hjnot
    exact h7 j (by simp at hjnot; omega)
  rw [h1, ← h2]

lemma coeff_mul_fin (b e : ℕ → ℚ) (hb : b 0 = 0) (he : ∀ j, 7 ≤ j → e j = 0) (n : ℕ) :
    coeff n (PowerSeries.mk b * PowerSeries.mk e) = ∑ j ∈ Finset.range 7, b (n - j) * e j := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => b i * e k)]
  have hrefl : (∑ k ∈ Finset.range (n+1), b k * e (n-k)) =
      ∑ j ∈ Finset.range (n+1), b (n-j) * e j := by
    rw [← Finset.sum_range_reflect (fun j => b (n-j) * e j) (n+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self hk']
  rw [hrefl]
  exact sum_range_eq_of_zero (fun j => b (n-j) * e j) n
    (fun j hj => by simp [he j hj])
    (fun j hj => by simp [Nat.sub_eq_zero_of_le (le_of_lt hj), hb])

private noncomputable def Dp : Polynomial ℚ :=
  1 + Polynomial.X - Polynomial.X^2 - (Polynomial.X^3 + Polynomial.X^3) - Polynomial.X^4 + Polynomial.X^5 + Polynomial.X^6

lemma Dp_coeff_zero : ∀ j, 7 ≤ j → Dp.coeff j = 0 := by
  intro j hj
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  have h1' : (1:ℕ) ≠ j := by omega
  have h2 : j ≠ 2 := by omega
  have h3 : j ≠ 3 := by omega
  have h4 : j ≠ 4 := by omega
  have h5 : j ≠ 5 := by omega
  have h6 : j ≠ 6 := by omega
  unfold Dp
  simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one, h0, h1', h2, h3, h4, h5, h6]

lemma hD_mk : ((1-X)^2*(1+X)^2*(1+X+X^2) : PowerSeries ℚ) =
    PowerSeries.mk (fun j => Dp.coeff j) := by
  have hE : (Dp : PowerSeries ℚ) = PowerSeries.mk (fun j => Dp.coeff j) := rfl
  rw [← hE]
  unfold Dp
  push_cast
  ring

lemma Dp_coeff_0 : Dp.coeff 0 = 1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma Dp_coeff_1 : Dp.coeff 1 = 1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma Dp_coeff_2 : Dp.coeff 2 = -1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma Dp_coeff_3 : Dp.coeff 3 = -2 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num

lemma Dp_coeff_4 : Dp.coeff 4 = -1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma Dp_coeff_5 : Dp.coeff 5 = 1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma Dp_coeff_6 : Dp.coeff 6 = 1 := by
  unfold Dp; simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

lemma coeff_formula (n : ℕ) :
    coeff n (PowerSeries.mk a * ((1-X)^2*(1+X)^2*(1+X+X^2) : PowerSeries ℚ)) = L n := by
  rw [hD_mk, coeff_mul_fin a (fun j => Dp.coeff j) a_zero Dp_coeff_zero n]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Dp_coeff_0, Dp_coeff_1, Dp_coeff_2, Dp_coeff_3, Dp_coeff_4, Dp_coeff_5, Dp_coeff_6]
  simp only [Nat.sub_zero]
  unfold L
  ring

lemma L_eq_zero : ∀ n : ℕ, 7 ≤ n → L n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 13 with h | h
    · interval_cases n <;> norm_num [L, a, reflectionCount]
    · have h1 : L (n - 6) = 0 := ih (n-6) (by omega) (by omega)
      have h2 : L ((n-6) + 6) = L (n-6) := L_shift (n-6) (by omega)
      have e : (n-6) + 6 = n := by omega
      rw [e] at h2
      rw [h2]
      exact h1

lemma coeff_N (n : ℕ) :
    coeff n (X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) : PowerSeries ℚ)
      = (if n = 1 then (1:ℚ) else 0) + (if n = 2 then 4 else 0) + (if n = 3 then 4 else 0)
        + (if n = 4 then 4 else 0) + (if n = 5 then 3 else 0) + (if n = 6 then 2 else 0) := by
  have hN : (X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) : PowerSeries ℚ)
      = X + (X^2+X^2+X^2+X^2) + (X^3+X^3+X^3+X^3) + (X^4+X^4+X^4+X^4)
        + (X^5+X^5+X^5) + (X^6+X^6) := by
    ring
  rw [hN]
  simp only [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]
  split_ifs <;> ring

theorem reflection_series :
    (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else (reflectionCount n : ℚ)) *
        ((1-X)^2*(1+X)^2*(1+X+X^2)) =
      X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) := by
  have hS : (PowerSeries.mk fun n : ℕ => if n = 0 then 0 else (reflectionCount n : ℚ))
      = PowerSeries.mk a := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h : n = 0
    · subst h; unfold a; rw [reflectionCount_zero]; norm_num
    · rw [if_neg h]; rfl
  rw [hS]
  ext n
  rw [coeff_formula n, coeff_N]
  by_cases hn : n ≤ 6
  · interval_cases n <;> norm_num [L, a, reflectionCount]
  · have hn7 : 7 ≤ n := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    simp only [h1, h2, h3, h4, h5, h6, if_false]
    rw [L_eq_zero n hn7]
    ring

end A197988W2

namespace A197988W3

/-- Number of nonnegative integer solutions of `s+a*v0+b*v1+c*v2=n`. -/
private noncomputable def C3 (a b c s n : ℕ) : ℕ :=
  Nat.card {v : Fin 3 → ℕ // s + a * v 0 + b * v 1 + c * v 2 = n}

/-- Number of nonnegative integer solutions of `s+a*v0+b*v1=n`. -/
private noncomputable def C2 (a b s n : ℕ) : ℕ :=
  Nat.card {v : Fin 2 → ℕ // s + a * v 0 + b * v 1 = n}

/-- The five strip families, with their multiplicities. -/
private noncomputable def A (n : ℕ) : ℕ :=
  2*C3 2 2 1 2 n + 2*C3 3 2 1 5 n + C3 1 1 3 1 n +
    C3 3 1 1 4 n + C2 3 1 3 n

/-- Candidate reflection count: values for n=1,...,12 are 1,3,2,7,5,10,7,15,8,19,11,22. -/
private def reflectionCount (n : ℕ) : ℕ :=
  match n % 6 with
  | 0 => 2*n - 2
  | 1 => n
  | 2 => 2*n - 1
  | 3 => n - 1
  | 4 => 2*n - 1
  | _ => n

/-- Number of nonnegative integer solutions of `a*x+b*y ≤ M`. -/
private noncomputable def Pab (a b M : ℕ) : ℕ := {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ M}.ncard

/-- Number of nonnegative integer solutions of `a*x+b*y = m`. -/
private noncomputable def Rab (a b m : ℕ) : ℕ := {p : ℕ × ℕ | a * p.1 + b * p.2 = m}.ncard

/-- The first difference of `A`, in closed form, for `n ≥ 6`. -/
private noncomputable def stepCount (n : ℕ) : ℕ :=
  2 * Rab 2 2 (n - 2) + 2 * Rab 3 2 (n - 5) + Rab 3 1 (n - 1) + Rab 3 1 (n - 4) +
    (Rab 3 1 (n - 3) - Rab 3 1 (n - 4))

/-! ### Finiteness of the counting sets -/

lemma finite_le (a b M : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ({p : ℕ × ℕ | a * p.1 + b * p.2 ≤ M} : Set (ℕ × ℕ)).Finite := by
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.range (M + 1) ×ˢ Finset.range (M + 1))) ?_
  intro p hp
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp ⊢
  have h1 : p.1 ≤ a * p.1 := Nat.le_mul_of_pos_left p.1 ha
  have h2 : p.2 ≤ b * p.2 := Nat.le_mul_of_pos_left p.2 hb
  omega

lemma finite_eq (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ({p : ℕ × ℕ | a * p.1 + b * p.2 = m} : Set (ℕ × ℕ)).Finite := by
  refine (finite_le a b m ha hb).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  omega

lemma Pab_succ (a b M : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Pab a b (M + 1) = Pab a b M + Rab a b (M + 1) := by
  have hunion : {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ M + 1}
      = {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ M}
        ∪ {p : ℕ × ℕ | a * p.1 + b * p.2 = M + 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hd : Disjoint {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ M}
      {p : ℕ × ℕ | a * p.1 + b * p.2 = M + 1} := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [Set.mem_ofPred_eq] at hp hq
    omega
  rw [Pab, Rab, hunion,
    Set.ncard_union_eq hd (finite_le a b M ha hb) (finite_eq a b (M + 1) ha hb)]
  simp only [Pab]

lemma mul_eq_zero_of_pos {a b : ℕ} (ha : 0 < a) (h : a * b = 0) : b = 0 := by
  rcases Nat.mul_eq_zero.mp h with h' | h'
  · omega
  · exact h'

lemma Pab_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Pab a b 0 = 1 := by
  have h : {p : ℕ × ℕ | a * p.1 + b * p.2 ≤ 0} = {((0, 0) : ℕ × ℕ)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hp
      have h1 : a * p.1 = 0 := by omega
      have h2 : b * p.2 = 0 := by omega
      exact Prod.ext (mul_eq_zero_of_pos ha h1) (mul_eq_zero_of_pos hb h2)
    · rintro rfl
      omega
  rw [Pab, h]
  simp

lemma Rab_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Rab a b 0 = 1 := by
  have h : {p : ℕ × ℕ | a * p.1 + b * p.2 = 0} = {((0, 0) : ℕ × ℕ)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hp
      have h1 : a * p.1 = 0 := by omega
      have h2 : b * p.2 = 0 := by omega
      exact Prod.ext (mul_eq_zero_of_pos ha h1) (mul_eq_zero_of_pos hb h2)
    · rintro rfl
      omega
  rw [Rab, h]
  simp

/-! ### Closed forms for `Rab` -/

lemma Rab31_form (t r : ℕ) (hr : r < 3) : Rab 3 1 (3 * t + r) = t + 1 := by
  have h : (Set.Iic t : Set ℕ).ncard
      = ({p : ℕ × ℕ | 3 * p.1 + 1 * p.2 = 3 * t + r}).ncard := by
    refine Set.ncard_congr (fun j _ => ((j, 3 * t + r - 3 * j) : ℕ × ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hj ⊢
      omega
    · intro j₁ _ j₂ _ hh
      simp only [Prod.mk.injEq] at hh
      omega
    · rintro ⟨p1, p2⟩ hp
      simp only [Set.mem_ofPred_eq] at hp
      refine ⟨p1, ?_, ?_⟩
      · simp only [Set.mem_Iic]
        omega
      · show ((p1, 3 * t + r - 3 * p1) : ℕ × ℕ) = (p1, p2)
        rw [Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
  rw [Rab, ← h]
  simp

lemma Rab22_even (t : ℕ) : Rab 2 2 (2 * t) = t + 1 := by
  have h : (Set.Iic t : Set ℕ).ncard
      = ({p : ℕ × ℕ | 2 * p.1 + 2 * p.2 = 2 * t}).ncard := by
    refine Set.ncard_congr (fun j _ => ((j, t - j) : ℕ × ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hj ⊢
      omega
    · intro j₁ _ j₂ _ hh
      simp only [Prod.mk.injEq] at hh
      omega
    · rintro ⟨p1, p2⟩ hp
      simp only [Set.mem_ofPred_eq] at hp
      refine ⟨p1, ?_, ?_⟩
      · simp only [Set.mem_Iic]
        omega
      · show ((p1, t - p1) : ℕ × ℕ) = (p1, p2)
        rw [Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
  rw [Rab, ← h]
  simp

lemma Rab22_odd (t : ℕ) : Rab 2 2 (2 * t + 1) = 0 := by
  rw [Rab, ← Nat.card_coe_set_eq, Nat.card_eq_zero]
  refine Or.inl ⟨fun p => ?_⟩
  have hp : 2 * p.1.1 + 2 * p.1.2 = 2 * t + 1 := p.2
  omega

lemma Rab31_succ (m : ℕ) : Rab 3 1 m ≤ Rab 3 1 (m + 1) := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r : ℕ, r < 3 ∧ m = 3 * t + r := by
    refine ⟨m / 3, m % 3, by omega, ?_⟩
    have h := Nat.div_add_mod' m 3
    rw [mul_comm] at h
    omega
  interval_cases r
  · have e : 3 * t + 0 + 1 = 3 * t + 1 := by omega
    rw [e, Rab31_form t 0 (by norm_num), Rab31_form t 1 (by norm_num)]
    try omega
  · have e : 3 * t + 1 + 1 = 3 * t + 2 := by omega
    rw [e, Rab31_form t 1 (by norm_num), Rab31_form t 2 (by norm_num)]
    try omega
  · have e : 3 * t + 2 + 1 = 3 * (t + 1) + 0 := by omega
    rw [e, Rab31_form t 2 (by norm_num), Rab31_form (t + 1) 0 (by norm_num)]
    omega

/-! ### Closed forms for `Rab 3 2` -/

/-- Solutions of `3x + 2y = 6t + 2c` (`c ≤ 2`) are indexed by `x = 2j`, `j ≤ t`. -/
lemma rab32_even (t c : ℕ) (hc : c ≤ 2) : Rab 3 2 (6 * t + 2 * c) = t + 1 := by
  have key : (Set.Iic t).ncard
      = {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c}.ncard :=
    Set.ncard_congr (s := Set.Iic t)
      (t := {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c})
      (fun j _ => (2 * j, 3 * t + c - 3 * j))
      (by
        rintro j hj
        simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hj ⊢
        omega)
      (by
        rintro a b ha hb hab
        simp only [Prod.mk.injEq] at hab
        omega)
      (by
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_ofPred_eq] at hxy
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
        · refine ⟨k, ?_, ?_⟩
          · show k ≤ t
            omega
          · exact Prod.ext rfl (by omega)
        · omega)
  show {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c}.ncard = t + 1
  rw [← key, Set.ncard_Iic_nat]

/-- The odd index set `{j | 3j+1 ≤ 3t}` has `t` elements. -/
lemma rab32_dom_zero (t : ℕ) : {j : ℕ | 3 * j + 1 ≤ 3 * t}.ncard = t := by
  have h : {j : ℕ | 3 * j + 1 ≤ 3 * t} = Set.Iio t := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor <;> intro hh <;> omega
  rw [h, Set.ncard_Iio_nat]

/-- The odd index set `{j | 3j+1 ≤ 3t+c}` has `t+1` elements for `1 ≤ c ≤ 2`. -/
lemma rab32_dom_pos (t c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ 2) :
    {j : ℕ | 3 * j + 1 ≤ 3 * t + c}.ncard = t + 1 := by
  have h : {j : ℕ | 3 * j + 1 ≤ 3 * t + c} = Set.Iic t := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor <;> intro hh <;> omega
  rw [h, Set.ncard_Iic_nat]

/-- Solutions of `3x + 2y = 6t + 2c + 1` (`c ≤ 2`) are indexed by `x = 2j+1`,
`3j+1 ≤ 3t+c`. -/
lemma rab32_odd (t c : ℕ) (hc : c ≤ 2) :
    Rab 3 2 (6 * t + 2 * c + 1) = t + (if c = 0 then 0 else 1) := by
  have key : {j : ℕ | 3 * j + 1 ≤ 3 * t + c}.ncard
      = {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c + 1}.ncard :=
    Set.ncard_congr (s := {j : ℕ | 3 * j + 1 ≤ 3 * t + c})
      (t := {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c + 1})
      (fun j _ => (2 * j + 1, 3 * t + c - 1 - 3 * j))
      (by
        rintro j hj
        simp only [Set.mem_ofPred_eq] at hj ⊢
        omega)
      (by
        rintro a b ha hb hab
        simp only [Prod.mk.injEq] at hab
        omega)
      (by
        rintro ⟨x, y⟩ hxy
        simp only [Set.mem_ofPred_eq] at hxy
        obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
        · omega
        · refine ⟨k, ?_, ?_⟩
          · show 3 * k + 1 ≤ 3 * t + c
            omega
          · exact Prod.ext rfl (by omega))
  show {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 = 6 * t + 2 * c + 1}.ncard
      = t + (if c = 0 then 0 else 1)
  rw [← key]
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : {j : ℕ | 3 * j + 1 ≤ 3 * t + 0}.ncard = t := by
      have hset : {j : ℕ | 3 * j + 1 ≤ 3 * t + 0} = {j : ℕ | 3 * j + 1 ≤ 3 * t} := by
        simp only [Nat.add_zero]
      rw [hset]
      exact rab32_dom_zero t
    rw [h0]
    simp
  · rw [rab32_dom_pos t c (by omega) hc]
    simp [hc0]

theorem Rab32_form (t r : ℕ) (hr : r < 6) :
    Rab 3 2 (6 * t + r) = t + (if r = 1 then 0 else 1) := by
  rcases r with _ | _ | _ | _ | _ | _ | r
  · simpa using rab32_even t 0 (by norm_num)
  · simpa using rab32_odd t 0 (by norm_num)
  · simpa using rab32_even t 1 (by norm_num)
  · simpa using rab32_odd t 1 (by norm_num)
  · simpa using rab32_even t 2 (by norm_num)
  · simpa using rab32_odd t 2 (by norm_num)
  · omega

/-- `Rab 3 2` at `6t`, without the conditional. -/
lemma Rab32_eq0 (t : ℕ) : Rab 3 2 (6 * t + 0) = t + 1 := by
  simpa using Rab32_form t 0 (by norm_num)

lemma Rab32_eq1 (t : ℕ) : Rab 3 2 (6 * t + 1) = t := by
  simpa using Rab32_form t 1 (by norm_num)

lemma Rab32_eq2 (t : ℕ) : Rab 3 2 (6 * t + 2) = t + 1 := by
  simpa using Rab32_form t 2 (by norm_num)

lemma Rab32_eq3 (t : ℕ) : Rab 3 2 (6 * t + 3) = t + 1 := by
  simpa using Rab32_form t 3 (by norm_num)

lemma Rab32_eq4 (t : ℕ) : Rab 3 2 (6 * t + 4) = t + 1 := by
  simpa using Rab32_form t 4 (by norm_num)

lemma Rab32_eq5 (t : ℕ) : Rab 3 2 (6 * t + 5) = t + 1 := by
  simpa using Rab32_form t 5 (by norm_num)

/-! ### Relating `C3`, `C2` to the two-variable counts -/

lemma C3_eq_zero (a b c s n : ℕ) (h : n < s) : C3 a b c s n = 0 := by
  rw [C3, Nat.card_eq_zero]
  refine Or.inl ⟨fun v => ?_⟩
  have hv : s + a * v.1 0 + b * v.1 1 + c * v.1 2 = n := v.2
  omega

lemma C2_eq_zero (a b s n : ℕ) (h : n < s) : C2 a b s n = 0 := by
  rw [C2, Nat.card_eq_zero]
  refine Or.inl ⟨fun v => ?_⟩
  have hv : s + a * v.1 0 + b * v.1 1 = n := v.2
  omega

lemma C2_shift (a b s n : ℕ) (hs : s ≤ n) : C2 a b s n = Rab a b (n - s) := by
  rw [C2, Rab]
  refine Nat.card_congr
    ⟨fun v => ⟨(v.1 0, v.1 1), ?_⟩,
      fun p => ⟨fun i : Fin 2 => if i = 0 then p.1.1 else p.1.2, ?_⟩, ?_, ?_⟩
  · have hv : s + a * v.1 0 + b * v.1 1 = n := v.2
    show a * (v.1 0) + b * (v.1 1) = n - s
    omega
  · have hp : a * p.1.1 + b * p.1.2 = n - s := p.2
    show s + a * ((fun i : Fin 2 => if i = 0 then p.1.1 else p.1.2) 0)
      + b * ((fun i : Fin 2 => if i = 0 then p.1.1 else p.1.2) 1) = n
    simp
    omega
  · intro v
    apply Subtype.ext
    funext i
    fin_cases i <;> simp
  · intro p
    apply Subtype.ext
    show (((fun i : Fin 2 => if i = 0 then p.1.1 else p.1.2) 0,
      (fun i : Fin 2 => if i = 0 then p.1.1 else p.1.2) 1) : ℕ × ℕ) = p
    simp

lemma C3_shift (a b s n : ℕ) (hs : s ≤ n) : C3 a b 1 s n = Pab a b (n - s) := by
  rw [C3, Pab]
  refine Nat.card_congr
    ⟨fun v => ⟨(v.1 0, v.1 1), ?_⟩,
      fun p => ⟨fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2, ?_⟩, ?_, ?_⟩
  · have hv : s + a * v.1 0 + b * v.1 1 + 1 * v.1 2 = n := v.2
    show a * (v.1 0) + b * (v.1 1) ≤ n - s
    omega
  · have hp : a * p.1.1 + b * p.1.2 ≤ n - s := p.2
    show s + a * ((fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2) 0)
      + b * ((fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2) 1)
      + 1 * ((fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2) 2) = n
    simp
    omega
  · intro v
    apply Subtype.ext
    funext i
    have hv : s + a * v.1 0 + b * v.1 1 + 1 * v.1 2 = n := v.2
    fin_cases i <;> simp <;> omega
  · intro p
    apply Subtype.ext
    show (((fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2) 0,
      (fun i : Fin 3 => if i = 0 then p.1.1 else
        if i = 1 then p.1.2 else n - s - a * p.1.1 - b * p.1.2) 1) : ℕ × ℕ) = p
    simp

/-- Swap the two end coordinates of `Fin 3`. -/
private def swapEnd : Equiv (Fin 3) (Fin 3) := Equiv.swap 0 2

lemma swapEnd_zero : swapEnd 0 = 2 := by decide

lemma swapEnd_one : swapEnd 1 = 1 := by decide

lemma swapEnd_two : swapEnd 2 = 0 := by decide

lemma C3_swap (a b c s n : ℕ) : C3 a b c s n = C3 c b a s n := by
  rw [C3, C3]
  refine Nat.card_congr
    ⟨fun v => ⟨fun i => v.1 (swapEnd i),
        show s + c * (fun i => v.1 (swapEnd i)) 0 + b * (fun i => v.1 (swapEnd i)) 1
          + a * (fun i => v.1 (swapEnd i)) 2 = n from by
          have hv : s + a * v.1 0 + b * v.1 1 + c * v.1 2 = n := v.2
          simp only [swapEnd_zero, swapEnd_one, swapEnd_two]
          omega⟩,
      fun v => ⟨fun i => v.1 (swapEnd i),
        show s + a * (fun i => v.1 (swapEnd i)) 0 + b * (fun i => v.1 (swapEnd i)) 1
          + c * (fun i => v.1 (swapEnd i)) 2 = n from by
          have hv : s + c * v.1 0 + b * v.1 1 + a * v.1 2 = n := v.2
          simp only [swapEnd_zero, swapEnd_one, swapEnd_two]
          omega⟩,
      ?_, ?_⟩
  · intro v
    apply Subtype.ext
    funext i
    show v.1 (swapEnd (swapEnd i)) = v.1 i
    rw [show swapEnd (swapEnd i) = i from Equiv.swap_apply_self 0 2 i]
  · intro v
    apply Subtype.ext
    funext i
    show v.1 (swapEnd (swapEnd i)) = v.1 i
    rw [show swapEnd (swapEnd i) = i from Equiv.swap_apply_self 0 2 i]

/-! ### Small values of the counting functions -/

lemma Pab22_0 : Pab 2 2 0 = 1 := by
  have h : {p : ℕ × ℕ | 2 * p.1 + 2 * p.2 ≤ 0}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2 ≤ 0)
          (Finset.range 1 ×ˢ (Finset.range 1))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab22_1 : Pab 2 2 1 = 1 := by
  have h : {p : ℕ × ℕ | 2 * p.1 + 2 * p.2 ≤ 1}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2 ≤ 1)
          (Finset.range 1 ×ˢ (Finset.range 1))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab22_2 : Pab 2 2 2 = 3 := by
  have h : {p : ℕ × ℕ | 2 * p.1 + 2 * p.2 ≤ 2}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2 ≤ 2)
          (Finset.range 2 ×ˢ (Finset.range 2))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab22_3 : Pab 2 2 3 = 3 := by
  have h : {p : ℕ × ℕ | 2 * p.1 + 2 * p.2 ≤ 3}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2 ≤ 3)
          (Finset.range 2 ×ˢ (Finset.range 2))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab32_0 : Pab 3 2 0 = 1 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 2 * p.2 ≤ 0}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 2 * p.2 ≤ 0)
          (Finset.range 1 ×ˢ (Finset.range 1))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab31_0 : Pab 3 1 0 = 1 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 ≤ 0}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 ≤ 0)
          (Finset.range 1 ×ˢ (Finset.range 1))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab31_1 : Pab 3 1 1 = 2 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 ≤ 1}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 ≤ 1)
          (Finset.range 1 ×ˢ (Finset.range 2))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab31_2 : Pab 3 1 2 = 3 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 ≤ 2}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 ≤ 2)
          (Finset.range 1 ×ˢ (Finset.range 3))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab31_3 : Pab 3 1 3 = 5 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 ≤ 3}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 ≤ 3)
          (Finset.range 2 ×ˢ (Finset.range 4))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Pab31_4 : Pab 3 1 4 = 7 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 ≤ 4}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 ≤ 4)
          (Finset.range 2 ×ˢ (Finset.range 5))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Pab, h, Set.ncard_coe_finset]
  decide

lemma Rab31_0 : Rab 3 1 0 = 1 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 = 0}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 = 0)
          (Finset.range 1 ×ˢ (Finset.range 1))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Rab, h, Set.ncard_coe_finset]
  decide

lemma Rab31_1 : Rab 3 1 1 = 1 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 = 1}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 = 1)
          (Finset.range 1 ×ˢ (Finset.range 2))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Rab, h, Set.ncard_coe_finset]
  decide

lemma Rab31_2 : Rab 3 1 2 = 1 := by
  have h : {p : ℕ × ℕ | 3 * p.1 + 1 * p.2 = 2}
      = ↑(Finset.filter (fun p : ℕ × ℕ => 3 * p.1 + 1 * p.2 = 2)
          (Finset.range 1 ×ˢ (Finset.range 3))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [Rab, h, Set.ncard_coe_finset]
  decide


/-! ### Values of `A` at `n = 0, …, 5` -/

lemma A0_eq : A 0 = 0 := by
  unfold A
  rw [C3_eq_zero 2 2 1 2 0 (by norm_num), C3_eq_zero 3 2 1 5 0 (by norm_num),
    C3_eq_zero 1 1 3 1 0 (by norm_num), C3_eq_zero 3 1 1 4 0 (by norm_num),
    C2_eq_zero 3 1 3 0 (by norm_num)]
  try norm_num

lemma A1_eq : A 1 = 1 := by
  unfold A
  rw [C3_eq_zero 2 2 1 2 1 (by norm_num), C3_eq_zero 3 2 1 5 1 (by norm_num),
    C3_swap 1 1 3 1 1, C3_shift 3 1 1 1 (by norm_num),
    C3_eq_zero 3 1 1 4 1 (by norm_num), C2_eq_zero 3 1 3 1 (by norm_num)]
  try norm_num [Pab31_0]

lemma A2_eq : A 2 = 4 := by
  unfold A
  rw [C3_shift 2 2 2 2 (by norm_num), C3_eq_zero 3 2 1 5 2 (by norm_num),
    C3_swap 1 1 3 1 2, C3_shift 3 1 1 2 (by norm_num),
    C3_eq_zero 3 1 1 4 2 (by norm_num), C2_eq_zero 3 1 3 2 (by norm_num)]
  try norm_num [Pab22_0, Pab31_1]

lemma A3_eq : A 3 = 6 := by
  unfold A
  rw [C3_shift 2 2 2 3 (by norm_num), C3_eq_zero 3 2 1 5 3 (by norm_num),
    C3_swap 1 1 3 1 3, C3_shift 3 1 1 3 (by norm_num),
    C3_eq_zero 3 1 1 4 3 (by norm_num), C2_shift 3 1 3 3 (by norm_num)]
  try norm_num [Pab22_1, Pab31_2, Rab31_0]

lemma A4_eq : A 4 = 13 := by
  unfold A
  rw [C3_shift 2 2 2 4 (by norm_num), C3_eq_zero 3 2 1 5 4 (by norm_num),
    C3_swap 1 1 3 1 4, C3_shift 3 1 1 4 (by norm_num), C3_shift 3 1 4 4 (by norm_num),
    C2_shift 3 1 3 4 (by norm_num)]
  try norm_num [Pab22_2, Pab31_3, Pab31_0, Rab31_1]

lemma A5_eq : A 5 = 18 := by
  unfold A
  rw [C3_shift 2 2 2 5 (by norm_num), C3_shift 3 2 5 5 (by norm_num),
    C3_swap 1 1 3 1 5, C3_shift 3 1 1 5 (by norm_num), C3_shift 3 1 4 5 (by norm_num),
    C2_shift 3 1 3 5 (by norm_num)]
  try norm_num [Pab22_3, Pab32_0, Pab31_4, Pab31_1, Rab31_2]

/-! ### First differences of the five families -/

lemma C3_step1 (a b s n : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : s + 1 ≤ n) :
    C3 a b 1 s n = C3 a b 1 s (n - 1) + Rab a b (n - s) := by
  have h1 : C3 a b 1 s n = Pab a b (n - s) := C3_shift a b s n (by omega)
  have h2 : C3 a b 1 s (n - 1) = Pab a b (n - 1 - s) := by
    exact C3_shift a b s (n - 1) (by omega)
  have e1 : n - 1 - s = n - s - 1 := by omega
  rw [h1, h2, e1]
  have hp := Pab_succ a b (n - s - 1) ha hb
  have e2 : n - s - 1 + 1 = n - s := by omega
  rw [e2] at hp
  exact hp

lemma C3_step3 (n : ℕ) (hn : 2 ≤ n) :
    C3 1 1 3 1 n = C3 1 1 3 1 (n - 1) + Rab 3 1 (n - 1) := by
  have h1 : C3 1 1 3 1 n = Pab 3 1 (n - 1) := by
    rw [C3_swap 1 1 3 1 n]
    exact C3_shift 3 1 1 n (by omega)
  have h2 : C3 1 1 3 1 (n - 1) = Pab 3 1 (n - 1 - 1) := by
    rw [C3_swap 1 1 3 1 (n - 1)]
    exact C3_shift 3 1 1 (n - 1) (by omega)
  rw [h1, h2]
  have hp := Pab_succ 3 1 (n - 1 - 1) (by norm_num) (by norm_num)
  have e2 : n - 1 - 1 + 1 = n - 1 := by omega
  rw [e2] at hp
  exact hp

lemma C2_step (n : ℕ) (hn : 4 ≤ n) :
    C2 3 1 3 n = C2 3 1 3 (n - 1) + (Rab 3 1 (n - 3) - Rab 3 1 (n - 4)) := by
  rw [C2_shift 3 1 3 n (by omega), C2_shift 3 1 3 (n - 1) (by omega)]
  have e : n - 1 - 3 = n - 4 := by omega
  rw [e]
  have hle : Rab 3 1 (n - 4) ≤ Rab 3 1 (n - 3) := by
    have h := Rab31_succ (n - 4)
    rw [show n - 4 + 1 = n - 3 from by omega] at h
    exact h
  exact (Nat.add_sub_cancel' hle).symm

lemma A_step (n : ℕ) (hn : 6 ≤ n) : A n = A (n - 1) + stepCount n := by
  have h1 := C3_step1 2 2 2 n (by norm_num) (by norm_num) (by omega)
  have h2 := C3_step1 3 2 5 n (by norm_num) (by norm_num) (by omega)
  have h3 := C3_step3 n (by omega)
  have h4 := C3_step1 3 1 4 n (by norm_num) (by norm_num) (by omega)
  have h5 := C2_step n (by omega)
  unfold A stepCount
  rw [h1, h2, h3, h4, h5]
  omega

/-! ### The first difference equals the reflection count -/

lemma stepCount_eq (n : ℕ) (hn : 6 ≤ n) : stepCount n = reflectionCount n := by
  obtain ⟨k, d, hd, rfl⟩ : ∃ k d : ℕ, d < 6 ∧ n = 6 * k + d := by
    refine ⟨n / 6, n % 6, by omega, ?_⟩
    have h := Nat.div_add_mod' n 6
    rw [mul_comm] at h
    omega
  interval_cases d
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 0) % 6 = 0 := by
      rw [Nat.mul_add_mod 6 k 0]
    have e1 : 6 * k + 0 - 2 = 2 * (3 * k - 1) := by omega
    have e2 : 6 * k + 0 - 5 = 6 * (k - 1) + 1 := by omega
    have e3 : 6 * k + 0 - 1 = 3 * (2 * k - 1) + 2 := by omega
    have e4 : 6 * k + 0 - 4 = 3 * (2 * k - 2) + 2 := by omega
    have e5 : 6 * k + 0 - 3 = 3 * (2 * k - 1) + 0 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_even (3 * k - 1), Rab32_eq1 (k - 1),
      Rab31_form (2 * k - 1) 2 (by norm_num), Rab31_form (2 * k - 2) 2 (by norm_num),
      Rab31_form (2 * k - 1) 0 (by norm_num)]
    omega
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 1) % 6 = 1 := by
      rw [Nat.mul_add_mod 6 k 1]
    have e1 : 6 * k + 1 - 2 = 2 * (3 * k - 1) + 1 := by omega
    have e2 : 6 * k + 1 - 5 = 6 * (k - 1) + 2 := by omega
    have e3 : 6 * k + 1 - 1 = 3 * (2 * k) + 0 := by omega
    have e4 : 6 * k + 1 - 4 = 3 * (2 * k - 1) + 0 := by omega
    have e5 : 6 * k + 1 - 3 = 3 * (2 * k - 1) + 1 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_odd (3 * k - 1), Rab32_eq2 (k - 1),
      Rab31_form (2 * k) 0 (by norm_num), Rab31_form (2 * k - 1) 0 (by norm_num),
      Rab31_form (2 * k - 1) 1 (by norm_num)]
    omega
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 2) % 6 = 2 := by
      rw [Nat.mul_add_mod 6 k 2]
    have e1 : 6 * k + 2 - 2 = 2 * (3 * k) := by omega
    have e2 : 6 * k + 2 - 5 = 6 * (k - 1) + 3 := by omega
    have e3 : 6 * k + 2 - 1 = 3 * (2 * k) + 1 := by omega
    have e4 : 6 * k + 2 - 4 = 3 * (2 * k - 1) + 1 := by omega
    have e5 : 6 * k + 2 - 3 = 3 * (2 * k - 1) + 2 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_even (3 * k), Rab32_eq3 (k - 1),
      Rab31_form (2 * k) 1 (by norm_num), Rab31_form (2 * k - 1) 1 (by norm_num),
      Rab31_form (2 * k - 1) 2 (by norm_num)]
    omega
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 3) % 6 = 3 := by
      rw [Nat.mul_add_mod 6 k 3]
    have e1 : 6 * k + 3 - 2 = 2 * (3 * k) + 1 := by omega
    have e2 : 6 * k + 3 - 5 = 6 * (k - 1) + 4 := by omega
    have e3 : 6 * k + 3 - 1 = 3 * (2 * k) + 2 := by omega
    have e4 : 6 * k + 3 - 4 = 3 * (2 * k - 1) + 2 := by omega
    have e5 : 6 * k + 3 - 3 = 3 * (2 * k) + 0 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_odd (3 * k), Rab32_eq4 (k - 1),
      Rab31_form (2 * k) 2 (by norm_num), Rab31_form (2 * k - 1) 2 (by norm_num),
      Rab31_form (2 * k) 0 (by norm_num)]
    omega
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 4) % 6 = 4 := by
      rw [Nat.mul_add_mod 6 k 4]
    have e1 : 6 * k + 4 - 2 = 2 * (3 * k + 1) := by omega
    have e2 : 6 * k + 4 - 5 = 6 * (k - 1) + 5 := by omega
    have e3 : 6 * k + 4 - 1 = 3 * (2 * k + 1) + 0 := by omega
    have e4 : 6 * k + 4 - 4 = 3 * (2 * k) + 0 := by omega
    have e5 : 6 * k + 4 - 3 = 3 * (2 * k) + 1 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_even (3 * k + 1), Rab32_eq5 (k - 1),
      Rab31_form (2 * k + 1) 0 (by norm_num), Rab31_form (2 * k) 0 (by norm_num),
      Rab31_form (2 * k) 1 (by norm_num)]
    omega
  · have hk : 1 ≤ k := by omega
    have hmod : (6 * k + 5) % 6 = 5 := by
      rw [Nat.mul_add_mod 6 k 5]
    have e1 : 6 * k + 5 - 2 = 2 * (3 * k + 1) + 1 := by omega
    have e2 : 6 * k + 5 - 5 = 6 * k + 0 := by omega
    have e3 : 6 * k + 5 - 1 = 3 * (2 * k + 1) + 1 := by omega
    have e4 : 6 * k + 5 - 4 = 3 * (2 * k) + 1 := by omega
    have e5 : 6 * k + 5 - 3 = 3 * (2 * k) + 2 := by omega
    simp only [stepCount, reflectionCount, hmod, e1, e2, e3, e4, e5,
      Rab22_odd (3 * k + 1), Rab32_eq0 k,
      Rab31_form (2 * k + 1) 1 (by norm_num), Rab31_form (2 * k) 1 (by norm_num),
      Rab31_form (2 * k) 2 (by norm_num)]
    omega

/-! ### The two target theorems -/

theorem A_zero : A 0 = 0 := A0_eq

theorem strip_count (n : ℕ) (hn : 0 < n) :
    A (n-1) + reflectionCount n = A n := by
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n
    · show A 0 + reflectionCount 1 = A 1
      rw [A0_eq, A1_eq]
      decide
    · show A 1 + reflectionCount 2 = A 2
      rw [A1_eq, A2_eq]
      decide
    · show A 2 + reflectionCount 3 = A 3
      rw [A2_eq, A3_eq]
      decide
    · show A 3 + reflectionCount 4 = A 4
      rw [A3_eq, A4_eq]
      decide
    · show A 4 + reflectionCount 5 = A 5
      rw [A4_eq, A5_eq]
      decide
  · rw [A_step n h, stepCount_eq n h]

end A197988W3

/-! ### The one remaining obligation: the reflection-strip classification

Everything else in this file is proved: the first H2 conjunct (a nonidentity
involution of `S₃` is a transposition, all three have the same fixed-coset type,
`Nat.card` of the fixed-coset fibre is one exactly when the class admits a
reflection), the closed form `A197988W2.reflectionCount`, and the rational
identity `A197988W2.reflection_series` (coefficient extraction plus `ring`).

The single remaining gap is geometric: the number of *classes* whose boundary
symmetry group contains a nonidentity involution must equal the number of
reflection-strip configurations, i.e. the first difference of the five strip
families.  This is the coefficient form of the Brinkmann--Van Cleemput
canonical-patch / reflection-strip classification (Van Cleemput's thesis,
Definitions 6.2.1 and 6.2.3 and Corollary 6.3.26; DOI 10.1016/j.dam.2011.06.014):
the reflection axis cuts a reflection-symmetric canonical patch into two ordered
strips, and each of the five strip families contributes the counts
`2*C3 2 2 1 2`, `2*C3 3 2 1 5`, `C3 1 1 3 1`, `C3 3 1 1 4`, `C2 3 1 3`.

It is isolated below as a *named* statement so that the remaining case can be attacked directly
without touching the rest of the development.  Its statement is exactly
`canonical n = A n - A (n-1)`; `A197988W3.strip_count` then identifies the right
side with the closed form `A197988W2.reflectionCount`, and
`A197988W2.reflection_series` closes the generating function.

To discharge it one must produce, for each `n`, a bijection
`{c : Classes (boundary n) // HasReflection n c} ≃ stripParams n`, where
`stripParams n` is the disjoint union of the five solution sets whose `Nat.card`
values are the five `C3`/`C2` terms of `A`: the inverse maps are "peel the strip
next to the reflection axis and read off the three strip lengths" and "glue two
copies of an ordered strip pair along the axis fracture".  The easy half
(strips → a patch with a reflection, distinct parameters → nonisomorphic
classes) is constructive; the hard half is that every reflection-symmetric
canonical patch arises that way, i.e. that peeling preserves `IsPatch`
(connectivity, no extra component, the three-pentagon and face-count conditions,
the boundary word `boundary n`) — see NOTES/plan in
`NOTES-oeis-a197988.R1.H2.md` in this repo. -/

/-- H1, the constructive half of the Brinkmann--Van Cleemput reflection-strip
classification: distinct strip parameters give nonisomorphic reflection-symmetric
canonical patches, so there are at least as many such classes as strip configurations. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → A197988W3.A n - A197988W3.A (n-1) ≤ A197988W1.canonical n

/-- H2, the peeling half of the same classification: every reflection-symmetric canonical
patch arises by gluing two ordered reflection strips along the axis, so there are at most as
many such classes as strip configurations. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → A197988W1.canonical n ≤ A197988W3.A n - A197988W3.A (n-1)

/-- The first-difference form, convenient for the assembly: reflection-fixed
canonical patches are counted by the first difference of the five strip
families.  This is `canonical_eq_strip_diff` plus `strip_count`, not a second
obligation. -/
theorem canonical_strip (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    A197988W1.canonical n + A197988W3.A (n-1) = A197988W3.A n := by
  have hdiff : A197988W1.canonical n = A197988W3.A n - A197988W3.A (n-1) :=
    Nat.le_antisymm (h2 n hn) (h1 n hn)
  have hstrip := A197988W3.strip_count n hn
  omega

theorem canonical_value (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    A197988W1.canonical n = A197988W2.reflectionCount n := by
  apply Nat.add_left_cancel (n := A197988W3.A (n-1))
  calc
    A197988W3.A (n-1) + A197988W1.canonical n =
        A197988W1.canonical n + A197988W3.A (n-1) := Nat.add_comm _ _
    _ = A197988W3.A n := canonical_strip h1 h2 n hn
    _ = A197988W3.A (n-1) + A197988W2.reflectionCount n := by
      have h := A197988W3.strip_count n hn
      change A197988W3.A (n-1) + A197988W3.reflectionCount n =
        A197988W3.A n at h
      exact h.symm



open OMA.S_oeis_a197988 in
/-- The conditional bridge: the classification hypothesis discharges hypothesis H2 of the
reduction `oeis-a197988.R1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a197988_R1.H2 := by
  intro h1 h2
  classical
  unfold OMA.R_oeis_a197988_R1.H2
  dsimp only
  refine ⟨A197988W2.reflectionCount, ?_, ?_⟩
  · intro n hn g hg hgg
    change Nat.card (Σ c : Classes (boundary n),
      MulAction.fixedBy (S3 ⧸ symm n c) g) = _
    calc
      Nat.card (Σ c : Classes (boundary n),
        MulAction.fixedBy (S3 ⧸ symm n c) g) =
          Nat.card (Σ c : Classes (boundary n),
            MulAction.fixedBy (S3 ⧸ symm n c) g) := rfl
      _ = Nat.card (Σ c : Classes (boundary n),
            MulAction.fixedBy (S3 ⧸ symm n c)
              (Equiv.swap (0 : Fin 3) 1)) :=
        card_sigma_fixed_reflection symm n g hg hgg
      _ = A197988W1.canonical n :=
        A197988W1.fixed_count n
      _ = A197988W2.reflectionCount n :=
        canonical_value h1 h2 n hn
  · exact A197988W2.reflection_series

end OMA.R_oeis_a197988_R1_H2_R2
