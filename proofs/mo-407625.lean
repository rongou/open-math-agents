import OMAStatements.S_mo_407625

/-
Crux. For every finite subgroup P of the unit quaternions with -1 in P and
with elements a and b in P satisfying a*b ≠ b*a, for every Sylow 2-subgroup
S of P, there exists a subgroup H of S with H ≠ S such that for every s in S,
if s is outside H then s squared equals -1 in the unit quaternions.
-/


namespace OMA
namespace TT

open scoped Matrix
open Quaternion

abbrev Q := Quaternion ℝ
abbrev UQ := ↥(unitary Q)

lemma norm_coordinates (a : UQ) :
    (a : Q).re ^ 2 + (a : Q).imI ^ 2 + (a : Q).imJ ^ 2 + (a : Q).imK ^ 2 = 1 := by
  have h := congrArg (fun z : Q => z.re) a.property.1
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_one] at h
  linear_combination h

def unitOfCoordinates (a : Q)
    (ha : a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1) : UQ :=
  ⟨a, by
    constructor <;> apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star,
        imK_star, re_one, imI_one, imJ_one, imK_one] <;> nlinarith [ha]⟩

lemma unit_inv (a : UQ) : ((a⁻¹ : UQ) : Q) = star (a : Q) := by
  rw [Unitary.coe_inv]
  exact inv_eq_of_mul_eq_one_right a.property.2

lemma neg_one_ne_one : (-1 : UQ) ≠ 1 := by
  intro h
  have hr := congrArg (fun a : UQ => (a : Q).re) h
  norm_num [Unitary.coe_neg] at hr

lemma sq_eq_neg_one_iff (a : UQ) : a ^ 2 = -1 ↔ (a : Q).re = 0 := by
  rw [pow_two]
  constructor
  · intro h
    have hr := congrArg (fun a : UQ => (a : Q).re) h
    change ((a : Q) * (a : Q)).re = ((-1 : UQ) : Q).re at hr
    simp only [Unitary.coe_neg, Submonoid.coe_one, re_neg, re_one, re_mul] at hr
    nlinarith [norm_coordinates a]
  · intro h
    apply Subtype.ext
    change (a : Q) * (a : Q) = ((-1 : UQ) : Q)
    rw [Unitary.coe_neg]
    apply Quaternion.ext <;>
      simp only [Submonoid.coe_one, re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg,
        re_one, imI_one, imJ_one, imK_one, h] <;> nlinarith [norm_coordinates a]

lemma sq_eq_one {a : UQ} (ha : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  rw [pow_two] at ha
  have h : (a : Q) * (a : Q) = 1 := congrArg Subtype.val ha
  have he : ((a : Q) - 1) * ((a : Q) + 1) = 0 := by
    rw [sub_mul, mul_add, h, mul_one, one_mul, add_comm (1 : Q), sub_self]
  rcases mul_eq_zero.mp he with ho | hn
  · left
    exact Subtype.ext (sub_eq_zero.mp ho)
  · right
    apply Subtype.ext
    rw [Unitary.coe_neg]
    exact eq_neg_of_add_eq_zero_left hn

lemma commute_coordinates (a b : Q) : Commute a b ↔
    a.imI * b.imJ = a.imJ * b.imI ∧
    a.imJ * b.imK = a.imK * b.imJ ∧
    a.imK * b.imI = a.imI * b.imK := by
  constructor
  · intro h
    have hi := congrArg (fun q : Q => q.imI) h.eq
    have hj := congrArg (fun q : Q => q.imJ) h.eq
    have hk := congrArg (fun q : Q => q.imK) h.eq
    simp only [imI_mul, imJ_mul, imK_mul] at hi hj hk
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨hi, hj, hk⟩
    show a * b = b * a
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;>
      nlinarith

def IsRealQ (a : Q) : Prop := a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0

lemma imag_proportional {a b : Q} (ha : ¬ IsRealQ a) (hab : Commute a b) :
    ∃ t : ℝ, b.imI = t * a.imI ∧ b.imJ = t * a.imJ ∧ b.imK = t * a.imK := by
  obtain ⟨hij, hjk, hki⟩ := (commute_coordinates a b).mp hab
  by_cases hi : a.imI = 0
  · by_cases hj : a.imJ = 0
    · have hk : a.imK ≠ 0 := fun h => ha ⟨hi, hj, h⟩
      refine ⟨b.imK / a.imK, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith
    · refine ⟨b.imJ / a.imJ, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith
  · refine ⟨b.imI / a.imI, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

lemma commute_of_commute {a b c : Q} (ha : ¬ IsRealQ a)
    (hb : Commute a b) (hc : Commute a c) : Commute b c := by
  obtain ⟨s, si, sj, sk⟩ := imag_proportional ha hb
  obtain ⟨t, ti, tj, tk⟩ := imag_proportional ha hc
  rw [commute_coordinates, si, sj, sk, ti, tj, tk]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma unit_real_iff (a : UQ) : IsRealQ (a : Q) ↔ a = 1 ∨ a = -1 := by
  constructor
  · rintro ⟨hi, hj, hk⟩
    apply sq_eq_one
    rw [pow_two]
    apply Subtype.ext
    change (a : Q) * (a : Q) = 1
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_one, imI_one, imJ_one, imK_one,
        hi, hj, hk] <;> nlinarith [norm_coordinates a]
  · rintro (rfl | rfl) <;> simp [IsRealQ, Unitary.coe_neg]

lemma commute_neg_one (a : UQ) : Commute (-1) a := by
  show (-1 : UQ) * a = a * (-1 : UQ)
  apply Subtype.ext
  change ((-1 : UQ) : Q) * (a : Q) = (a : Q) * ((-1 : UQ) : Q)
  simp [Unitary.coe_neg]

lemma neg_one_mul (a : UQ) : (-1) * a = -a := by
  apply Subtype.ext
  change ((-1 : UQ) : Q) * (a : Q) = ((-a : UQ) : Q)
  simp [Unitary.coe_neg]

lemma neg_ne_self_unit (a : UQ) : -a ≠ a := by
  rw [← neg_one_mul]
  intro h
  exact neg_one_ne_one (mul_right_cancel (h.trans (one_mul a).symm))

lemma quaternion_sum_sq_pos {q : Q} (hq : q ≠ 0) :
    0 < q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  by_contra! h
  apply hq
  apply Quaternion.ext <;>
    simp only [re_zero, imI_zero, imJ_zero, imK_zero] <;>
    nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

noncomputable def normalized (q : Q) (hq : q ≠ 0) : UQ := by
  let s := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
  let d := Real.sqrt s
  have hs : 0 < s := quaternion_sum_sq_pos hq
  have hd : d ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hds : d ^ 2 = s := Real.sq_sqrt hs.le
  refine unitOfCoordinates (d⁻¹ • q) ?_
  simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul]
  field_simp
  linear_combination -hds

lemma normalized_commute {q x : Q} (hq : q ≠ 0) (h : Commute q x) :
    Commute (normalized q hq : Q) x := by
  unfold normalized unitOfCoordinates
  exact h.smul_left _

lemma normalized_mul_eq {q a b : Q} (hq : q ≠ 0) (h : q * a = b * q) :
    (normalized q hq : Q) * a = b * (normalized q hq : Q) := by
  unfold normalized unitOfCoordinates
  rw [smul_mul_assoc, mul_smul_comm, h]

def qi : UQ := unitOfCoordinates ⟨0, 1, 0, 0⟩ (by norm_num)
def qj : UQ := unitOfCoordinates ⟨0, 0, 1, 0⟩ (by norm_num)

lemma pure_conjugate_aux {a b : UQ} (ha : a ^ 2 = -1) (hb : b ^ 2 = -1)
    (hab : a ≠ -b) : ∃ u : UQ, a * u = u * b := by
  have han : (a : Q) + (b : Q) ≠ 0 := by
    intro h
    apply hab
    apply Subtype.ext
    rw [Unitary.coe_neg]
    exact eq_neg_of_add_eq_zero_left h
  rw [pow_two] at ha hb
  have ha' : (a : Q) * (a : Q) = -1 := by
    simpa only [Unitary.coe_neg, Submonoid.coe_mul, Submonoid.coe_one] using congrArg Subtype.val ha
  have hb' : (b : Q) * (b : Q) = -1 := by
    simpa only [Unitary.coe_neg, Submonoid.coe_mul, Submonoid.coe_one] using congrArg Subtype.val hb
  refine ⟨normalized _ han, Subtype.ext ?_⟩
  symm
  exact normalized_mul_eq han (by rw [add_mul, mul_add, ha', hb', add_comm])

lemma pure_conjugate {a b : UQ} (ha : a ^ 2 = -1) (hb : b ^ 2 = -1) :
    ∃ u : UQ, a * u = u * b := by
  by_cases hab : a = -b
  · have hI : qi ^ 2 = -1 := (sq_eq_neg_one_iff qi).2 rfl
    have hJ : qj ^ 2 = -1 := (sq_eq_neg_one_iff qj).2 rfl
    have hi : qi ≠ qj := by
      intro h
      have h' := congrArg (fun q : UQ => (q : Q).imI) h
      norm_num [qi, qj, unitOfCoordinates] at h'
    have hi' : qi ≠ -qj := by
      intro h
      have h' := congrArg (fun q : UQ => (q : Q).imI) h
      change (1 : ℝ) = ((-qj : UQ) : Q).imI at h'
      rw [Unitary.coe_neg, imI_neg] at h'
      norm_num [qj, unitOfCoordinates] at h'
    have step (c : UQ) (hc : c ^ 2 = -1) (hca : a ≠ -c)
        (hcb : c ≠ -b) : ∃ u : UQ, a * u = u * b := by
      obtain ⟨u, hu⟩ := pure_conjugate_aux ha hc hca
      obtain ⟨v, hv⟩ := pure_conjugate_aux hc hb hcb
      exact ⟨u * v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩
    by_cases h₁ : a = -qi ∨ qi = -b
    · have hq : qi = b ∨ qi = -b := by
        rcases h₁ with h₁ | h₁
        · left
          rw [hab] at h₁
          simpa using h₁.symm
        · exact Or.inr h₁
      have hjb : qj ≠ b ∧ qj ≠ -b := by
        rcases hq with hn | hn
        · subst b
          exact ⟨Ne.symm hi, fun h => hi' (by rw [h, neg_neg])⟩
        · have hbq : b = -qi := by rw [hn, neg_neg]
          rw [hbq]
          simpa using And.intro (fun h : qj = -qi => hi' (by rw [h, neg_neg])) (Ne.symm hi)
      exact step qj hJ (fun h => hjb.1 (by simpa [hab] using h.symm)) hjb.2
    · exact step qi hI (fun h => h₁ (Or.inl h)) (fun h => h₁ (Or.inr h))
  · exact pure_conjugate_aux ha hb hab

end TT
end OMA


namespace OMA.TT

open scoped BigOperators
open MulAction

lemma proper_subgroups_avoid {G : Type*} [Group G] (H K : Subgroup G)
    (hH : H ≠ ⊤) (hK : K ≠ ⊤) : ∃ g : G, g ∉ H ∧ g ∉ K := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ H := by
    simpa [Subgroup.eq_top_iff'] using hH
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ K := by
    simpa [Subgroup.eq_top_iff'] using hK
  by_cases haK : a ∈ K
  · by_cases hbH : b ∈ H
    · refine ⟨a * b, ?_, ?_⟩
      · intro hab
        exact ha (by simpa using H.mul_mem hab (H.inv_mem hbH))
      · intro hab
        exact hb (by simpa [mul_assoc] using K.mul_mem (K.inv_mem haK) hab)
    · exact ⟨b, hbH, hb⟩
  · exact ⟨a, ha, haK⟩

lemma exists_small_stabilizer {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype X] [Nonempty X]
    (e : G) (he : e ≠ 1) (hefix : ∀ x : X, e • x = x)
    (hfix : ∀ g : G, g ≠ 1 → g ≠ e → Nat.card (fixedBy X g) = 2)
    (hstab : ∀ x : X, 4 ≤ Nat.card (stabilizer G x) ∧
        2 ∣ Nat.card (stabilizer G x))
    (hproper : ∀ x : X, stabilizer G x ≠ ⊤) :
    ∃ x : X, Nat.card (stabilizer G x) = 4 := by
  classical
  by_contra! h
  let Ω := orbitRel.Quotient G X
  letI : Fintype Ω := Fintype.ofFinite Ω
  letI (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  letI (w : Ω) : Fintype (orbit G w.out) := Fintype.ofFinite _
  letI (w : Ω) : Fintype (stabilizer G w.out) := Fintype.ofFinite _
  letI : Nonempty Ω := ⟨Quotient.mk'' (Classical.choice ‹Nonempty X›)⟩
  let n := Fintype.card G
  let k := Fintype.card Ω
  let m := Fintype.card X
  have hk : 0 < k := Fintype.card_pos
  have hm : 0 < m := Fintype.card_pos
  have hlarge (x : X) : 6 ≤ Nat.card (stabilizer G x) := by
    obtain ⟨lo, d, hd⟩ := hstab x
    specialize h x
    omega
  have hn : 6 ≤ n := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hle := Nat.card_le_card_of_injective (stabilizer G x).subtype Subtype.val_injective
    exact (hlarge x).trans (by simpa only [n, Nat.card_eq_fintype_card] using hle)
  have cardFixed (g : G) (hg : ∀ x : X, g • x = x) :
      Fintype.card (fixedBy X g) = m := by
    exact Fintype.card_congr
      ⟨Subtype.val, fun x => ⟨x, hg x⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 : Fintype.card (fixedBy X (1 : G)) = m := cardFixed 1 (one_smul G)
  have hE : Fintype.card (fixedBy X e) = m := cardFixed e hefix
  let t : Finset G := (Finset.univ.erase e).erase 1
  have ht : t.card = n - 2 := by
    simp [t, n, Finset.card_erase_of_mem, Ne.symm he]
    omega
  have htSum : (∑ g ∈ t, Fintype.card (fixedBy X g)) = 2 * (n - 2) := by
    calc
      _ = ∑ _g ∈ t, 2 := by
        apply Finset.sum_congr rfl
        intro g hg
        have hne := Finset.mem_erase.mp hg
        rw [← Nat.card_eq_fintype_card]
        exact hfix g hne.1 (Finset.mem_erase.mp hne.2).1
      _ = _ := by simp [ht, Nat.mul_comm]
  have hBurn := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  change (∑ g, Fintype.card (fixedBy X g)) = k * n at hBurn
  have hEraseOne := Finset.sum_erase_add (s := Finset.univ.erase e)
    (fun g : G => Fintype.card (fixedBy X g)) (by simp [Ne.symm he] : (1 : G) ∈ _)
  have hEraseE := Finset.sum_erase_add (s := Finset.univ)
    (fun g : G => Fintype.card (fixedBy X g)) (Finset.mem_univ e)
  change (∑ g ∈ t, Fintype.card (fixedBy X g)) +
    Fintype.card (fixedBy X (1 : G)) = _ at hEraseOne
  rw [htSum, h1] at hEraseOne
  rw [← hEraseOne, hE, hBurn] at hEraseE
  have hEquation : k * n = 2 * m + 2 * (n - 2) := by omega
  have hCard : m = ∑ w : Ω, Fintype.card (orbit G w.out) := by
    change Fintype.card X = _
    rw [Fintype.card_congr (selfEquivSigmaOrbits G X), Fintype.card_sigma]
  have hProd (w : Ω) :
      Fintype.card (orbit G w.out) * Fintype.card (stabilizer G w.out) = n :=
    card_orbit_mul_card_stabilizer_eq_card_group G w.out
  have hBound : 6 * m ≤ k * n := by
    rw [hCard, Finset.mul_sum]
    calc
      _ ≤ ∑ _w : Ω, n := by
        apply Finset.sum_le_sum
        intro w _
        rw [← hProd w, Nat.mul_comm 6]
        apply Nat.mul_le_mul_left
        simpa only [Nat.card_eq_fintype_card] using hlarge w.out
      _ = _ := by simp [k]
  have hkThree : k < 3 := by
    by_contra! hk'
    have := Nat.mul_le_mul_right n hk'
    omega
  have hkTwo : k = 2 := by
    by_contra hne
    have hkOne : k = 1 := by omega
    rw [hkOne, one_mul] at hEquation
    omega
  have hOrbitsSize : ∀ w : Ω, 2 ≤ Fintype.card (orbit G w.out) := by
    intro w
    by_contra! hsmall
    letI : Nonempty (orbit G w.out) := ⟨⟨w.out, mem_orbit_self w.out⟩⟩
    have hpos : 0 < Fintype.card (orbit G w.out) := Fintype.card_pos
    have hone : Fintype.card (orbit G w.out) = 1 := by omega
    have hcard := hProd w
    rw [hone, one_mul] at hcard
    apply hproper w.out
    apply Subgroup.eq_top_of_card_eq
    simpa [n] using hcard
  have hLower : k * 2 ≤ m := by
    rw [hCard]
    simpa [k] using Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset Ω)) => hOrbitsSize w)
  rw [hkTwo] at hEquation hLower
  omega

end OMA.TT

namespace OMA.TT

open Quaternion

lemma two_group_involution {G : Type*} [Group G] [Nontrivial G]
    (hG : IsPGroup 2 G) : ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow a
  cases k with
  | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hk))).elim
  | succ k =>
    refine ⟨a ^ (2 ^ k), ?_, ?_⟩
    · intro h
      have hle := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 2))
        (orderOf_dvd_of_pow_eq_one h)
      rw [hk, pow_succ] at hle
      have hp : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
      omega
    · rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]

lemma center_real (P : Subgroup UQ) (hP : ∃ a b : P, a * b ≠ b * a)
    {u : P} (hu : u ∈ Subgroup.center P) : IsRealQ ((u : UQ) : Q) := by
  by_contra hn
  obtain ⟨a, b, hne⟩ := hP
  have hComm (v : P) : Commute ((u : UQ) : Q) ((v : UQ) : Q) :=
    congrArg (fun v : P => ((v : UQ) : Q)) ((Subgroup.mem_center_iff.mp hu v).symm)
  exact hne (Subtype.ext (Subtype.ext (commute_of_commute hn (hComm a) (hComm b)).eq))

lemma subgroup_mem_center_of_real {P : Subgroup UQ} {u : P}
    (hu : IsRealQ ((u : UQ) : Q)) : u ∈ Subgroup.center P := by
  apply Subgroup.mem_center_iff.mpr
  intro v
  apply Subtype.ext
  rcases (unit_real_iff (u : UQ)).1 hu with h | h
  · change (v : UQ) * (u : UQ) = (u : UQ) * (v : UQ)
    simp [h]
  · change (v : UQ) * (u : UQ) = (u : UQ) * (v : UQ)
    rw [h]
    exact (commute_neg_one (v : UQ)).eq.symm

lemma re_zero_of_anticommute {a u : UQ} (hu : (u : Q).re = 0)
    (h : (a : Q) * (u : Q) = -((u : Q) * (a : Q))) : (a : Q).re = 0 := by
  have hi := congrArg (fun q : Q => q.imI) h
  have hj := congrArg (fun q : Q => q.imJ) h
  have hk := congrArg (fun q : Q => q.imK) h
  simp only [imI_mul, imJ_mul, imK_mul, imI_neg, imJ_neg, imK_neg, hu, zero_mul,
    mul_zero, zero_add, add_zero] at hi hj hk
  by_contra hn
  have hi' : (u : Q).imI = 0 :=
    (mul_eq_zero.mp (show (a : Q).re * (u : Q).imI = 0 by nlinarith)).resolve_left hn
  have hj' : (u : Q).imJ = 0 :=
    (mul_eq_zero.mp (show (a : Q).re * (u : Q).imJ = 0 by nlinarith)).resolve_left hn
  have hk' : (u : Q).imK = 0 :=
    (mul_eq_zero.mp (show (a : Q).re * (u : Q).imK = 0 by nlinarith)).resolve_left hn
  simpa [hu, hi', hj', hk'] using norm_coordinates u

lemma nonabelian_two_group (P : Subgroup UQ) [Finite P] (hP : IsPGroup 2 P)
    (hn : ∃ a b : P, a * b ≠ b * a) :
    ∃ H : Subgroup P, H ≠ ⊤ ∧ ∀ a : P, a ∉ H → (a : UQ) ^ 2 = -1 := by
  let C := Subgroup.center P
  let f : P →* P ⧸ C := QuotientGroup.mk' C
  have hQuot (u : P) : f u = 1 ↔ u ∈ C := QuotientGroup.eq_one_iff u
  obtain ⟨a, b, hab⟩ := hn
  have hn : ∃ a b : P, a * b ≠ b * a := ⟨a, b, hab⟩
  have hb : b ∉ C := fun hb => hab (Subgroup.mem_center_iff.mp hb a)
  letI : Nontrivial (P ⧸ C) := ⟨⟨f b, 1, fun h => hb ((hQuot b).mp h)⟩⟩
  let Z := Subgroup.center (P ⧸ C)
  have hPQ := hP.to_quotient C
  letI : Nontrivial Z := hPQ.center_nontrivial
  obtain ⟨z, hz, hz2⟩ := two_group_involution (hPQ.of_injective Z.subtype Subtype.val_injective)
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective C (z : P ⧸ C)
  change f u = (z : P ⧸ C) at hu
  have huC : u ∉ C := by
    intro h
    apply hz
    apply Subtype.ext
    exact hu.symm.trans ((hQuot u).mpr h)
  have hu2C : u ^ 2 ∈ C := by
    apply (hQuot _).mp
    rw [map_pow, hu]
    exact congrArg Subtype.val hz2
  have hu2 : (u : UQ) ^ 2 = -1 := by
    rcases (unit_real_iff ((u : UQ) ^ 2)).1 (center_real P hn hu2C) with hs | hs
    · rcases sq_eq_one hs with h | h <;>
        exact (huC (subgroup_mem_center_of_real ((unit_real_iff _).2 (by simp [h])))).elim
    · exact hs
  let H : Subgroup P := Subgroup.centralizer {u}
  have comm (v : P) : v ∈ H ↔ u * v = v * u := by
    simp [H, Subgroup.mem_centralizer_iff]
  refine ⟨H, ?_, ?_⟩
  · intro htop
    apply huC
    apply Subgroup.mem_center_iff.mpr
    intro v
    exact ((comm v).mp (htop ▸ Subgroup.mem_top v)).symm
  · intro v hv
    let c := v * u * v⁻¹ * u⁻¹
    have hc : c ∈ C := by
      apply (hQuot c).mp
      change f (v * u * v⁻¹ * u⁻¹) = 1
      simp only [map_mul, map_inv, hu]
      rw [Subgroup.mem_center_iff.mp z.property (f v)]
      group
    rcases (unit_real_iff (c : UQ)).mp (center_real P hn hc) with h1 | hneg
    · exfalso
      apply hv
      apply (comm v).mpr
      have h1' : c = 1 := Subtype.ext h1
      calc
        u * v = c * (u * v) := by rw [h1', one_mul]
        _ = v * u := by dsimp [c]; group
    · apply (sq_eq_neg_one_iff (v : UQ)).mpr
      apply re_zero_of_anticommute ((sq_eq_neg_one_iff (u : UQ)).mp hu2)
      have hAnti : (v : UQ) * (u : UQ) = -((u : UQ) * (v : UQ)) := calc
        _ = (c : UQ) * ((u : UQ) * (v : UQ)) := by dsimp [c]; group
        _ = _ := by rw [hneg, neg_one_mul]
      simpa only [Unitary.coe_neg, Submonoid.coe_mul] using congrArg Subtype.val hAnti

lemma abelian_four_group (P : Subgroup UQ) [Finite P] (hP : Nat.card P = 4)
    (hab : ∀ a b : P, Commute a b) (u : P) (hu : (u : UQ) ^ 2 = -1) :
    ∃ H : Subgroup P, H ≠ ⊤ ∧ ∀ a : P, a ∉ H → (a : UQ) ^ 2 = -1 := by
  let H : Subgroup P :=
    { carrier := {a | a ^ 2 = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ 2 = 1
        rw [(hab a b).mul_pow, show a ^ 2 = 1 from ha, show b ^ 2 = 1 from hb, mul_one]
      inv_mem' := fun {a} ha => by
        change (a⁻¹) ^ 2 = 1
        rw [inv_pow, show a ^ 2 = 1 from ha, inv_one] }
  refine ⟨H, ?_, ?_⟩
  · intro hh
    have h : u ∈ H := by rw [hh]; exact Subgroup.mem_top u
    change u ^ 2 = 1 at h
    apply neg_one_ne_one
    exact hu.symm.trans (congrArg Subtype.val h)
  · intro a ha
    have hd : orderOf a ∣ 4 := hP ▸ orderOf_dvd_natCard a
    have hp : a ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hs : ((a : UQ) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      exact congrArg Subtype.val hp
    rcases sq_eq_one hs with h1 | hn
    · exact (ha (Subtype.ext h1)).elim
    · exact hn

end OMA.TT

namespace OMA.TT

open Quaternion MulAction

noncomputable def imaginaryDirection (a : Q) (ha : ¬ IsRealQ a) : UQ :=
  normalized ⟨0, a.imI, a.imJ, a.imK⟩ (fun h => ha ⟨
    congrArg (fun q : Q => q.imI) h,
    congrArg (fun q : Q => q.imJ) h,
    congrArg (fun q : Q => q.imK) h⟩)

lemma imaginaryDirection_re (a : Q) (ha : ¬ IsRealQ a) :
    (imaginaryDirection a ha : Q).re = 0 := by
  change (_ : ℝ) * 0 = 0
  exact mul_zero _

lemma imaginaryDirection_commute (a : Q) (ha : ¬ IsRealQ a) :
    Commute a (imaginaryDirection a ha : Q) := by
  apply Commute.symm
  apply normalized_commute
  apply (commute_coordinates _ _).mpr
  exact ⟨mul_comm _ _, mul_comm _ _, mul_comm _ _⟩

lemma pure_not_real {u : UQ} (hu : (u : Q).re = 0) : ¬ IsRealQ (u : Q) := by
  rintro ⟨hi, hj, hk⟩
  simpa [hu, hi, hj, hk] using norm_coordinates u

lemma unit_coe_commute {a b : UQ} (h : Commute a b) : Commute (a : Q) (b : Q) :=
  congrArg Subtype.val h.eq

lemma unit_commute_of_coe {a b : UQ} (h : Commute (a : Q) (b : Q)) : Commute a b :=
  Subtype.ext h.eq

lemma pure_commute_eq_or_neg {u v : UQ} (hu : (u : Q).re = 0) (hv : (v : Q).re = 0)
    (h : Commute (u : Q) (v : Q)) : v = u ∨ v = -u := by
  obtain ⟨t, hi, hj, hk⟩ := imag_proportional (pure_not_real hu) h
  have hnu := norm_coordinates u
  have hnv := norm_coordinates v
  rw [hu] at hnu
  rw [hv, hi, hj, hk] at hnv
  have ht : t ^ 2 = 1 := by linear_combination hnv - t ^ 2 * hnu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans (one_pow 2).symm) with ht | ht
  · left
    apply Subtype.ext
    exact Quaternion.ext _ _ (hv.trans hu.symm)
      (by simpa [ht] using hi) (by simpa [ht] using hj) (by simpa [ht] using hk)
  · right
    apply Subtype.ext
    rw [Unitary.coe_neg]
    apply Quaternion.ext
    · simp [hu, hv]
    · simpa [ht] using hi
    · simpa [ht] using hj
    · simpa [ht] using hk

lemma aut_neg_one (f : UQ ≃* UQ) : f (-1) = -1 := by
  have hs : (-1 : UQ) ^ 2 = 1 := by
    rw [pow_two, neg_one_mul, neg_neg]
  have he : (f (-1)) ^ 2 = 1 := by rw [← map_pow, hs, map_one]
  rcases sq_eq_one he with h | h
  · exact (neg_one_ne_one (f.injective (h.trans (map_one f).symm))).elim
  · exact h

lemma aut_nonreal (f : UQ ≃* UQ) (a : UQ) (ha : ¬ IsRealQ (a : Q)) :
    ¬ IsRealQ (f a : Q) := by
  intro h
  apply ha
  apply (unit_real_iff a).mpr
  rcases (unit_real_iff (f a)).mp h with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · exact Or.inr (f.injective (h.trans (aut_neg_one f).symm))

lemma neg_pure {u : UQ} (hu : (u : Q).re = 0) : ((-u : UQ) : Q).re = 0 := by
  simp [Unitary.coe_neg, hu]

lemma commute_neg_right {a u : UQ} (h : Commute a u) : Commute a (-u) := by
  apply unit_commute_of_coe
  rw [Unitary.coe_neg]
  exact (unit_coe_commute h).neg_right

def ActiveDirection (P : Subgroup UQ) :=
  {u : UQ // (u : Q).re = 0 ∧ ∃ a : P, ¬ IsRealQ ((a : UQ) : Q) ∧ Commute (a : UQ) u}

noncomputable instance directionAction (P : Subgroup UQ) : MulAction P (ActiveDirection P) where
  smul a u := ⟨MulAut.conj (a : UQ) u.val, by
    let f := MulAut.conj (a : UQ)
    obtain ⟨hu, b, hb, hc⟩ := u.property
    refine ⟨(sq_eq_neg_one_iff (f u.val)).mp ?_,
      ⟨MulAut.conj a b, aut_nonreal f (b : UQ) hb, hc.map f⟩⟩
    rw [← map_pow, (sq_eq_neg_one_iff u.val).mpr hu, aut_neg_one]⟩
  one_smul u := by
    apply Subtype.ext
    change MulAut.conj (1 : UQ) u.val = u.val
    rw [map_one]
    rfl
  mul_smul a b u := by
    apply Subtype.ext
    change MulAut.conj ((a : UQ) * (b : UQ)) u.val = _
    rw [map_mul]
    rfl

lemma direction_fixed {P : Subgroup UQ} (a : P) (u : ActiveDirection P) :
    a • u = u ↔ Commute (a : UQ) u.val := by
  constructor
  · intro h
    have he : (a : UQ) * u.val * (a : UQ)⁻¹ = u.val := congrArg Subtype.val h
    show (a : UQ) * u.val = u.val * (a : UQ)
    calc
      _ = ((a : UQ) * u.val * (a : UQ)⁻¹) * (a : UQ) := by group
      _ = _ := by rw [he]
  · intro h
    apply Subtype.ext
    change (a : UQ) * u.val * (a : UQ)⁻¹ = u.val
    rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]

lemma fixed_direction_pair {P : Subgroup UQ} (a : P) (ha : ¬ IsRealQ ((a : UQ) : Q)) :
    ∃ u v : ActiveDirection P, u ≠ v ∧ ∀ w : ActiveDirection P,
      (a • w = w ↔ w = u ∨ w = v) := by
  let d := imaginaryDirection ((a : UQ) : Q) ha
  have hd := imaginaryDirection_re ((a : UQ) : Q) ha
  have hda := imaginaryDirection_commute ((a : UQ) : Q) ha
  let u : ActiveDirection P := ⟨d, hd, a, ha, unit_commute_of_coe hda⟩
  let v : ActiveDirection P := ⟨-d, neg_pure hd, a, ha, commute_neg_right (unit_commute_of_coe hda)⟩
  refine ⟨u, v, fun h => neg_ne_self_unit d (congrArg Subtype.val h.symm), ?_⟩
  intro w
  rw [direction_fixed]
  constructor
  · intro h
    have hh := commute_of_commute ha hda (unit_coe_commute h)
    rcases pure_commute_eq_or_neg hd w.property.1 hh with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact unit_commute_of_coe hda
    · exact commute_neg_right (unit_commute_of_coe hda)

noncomputable def fixed_direction_equiv {P : Subgroup UQ} (a : P)
    (ha : ¬ IsRealQ ((a : UQ) : Q)) : fixedBy (ActiveDirection P) a ≃ Bool := by
  classical
  apply Classical.choice
  obtain ⟨u, v, hne, hf⟩ := fixed_direction_pair a ha
  refine ⟨(Equiv.ofBijective (fun b : Bool => if b then
      (⟨u, (hf u).2 (Or.inl rfl)⟩ : fixedBy (ActiveDirection P) a) else
      ⟨v, (hf v).2 (Or.inr rfl)⟩) ⟨?_, ?_⟩).symm⟩
  · intro x y h
    cases x <;> cases y
    · rfl
    · exact (hne (congrArg Subtype.val h).symm).elim
    · exact (hne (congrArg Subtype.val h)).elim
    · rfl
  · intro w
    rcases (hf w.val).mp w.property with h | h
    · exact ⟨true, Subtype.ext h.symm⟩
    · exact ⟨false, Subtype.ext h.symm⟩

lemma direction_finite (P : Subgroup UQ) [Finite P] : Finite (ActiveDirection P) := by
  let M := {a : P // ¬ IsRealQ ((a : UQ) : Q)}
  letI (a : M) : Finite (fixedBy (ActiveDirection P) a.val) :=
    Finite.of_equiv Bool ((fixed_direction_equiv a.val a.property).symm)
  apply Finite.of_surjective (fun p : Σ a : M, fixedBy (ActiveDirection P) a.val => p.2.val)
  intro u
  obtain ⟨a, ha, hc⟩ := u.property.2
  exact ⟨⟨⟨a, ha⟩, ⟨u, (direction_fixed a u).mpr hc⟩⟩, rfl⟩

lemma stabilize_commute {P : Subgroup UQ} (u : ActiveDirection P)
    (a b : stabilizer P u) : Commute a b := by
  have ha := (direction_fixed a.val u).mp a.property
  have hb := (direction_fixed b.val u).mp b.property
  exact Subtype.ext (Subtype.ext (unit_commute_of_coe
    (commute_of_commute (pure_not_real u.property.1) (unit_coe_commute ha.symm)
      (unit_coe_commute hb.symm))).eq)

end OMA.TT

namespace OMA.TT

open Quaternion MulAction

lemma nonabelian_stabilizer_four (P : Subgroup UQ) [Finite P] (hneg : (-1 : UQ) ∈ P)
    (hn : ∃ a b : P, a * b ≠ b * a) :
    ∃ u : ActiveDirection P, Nat.card (stabilizer P u) = 4 := by
  classical
  letI : Fintype P := Fintype.ofFinite _
  letI : Finite (ActiveDirection P) := direction_finite P
  letI : Fintype (ActiveDirection P) := Fintype.ofFinite _
  let e : P := ⟨-1, hneg⟩
  have he : e ≠ 1 := fun h => neg_one_ne_one (congrArg Subtype.val h)
  have hef (u : ActiveDirection P) : e • u = u :=
    (direction_fixed e u).mpr (commute_neg_one u.val)
  obtain ⟨a, b, hab⟩ := hn
  have hnreal : ¬ IsRealQ ((b : UQ) : Q) :=
    fun hh => hab (Subgroup.mem_center_iff.mp (subgroup_mem_center_of_real hh) a)
  obtain ⟨u, -, -, -⟩ := fixed_direction_pair b hnreal
  letI : Nonempty (ActiveDirection P) := ⟨u⟩
  apply exists_small_stabilizer e he hef
  · intro g hg1 hge
    have hnreal : ¬ IsRealQ ((g : UQ) : Q) := by
      intro h
      rcases (unit_real_iff (g : UQ)).mp h with h | h
      · exact hg1 (Subtype.ext h)
      · exact hge (Subtype.ext h)
    rw [Nat.card_congr (fixed_direction_equiv g hnreal)]
    simp [Nat.card_eq_fintype_card]
  · intro x
    obtain ⟨c, hcr, hcc⟩ := x.property.2
    let H := stabilizer P x
    let z : H := ⟨e, hef x⟩
    let w : H := ⟨c, (direction_fixed c x).mpr hcc⟩
    have hz : z ≠ 1 := fun h => he (congrArg Subtype.val h)
    have hw1 : w ≠ 1 := by
      intro h
      apply hcr
      have hh : (c : UQ) = 1 := congrArg (fun g : H => (g.val : UQ)) h
      exact (unit_real_iff _).mpr (Or.inl hh)
    have hwz : w ≠ z := by
      intro h
      apply hcr
      have hh : (c : UQ) = -1 := congrArg (fun g : H => (g.val : UQ)) h
      exact (unit_real_iff _).mpr (Or.inr hh)
    have hs : z ^ 2 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      change (-1 : UQ) ^ 2 = 1
      rw [pow_two, neg_one_mul, neg_neg]
    have ho : orderOf z = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hs) with h | h
      · exact (hz (orderOf_eq_one_iff.mp h)).elim
      · exact h
    have hd : 2 ∣ Nat.card H := ho ▸ orderOf_dvd_natCard z
    let i : Fin 3 → H := ![1, z, w]
    have hi : Function.Injective i := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [i, Ne.symm hz, Ne.symm hw1, Ne.symm hwz]
    have hle := Nat.card_le_card_of_injective i hi
    have hle' : 3 ≤ Nat.card H := by simpa using hle
    change 3 ≤ Nat.card (stabilizer P x) at hle'
    change 2 ∣ Nat.card (stabilizer P x) at hd
    exact ⟨by omega, hd⟩
  · intro x hx
    have ha : a ∈ stabilizer P x := by rw [hx]; exact Subgroup.mem_top a
    have hb : b ∈ stabilizer P x := by rw [hx]; exact Subgroup.mem_top b
    exact hab (congrArg Subtype.val (stabilize_commute x ⟨a, ha⟩ ⟨b, hb⟩).eq)

lemma order_four_in_size_four (P : Subgroup UQ) [Finite P] (hc : Nat.card P = 4) :
    ∃ u : P, (u : UQ) ^ 2 = -1 := by
  classical
  by_contra! h
  have hq (u : P) : (u : UQ) = 1 ∨ (u : UQ) = -1 := by
    have hd : orderOf u ∣ 4 := hc ▸ orderOf_dvd_natCard u
    have hp : u ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hs : ((u : UQ) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      exact congrArg Subtype.val hp
    rcases sq_eq_one hs with he | he
    · exact sq_eq_one he
    · exact (h u he).elim
  let f : P → Bool := fun u => if (u : UQ) = 1 then true else false
  have hf : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    rcases hq u with hu | hu <;> rcases hq v with hv | hv
    · exact hu.trans hv.symm
    · simp only [f, hu, hv, if_pos rfl, if_neg neg_one_ne_one] at huv
      cases huv
    · simp only [f, hu, hv, if_pos rfl, if_neg neg_one_ne_one] at huv
      cases huv
    · exact hu.trans hv.symm
  have hcard := Nat.card_le_card_of_injective f hf
  rw [hc] at hcard
  norm_num at hcard

end OMA.TT

namespace OMA.TT

open MulAction

lemma sylow_contains_ab_stabilizer (P : Subgroup UQ) [Finite P]
    (S : Sylow 2 P) (hS : ∀ a b : S, Commute a b)
    (x : ActiveDirection P) (hx : Nat.card (stabilizer P x) = 4) :
    Nat.card S = 4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := stabilizer P x
  have hH : IsPGroup 2 H := IsPGroup.of_card (n := 2) hx
  obtain ⟨T, hT⟩ := hH.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P S T
  have hSubgroup : T.1 = S.1.map (MulAut.conj g).toMonoidHom := by
    rw [← hg]
    rfl
  let e : S ≃* T := (S.1.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).trans (MulEquiv.subgroupCongr hSubgroup.symm)
  have hTComm (a b : T) : Commute a b := by
    obtain ⟨u, rfl⟩ := e.surjective a
    obtain ⟨v, rfl⟩ := e.surjective b
    exact (hS u v).map e.toMonoidHom
  obtain ⟨u, hu, hux⟩ := x.property.2
  have huH : u ∈ H := (direction_fixed u x).mpr hux
  have hTH : T.1 ≤ H := by
    intro v hv
    change v • x = x
    apply (direction_fixed v x).mpr
    have hcv : Commute (u : UQ) (v : UQ) :=
      (hTComm ⟨u, hT huH⟩ ⟨v, hv⟩).map (P.subtype.comp T.1.subtype)
    exact unit_commute_of_coe (commute_of_commute hu (unit_coe_commute hcv) (unit_coe_commute hux))
  calc
    Nat.card S = Nat.card T := Nat.card_congr e.toEquiv
    _ = Nat.card H := by rw [le_antisymm hTH hT]
    _ = 4 := hx

lemma sylow_square_avoid (P : Subgroup UQ) [Finite P] (hneg : (-1 : UQ) ∈ P)
    (hn : ∃ a b : P, a * b ≠ b * a) (S : Sylow 2 P) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ ∀ a : S, a ∉ H → ((a.val : P) : UQ) ^ 2 = -1 := by
  let T : Subgroup UQ := S.1.map P.subtype
  let e : S ≃* T := S.1.equivMapOfInjective P.subtype Subtype.val_injective
  letI : Finite T := Finite.of_equiv S e.toEquiv
  have hE (a : S) : (e a : UQ) = (a.val : UQ) := rfl
  have hT : IsPGroup 2 T := S.isPGroup'.of_surjective e.toMonoidHom e.surjective
  have hProper : ∃ H : Subgroup T, H ≠ ⊤ ∧ ∀ a : T, a ∉ H → (a : UQ) ^ 2 = -1 := by
    by_cases hST : ∃ a b : S, a * b ≠ b * a
    · obtain ⟨a, b, hab⟩ := hST
      apply nonabelian_two_group T hT
      refine ⟨e a, e b, ?_⟩
      intro hh
      exact hab (e.injective (by simpa only [map_mul] using hh))
    · push_neg at hST
      obtain ⟨x, hx⟩ := nonabelian_stabilizer_four P hneg hn
      have hcardS := sylow_contains_ab_stabilizer P S hST x hx
      have hcardT : Nat.card T = 4 := (Nat.card_congr e.toEquiv).symm.trans hcardS
      obtain ⟨u, hu⟩ := order_four_in_size_four T hcardT
      apply abelian_four_group T hcardT _ u hu
      intro a b
      obtain ⟨v, rfl⟩ := e.surjective a
      obtain ⟨w, rfl⟩ := e.surjective b
      exact (show Commute v w from hST v w).map e.toMonoidHom
  obtain ⟨H, hH, hSq⟩ := hProper
  refine ⟨H.comap e.toMonoidHom, ?_, ?_⟩
  · intro h
    apply hH
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    have ha : a ∈ H.comap e.toMonoidHom := by rw [h]; exact Subgroup.mem_top a
    exact ha
  · intro a ha
    simpa [hE] using hSq (e a) ha

lemma sylow_range_submap {G : Type*} [Group G] [Finite G] (S : Sylow 2 G)
    (f : G →* UQ) :
    ∃ T : Sylow 2 f.range, ∃ e : S →* T, Function.Surjective e ∧
      ∀ a : S, ((e a).val : UQ) = f a.val := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T : Sylow 2 f.range := S.mapSurjective f.rangeRestrict_surjective
  have hT : T.1 = S.1.map f.rangeRestrict := Sylow.coe_mapSurjective _ _
  let e : S →* T := (f.rangeRestrict.comp S.1.subtype).codRestrict T.1 (fun a => by
    rw [hT]
    exact ⟨a.val, a.property, rfl⟩)
  refine ⟨T, e, ?_, fun _ => rfl⟩
  intro b
  have hb : (b.val : f.range) ∈ S.1.map f.rangeRestrict := hT ▸ b.property
  obtain ⟨a, ha, he⟩ := hb
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

lemma comap_proper {A B : Type*} [Group A] [Group B] (u : A →* B)
    (hu : Function.Surjective u) (M : Subgroup B) (hM : M ≠ ⊤) : M.comap u ≠ ⊤ := by
  intro ht
  apply hM
  apply (Subgroup.eq_top_iff' _).mpr
  intro b
  obtain ⟨a, rfl⟩ := hu b
  have ha : a ∈ M.comap u := by rw [ht]; exact Subgroup.mem_top a
  exact ha

lemma simultaneous_order_four {G : Type*} [Group G] [Finite G] (f g : G →* UQ)
    (hf : (-1 : UQ) ∈ f.range) (hg : (-1 : UQ) ∈ g.range)
    (hnf : ∃ a b : f.range, a * b ≠ b * a)
    (hng : ∃ a b : g.range, a * b ≠ b * a) :
    ∃ a : G, (f a) ^ 2 = -1 ∧ (g a) ^ 2 = -1 := by
  letI : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  letI : Finite g.range := Finite.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  let S : Sylow 2 G := default
  obtain ⟨T, e, he, heval⟩ := sylow_range_submap S f
  obtain ⟨R, d, hd, hdval⟩ := sylow_range_submap S g
  obtain ⟨H, hH, hsH⟩ := sylow_square_avoid f.range hf hnf T
  obtain ⟨K, hK, hsK⟩ := sylow_square_avoid g.range hg hng R
  obtain ⟨a, ha, hb⟩ := proper_subgroups_avoid (H.comap e) (K.comap d)
    (comap_proper e he H hH) (comap_proper d hd K hK)
  exact ⟨a.val, heval a ▸ hsH (e a) ha, hdval a ▸ hsK (d a) hb⟩

end OMA.TT

namespace OMA.TT

noncomputable section

open OMA.S_mo_407625 Quaternion
open scoped Matrix

def coordinates (a : Q) : Vec4 := ![a.re, a.imI, a.imJ, a.imK]

def ofCoordinates (v : Vec4) : Q := ⟨v 0, v 1, v 2, v 3⟩

lemma coordinates_ofCoordinates (v : Vec4) : coordinates (ofCoordinates v) = v := by
  ext i
  fin_cases i <;> rfl

lemma coordinates_injective : Function.Injective coordinates := by
  intro x y h
  apply Quaternion.ext x y
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

lemma coordinates_unit (u : UQ) : coordinates (u : Q) ∈ unitSphere := by
  simpa [unitSphere, coordinates, dotProduct, Fin.sum_univ_succ, pow_two, add_assoc]
    using norm_coordinates u

lemma matrix_eq_on_quaternions {A B : Mat4}
    (h : ∀ x : Q, A *ᵥ coordinates x = B *ᵥ coordinates x) : A = B := by
  ext i j
  have he := congrFun (h (ofCoordinates (Pi.single j 1))) i
  simpa [coordinates_ofCoordinates, Matrix.mulVec, dotProduct, Pi.single_apply] using he

def leftMatrix (a : Q) : Mat4 :=
  !![a.re, -a.imI, -a.imJ, -a.imK;
     a.imI, a.re, -a.imK, a.imJ;
     a.imJ, a.imK, a.re, -a.imI;
     a.imK, -a.imJ, a.imI, a.re]

lemma leftMatrix_apply (a x : Q) :
    leftMatrix a *ᵥ coordinates x = coordinates (a * x) := by
  ext i
  fin_cases i <;>
    simp [leftMatrix, coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      re_mul, imI_mul, imJ_mul, imK_mul] <;> ring

lemma leftMatrix_one : leftMatrix 1 = 1 := by
  apply matrix_eq_on_quaternions
  intro x
  simp [leftMatrix_apply]

lemma leftMatrix_mul (a b : Q) : leftMatrix (a * b) = leftMatrix a * leftMatrix b := by
  apply matrix_eq_on_quaternions
  intro x
  simp [← Matrix.mulVec_mulVec, leftMatrix_apply, mul_assoc]

lemma leftMatrix_transpose (a : Q) : (leftMatrix a)ᵀ = leftMatrix (star a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMatrix, re_star, imI_star, imJ_star, imK_star]

lemma leftMatrix_orthogonal (a : UQ) : leftMatrix (a : Q) ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, leftMatrix_transpose, ← leftMatrix_mul,
    a.property.2, leftMatrix_one]

def starMatrix : Mat4 := Matrix.diagonal ![1, -1, -1, -1]

lemma starMatrix_apply (x : Q) : starMatrix *ᵥ coordinates x = coordinates (star x) := by
  ext i
  fin_cases i <;>
    simp [starMatrix, Matrix.mulVec_diagonal, coordinates, re_star, imI_star, imJ_star, imK_star]

lemma starMatrix_sq : starMatrix * starMatrix = 1 := by
  apply matrix_eq_on_quaternions
  intro x
  simp [← Matrix.mulVec_mulVec, starMatrix_apply]

lemma starMatrix_orthogonal : starMatrix ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, show starMatrixᵀ = starMatrix by simp [starMatrix]]
  exact starMatrix_sq

def spinMatrix (p : UQ × UQ) : Mat4 :=
  leftMatrix (p.1 : Q) * starMatrix * leftMatrix (p.2 : Q) * starMatrix

lemma spinMatrix_apply (p : UQ × UQ) (x : Q) :
    spinMatrix p *ᵥ coordinates x = coordinates ((p.1 : Q) * x * ((p.2⁻¹ : UQ) : Q)) := by
  simp [spinMatrix, ← Matrix.mulVec_mulVec, leftMatrix_apply, starMatrix_apply, unit_inv, mul_assoc]

def spin : UQ × UQ →* O4 where
  toFun p := ⟨spinMatrix p, mul_mem (mul_mem
    (mul_mem (leftMatrix_orthogonal p.1) starMatrix_orthogonal)
    (leftMatrix_orthogonal p.2)) starMatrix_orthogonal⟩
  map_one' := by
    apply Subtype.ext
    apply matrix_eq_on_quaternions
    intro x
    simp [spinMatrix_apply]
  map_mul' p q := by
    apply Subtype.ext
    apply matrix_eq_on_quaternions
    intro x
    change spinMatrix (p * q) *ᵥ coordinates x = (spinMatrix p * spinMatrix q) *ᵥ coordinates x
    simp [← Matrix.mulVec_mulVec, spinMatrix_apply, Prod.fst_mul, Prod.snd_mul, mul_inv_rev,
      mul_assoc]

lemma spinMatrix_apply_unit (p : UQ × UQ) (x : UQ) :
    spinMatrix p *ᵥ coordinates (x : Q) = coordinates ((p.1 * x * p.2⁻¹ : UQ) : Q) :=
  spinMatrix_apply p (x : Q)

lemma spin_ker_pair (p : UQ × UQ) (hp : spin p = 1) :
    p = (1, 1) ∨ p = (-1, -1) := by
  have h (x : UQ) : p.1 * x * p.2⁻¹ = x := by
    apply Subtype.ext
    apply coordinates_injective
    rw [← spinMatrix_apply_unit]
    change ((spin p : O4) : Mat4) *ᵥ coordinates (x : Q) = _
    simp [hp]
  have hEq : p.1 = p.2 := by
    have hh := h 1
    simpa [mul_inv_eq_one] using hh
  have hc (x : UQ) : Commute p.1 x := by
    show p.1 * x = x * p.1
    have hh := congrArg (fun a : UQ => a * p.2) (h x)
    simpa [mul_assoc, hEq] using hh
  obtain ⟨h₁, _, h₂⟩ := (commute_coordinates _ _).mp (unit_coe_commute (hc qi))
  obtain ⟨h₃, _, _⟩ := (commute_coordinates _ _).mp (unit_coe_commute (hc qj))
  have hr : IsRealQ (p.1 : Q) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [qi, qj, unitOfCoordinates] using h₃
    · simpa [qi, unitOfCoordinates] using h₁.symm
    · simpa [qi, unitOfCoordinates] using h₂
  rcases (unit_real_iff p.1).mp hr with h₁ | h₁
  · exact Or.inl (Prod.ext h₁ (hEq.symm.trans h₁))
  · exact Or.inr (Prod.ext h₁ (hEq.symm.trans h₁))

lemma spin_fixed_of_order_four (p : UQ × UQ) (ha : p.1 ^ 2 = -1) (hb : p.2 ^ 2 = -1) :
    ∃ x ∈ unitSphere, spinMatrix p *ᵥ x = x := by
  obtain ⟨u, hu⟩ := pure_conjugate ha hb
  refine ⟨coordinates (u : Q), coordinates_unit u, ?_⟩
  rw [spinMatrix_apply_unit, hu, mul_assoc, mul_inv_cancel, mul_one]

end

end OMA.TT

namespace OMA.TT

noncomputable section

open OMA.S_mo_407625 Quaternion
open scoped Matrix

def soInO : SO4 →* O4 where
  toFun a := ⟨a.val, (Matrix.mem_specialOrthogonalGroup_iff.mp a.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def starO : O4 := ⟨starMatrix, starMatrix_orthogonal⟩

lemma starO_square : starO * starO = 1 := Subtype.ext starMatrix_sq

lemma starO_swap (p : UQ × UQ) : starO * spin p = spin p.swap * starO := by
  apply Subtype.ext
  apply matrix_eq_on_quaternions
  intro x
  change (starMatrix * spinMatrix p) *ᵥ coordinates x =
    (spinMatrix p.swap * starMatrix) *ᵥ coordinates x
  simp [← Matrix.mulVec_mulVec, spinMatrix_apply, starMatrix_apply, unit_inv, mul_assoc]

lemma spin_neg_pair : spin (-1, -1) = 1 := by
  apply Subtype.ext
  apply matrix_eq_on_quaternions
  intro x
  change spinMatrix (-1, -1) *ᵥ coordinates x = (1 : Mat4) *ᵥ coordinates x
  simp [spinMatrix_apply, unit_inv, Unitary.coe_neg]

lemma finiteSpinKer : Finite spin.ker := by
  classical
  let f : spin.ker → Bool := fun a => if a.val = (1, 1) then true else false
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  rcases spin_ker_pair u.val u.property with hu | hu <;>
    rcases spin_ker_pair v.val v.property with hv | hv
  · exact hu.trans hv.symm
  · have hn : ((-1, -1) : UQ × UQ) ≠ (1, 1) :=
      fun h => neg_one_ne_one (congrArg Prod.fst h)
    simp [f, hu, hv, hn] at h
  · have hn : ((-1, -1) : UQ × UQ) ≠ (1, 1) :=
      fun h => neg_one_ne_one (congrArg Prod.fst h)
    simp [f, hu, hv, hn] at h
  · exact hu.trans hv.symm

def liftGroup (Γ : Subgroup SO4) : Subgroup (UQ × UQ) :=
  (Γ.map soInO).comap spin

lemma finiteLift (Γ : Subgroup SO4) [Finite Γ] : Finite (liftGroup Γ) := by
  classical
  let R := Γ.map soInO
  letI : Finite R := Finite.of_surjective (fun a : Γ => (⟨soInO a.val, ⟨a.val, a.property, rfl⟩⟩ : R))
    (fun ⟨b, a, ha, hb⟩ => ⟨⟨a, ha⟩, Subtype.ext hb⟩)
  letI := finiteSpinKer
  let F : liftGroup Γ → R := fun a => ⟨spin a.val, a.property⟩
  let t (b : Set.range F) : liftGroup Γ := Classical.choose b.property
  have ht (b : Set.range F) : F (t b) = b.val := Classical.choose_spec b.property
  let k (a : liftGroup Γ) : spin.ker :=
    ⟨a.val * (t ⟨F a, ⟨a, rfl⟩⟩).val⁻¹, by
      change spin (a.val * (t ⟨F a, ⟨a, rfl⟩⟩).val⁻¹) = 1
      rw [map_mul, map_inv]
      have h := congrArg Subtype.val (ht ⟨F a, ⟨a, rfl⟩⟩)
      change spin (t ⟨F a, ⟨a, rfl⟩⟩).val = spin a.val at h
      rw [h, mul_inv_cancel]⟩
  apply Finite.of_injective (fun a => (F a, k a))
  intro a b h
  have hF : F a = F b := congrArg Prod.fst h
  have hk := congrArg (fun p : R × spin.ker => p.2.val) h
  change a.val * (t ⟨F a, _⟩).val⁻¹ = b.val * (t ⟨F b, _⟩).val⁻¹ at hk
  generalize hta : (⟨F a, ⟨a, rfl⟩⟩ : Set.range F) = a' at hk
  generalize htb : (⟨F b, ⟨b, rfl⟩⟩ : Set.range F) = b' at hk
  have he : a' = b' := hta.symm.trans ((Subtype.ext hF).trans htb)
  rw [he] at hk
  exact Subtype.ext (mul_right_cancel hk)

lemma commuting_direction (P : Subgroup UQ) (hP : ∀ a b : P, a * b = b * a) :
    ∃ u : UQ, u ^ 2 = -1 ∧ ∀ a : P, Commute (a : UQ) u := by
  classical
  by_cases h : ∃ a : P, ¬ IsRealQ ((a : UQ) : Q)
  · obtain ⟨a, ha⟩ := h
    let u := imaginaryDirection ((a : UQ) : Q) ha
    refine ⟨u, (sq_eq_neg_one_iff _).mpr (imaginaryDirection_re _ ha), ?_⟩
    intro b
    apply unit_commute_of_coe
    exact commute_of_commute ha (congrArg (fun c : P => ((c : UQ) : Q)) (hP a b))
      (imaginaryDirection_commute _ ha)
  · push_neg at h
    refine ⟨qi, (sq_eq_neg_one_iff qi).mpr rfl, ?_⟩
    intro a
    rcases (unit_real_iff (a : UQ)).mp (h a) with ho | hn
    · rw [ho]
      exact Commute.one_left _
    · rw [hn]
      exact commute_neg_one _

lemma spin_left_one (u : UQ) : spinMatrix (u, 1) = leftMatrix (u : Q) := by
  apply matrix_eq_on_quaternions
  intro x
  simp [spinMatrix_apply, leftMatrix_apply]

lemma spin_qi_structure : spinMatrix (qi, 1) = complexStructure := by
  rw [spin_left_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMatrix, qi, unitOfCoordinates, complexStructure]

lemma conjugates_spin_left (u : UQ) (hu : u ^ 2 = -1) :
    ∃ q : O4, q * spin (u, 1) * q⁻¹ = spin (qi, 1) := by
  obtain ⟨v, hv⟩ := pure_conjugate ((sq_eq_neg_one_iff qi).mpr rfl) hu
  refine ⟨spin (v, 1), ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply Prod.ext
  · change v * u * v⁻¹ = qi
    rw [← hv, mul_assoc, mul_inv_cancel, mul_one]
  · simp

lemma conjugates_spin_right (u : UQ) (hu : u ^ 2 = -1) :
    ∃ q : O4, q * spin (1, u) * q⁻¹ = spin (qi, 1) := by
  obtain ⟨q, hq⟩ := conjugates_spin_left u hu
  refine ⟨q * starO, ?_⟩
  have he : starO * spin (1, u) * starO⁻¹ = spin (u, 1) := by
    rw [starO_swap, mul_assoc, mul_inv_cancel, mul_one]
    rfl
  calc
    _ = q * (starO * spin (1,u) * starO⁻¹) * q⁻¹ := by group
    _ = _ := by rw [he, hq]

lemma u2_conjugate_of_spin_commute (Γ : Subgroup SO4) (p : UQ × UQ)
    (hp : ∀ a : Γ, Commute (soInO a.val) (spin p))
    (hq : ∃ q : O4, q * spin p * q⁻¹ = spin (qi, 1)) :
    IsConjugateIntoU2 Γ := by
  obtain ⟨q, hq⟩ := hq
  refine ⟨q, ?_⟩
  intro a
  have h := (hp a).map (MulAut.conj q).toMonoidHom
  change Commute (q * soInO a.val * q⁻¹) (q * spin p * q⁻¹) at h
  rw [hq] at h
  have he := congrArg Subtype.val h.eq
  change (q.val * (a.val : Mat4) * (q⁻¹ : O4).val) * spinMatrix (qi,1) =
    spinMatrix (qi,1) * (q.val * (a.val : Mat4) * (q⁻¹ : O4).val) at he
  rwa [spin_qi_structure, show (q⁻¹ : O4).val = q.valᵀ from rfl] at he

lemma conjugate_of_free (Γ : Subgroup SO4) [Finite Γ] (hf : actsFreely Γ)
    (cover : ∀ A : SO4, ∃ p : UQ × UQ, spin p = soInO A) :
    IsConjugateIntoU2 Γ := by
  classical
  let L := liftGroup Γ
  letI : Finite L := finiteLift Γ
  let f : L →* UQ := (MonoidHom.fst UQ UQ).comp L.subtype
  let g : L →* UQ := (MonoidHom.snd UQ UQ).comp L.subtype
  have hL (a : Γ) : ∃ b : L, spin b.val = soInO a.val := by
    obtain ⟨b, hb⟩ := cover a.val
    refine ⟨⟨b, ?_⟩, hb⟩
    change spin b ∈ Γ.map soInO
    rw [hb]
    exact ⟨a.val, a.property, rfl⟩
  let z : L := ⟨(-1, -1), by
    change spin (-1,-1) ∈ Γ.map soInO
    rw [spin_neg_pair]
    exact (Γ.map soInO).one_mem⟩
  have hnf : ¬ ((∃ a b : f.range, a * b ≠ b * a) ∧
      (∃ a b : g.range, a * b ≠ b * a)) := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨b, hb₁, hb₂⟩ := simultaneous_order_four f g ⟨z, rfl⟩ ⟨z, rfl⟩ h₁ h₂
    obtain ⟨a, ha, hab⟩ : spin b.val ∈ Γ.map soInO := b.property
    let aΓ : Γ := ⟨a, ha⟩
    have ha1 : aΓ ≠ 1 := by
      intro h
      have h' : a = 1 := congrArg Subtype.val h
      rw [h', map_one] at hab
      rcases spin_ker_pair b.val hab.symm with he | he
      · change b.val.1 ^ 2 = -1 at hb₁
        simp [he] at hb₁
        exact neg_one_ne_one hb₁.symm
      · change b.val.1 ^ 2 = -1 at hb₁
        rw [he] at hb₁
        rw [pow_two, neg_one_mul, neg_neg] at hb₁
        exact neg_one_ne_one hb₁.symm
    obtain ⟨x, hx, hfix⟩ := spin_fixed_of_order_four b.val hb₁ hb₂
    apply hf aΓ ha1 x hx
    change (soInO a).val *ᵥ x = x
    rw [hab]
    exact hfix
  push_neg at hnf
  by_cases hLeft : ∃ a b : f.range, a * b ≠ b * a
  · have hRight := hnf hLeft
    obtain ⟨u, hu, hComm⟩ := commuting_direction g.range hRight
    apply u2_conjugate_of_spin_commute Γ (1, u) _ (conjugates_spin_right u hu)
    intro a
    obtain ⟨b, hb⟩ := hL a
    rw [← hb]
    apply Commute.map _ spin
    apply Prod.ext
    · simp
    · exact hComm ⟨g b, b, rfl⟩
  · push_neg at hLeft
    obtain ⟨u, hu, hComm⟩ := commuting_direction f.range hLeft
    apply u2_conjugate_of_spin_commute Γ (u, 1) _ (conjugates_spin_left u hu)
    intro a
    obtain ⟨b, hb⟩ := hL a
    rw [← hb]
    apply Commute.map _ spin
    apply Prod.ext
    · exact hComm ⟨f b, b, rfl⟩
    · simp

end

end OMA.TT

namespace OMA.TT

noncomputable section

open OMA.S_mo_407625 Quaternion
open scoped Matrix BigOperators

def spinOrStar : Subgroup O4 where
  carrier := {A | ∃ p : UQ × UQ, A = spin p ∨ A = spin p * starO}
  one_mem' := ⟨1, Or.inl (map_one spin).symm⟩
  mul_mem' := by
    rintro A B ⟨p, rfl | rfl⟩ ⟨q, rfl | rfl⟩
    · exact ⟨p*q, Or.inl (map_mul spin p q).symm⟩
    · exact ⟨p*q, Or.inr (by rw [map_mul, mul_assoc])⟩
    · refine ⟨p*q.swap, Or.inr ?_⟩
      rw [mul_assoc, starO_swap, map_mul, mul_assoc]
    · refine ⟨p*q.swap, Or.inl ?_⟩
      calc
        _ = spin p * (starO * spin q) * starO := by group
        _ = _ := by rw [starO_swap, map_mul]; simp only [mul_assoc, starO_square, mul_one]
  inv_mem' := by
    rintro A ⟨p, rfl | rfl⟩
    · exact ⟨p⁻¹, Or.inl (map_inv spin p).symm⟩
    · refine ⟨p⁻¹.swap, Or.inr ?_⟩
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right starO_square, ← map_inv, starO_swap]

def reflector (u : UQ) : O4 := spin (-u, u⁻¹) * starO

lemma reflector_mem (u : UQ) : reflector u ∈ spinOrStar := ⟨(-u,u⁻¹), Or.inr rfl⟩

lemma reflector_apply_quaternion (u : UQ) (x : Q) :
    (reflector u).val *ᵥ coordinates x =
      coordinates x - (2 * (coordinates (u : Q) ⬝ᵥ coordinates x)) • coordinates (u : Q) := by
  change (spinMatrix (-u,u⁻¹) * starMatrix) *ᵥ coordinates x = _
  rw [← Matrix.mulVec_mulVec, starMatrix_apply, spinMatrix_apply]
  simp only [Prod.fst, Prod.snd, inv_inv, Unitary.coe_neg]
  have hu := norm_coordinates u
  ext i
  fin_cases i <;>
    simp [coordinates, dotProduct, Fin.sum_univ_succ, re_mul, imI_mul, imJ_mul,
      imK_mul, re_neg, imI_neg, imJ_neg, imK_neg, re_star, imI_star, imJ_star, imK_star]
  · linear_combination x.re * hu
  · linear_combination x.imI * hu
  · linear_combination x.imJ * hu
  · linear_combination x.imK * hu

lemma reflector_apply (u : UQ) (x : Vec4) :
    (reflector u).val *ᵥ x = x - (2 * (coordinates (u : Q) ⬝ᵥ x)) • coordinates (u : Q) := by
  simpa only [coordinates_ofCoordinates] using reflector_apply_quaternion u (ofCoordinates x)

lemma reflector_between (x y : Vec4) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : x ≠ y) :
    ∃ u : UQ, (reflector u).val *ᵥ x = y ∧
      ∀ z : Vec4, (x-y) ⬝ᵥ z = 0 → (reflector u).val *ᵥ z = z := by
  let v := x-y
  let q := ofCoordinates v
  have hq : q ≠ 0 := by
    intro h
    apply hxy
    apply sub_eq_zero.mp
    change v = 0
    have hh : coordinates (ofCoordinates v) = coordinates 0 := congrArg coordinates h
    rw [coordinates_ofCoordinates] at hh
    rw [hh]
    ext i
    fin_cases i <;> rfl
  let s := q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2
  let d := Real.sqrt s
  have hs : 0 < s := quaternion_sum_sq_pos hq
  have hd : d ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hs' : d ^ 2 = v ⬝ᵥ v := by
    rw [Real.sq_sqrt hs.le]
    simp only [s, q, ofCoordinates, dotProduct, Fin.sum_univ_succ, Finset.sum_empty, pow_two]
    simp only [show Fin.succ (0 : Fin 3) = 1 by rfl,
      show (Fin.succ (0 : Fin 2)).succ = 2 by rfl,
      show (Fin.succ (0 : Fin 1)).succ.succ = 3 by rfl]
    ring
  let u := normalized q hq
  have hu : coordinates (u : Q) = d⁻¹ • v := by
    ext i
    fin_cases i <;> rfl
  have hdv (z : Vec4) : coordinates (u : Q) ⬝ᵥ z = d⁻¹ * (v ⬝ᵥ z) := by
    rw [hu]
    simp [dotProduct, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul]
    ring
  have hvx : 2 * (v ⬝ᵥ x) = d ^ 2 := by
    rw [hs']
    dsimp [v]
    rw [sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, hx, hy,
      dotProduct_comm x y]
    ring
  refine ⟨u, ?_, ?_⟩
  · rw [reflector_apply, hdv, hu]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have he : (2 * (d⁻¹ * (v ⬝ᵥ x))) * d⁻¹ = 1 := by
      field_simp
      exact hvx
    rw [← mul_assoc, he, one_mul]
    change x i - (x i - y i) = y i
    ring
  · intro z hz
    change v ⬝ᵥ z = 0 at hz
    rw [reflector_apply, hdv, hz]
    simp

lemma orthogonal_dot (A : O4) (x y : Vec4) :
    (A.val *ᵥ x) ⬝ᵥ (A.val *ᵥ y) = x ⬝ᵥ y := by
  have hA : A.valᵀ * A.val = 1 := congrArg Subtype.val (inv_mul_cancel A)
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA,
    Matrix.vecMul_one]

def axis (i : Fin 4) : Vec4 := Pi.single i 1

lemma axis_dot (i j : Fin 4) : axis i ⬝ᵥ axis j = if i = j then 1 else 0 := by
  simp [axis, dotProduct, Pi.single_apply, eq_comm]

lemma matrix_eq_on_axes {A B : Mat4} (h : ∀ i, A *ᵥ axis i = B *ᵥ axis i) : A = B := by
  ext i j
  simpa [axis, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h j) i

set_option maxHeartbeats 1000000 in
lemma all_orthogonal_spinOrStar (A : O4) : A ∈ spinOrStar := by
  have step (k : ℕ) (hk : k ≤ 4) :
      ∃ R : O4, R ∈ spinOrStar ∧
        ∀ i : Fin 4, i.val < k → (R * A).val *ᵥ axis i = axis i := by
    induction k with
    | zero =>
      exact ⟨1, spinOrStar.one_mem, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨R, hR, hOld⟩ := ih (by omega)
      let j : Fin 4 := ⟨k, by omega⟩
      let C := R * A
      let x := C.val *ᵥ axis j
      let y := axis j
      by_cases he : x = y
      · refine ⟨R, hR, ?_⟩
        intro i hi
        by_cases hij : i = j
        · subst i
          exact he
        · apply hOld
          have hv : i.val ≠ k := fun h => hij (Fin.ext h)
          omega
      · have hy : y ⬝ᵥ y = 1 := by simp [y, axis_dot]
        have hx : x ⬝ᵥ x = 1 := (orthogonal_dot C (axis j) (axis j)).trans hy
        obtain ⟨u, hu, huFix⟩ := reflector_between x y hx hy he
        refine ⟨reflector u * R, spinOrStar.mul_mem (reflector_mem u) hR, ?_⟩
        intro i hi
        change ((reflector u).val * R.val * A.val) *ᵥ axis i = axis i
        rw [mul_assoc, ← Matrix.mulVec_mulVec]
        change (reflector u).val *ᵥ (C.val *ᵥ axis i) = axis i
        by_cases hij : i = j
        · subst i
          exact hu
        · have hv : i.val ≠ k := fun h => hij (Fin.ext h)
          have hiOld : i.val < k := by omega
          have hCi : C.val *ᵥ axis i = axis i := hOld i hiOld
          rw [hCi]
          apply huFix
          have hd : x ⬝ᵥ axis i = y ⬝ᵥ axis i := by
            simpa only [x, y, hCi] using orthogonal_dot C (axis j) (axis i)
          rw [sub_dotProduct, hd, sub_self]
  obtain ⟨R, hR, hRA⟩ := step 4 le_rfl
  have he : R * A = 1 := by
    apply Subtype.ext
    apply matrix_eq_on_axes
    intro i
    simpa using hRA i i.isLt
  have hAi : A = R⁻¹ := (inv_eq_of_mul_eq_one_right he).symm
  rw [hAi]
  exact spinOrStar.inv_mem hR

lemma det_leftMatrix (a : Q) :
    (leftMatrix a).det = (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, leftMatrix, Fin.succAbove]
  ring

lemma det_starMatrix : starMatrix.det = -1 := by
  norm_num [starMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]

lemma det_spinMatrix (p : UQ × UQ) : (spinMatrix p).det = 1 := by
  simp [spinMatrix, Matrix.det_mul, det_leftMatrix, det_starMatrix, norm_coordinates]

lemma spin_cover (A : SO4) : ∃ p : UQ × UQ, spin p = soInO A := by
  obtain ⟨p, h | h⟩ := all_orthogonal_spinOrStar (soInO A)
  · exact ⟨p, h.symm⟩
  · have hd := congrArg (fun M : O4 => M.val.det) h
    change A.val.det = (spinMatrix p * starMatrix).det at hd
    rw [(Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2, Matrix.det_mul,
      det_spinMatrix, det_starMatrix, one_mul] at hd
    norm_num at hd

end

end OMA.TT


theorem OMA.solution : type_of% @OMA.S_mo_407625.main := by
  intro Γ _ hfree _
  exact OMA.TT.conjugate_of_free Γ hfree OMA.TT.spin_cover
