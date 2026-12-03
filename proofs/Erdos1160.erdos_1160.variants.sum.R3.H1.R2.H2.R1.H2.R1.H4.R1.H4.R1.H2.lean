import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace OMA.EvenSimple172To356

lemma z7 (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

def zo {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { e.permCongr with
    map_mul' := fun p q => by ext y; simp [Equiv.permCongr_apply] }

lemma zg {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma zc {S : Type*} [Group S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ H)) := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have zt : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ : ∃ g : S, g ∉ H := by
      by_contra! hall; exact hH (eq_top_iff.mpr fun x _ => hall x)
    have hg_ker : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
    let q1 : S ⧸ H := QuotientGroup.mk 1
    have hact : φ g q1 = q1 := by rw [MonoidHom.mem_ker.mp hg_ker]; rfl
    have hsmul : φ g q1 = QuotientGroup.mk g := by
      change g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk g
      change QuotientGroup.mk (g * 1) = QuotientGroup.mk g; rw [mul_one]
    have hginv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp (hsmul.symm.trans hact)
    rw [mul_one] at hginv
    exact hg (inv_inv g ▸ H.inv_mem hginv)
  have k5 : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right zt
  exact (MonoidHom.ker_eq_bot_iff φ).mp k5

lemma za {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) {m : ℕ} (hidx : H.index = m) :
    ∃ φ : S →* alternatingGroup (Fin m), Function.Injective φ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hcard_Q : Fintype.card (S ⧸ H) = m := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let eQ : S ⧸ H ≃ Fin m := Fintype.equivFinOfCardEq hcard_Q
  let φ₀ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hφ₀_inj : Function.Injective φ₀ := zc H hH
  let φ : S →* Equiv.Perm (Fin m) := (zo eQ).toMonoidHom.comp φ₀
  have hφ_inj : Function.Injective φ := (zo eQ).injective.comp hφ₀_inj
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · exfalso; apply hnc
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
    · exact htop
  have kb : ∀ x : S, φ x ∈ alternatingGroup (Fin m) := fun x => by
    have hx : x ∈ ψ.ker := by rw [hψ_top]; trivial
    exact Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)
  refine ⟨{ toFun := fun x => ⟨φ x, kb x⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun a b => Subtype.ext (map_mul φ a b) },
    fun a b h => hφ_inj (congrArg Subtype.val h)⟩

lemma z5 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (H : Subgroup S) (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let m := H.index
  obtain ⟨φ_alt, hφ_alt_inj⟩ := za hnc H hH (m := m) rfl
  have hS_eq : Nat.card S = Nat.card φ_alt.range :=
    Nat.card_congr (Equiv.ofInjective φ_alt hφ_alt_inj)
  have jv : Nat.card S ∣ Nat.card (alternatingGroup (Fin m)) :=
    hS_eq ▸ φ_alt.range.card_subgroup_dvd_card
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m ≤ 1 := by omega
    have jp : Nat.card (alternatingGroup (Fin m)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> decide
    have hS_le1 : Nat.card S ≤ 1 :=
      (Nat.card_le_card_of_injective φ_alt hφ_alt_inj).trans jp
    have hgt1 : 1 < Nat.card S := Finite.one_lt_card
    omega
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm_ge2
  have jx : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  obtain ⟨d, hd⟩ := jv
  refine ⟨d, ?_⟩
  rw [← jx, hd, mul_assoc]

lemma z1 {S : Type*} [Group S] [Finite S]
    (p k m : ℕ) (hp : p.Prime) [Fact p.Prime] (hm0 : m ≠ 0) (hpm : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ k * m) (P : Sylow p S) : Nat.card P = p ^ k := by
  have hfact : (Nat.card S).factorization p = k := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0,
      Nat.Prime.factorization_pow hp, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  rw [P.card_eq_multiplicity, hfact]

lemma z0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (hndvd : ¬ (2 * (p ^ k * m) ∣ m.factorial)) (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hP_card : Nat.card P = p ^ k := z1 p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hne_top : P.toSubgroup ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hidx; omega
  have hdvd := z5 hnc P.toSubgroup hne_top
  rw [hcard, hidx] at hdvd
  exact hndvd hdvd

lemma z6 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    haveI : Fact p.Prime := ⟨hp⟩
    2 ≤ Nat.card (Sylow p S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  by_contra hlt
  have hsub : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let P : Sylow p S := Classical.arbitrary (Sylow p S)
  have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
  have jj : 1 ≤ (Nat.card S).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos.ne') hdvd
  have hP_gt1 : 1 < Nat.card P := by
    rw [P.card_eq_multiplicity]
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ (Nat.card S).factorization p := Nat.pow_le_pow_right hp.pos jj
  have hne_bot : P.toSubgroup ≠ ⊥ := by
    intro hbot; change Nat.card P.toSubgroup > 1 at hP_gt1; rw [hbot] at hP_gt1; simp at hP_gt1
  have htop : P.toSubgroup = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm).resolve_left hne_bot
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p := by
    have h1 : Nat.card P = p ^ (Nat.card S).factorization p := P.card_eq_multiplicity
    change Nat.card P.toSubgroup = _ at h1; rw [htop] at h1; simpa using h1
  exact zg hnc p _ hp hS_card

lemma z3 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k m : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hm0 : 0 < m) (hpm : ¬ p ∣ m)
    (huniq : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1)
    (hcard : Nat.card S = p ^ k * m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  have hp_dvd : p ∣ Nat.card S := by
    rw [hcard]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := z6 hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p ^ k := z1 p k m hp (by omega) hpm hcard P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm (p ^ k) m] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd hm0 hdvd
  have heq1 : Nat.card (Sylow p S) = 1 :=
    huniq ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  omega

lemma z2 {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hc : Nat.card H = Nat.card K) : H = K := by
  classical
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let inc (x : H) : K := ⟨x.1, hle x.2⟩
  have hinj : Function.Injective inc := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : K → G) h)
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]⟩
  apply le_antisymm hle
  intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
  have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2

/-- Burnside normal `p`-complement contradiction when `N_S(P) ≤ C_S(P)`. -/
lemma z8 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (P : Sylow p S) (hP_gt1 : 1 < Nat.card P)
    (hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) : False := by
  let _ : P.toSubgroup.FiniteIndex := inferInstance
  let K := (MonoidHom.transferSylow P hNP).ker
  have hcomp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P hNP
  have hK_idx : K.index = Nat.card P := hcomp.symm.index_eq_card
  have jf : K ≠ ⊤ := by
    intro htop; rw [htop, Subgroup.index_top] at hK_idx; omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance).resolve_right jf
  have hm := K.index_mul_card
  rw [hK_idx, hK_bot, Subgroup.card_bot, mul_one] at hm
  have hS_card : Nat.card S = p ^ (Nat.card S).factorization p :=
    hm.symm.trans P.card_eq_multiplicity
  exact zg hnc p _ hp hS_card

/-- If `|S| = p * m` (`p` prime, `¬ p ∣ m`) and the only `d > 1` dividing `m` with `d % p = 1`
is `d = m`, then `N_S(P) = P ≤ C_S(P)`, contradicting simplicity by Burnside transfer! -/
lemma zb {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p m : ℕ) (hp : p.Prime) (hm1 : 1 < m) (hpm : ¬ p ∣ m)
    (honly : ∀ d : Fin (m + 1), d.val ∣ m → d.val % p = 1 → d.val = 1 ∨ d.val = m)
    (hcard : Nat.card S = p * m) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (Sylow p S) := z7 S p
  have hp_dvd : p ∣ Nat.card S := by rw [hcard]; exact dvd_mul_right p m
  have hge2 : 2 ≤ Nat.card (Sylow p S) := z6 hnc hp hp_dvd
  let P : Sylow p S := Classical.arbitrary _
  have hP_card : Nat.card P = p := by
    simpa [pow_one] using z1 p 1 m hp (by omega) hpm (by simpa [pow_one] using hcard) P
  have hidx : P.toSubgroup.index = m := by
    have hmul := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hmul
    rw [hP_card, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card (Sylow p S) ∣ m := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow p S) % p = 1 :=
    Eq.trans (card_sylow_modEq_one p S) (Nat.mod_eq_of_lt hp.one_lt)
  have hle : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hnp_or : Nat.card (Sylow p S) = 1 ∨ Nat.card (Sylow p S) = m :=
    honly ⟨Nat.card (Sylow p S), Nat.lt_succ_of_le hle⟩ hdvd hmod
  have hnp_eq : Nat.card (Sylow p S) = m := hnp_or.resolve_left (by omega)
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = m := (Sylow.card_eq_index_normalizer P).symm.trans hnp_eq
  have hN_card : Nat.card N = p := by
    have hmul := N.index_mul_card
    rw [hN_idx, hcard, mul_comm p m] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  have hP_eq_N : P.toSubgroup = N :=
    z2 P.le_normalizer (hP_card.trans hN_card.symm)
  obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  have : IsMulCommutative P.toSubgroup := ⟨⟨fun a b => by
    obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
    exact zpow_mul_comm g₀ u v⟩⟩
  have hNP : Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
    change N ≤ Subgroup.centralizer (P : Set S)
    rw [← hP_eq_N]; exact P.le_centralizer
  exact z8 hnc hp P (hP_card.symm ▸ hp.one_lt) hNP

lemma zn {G : Type*} [Group G] {p : ℕ} {x : G} (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p]
  rw [pow_add, pow_mul, hxp, one_pow, mul_one]

/- Special Case 1: `|S| = 300 = 5 ^ 2 * 12` (`n_5 = 6` => `600 ∣ 6! = 720` false!) -/

lemma q2 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 300) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 25 :=
    z1 5 2 12 (by decide) (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 12 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 12 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have hn5 : Nat.card (Sylow 5 S) = 6 := by
    have hle : Nat.card (Sylow 5 S) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    interval_cases c <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hN5_idx : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have zl : N5 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN5_idx; omega
  have zr := z5 hnc N5 zl
  rw [hcard, hN5_idx] at zr
  revert zr; decide

/- Special Case 2: `|S| = 180` (`n_5 = 6` => index-2 normal subgroup of `A_6`!) -/

lemma q3 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 180) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by decide) (by omega)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 5 :=
    z1 5 1 36 (by decide) (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 36 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 36 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have q9 : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 36 := by
    have hle : Nat.card (Sylow 5 S) ≤ 36 := Nat.le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    interval_cases c <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  rcases q9 with hn6 | hn36
  · have hN5_idx : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn6
    have zl : N5 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN5_idx; omega
    obtain ⟨φ, hφ_inj⟩ := za hnc N5 zl hN5_idx
    have zu : Nat.card φ.range = 180 :=
      (Nat.card_congr (Equiv.ofInjective φ hφ_inj)).symm.trans hcard
    have qu : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      have : Nontrivial (Fin 6) := ⟨0, 1, by decide⟩
      have h2 : 2 * Nat.card (alternatingGroup (Fin 6)) = 720 := by
        rw [Nat.card_eq_fintype_card, two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
        decide
      omega
    have hidx2 : φ.range.index = 2 := by
      have hm := φ.range.index_mul_card
      rw [zu, qu] at hm; omega
    have hnorm : φ.range.Normal := Subgroup.normal_of_index_eq_two hidx2
    have hsimpA6 : IsSimpleGroup (alternatingGroup (Fin 6)) :=
      alternatingGroup.isSimpleGroup (by simp)
    rcases hsimpA6.eq_bot_or_eq_top_of_normal φ.range hnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at zu; omega
    · rw [htop, Subgroup.card_top, qu] at zu; omega
  · -- `n_5 = 36` => `|N5| = 5`, so `N5 = P5 ≤ C_S(P5)`, killed by Burnside transfer!
    have hN5_idx : N5.index = 36 := (Sylow.card_eq_index_normalizer P5).symm.trans hn36
    have qb : Nat.card N5 = 5 := by
      have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
    have hP5_eq : P5.toSubgroup = N5 :=
      z2 P5.le_normalizer (zf.trans qb.symm)
    obtain ⟨g₀, hg₀⟩ := (isCyclic_of_prime_card zf).exists_generator
    have : IsMulCommutative P5.toSubgroup := ⟨⟨fun a b => by
      obtain ⟨u, rfl⟩ := hg₀ a; obtain ⟨v, rfl⟩ := hg₀ b
      exact zpow_mul_comm g₀ u v⟩⟩
    have hNP : Subgroup.normalizer (P5 : Set S) ≤ Subgroup.centralizer (P5 : Set S) := by
      change N5 ≤ Subgroup.centralizer (P5 : Set S)
      rw [← hP5_eq]; exact P5.le_centralizer
    exact z8 hnc (by decide) P5 (by omega) hNP

/- Special Case 3: `|S| = 240` (`n_5 = 16` => `|N_5| = 15` => `N_5 ≤ C_S(P_5)` => Burnside!) -/

lemma zz {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 240) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Finite (Sylow 5 S) := z7 S 5
  have h5_ge2 : 2 ≤ Nat.card (Sylow 5 S) := z6 hnc (by decide) (by rw [hcard]; decide)
  let P5 : Sylow 5 S := Classical.arbitrary _
  have zf : Nat.card P5 = 5 :=
    z1 5 1 48 (by decide) (by decide) (by decide) hcard P5
  have hidx : P5.toSubgroup.index = 48 := by
    have hm := P5.toSubgroup.index_mul_card
    change P5.toSubgroup.index * Nat.card P5 = Nat.card S at hm
    rw [zf, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 5 S) ∣ 48 := hidx ▸ Sylow.card_dvd_index P5
  have hmod : Nat.card (Sylow 5 S) % 5 = 1 := card_sylow_modEq_one 5 S
  have q9 : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 16 := by
    have hle : Nat.card (Sylow 5 S) ≤ 48 := Nat.le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 5 S)
    change c ∣ 48 at hdvd
    change c % 5 = 1 at hmod
    change 2 ≤ c at h5_ge2
    interval_cases c <;> omega
  let N5 := Subgroup.normalizer (P5 : Set S)
  have hn5 : Nat.card (Sylow 5 S) = 16 := q9.resolve_left fun hn6 => by
    have qy : N5.index = 6 := (Sylow.card_eq_index_normalizer P5).symm.trans hn6
    have zl : N5 ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at qy; omega
    have zr := z5 hnc N5 zl
    rw [hcard, qy] at zr
    revert zr; decide
  have hN5_idx : N5.index = 16 := (Sylow.card_eq_index_normalizer P5).symm.trans hn5
  have qb : Nat.card N5 = 15 := by
    have hm := N5.index_mul_card; rw [hN5_idx, hcard] at hm; omega
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card zf).exists_generator
  let x : S := x₀.1
  have hzpow_x : Subgroup.zpowers x = P5.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr x₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = 5 := by rw [← Nat.card_zpowers, hzpow_x]; exact zf
  have hx_pow5 : x ^ 5 = 1 := hord_x ▸ pow_orderOf_eq_one x
  let pow5Map (i : Fin 5) : P5.toSubgroup := ⟨x ^ i.val, P5.toSubgroup.pow_mem x₀.2 i.val⟩
  have qi : Function.Injective pow5Map := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := x ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : 5 ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype P5.toSubgroup := Fintype.ofFinite _
  have ji : Function.Bijective pow5Map := (Fintype.bijective_iff_injective_and_card pow5Map).mpr
    ⟨qi, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      show Nat.card P5.toSubgroup = 5 from zf]⟩
  have hNP : N5 ≤ Subgroup.centralizer (P5 : Set S) := by
    intro g hg
    have hg15 : g ^ 15 = 1 := by
      have h1 : (⟨g, hg⟩ : N5) ^ 15 = 1 := by
        have hp := pow_card_eq_one' (x := (⟨g, hg⟩ : N5))
        rwa [qb] at hp
      exact congrArg Subtype.val h1
    have hgx_P5 : g * x * g⁻¹ ∈ P5.toSubgroup := (Subgroup.mem_normalizer_iff.mp hg x).mp x₀.2
    obtain ⟨r, hr⟩ := ji.2 ⟨g * x * g⁻¹, hgx_P5⟩
    have hr_eq : g * x * g⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
    have jq : ∀ m : ℕ, ∀ k : ℕ, (g ^ m) * x ^ k * (g ^ m)⁻¹ = x ^ (r.val ^ m * k) := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        have hstep1 : ∀ a : ℕ, g * x ^ a * g⁻¹ = (x ^ r.val) ^ a := fun a => by
          induction a with
          | zero => simp
          | succ a iha =>
            calc g * x ^ (a + 1) * g⁻¹ = (g * x ^ a * g⁻¹) * (g * x * g⁻¹) := by group
              _ = (x ^ r.val) ^ a * x ^ r.val := by rw [iha, hr_eq]
              _ = (x ^ r.val) ^ (a + 1) := (pow_succ _ _).symm
        calc g ^ (m + 1) * x ^ k * (g ^ (m + 1))⁻¹
            = g * (g ^ m * x ^ k * (g ^ m)⁻¹) * g⁻¹ := by rw [pow_succ']; group
          _ = g * x ^ (r.val ^ m * k) * g⁻¹ := by rw [ih k]
          _ = (x ^ r.val) ^ (r.val ^ m * k) := hstep1 _
          _ = x ^ (r.val ^ (m + 1) * k) := by rw [← pow_mul, pow_succ', mul_assoc]
    have hr15_x : x ^ (r.val ^ 15) = x := by
      have h := jq 15 1
      rw [hg15, pow_one, mul_one] at h
      simpa using h.symm
    have q5 : r.val ^ 15 % 5 = 1 := by
      have h1 : pow5Map ⟨r.val ^ 15 % 5, Nat.mod_lt _ (by decide)⟩ = pow5Map ⟨1, by decide⟩ := by
        apply Subtype.ext
        change x ^ (r.val ^ 15 % 5) = x ^ 1
        rw [zn hx_pow5, hr15_x, pow_one]
      exact congrArg Fin.val (qi h1)
    have hr1 : r = 1 := by
      fin_cases r
      · exact absurd q5 (by decide)
      · rfl
      · exact absurd q5 (by decide)
      · exact absurd q5 (by decide)
      · exact absurd q5 (by decide)
    have k1 : Commute g x := by
      rw [hr1] at hr_eq
      calc g * x = (g * x * g⁻¹) * g := by group
        _ = x * g := by simpa using congrArg (· * g) hr_eq
    rw [Subgroup.mem_centralizer_iff]
    intro p hp
    have hp_x : p ∈ Subgroup.zpowers x := hzpow_x.symm ▸ hp
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp_x
    exact (k1.zpow_right n).symm
  exact z8 hnc (by decide) P5 (by omega) hNP

/- Special Cases 4 & 5: `|S| = 264` (`p = 11`) and `|S| = 336` (`p = 7`) via `p ≡ 3 (mod 4)` Normalizer Involution Sign! -/

/-- General lemma: if `p` is an odd prime with `p % 4 = 3`, `P : Sylow p S` has `|P| = p`,
`N := N_S(P)` has index `p + 1` in `S`, `2 ∣ |N|`, and `¬ p ∣ (|N| / p)` (i.e. `P` is the unique
order-`p` subgroup in `N` via `gcd(p, [N : P]) = 1`), then an involution `t ∈ N` acts on
`S ⧸ N` (`p + 1` points) either trivially (`t = 1`) or as `(p - 1) / 2` swaps (`sign = -1`),
contradicting `S ↪ alternatingGroup`! -/
lemma z9 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p q : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp4 : p % 4 = 3) (hq_even : 2 ∣ q) (hpq_cop : Nat.Coprime p q)
    (P : Sylow p S) (hP_card : Nat.card P = p)
    (hN_idx : (Subgroup.normalizer (P : Set S)).index = p + 1)
    (hN_card : Nat.card (Subgroup.normalizer (P : Set S)) = p * q) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let N := Subgroup.normalizer (P : Set S)
  have zs : N ≠ ⊤ := by
    intro htop
    have h1 : N.index = p + 1 := hN_idx
    rw [htop, Subgroup.index_top] at h1
    have := hp.pos
    omega
  obtain ⟨x₀, hx₀_gen⟩ := (isCyclic_of_prime_card hP_card).exists_generator
  let x : S := x₀.1
  have hzpow_x : Subgroup.zpowers x = P.toSubgroup := by
    apply le_antisymm (Subgroup.zpowers_le.mpr x₀.2)
    intro z hz; obtain ⟨n, hn⟩ := hx₀_gen ⟨z, hz⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hord_x : orderOf x = p := by rw [← Nat.card_zpowers, hzpow_x]; exact hP_card
  have hx_powp : x ^ p = 1 := hord_x ▸ pow_orderOf_eq_one x
  have hx_N : x ∈ N := P.le_normalizer x₀.2
  -- Quotient `N ⧸ (P.subgroupOf N)` has card `q`
  let P_N : Subgroup N := P.toSubgroup.subgroupOf N
  have hP_N_norm : P_N.Normal := Subgroup.normal_in_normalizer
  have jg : Nat.card P_N = p :=
    (Nat.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, P.le_normalizer z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans hP_card
  have jb : Nat.card (N ⧸ P_N) = q := by
    have hm := P_N.index_mul_card
    rw [Subgroup.index_eq_card, jg, hN_card, mul_comm _ p] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos hm
  -- `x` fixes NO coset `q₀ ≠ mk 1` in `S ⧸ N`!
  let q1 : S ⧸ N := QuotientGroup.mk 1
  have jo : ∀ q₀ : S ⧸ N, q₀ ≠ q1 → x • q₀ ≠ q₀ := by
    intro q₀ hq₀_ne hx_fix
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    change QuotientGroup.mk (x * g) = QuotientGroup.mk g at hx_fix
    have hginv : (x * g)⁻¹ * g ∈ N := QuotientGroup.eq.mp hx_fix
    have hu_N : g⁻¹ * x * g ∈ N := by
      have h := N.inv_mem (by simpa [mul_assoc] using hginv)
      simpa [mul_assoc] using h
    let uN : N := ⟨g⁻¹ * x * g, hu_N⟩
    let uQ : N ⧸ P_N := QuotientGroup.mk uN
    have qk : orderOf uQ ∣ p := by
      apply orderOf_dvd_of_pow_eq_one
      have hu_p : (g⁻¹ * x * g) ^ p = 1 := by
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_pow φg x p
        change g⁻¹ * x ^ p * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ p at hm
        rw [inv_inv, hx_powp] at hm
        simpa [mul_assoc] using hm.symm
      have huN_p : uN ^ p = 1 := Subtype.ext hu_p
      change QuotientGroup.mk (uN ^ p) = QuotientGroup.mk 1
      rw [huN_p]
    have qn : orderOf uQ ∣ q := jb ▸ orderOf_dvd_natCard uQ
    have hu_ord1 : orderOf uQ = 1 := Nat.eq_one_of_dvd_coprimes hpq_cop qk qn
    have huQ_1 : QuotientGroup.mk (s := P_N) uN = QuotientGroup.mk 1 := orderOf_eq_one_iff.mp hu_ord1
    have hu_P : g⁻¹ * x * g ∈ P.toSubgroup := by
      have h1 := P_N.inv_mem (QuotientGroup.eq.mp huQ_1)
      have h2 : uN ∈ P_N := by simpa using h1
      exact h2
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let conjG (z : P.toSubgroup) : P.toSubgroup :=
      ⟨g⁻¹ * z.1 * g, by
        have hz_x : z.1 ∈ Subgroup.zpowers x := hzpow_x.symm ▸ z.2
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hz_x
        rw [← hn]
        let φg : S →* S := MulAut.conj g⁻¹
        have hm := map_zpow φg x n
        change g⁻¹ * x ^ n * (g⁻¹)⁻¹ = (g⁻¹ * x * (g⁻¹)⁻¹) ^ n at hm
        rw [inv_inv] at hm
        rw [hm]
        exact P.toSubgroup.zpow_mem hu_P n⟩
    have j4 : Function.Injective conjG := fun a b h => by
      have heq : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val h
      apply Subtype.ext
      calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
        _ = g * (g⁻¹ * b.1 * g) * g⁻¹ := by rw [heq]
        _ = b.1 := by group
    have j6 : Function.Bijective conjG :=
      (Fintype.bijective_iff_injective_and_card conjG).mpr ⟨j4, rfl⟩
    have hg_N : g ∈ N := by
      change g ∈ Subgroup.normalizer (P.toSubgroup : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro y; constructor
      · intro hy
        obtain ⟨z, hz⟩ := j6.2 ⟨y, hy⟩
        have hzy : g⁻¹ * z.1 * g = y := congrArg Subtype.val hz
        have hgy : g * y * g⁻¹ = z.1 := by rw [← hzy]; group
        rw [hgy]; exact z.2
      · intro hy
        have h := (conjG ⟨g * y * g⁻¹, hy⟩).2
        change g⁻¹ * (g * y * g⁻¹) * g ∈ P.toSubgroup at h
        rwa [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at h
    apply hq₀_ne
    change QuotientGroup.mk g = QuotientGroup.mk 1
    rw [QuotientGroup.eq]
    simpa using N.inv_mem hg_N
  -- Pick involution `t ∈ N` (`2 ∣ p * q`)
  let _ : Fintype N := Fintype.ofFinite _
  have h2_N : 2 ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, hN_card]
    exact dvd_mul_of_dvd_right hq_even p
  obtain ⟨t₀, ht₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_N
  let t : S := t₀.1
  have ht_N : t ∈ N := t₀.2
  have hord_t : orderOf t = 2 :=
    (orderOf_injective N.subtype Subtype.val_injective t₀).trans ht₀_ord
  have ht_ne1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at hord_t; omega
  have ht_sq : t ^ 2 = 1 := hord_t ▸ pow_orderOf_eq_one t
  -- `⟨t⟩` (`2`-group!) fixes `q1` and at least one `q₀ ≠ q1` (since `|(S ⧸ N) \ {q1}| = p` is odd!)
  let T : Subgroup S := Subgroup.zpowers t
  have hT_card : Nat.card T = 2 := by rw [Nat.card_zpowers, hord_t]
  have jh : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hT_card)
  have hT_le_N : T ≤ N := Subgroup.zpowers_le.mpr ht_N
  have qh : ∀ g : T, g • q1 = q1 := fun g => by
    change QuotientGroup.mk (g.1 * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using N.inv_mem (hT_le_N g.2)
  let X_compl := {q : S ⧸ N // q ≠ q1}
  let _ : MulAction T X_compl :=
    { smul := fun g q => ⟨g • q.1, fun h => q.2 (by
        have h1 : g⁻¹ • (g • q.1) = g⁻¹ • q1 := congrArg (fun z => g⁻¹ • z) h
        rw [inv_smul_smul, qh g⁻¹] at h1; exact h1)⟩
      one_smul := fun q => Subtype.ext (one_smul T q.1)
      mul_smul := fun g₁ g₂ q => Subtype.ext (mul_smul g₁ g₂ q.1) }
  let _ : Fintype (S ⧸ N) := Fintype.ofFinite _
  let _ : Fintype X_compl := Fintype.ofFinite _
  have hcard_Q : Fintype.card (S ⧸ N) = p + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hN_idx]
  have hcard_X : Fintype.card X_compl = p := by
    have hsum : Fintype.card ({q : S ⧸ N // q = q1} ⊕ X_compl) = Fintype.card (S ⧸ N) :=
      Fintype.card_congr (Equiv.sumCompl (fun q : S ⧸ N => q = q1))
    rw [Fintype.card_sum, Fintype.card_unique, hcard_Q] at hsum; omega
  have qq : Fintype.card X_compl ≡ Fintype.card (MulAction.fixedPoints T X_compl) [MOD 2] := by
    simpa [Nat.card_eq_fintype_card] using jh.card_modEq_card_fixedPoints X_compl
  have jw : 0 < Fintype.card (MulAction.fixedPoints T X_compl) := by
    rw [hcard_X] at qq
    have hm : p % 2 = Fintype.card (MulAction.fixedPoints T X_compl) % 2 := qq
    omega
  obtain ⟨⟨⟨q₀, hq₀_ne⟩, hq₀_fix⟩⟩ : Nonempty (MulAction.fixedPoints T X_compl) :=
    Fintype.card_pos_iff.mp jw
  have qc₀ : t • q₀ = q₀ :=
    congrArg Subtype.val (hq₀_fix ⟨t, Subgroup.mem_zpowers t⟩)
  have qj : t • q1 = q1 := qh ⟨t, Subgroup.mem_zpowers t⟩
  -- `P` acts transitively on `X_compl` (`p` points: `(x ^ i) • q₀` for `i : Fin p` are distinct!)
  let orbMap (i : Fin p) : X_compl :=
    ⟨(x ^ i.val) • q₀, fun h => hq₀_ne (by
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • q1 :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) h
      rw [inv_smul_smul] at h1
      have hq1 : (x ^ i.val)⁻¹ • q1 = q1 := by
        change QuotientGroup.mk ((x ^ i.val)⁻¹ * 1) = QuotientGroup.mk 1
        rw [mul_one, QuotientGroup.eq]
        simpa using N.pow_mem hx_N i.val
      exact h1.trans hq1)⟩
  have qw : Function.Injective orbMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    by_contra hne
    have hdiff_pos : 0 < j.val - i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have jt : j.val - i.val < p := by omega
    have hfix_d : (x ^ (j.val - i.val)) • q₀ = q₀ := by
      have heq : (x ^ i.val) • q₀ = (x ^ j.val) • q₀ := congrArg Subtype.val hij
      have h1 : (x ^ i.val)⁻¹ • ((x ^ i.val) • q₀) = (x ^ i.val)⁻¹ • ((x ^ j.val) • q₀) :=
        congrArg (fun z => (x ^ i.val)⁻¹ • z) heq
      rw [inv_smul_smul, ← mul_smul] at h1
      have hpow_d : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
        apply mul_left_cancel (a := x ^ i.val)
        calc x ^ i.val * ((x ^ i.val)⁻¹ * x ^ j.val) = x ^ j.val := by group
          _ = x ^ (i.val + (j.val - i.val)) := by rw [Nat.add_sub_of_le hle]
          _ = x ^ i.val * x ^ (j.val - i.val) := pow_add _ _ _
      rw [hpow_d] at h1
      exact h1.symm
    -- Since `0 < d < p` and `p` is prime, `gcd(d, p) = 1`, so `orderOf (x ^ d) = p`? Even simpler:
    -- `Subgroup.zpowers (x ^ d) ≤ P` has `x ^ d ≠ 1`, so `zpowers (x ^ d) = P`, hence `x ∈ zpowers (x ^ d)`!
    let d := j.val - i.val
    have hxd_ne1 : x ^ d ≠ 1 := by
      intro h1
      have hdvd : p ∣ d := hord_x ▸ orderOf_dvd_of_pow_eq_one h1
      have := Nat.eq_zero_of_dvd_of_lt hdvd jt
      omega
    have hxd_ord : orderOf (x ^ d) = p := by
      have hp_pow : (x ^ d) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx_powp, one_pow]
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp_pow) with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hxd_ne1
      · exact hp_eq
    have hz_eq : Subgroup.zpowers (x ^ d) = P.toSubgroup :=
      z2 (Subgroup.zpowers_le.mpr (P.toSubgroup.pow_mem x₀.2 d))
        (by rw [Nat.card_zpowers, hxd_ord, hP_card])
    have jn : x ∈ Subgroup.zpowers (x ^ d) := hz_eq.symm ▸ x₀.2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp jn
    have jc : ∀ n : ℤ, ((x ^ d) ^ n) • q₀ = q₀ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, mul_smul, hfix_d, ih]
      | pred k ih =>
        have hinv : (x ^ d)⁻¹ • q₀ = q₀ := by
          have h := congrArg (fun z => (x ^ d)⁻¹ • z) hfix_d
          rw [inv_smul_smul] at h; exact h.symm
        rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
    have hx_fix : x • q₀ = q₀ := by rw [← hm]; exact jc m
    exact jo q₀ hq₀_ne hx_fix
  have qt : Function.Bijective orbMap :=
    (Fintype.bijective_iff_injective_and_card orbMap).mpr
      ⟨qw, by rw [Fintype.card_fin, hcard_X]⟩
  -- Determine `t * x * t⁻¹ ∈ P = zpowers x`: since `t^2 = 1`, `r^2 ≡ 1 (mod p)` => `r = 1` or `r = p - 1`!
  let powpMap (i : Fin p) : P.toSubgroup := ⟨x ^ i.val, P.toSubgroup.pow_mem x₀.2 i.val⟩
  have qg : Function.Injective powpMap := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    have heq : x ^ i.val = x ^ j.val := congrArg Subtype.val hij
    have hsub : x ^ (j.val - i.val) = 1 := by
      apply mul_left_cancel (a := x ^ i.val)
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    have hd : p ∣ j.val - i.val := by
      have hd0 := orderOf_dvd_of_pow_eq_one hsub; rwa [hord_x] at hd0
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega)
  let _ : Fintype P.toSubgroup := Fintype.ofFinite _
  have jk : Function.Bijective powpMap :=
    (Fintype.bijective_iff_injective_and_card powpMap).mpr
      ⟨qg, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
        show Nat.card P.toSubgroup = p from hP_card]⟩
  obtain ⟨r, hr⟩ := jk.2 ⟨t * x * t⁻¹, (Subgroup.mem_normalizer_iff.mp ht_N x).mp x₀.2⟩
  have hr_eq : t * x * t⁻¹ = x ^ r.val := (congrArg Subtype.val hr).symm
  have htx_pow : ∀ k : ℕ, t * x ^ k = x ^ (r.val * k) * t := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have htx1 : t * x = x ^ r.val * t := by
        calc t * x = (t * x * t⁻¹) * t := by group
          _ = x ^ r.val * t := by rw [hr_eq]
      calc t * x ^ (k + 1) = (t * x ^ k) * x := by rw [pow_succ, mul_assoc]
        _ = x ^ (r.val * k) * (t * x) := by rw [ih, mul_assoc]
        _ = x ^ (r.val * k) * (x ^ r.val * t) := by rw [htx1]
        _ = x ^ (r.val * (k + 1)) * t := by rw [Nat.mul_succ, pow_add, mul_assoc]
  have hr2_mod : (r.val * r.val) % p = 1 := by
    have h1 : x ^ (r.val * r.val) = x := by
      calc x ^ (r.val * r.val)
          = x ^ (r.val * r.val) * t ^ 2 := by rw [ht_sq, mul_one]
        _ = (x ^ (r.val * r.val) * t) * t := by rw [sq, mul_assoc]
        _ = (t * x ^ r.val) * t := by rw [← htx_pow r.val]
        _ = t * (x ^ (r.val * 1) * t) := by rw [mul_one, mul_assoc]
        _ = t * (t * x ^ 1) := by rw [← htx_pow 1]
        _ = t ^ 2 * x := by rw [pow_one, sq, mul_assoc]
        _ = x := by rw [ht_sq, one_mul]
    have hp_gt1 : 1 < p := hp.one_lt
    have h2 : powpMap ⟨(r.val * r.val) % p, Nat.mod_lt _ hp.pos⟩ = powpMap ⟨1, hp_gt1⟩ := by
      apply Subtype.ext
      change x ^ ((r.val * r.val) % p) = x ^ 1
      rw [zn hx_powp, h1, pow_one]
    exact congrArg Fin.val (qg h2)
  -- Since `p` is prime and `r < p`, `p ∣ (r - 1) * (r + 1)` => `r = 1` or `r = p - 1`!
  have k4 : r.val = 1 ∨ r.val = p - 1 := by
    have jm : p ∣ (r.val - 1) * (r.val + 1) := by
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0
        have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      have js : (r.val - 1) * (r.val + 1) = r.val * r.val - 1 := by
        zify [hr_ge1, show 1 ≤ r.val * r.val by nlinarith]; ring
      rw [js]
      have hmod1 : 1 ≡ r.val * r.val [MOD p] :=
        (Nat.mod_eq_of_lt hp.one_lt).trans hr2_mod.symm
      exact (Nat.modEq_iff_dvd' (by nlinarith)).mp hmod1
    rcases hp.dvd_mul.mp jm with hd1 | hd2
    · left
      have hr_lt : r.val < p := r.isLt
      have h0 := Nat.eq_zero_of_dvd_of_lt hd1 (by omega)
      have hr_ge1 : 1 ≤ r.val := by
        by_contra h0'; have hr0 : r.val = 0 := by omega
        rw [hr0, zero_mul, Nat.zero_mod] at hr2_mod; omega
      omega
    · right
      have heq_p : r.val + 1 = p := le_antisymm (by have := r.isLt; omega) (Nat.le_of_dvd (by omega) hd2)
      omega
  -- Embed `S` into `Equiv.Perm (S ⧸ N)` (`sign = 1`!)
  let φ₀ : S →* Equiv.Perm (S ⧸ N) := MulAction.toPermHom S (S ⧸ N)
  have hφ₀_inj : Function.Injective φ₀ := zc N zs
  have hsign_t : Equiv.Perm.sign (φ₀ t) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ₀
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have ht_ker : t ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp ht_ker
  rcases k4 with hr1 | hr_pm1
  · -- `r.val = 1` => `φ₀ t` fixes `q1` and every `(x ^ i) • q₀`, so `φ₀ t = 1` => `t = 1`!
    have hφt_one : φ₀ t = 1 := by
      apply Equiv.ext; intro q
      by_cases hq : q = q1
      · rw [hq]; exact qj
      · obtain ⟨i, hi⟩ := qt.2 ⟨q, hq⟩
        have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
        rw [← hqi]
        change t • ((x ^ i.val) • q₀) = (x ^ i.val) • q₀
        rw [← mul_smul, htx_pow i.val, hr1, one_mul, mul_smul, qc₀]
    exact ht_ne1 (hφ₀_inj (hφt_one.trans (map_one φ₀).symm))
  · -- `r.val = p - 1`: count fixed points of `φ₀ t` on `S ⧸ N`!
    -- On `q1`: fixed! On `(x ^ i) • q₀` (`i : Fin p`): `t • ((x ^ i) • q₀) = (x ^ ((p - 1) * i % p)) • q₀`,
    -- which equals `(x ^ i) • q₀` iff `(p - 1) * i ≡ i (mod p)` iff `2 * i ≡ 0 (mod p)` iff `i = 0`!
    -- So `Function.fixedPoints (φ₀ t)` has EXACTLY `2` elements (`q1` and `q₀`)!
    -- By `Equiv.Perm.sign_of_pow_two_eq_one`, `sign (φ₀ t) = (-1) ^ ((p + 1 - 2) / 2) = (-1) ^ ((p - 1) / 2) = -1` (since `p % 4 = 3`), contradiction!
    have qa : ∀ q : S ⧸ N, φ₀ t q = q ↔ q = q1 ∨ q = q₀ := by
      intro q
      constructor
      · intro hfix
        by_cases hq : q = q1
        · exact Or.inl hq
        · right
          obtain ⟨i, hi⟩ := qt.2 ⟨q, hq⟩
          have hqi : (x ^ i.val) • q₀ = q := congrArg Subtype.val hi
          have hact : (x ^ (((p - 1) * i.val) % p)) • q₀ = (x ^ i.val) • q₀ := by
            rw [zn hx_powp, ← hr_pm1]
            calc x ^ (r.val * i.val) • q₀
                = (x ^ (r.val * i.val) * t) • q₀ := by rw [mul_smul, qc₀]
              _ = (t * x ^ i.val) • q₀ := by rw [htx_pow i.val]
              _ = t • ((x ^ i.val) • q₀) := mul_smul _ _ _
              _ = (x ^ i.val) • q₀ := by rw [hqi]; exact hfix
          have heq_orb : orbMap ⟨((p - 1) * i.val) % p, Nat.mod_lt _ hp.pos⟩ = orbMap i :=
            Subtype.ext hact
          have hmod_eq : ((p - 1) * i.val) % p = i.val := congrArg Fin.val (qw heq_orb)
          have hi0 : i.val = 0 := by
            have h2i_dvd : p ∣ 2 * i.val := by
              have hsum : (p - 1) * i.val + i.val = p * i.val := by
                have hp1 : 1 ≤ p := hp.pos
                zify [hp1]; ring
              have h1 : (((p - 1) * i.val) % p + i.val) % p = (p * i.val) % p := by
                rw [Nat.mod_add_mod, hsum]
              rw [hmod_eq, Nat.mul_mod_right, ← two_mul] at h1
              exact Nat.dvd_of_mod_eq_zero h1
            have hcop2p : Nat.Coprime p 2 :=
              (hp.coprime_iff_not_dvd).mpr fun hd => by
                have := Nat.le_of_dvd (by decide) hd
                omega
            exact Nat.eq_zero_of_dvd_of_lt (hcop2p.dvd_of_dvd_mul_left h2i_dvd) i.isLt
          rw [← hqi, hi0, pow_zero, one_smul]
      · rintro (rfl | rfl)
        · exact qj
        · exact qc₀
    have j7 : Fintype.card (Function.fixedPoints (φ₀ t)) = 2 := by
      have hq1_fp : q1 ∈ Function.fixedPoints (φ₀ t) := (qa q1).mpr (Or.inl rfl)
      have hq₀_fp : q₀ ∈ Function.fixedPoints (φ₀ t) := (qa q₀).mpr (Or.inr rfl)
      let eFix : Fin 2 ≃ Function.fixedPoints (φ₀ t) :=
        { toFun := fun k => if k = 0 then ⟨q1, hq1_fp⟩ else ⟨q₀, hq₀_fp⟩
          invFun := fun z => if z.1 = q1 then 0 else 1
          left_inv := fun k => by
            fin_cases k
            · simp
            · simp [hq₀_ne]
          right_inv := fun ⟨z, hz⟩ => by
            rcases (qa z).mp hz with rfl | rfl
            · simp
            · simp [hq₀_ne] }
      exact (Fintype.card_congr eFix).symm.trans (Fintype.card_fin 2)
    have hφt_sq : (φ₀ t) ^ 2 = 1 := by rw [← map_pow, ht_sq, map_one]
    have zp := Equiv.Perm.sign_of_pow_two_eq_one hφt_sq
    rw [hcard_Q, j7, hsign_t] at zp
    have jr : Odd ((p + 1 - 2) / 2) := by
      refine ⟨(p - 3) / 4, ?_⟩
      omega
    rw [jr.neg_one_pow] at zp
    exact absurd zp (by decide)

lemma zx {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 264) : False := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (Sylow 11 S) := z7 S 11
  have hge2 : 2 ≤ Nat.card (Sylow 11 S) := z6 hnc (by decide) (by omega)
  let P : Sylow 11 S := Classical.arbitrary _
  have hP_card : Nat.card P = 11 :=
    z1 11 1 24 (by decide) (by decide) (by decide) hcard P
  have hidx : P.toSubgroup.index = 24 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 11 S) ∣ 24 := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 11 S) % 11 = 1 := card_sylow_modEq_one 11 S
  have hn11 : Nat.card (Sylow 11 S) = 12 := by
    have hle : Nat.card (Sylow 11 S) ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 11 S)
    interval_cases c <;> omega
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = 12 := (Sylow.card_eq_index_normalizer P).symm.trans hn11
  have hN_card : Nat.card N = 11 * 2 := by
    have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
  exact z9 hnc (p := 11) (q := 2)
    (by decide) (by decide) (by decide) (by decide) P hP_card hN_idx hN_card

lemma q0 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 336) : False := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Finite (Sylow 7 S) := z7 S 7
  have hge2 : 2 ≤ Nat.card (Sylow 7 S) := z6 hnc (by decide) (by omega)
  let P : Sylow 7 S := Classical.arbitrary _
  have hP_card : Nat.card P = 7 :=
    z1 7 1 48 (by decide) (by decide) (by decide) hcard P
  have hidx : P.toSubgroup.index = 48 := by
    have hm := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card S at hm
    rw [hP_card, hcard] at hm; omega
  have hdvd : Nat.card (Sylow 7 S) ∣ 48 := hidx ▸ Sylow.card_dvd_index P
  have hmod : Nat.card (Sylow 7 S) % 7 = 1 := card_sylow_modEq_one 7 S
  have hn7 : Nat.card (Sylow 7 S) = 8 := by
    have hle : Nat.card (Sylow 7 S) ≤ 48 := Nat.le_of_dvd (by decide) hdvd
    set c := Nat.card (Sylow 7 S)
    interval_cases c <;> omega
  let N := Subgroup.normalizer (P : Set S)
  have hN_idx : N.index = 8 := (Sylow.card_eq_index_normalizer P).symm.trans hn7
  have hN_card : Nat.card N = 7 * 6 := by
    have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
  exact z9 hnc (p := 7) (q := 6)
    (by decide) (by decide) (by decide) (by decide) P hP_card hN_idx hN_card

/- Special Case 6: `|S| = 288 = 2 ^ 5 * 3 ^ 2` via Steiner Triple Contradiction (`6 ∣ 20`) on `Fix(d)` -/

lemma z4 {G : Type*} [Group G] {p : ℕ}
    {P K N : Subgroup G} (hP : IsPGroup p P) (hKP : K ≤ P) (hKN : K ≤ N) :
    IsPGroup p (K.subgroupOf N) :=
  (hP.to_subgroup (K.subgroupOf P)).of_equiv
    { toFun := fun z => ⟨⟨z.1.1, hKN z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hKP z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

lemma zy {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 288) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Finite (Sylow 2 S) := z7 S 2
  let _ : Fintype (Sylow 2 S) := Fintype.ofFinite _
  -- 1) Every proper subgroup `H < S` has `Nat.card H ≤ 36` (`8 ≤ H.index` since `576 ∣ H.index!`)
  have q7 : ∀ H : Subgroup S, H ≠ ⊤ → Nat.card H ≤ 36 := by
    intro H hH
    have hdvd := z5 hnc H hH
    rw [hcard] at hdvd
    have k9 : 8 ≤ H.index := by
      by_contra hlt8
      set idx := H.index
      interval_cases idx <;> revert hdvd <;> decide
    have hm := H.index_mul_card
    rw [hcard] at hm
    have h8 : 8 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ k9
    omega
  -- 2) `n_2 = 9`, and `N_S(P) = P` (`|P| = 32`) for every `P : Sylow 2 S`
  have zd : ∀ P : Sylow 2 S, Nat.card P = 32 := fun P =>
    z1 2 5 9 (by decide) (by decide) (by decide) hcard P
  have hn2_ge2 : 2 ≤ Nat.card (Sylow 2 S) := z6 hnc (by decide) (by omega)
  let P₀ : Sylow 2 S := Classical.arbitrary _
  have hP₀_idx : P₀.toSubgroup.index = 9 := by
    have hm := P₀.toSubgroup.index_mul_card
    change P₀.toSubgroup.index * Nat.card P₀ = Nat.card S at hm
    rw [zd P₀, hcard] at hm; omega
  have hn2_eq9 : Nat.card (Sylow 2 S) = 9 := by
    have hdvd : Nat.card (Sylow 2 S) ∣ 9 := hP₀_idx ▸ Sylow.card_dvd_index P₀
    have hle : Nat.card (Sylow 2 S) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      set c := Nat.card (Sylow 2 S); interval_cases c <;> omega
    rcases hcases with hc3 | hc9
    · exfalso
      let N := Subgroup.normalizer (P₀ : Set S)
      have hN_idx : N.index = 3 := (Sylow.card_eq_index_normalizer P₀).symm.trans hc3
      have zs : N ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hN_idx; omega
      have hN_card : Nat.card N = 96 := by
        have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
      have := q7 N zs
      omega
    · exact hc9
  have qd : ∀ P : Sylow 2 S, Subgroup.normalizer (P : Set S) = P.toSubgroup := by
    intro P
    let N := Subgroup.normalizer (P : Set S)
    have hN_idx : N.index = 9 := (Sylow.card_eq_index_normalizer P).symm.trans hn2_eq9
    have hN_card : Nat.card N = 32 := by
      have hm := N.index_mul_card; rw [hN_idx, hcard] at hm; omega
    exact (z2 P.le_normalizer ((zd P).trans hN_card.symm)).symm
  -- 3) For ALL `P, Q : Sylow 2 S`, `4 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup)` (product pigeonhole `1024 > 3 * 288`)
  have zw : ∀ P Q : Sylow 2 S, 4 ≤ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) := by
    intro P Q
    let _ : Fintype P.toSubgroup := Fintype.ofFinite _
    let _ : Fintype Q.toSubgroup := Fintype.ofFinite _
    let mulPQ (ab : P.toSubgroup × Q.toSubgroup) : S := ab.1.1 * ab.2.1
    let fibCard (s : S) : ℕ := Fintype.card {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}
    have hsum : ∑ s : S, fibCard s = 1024 := by
      have hsig : Fintype.card (Σ s : S, {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s}) =
          Fintype.card (P.toSubgroup × Q.toSubgroup) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv mulPQ)
      rw [Fintype.card_sigma, Fintype.card_prod, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, show Nat.card P.toSubgroup = 32 from zd P,
        show Nat.card Q.toSubgroup = 32 from zd Q] at hsig
      exact hsig
    obtain ⟨s₀, _, hs₀_sup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨1, Finset.mem_univ 1⟩ fibCard
    set M := fibCard s₀
    have h1024_le : 1024 ≤ 288 * M := by
      have hcardS : (Finset.univ : Finset S).card = 288 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
      rw [← hsum, ← hcardS]
      calc ∑ s ∈ Finset.univ, fibCard s
          ≤ ∑ _s ∈ (Finset.univ : Finset S), M := Finset.sum_le_sum fun s _ => by
              rw [← hs₀_sup]; exact Finset.le_sup (f := fibCard) (Finset.mem_univ s)
        _ = (Finset.univ : Finset S).card * M := by rw [Finset.sum_const, smul_eq_mul]
    have hM_ge4 : 4 ≤ fibCard s₀ := by change 4 ≤ M; omega
    obtain ⟨ab₀⟩ : Nonempty {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀} :=
      Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) hM_ge4)
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    let _ : Fintype D := Fintype.ofFinite _
    let toD (ab : {ab : P.toSubgroup × Q.toSubgroup // mulPQ ab = s₀}) : D :=
      ⟨ab₀.1.1.1⁻¹ * ab.1.1.1, P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ab₀.1.1.2) ab.1.1.2, by
        have h0 : ab₀.1.1.1 * ab₀.1.2.1 = s₀ := ab₀.2
        have h1 : ab.1.1.1 * ab.1.2.1 = s₀ := ab.2
        have heq : ab₀.1.1.1⁻¹ * ab.1.1.1 = ab₀.1.2.1 * ab.1.2.1⁻¹ := by
          apply mul_left_cancel (a := ab₀.1.1.1)
          apply mul_right_cancel (b := ab.1.2.1)
          calc ab₀.1.1.1 * (ab₀.1.1.1⁻¹ * ab.1.1.1) * ab.1.2.1
              = ab.1.1.1 * ab.1.2.1 := by group
            _ = ab₀.1.1.1 * ab₀.1.2.1 := h1.trans h0.symm
            _ = ab₀.1.1.1 * (ab₀.1.2.1 * ab.1.2.1⁻¹) * ab.1.2.1 := by group
        rw [heq]
        exact Q.toSubgroup.mul_mem ab₀.1.2.2 (Q.toSubgroup.inv_mem ab.1.2.2)⟩
    have jz : Function.Injective toD := by
      intro x₁ x₂ hx
      have ha : x₁.1.1.1 = x₂.1.1.1 := mul_left_cancel (congrArg Subtype.val hx)
      have hb : x₁.1.2.1 = x₂.1.2.1 := by
        have h1 : x₁.1.1.1 * x₁.1.2.1 = x₂.1.1.1 * x₂.1.2.1 := x₁.2.trans x₂.2.symm
        rw [ha] at h1
        exact mul_left_cancel h1
      apply Subtype.ext
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    have hM_le_D : fibCard s₀ ≤ Nat.card D := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toD jz
    change 4 ≤ Nat.card D
    omega
  -- Helper: if `D < P.toSubgroup` for `P : Sylow 2 S`, then `2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ N_S(D))`
  have zj : ∀ (P : Sylow 2 S) (D : Subgroup S),
      D ≤ P.toSubgroup → Nat.card D < 32 →
      2 * Nat.card D ∣ Nat.card (P.toSubgroup ⊓ Subgroup.normalizer (D : Set S) : Subgroup S) := by
    intro P D hDP hD_lt
    let DP : Subgroup P.toSubgroup := D.subgroupOf P.toSubgroup
    have k2 : Nat.card DP = Nat.card D :=
      Nat.card_congr
        { toFun := fun z => ⟨z.1.1, z.2⟩
          invFun := fun z => ⟨⟨z.1, hDP z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have j2 : DP ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.card_top, show Nat.card P.toSubgroup = 32 from zd P] at k2
      omega
    have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
    have hnc_P : NormalizerCondition P.toSubgroup := Group.normalizerCondition_of_isNilpotent
    let NP_D : Subgroup P.toSubgroup := Subgroup.normalizer (DP : Set P.toSubgroup)
    have qf : DP < NP_D := lt_of_le_of_ne DP.le_normalizer fun heq =>
      j2 (normalizerCondition_iff_only_full_group_self_normalizing.mp hnc_P DP heq.symm)
    let PN : Subgroup S := P.toSubgroup ⊓ Subgroup.normalizer (D : Set S)
    have hmap_le : NP_D.map P.toSubgroup.subtype ≤ PN := by
      rintro g ⟨u, hu, rfl⟩
      refine ⟨u.2, ?_⟩
      change u.1 ∈ Subgroup.normalizer (D : Set S)
      rw [Subgroup.mem_normalizer_iff]
      intro z; constructor
      · intro hz
        have h1 := (Subgroup.mem_normalizer_iff.mp hu ⟨z, hDP hz⟩).mp hz
        exact h1
      · intro hz
        have huz_P : u.1 * z * u.1⁻¹ ∈ P.toSubgroup := hDP hz
        have hz_P : z ∈ P.toSubgroup := by
          have h := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem u.2) huz_P) u.2
          simpa [mul_assoc] using h
        exact (Subgroup.mem_normalizer_iff.mp hu ⟨z, hz_P⟩).mpr hz
    have hNP_card_lt : Nat.card D < Nat.card PN := by
      obtain ⟨u, hu_NP, hu_not_DP⟩ : ∃ u ∈ NP_D, u ∉ DP := by
        by_contra! hall
        exact qf.ne (le_antisymm qf.le hall)
      have qs : D ≤ PN := le_inf hDP D.le_normalizer
      have hu_PN : u.1 ∈ PN := hmap_le ⟨u, hu_NP, rfl⟩
      have k8 : u.1 ∉ D := hu_not_DP
      by_contra hle_card
      have jy := z2 qs
        (le_antisymm (Subgroup.card_le_of_le qs) (by omega))
      exact k8 (jy ▸ hu_PN)
    have jd : Nat.card D ∣ 32 :=
      (zd P) ▸ Subgroup.card_dvd_of_le hDP
    have j9 : Nat.card PN ∣ 32 :=
      (zd P) ▸ Subgroup.card_dvd_of_le inf_le_left
    have hD_le32 : Nat.card D ≤ 32 := Nat.le_of_dvd (by decide) jd
    have hPN_le32 : Nat.card PN ≤ 32 := Nat.le_of_dvd (by decide) j9
    set cd := Nat.card D
    set cpn := Nat.card PN
    interval_cases cd <;> interval_cases cpn <;> omega
  -- 4) Maximize `|P ⊓ Q|` over distinct Sylow 2-subgroups: prove EVERY `P ≠ Q` has `|P ⊓ Q| = 4` and `|N_S(P ⊓ Q)| = 24`!
  let DistPQ := {pq : Sylow 2 S × Sylow 2 S // pq.1 ≠ pq.2}
  let _ : Fintype DistPQ := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 S) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]; decide)
  obtain ⟨P_a, P_b, hPab⟩ := exists_pair_ne (Sylow 2 S)
  let intCard (pq : DistPQ) : ℕ := Nat.card (pq.1.1.toSubgroup ⊓ pq.1.2.toSubgroup : Subgroup S)
  obtain ⟨pq_m, _, hpq_sup⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨(P_a, P_b), hPab⟩, Finset.mem_univ _⟩ intCard
  set k_max := intCard pq_m
  have zq : ∀ pq : DistPQ, intCard pq ≤ k_max := fun pq => by
    rw [← hpq_sup]; exact Finset.le_sup (f := intCard) (Finset.mem_univ pq)
  -- For ANY `pq : DistPQ` with `intCard pq = k_max`, `6 * k_max ∣ Nat.card (N_S(P ⊓ Q))` and `Nat.card (N_S(P ⊓ Q)) ≤ 36`!
  have zv : ∀ (P Q : Sylow 2 S) (hne : P ≠ Q),
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = k_max →
      6 * k_max ∣ Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) ≤ 36 := by
    intro P Q hne hk_eq
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hk_D : Nat.card D = k_max := hk_eq
    have hk_ge4 : 4 ≤ k_max := hk_eq ▸ zw P Q
    have hk_lt32 : k_max < 32 := by
      by_contra hge32
      have hle32 : Nat.card D ≤ 32 :=
        Nat.le_of_dvd (by decide) ((zd P) ▸ Subgroup.card_dvd_of_le inf_le_left)
      have hc32 : Nat.card D = 32 := by omega
      have hDP_eq : D = P.toSubgroup := z2 inf_le_left (hc32.trans (zd P).symm)
      have hDQ_eq : D = Q.toSubgroup := z2 inf_le_right (hc32.trans (zd Q).symm)
      exact hne (Sylow.ext (hDP_eq.symm.trans hDQ_eq))
    let N : Subgroup S := Subgroup.normalizer (D : Set S)
    have zs : N ≠ ⊤ := by
      intro htop
      have hD_norm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hD_norm with hbot | hD_top
      · rw [hbot, Subgroup.card_bot] at hk_D; omega
      · rw [hD_top, Subgroup.card_top, hcard] at hk_D; omega
    have hN_le36 : Nat.card N ≤ 36 := q7 N zs
    let PN : Subgroup S := P.toSubgroup ⊓ N
    let QN : Subgroup S := Q.toSubgroup ⊓ N
    have h2k_PN : 2 * k_max ∣ Nat.card PN := hk_D ▸ zj P D inf_le_left (hk_D.symm ▸ hk_lt32)
    have h2k_QN : 2 * k_max ∣ Nat.card QN := hk_D ▸ zj Q D inf_le_right (hk_D.symm ▸ hk_lt32)
    let _ : Finite (Sylow 2 N) := z7 N 2
    let PN_sub : Subgroup N := PN.subgroupOf N
    let QN_sub : Subgroup N := QN.subgroupOf N
    have hPN_pg : IsPGroup 2 PN_sub := z4 P.isPGroup' inf_le_left inf_le_right
    have hQN_pg : IsPGroup 2 QN_sub := z4 Q.isPGroup' inf_le_left inf_le_right
    obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
    obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
    have hT12_ne : T₁ ≠ T₂ := by
      intro hT_eq
      let U : Subgroup S := T₁.toSubgroup.map N.subtype
      have hU_pg : IsPGroup 2 U := T₁.isPGroup'.map N.subtype
      obtain ⟨R, hU_le_R⟩ := hU_pg.exists_le_sylow
      have ja : PN ≤ P.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
      have jl : QN ≤ Q.toSubgroup ⊓ R.toSubgroup :=
        le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
      have hPN_gt : k_max < Nat.card PN := by
        have hpos : 0 < Nat.card PN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_PN; omega
      have hQN_gt : k_max < Nat.card QN := by
        have hpos : 0 < Nat.card QN := Nat.card_pos
        have := Nat.le_of_dvd hpos h2k_QN; omega
      have hPR_eq : P = R := by
        by_contra hPR
        have hle := zq ⟨(P, R), hPR⟩
        have hgt : k_max < intCard ⟨(P, R), hPR⟩ :=
          lt_of_lt_of_le hPN_gt (Subgroup.card_le_of_le ja)
        omega
      have hQR_eq : Q = R := by
        by_contra hQR
        have hle := zq ⟨(Q, R), hQR⟩
        have hgt : k_max < intCard ⟨(Q, R), hQR⟩ :=
          lt_of_lt_of_le hQN_gt (Subgroup.card_le_of_le jl)
        omega
      exact hne (hPR_eq.trans hQR_eq.symm)
    have hn2_N_ge2 : 2 ≤ Nat.card (Sylow 2 N) := by
      have : Nontrivial (Sylow 2 N) := ⟨T₁, T₂, hT12_ne⟩
      exact Finite.one_lt_card
    have h2k_T₁ : 2 * k_max ∣ Nat.card T₁ := by
      have qp : Nat.card PN_sub = Nat.card PN :=
        Nat.card_congr
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact h2k_PN.trans (qp.symm ▸ Subgroup.card_dvd_of_le hPN_le_T₁)
    have hidx_gt1 : 1 < T₁.toSubgroup.index := by
      have ju := Sylow.card_dvd_index T₁
      have hpos : 0 < T₁.toSubgroup.index := by
        have hm := T₁.toSubgroup.index_mul_card
        have hcN : 0 < Nat.card N := Nat.card_pos
        by_contra h0; have hz : T₁.toSubgroup.index = 0 := by omega
        rw [hz, zero_mul] at hm; omega
      have := Nat.le_of_dvd hpos ju
      omega
    have hnot2_idx : ¬ 2 ∣ T₁.toSubgroup.index := T₁.not_dvd_index
    have qm : T₁.toSubgroup.index ∣ 288 := by
      have h1 : T₁.toSubgroup.index ∣ Nat.card N := Subgroup.index_dvd_card T₁.toSubgroup
      exact h1.trans (hcard ▸ N.card_subgroup_dvd_card)
    have j3 : 3 ∣ T₁.toSubgroup.index := by
      have hle288 := Nat.le_of_dvd (by decide) qm
      set idx := T₁.toSubgroup.index
      interval_cases idx <;> omega
    have h6k_N : 6 * k_max ∣ Nat.card N := by
      rw [← T₁.toSubgroup.index_mul_card]
      obtain ⟨a, ha⟩ := j3
      obtain ⟨b, hb⟩ := h2k_T₁
      refine ⟨a * b, ?_⟩
      rw [ha, hb]; ring
    exact ⟨h6k_N, hN_le36⟩
  obtain ⟨h6k_m, hNm_le36⟩ := zv pq_m.1.1 pq_m.1.2 pq_m.2 rfl
  have zm : k_max = 4 := by
    have hk_ge4 : 4 ≤ k_max := zw pq_m.1.1 pq_m.1.2
    have hpos_Nm : 0 < Nat.card (Subgroup.normalizer ((pq_m.1.1.toSubgroup ⊓ pq_m.1.2.toSubgroup : Subgroup S) : Set S)) :=
      Nat.card_pos
    have h6k_le : 6 * k_max ≤ 36 :=
      (Nat.le_of_dvd hpos_Nm h6k_m).trans hNm_le36
    have ka : k_max ∣ 32 :=
      zd pq_m.1.1 ▸ Subgroup.card_dvd_of_le inf_le_left
    set km := k_max
    change 4 ≤ km at hk_ge4
    change 6 * km ≤ 36 at h6k_le
    change km ∣ 32 at ka
    have hkm_le6 : km ≤ 6 := by omega
    interval_cases km <;> omega
  have zh : ∀ (P Q : Sylow 2 S), P ≠ Q →
      Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 4 ∧
      Nat.card (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)) = 24 ∧
      Nat.card (Sylow 2 (Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S))) = 3 := by
    intro P Q hne
    have hc4 : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) = 4 :=
      le_antisymm (zm ▸ zq ⟨(P, Q), hne⟩) (zw P Q)
    obtain ⟨h24_dvd, hle36⟩ := zv P Q hne (hc4.trans zm.symm)
    rw [zm] at h24_dvd
    let N := Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) : Set S)
    have hpos : 0 < Nat.card N := Nat.card_pos
    have je : 24 ∣ Nat.card N := h24_dvd
    have hc24 : Nat.card N = 24 := by
      obtain ⟨m, hm⟩ := je
      have hle_N : Nat.card N ≤ 36 := hle36
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
    let _ : Finite (Sylow 2 N) := z7 N 2
    let T₀ : Sylow 2 N := Classical.arbitrary _
    have hT₀_card : Nat.card T₀ = 8 :=
      z1 2 3 3 (by decide) (by decide) (by decide) hc24 T₀
    have hT₀_idx : T₀.toSubgroup.index = 3 := by
      have hm := T₀.toSubgroup.index_mul_card
      change T₀.toSubgroup.index * Nat.card T₀ = Nat.card N at hm
      rw [hT₀_card, hc24] at hm; omega
    have k3 : Nat.card (Sylow 2 N) ∣ 3 := hT₀_idx ▸ Sylow.card_dvd_index T₀
    have hn2_ge2_N : 2 ≤ Nat.card (Sylow 2 N) := by
      by_contra hlt2
      have hsub : Subsingleton (Sylow 2 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPN_dvd : 8 ∣ Nat.card (P.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := zj P (P.toSubgroup ⊓ Q.toSubgroup) inf_le_left (by rw [hc4]; decide)
        rwa [hc4] at h0
      let PN_sub : Subgroup N := (P.toSubgroup ⊓ N).subgroupOf N
      have hPN_pg : IsPGroup 2 PN_sub := z4 P.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₁, hPN_le_T₁⟩ := hPN_pg.exists_le_sylow
      let QN_sub : Subgroup N := (Q.toSubgroup ⊓ N).subgroupOf N
      have hQN_pg : IsPGroup 2 QN_sub := z4 Q.isPGroup' inf_le_left inf_le_right
      obtain ⟨T₂, hQN_le_T₂⟩ := hQN_pg.exists_le_sylow
      have hT_eq : T₁ = T₂ := Subsingleton.elim T₁ T₂
      obtain ⟨R, hU_le_R⟩ := (T₁.isPGroup'.map N.subtype).exists_le_sylow
      have hPN_card_ge8 : 8 ≤ Nat.card (P.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hPN_dvd
      have hQN_dvd : 8 ∣ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) := by
        have h0 := zj Q (P.toSubgroup ⊓ Q.toSubgroup) inf_le_right (by rw [hc4]; decide)
        rwa [hc4] at h0
      have hQN_card_ge8 : 8 ≤ Nat.card (Q.toSubgroup ⊓ N : Subgroup S) :=
        Nat.le_of_dvd Nat.card_pos hQN_dvd
      have hPR : P = R := by
        by_contra hnePR
        have hcPR := le_antisymm (zm ▸ zq ⟨(P, R), hnePR⟩) (zw P R)
        have hlePR : P.toSubgroup ⊓ N ≤ P.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hPN_le_T₁ hz, rfl⟩
        have := Subgroup.card_le_of_le hlePR
        omega
      have hQR : Q = R := by
        by_contra hneQR
        have hcQR := le_antisymm (zm ▸ zq ⟨(Q, R), hneQR⟩) (zw Q R)
        have hleQR : Q.toSubgroup ⊓ N ≤ Q.toSubgroup ⊓ R.toSubgroup :=
          le_inf inf_le_left fun z hz => hU_le_R ⟨⟨z, hz.2⟩, hT_eq ▸ hQN_le_T₂ hz, rfl⟩
        have := Subgroup.card_le_of_le hleQR
        omega
      exact hne (hPR.trans hQR.symm)
    have hn2_eq3 : Nat.card (Sylow 2 N) = 3 := by
      have hle3 := Nat.le_of_dvd (by decide) k3
      set c := Nat.card (Sylow 2 N); interval_cases c <;> omega
    exact ⟨hc4, hc24, hn2_eq3⟩
  -- 5) Pick involution `d ∈ P_a ⊓ P_b` (`orderOf d = 2`), show `{P : Sylow 2 S | d ∈ P}` has card `5`!
  let D₀ : Subgroup S := P_a.toSubgroup ⊓ P_b.toSubgroup
  let _ : Fintype D₀ := Fintype.ofFinite _
  have h2_D₀ : 2 ∣ Fintype.card D₀ := by
    rw [← Nat.card_eq_fintype_card, (zh P_a P_b hPab).1]; decide
  obtain ⟨d₀, hd₀_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_D₀
  let d : S := d₀.1
  have hord_d : orderOf d = 2 :=
    (orderOf_injective D₀.subtype Subtype.val_injective d₀).trans hd₀_ord
  have hd_ne1 : d ≠ 1 := fun h => by rw [h, orderOf_one] at hord_d; omega
  have hd_sq : d ^ 2 = 1 := hord_d ▸ pow_orderOf_eq_one d
  -- Conjugation action of `S` on `Sylow 2 S` (`9` points): `g • P = P ↔ g ∈ N_S(P) ↔ g ∈ P`!
  let φ_syl : S →* Equiv.Perm (Sylow 2 S) := MulAction.toPermHom S (Sylow 2 S)
  have ze : ∀ (g : S) (P : Sylow 2 S), φ_syl g P = P ↔ g ∈ P.toSubgroup := by
    intro g P
    change g • P = P ↔ g ∈ P.toSubgroup
    rw [← qd P]
    -- `g • P = P ↔ g ∈ normalizer P` (`Sylow.smul_eq_iff_mem_normalizer`!)
    exact Sylow.smul_eq_iff_mem_normalizer
  have hφ_syl_inj : Function.Injective φ_syl := by
    have zt : φ_syl.ker ≠ ⊤ := by
      intro htop
      -- If `φ_syl.ker = ⊤`, every `g : S` lies in `P_a`, so `P_a = ⊤`, impossible (`32 ≠ 288`)!
      have hP_top : P_a.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ => by
        have hg : φ_syl g P_a = P_a := by rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)]; rfl
        exact (ze g P_a).mp hg
      have hc := zd P_a
      change Nat.card P_a.toSubgroup = 32 at hc
      rw [hP_top, Subgroup.card_top, hcard] at hc; omega
    have hbot := (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ_syl.ker inferInstance).resolve_right zt
    exact (MonoidHom.ker_eq_bot_iff φ_syl).mp hbot
  have hsign_d : Equiv.Perm.sign (φ_syl d) = 1 := by
    let ψ : S →* ℤˣ := Equiv.Perm.sign.comp φ_syl
    have hψ_top : ψ.ker = ⊤ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
      · exfalso; apply hnc
        have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
        exact ⟨⟨fun a b => hψ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      · exact htop
    have hd_ker : d ∈ ψ.ker := by rw [hψ_top]; trivial
    exact MonoidHom.mem_ker.mp hd_ker
  let F := Function.fixedPoints (φ_syl d)
  have hPa_F : P_a ∈ F := (ze d P_a).mpr d₀.2.1
  have hPb_F : P_b ∈ F := (ze d P_b).mpr d₀.2.2
  have hr_ge2 : 2 ≤ Fintype.card F := by
    have : Nontrivial F := ⟨⟨P_a, hPa_F⟩, ⟨P_b, hPb_F⟩, fun h => hPab (congrArg Subtype.val h)⟩
    exact Fintype.one_lt_card
  have q4 : Fintype.card (Sylow 2 S) = 9 := by
    rw [← Nat.card_eq_fintype_card, hn2_eq9]
  have hr_lt9 : Fintype.card F < 9 := by
    by_contra hge9
    have hge9' : 9 ≤ Fintype.card F := not_lt.mp hge9
    have hle9 : Fintype.card F ≤ 9 := by
      have := Fintype.card_le_of_injective (Subtype.val : F → Sylow 2 S) Subtype.val_injective
      rwa [q4] at this
    have k0 : ∀ P : Sylow 2 S, φ_syl d P = P := by
      have hbij : Function.Bijective (Subtype.val : F → Sylow 2 S) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subtype.val_injective, (le_antisymm hle9 hge9').trans q4.symm⟩
      intro P; obtain ⟨z, rfl⟩ := hbij.2 P; exact z.2
    have hφd_one : φ_syl d = 1 := Equiv.ext k0
    exact hd_ne1 (hφ_syl_inj (hφd_one.trans (map_one φ_syl).symm))
  have hr_odd : Fintype.card F % 2 = 1 := by
    let Td : Subgroup S := Subgroup.zpowers d
    have hTd_pg : IsPGroup 2 Td := IsPGroup.of_card (n := 1) (by rw [pow_one, Nat.card_zpowers, hord_d])
    have hmod : Nat.card (Sylow 2 S) ≡ Nat.card (MulAction.fixedPoints Td (Sylow 2 S)) [MOD 2] :=
      hTd_pg.card_modEq_card_fixedPoints (Sylow 2 S)
    have hset_eq : MulAction.fixedPoints Td (Sylow 2 S) = F := by
      ext P; constructor
      · intro hP; exact hP ⟨d, Subgroup.mem_zpowers d⟩
      · intro hP ⟨g, hg⟩
        change g • P = P
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        clear hg
        have hdP : d • P = P := hP
        induction n with
        | zero => simp
        | succ k ih => rw [zpow_add, zpow_one, mul_smul, hdP, ih]
        | pred k ih =>
          have hd_inv : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by rwa [← sq])
          rw [zpow_sub, zpow_one, mul_smul, hd_inv, hdP, ih]
    rw [hn2_eq9, hset_eq, Nat.card_eq_fintype_card] at hmod
    have hm : 9 % 2 = Fintype.card F % 2 := hmod
    omega
  have hr_eq5 : Fintype.card F = 5 := by
    have hφd_sq : (φ_syl d) ^ 2 = 1 := by rw [← map_pow, hd_sq, map_one]
    set r := Fintype.card F
    have qx : (1 : ℤˣ) = (-1) ^ ((9 - r) / 2) := by
      have hs := Equiv.Perm.sign_of_pow_two_eq_one hφd_sq
      rwa [q4, hsign_d] at hs
    interval_cases r
    · exact absurd hr_odd (by decide)
    · exact absurd qx (by decide)
    · exact absurd hr_odd (by decide)
    · rfl
    · exact absurd hr_odd (by decide)
    · exact absurd qx (by decide)
    · exact absurd hr_odd (by decide)
  -- 6) Final Steiner triple contradiction (`6 ∣ 20`):
  -- Let `FPairs := {pq : F × F // pq.1 ≠ pq.2}` (`Fintype.card FPairs = 5 * 4 = 20`)!
  -- Group `FPairs` by `intSub pq := pq.1.1.toSubgroup ⊓ pq.2.1.toSubgroup : Subgroup S`!
  -- Show EVERY nonempty fiber of `intSub` has cardinality `3 * 2 = 6`, so `6 ∣ 20`, contradiction!
  let FPairs := {pq : F × F // pq.1 ≠ pq.2}
  let _ : Fintype FPairs := Fintype.ofFinite _
  have qo : Fintype.card FPairs = 20 := by
    have hsum : Fintype.card ({pq : F × F // pq.1 = pq.2} ⊕ FPairs) = Fintype.card (F × F) :=
      Fintype.card_congr (Equiv.sumCompl (fun pq : F × F => pq.1 = pq.2))
    have hdiag : Fintype.card {pq : F × F // pq.1 = pq.2} = Fintype.card F :=
      Fintype.card_congr
        { toFun := fun pq => pq.1.1
          invFun := fun u => ⟨(u, u), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_sum, hdiag, Fintype.card_prod, hr_eq5] at hsum
    omega
  let intSub (pq : FPairs) : Subgroup S := pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup
  let Im := Set.range intSub
  let _ : Fintype Im := Fintype.ofFinite _
  let q6 (pq : FPairs) : Im := ⟨intSub pq, ⟨pq, rfl⟩⟩
  have j5 : ∀ D_im : Im, Fintype.card {pq : FPairs // q6 pq = D_im} = 6 := by
    rintro ⟨D', pq₀, rfl⟩
    let P₁ := pq₀.1.1.1
    let Q₁ := pq₀.1.2.1
    have k6 : P₁ ≠ Q₁ := fun h => pq₀.2 (Subtype.ext h)
    obtain ⟨hD'_card4, hND'_card24, hn2_ND'_eq3⟩ := zh P₁ Q₁ k6
    let ND' := Subgroup.normalizer ((P₁.toSubgroup ⊓ Q₁.toSubgroup : Subgroup S) : Set S)
    let _ : Finite (Sylow 2 ND') := z7 ND' 2
    let _ : Fintype (Sylow 2 ND') := Fintype.ofFinite _
    -- Bijection between `{R : F // P₁ ⊓ Q₁ ≤ R.1.toSubgroup}` and `Sylow 2 ND'` (card `3`)!
    let D'_val : Subgroup S := P₁.toSubgroup ⊓ Q₁.toSubgroup
    have hD'_val_card4 : Nat.card D'_val = 4 := hD'_card4
    have hd_mem_D' : d ∈ D'_val :=
      ⟨(ze d P₁).mp pq₀.1.1.2, (ze d Q₁).mp pq₀.1.2.2⟩
    let GoodF := {R : F // D'_val ≤ R.1.toSubgroup}
    let _ : Fintype GoodF := Fintype.ofFinite _
    -- Every `R : GoodF` has `|(R.1 ⊓ ND')| ≥ 8`, and `|Sylow 2 ND'|` elements of `Sylow 2 ND'` have card `8`, so `(R.1 ⊓ ND').subgroupOf ND'` IS a `Sylow 2 ND'`!
    have zi : ∀ R : GoodF, ∃! T : Sylow 2 ND',
        ((R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = T.toSubgroup := by
      intro R
      have h8_dvd : 8 ∣ Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := zj R.1.1 D'_val R.2 (by rw [hD'_val_card4]; decide)
        rwa [hD'_val_card4] at h0
      let RN_sub : Subgroup ND' := (R.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND'
      have ql : 8 ≤ Nat.card RN_sub := by
        have heq : Nat.card RN_sub = Nat.card (R.1.1.toSubgroup ⊓ ND' : Subgroup S) :=
          Nat.card_congr
            { toFun := fun z => ⟨z.1.1, z.2⟩, invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq]
        exact Nat.le_of_dvd Nat.card_pos h8_dvd
      have hRN_pg : IsPGroup 2 RN_sub :=
        z4 R.1.1.isPGroup' inf_le_left inf_le_right
      obtain ⟨T, hRN_le_T⟩ := hRN_pg.exists_le_sylow
      have q8 : Nat.card T = 8 :=
        z1 2 3 3 (by decide) (by decide) (by decide) hND'_card24 T
      have k7 : Nat.card RN_sub ≤ 8 :=
        (Subgroup.card_le_of_le hRN_le_T).trans (le_of_eq q8)
      have qr : RN_sub = T.toSubgroup :=
        z2 hRN_le_T
          ((le_antisymm k7 ql).trans q8.symm)
      exact ⟨T, qr, fun T' hT' => Sylow.ext (qr.symm.trans hT').symm⟩
    let toSyl (R : GoodF) : Sylow 2 ND' := (zi R).choose
    have j1 : Function.Injective toSyl := by
      intro R₁ R₂ hT
      by_contra hneR
      have hne_syl : R₁.1.1 ≠ R₂.1.1 := fun h => hneR (Subtype.ext (Subtype.ext h))
      have hc4 := (zh R₁.1.1 R₂.1.1 hne_syl).1
      have h1 := (zi R₁).choose_spec.1
      have h2 := (zi R₂).choose_spec.1
      rw [show (zi R₁).choose = toSyl R₁ from rfl, hT] at h1
      have heq_sub : ((R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') =
          ((R₂.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') := h1.trans h2.symm
      have hle_int : (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) ≤ R₁.1.1.toSubgroup ⊓ R₂.1.1.toSubgroup := by
        intro z hz
        refine ⟨hz.1, ?_⟩
        have hz_sub : (⟨z, hz.2⟩ : ND') ∈ (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := hz
        rw [heq_sub] at hz_sub
        exact hz_sub.1
      have h8_dvd : 8 ∣ Nat.card (R₁.1.1.toSubgroup ⊓ ND' : Subgroup S) := by
        have h0 := zj R₁.1.1 D'_val R₁.2 (by rw [hD'_val_card4]; decide)
        rwa [hD'_val_card4] at h0
      have h8_le := (Nat.le_of_dvd Nat.card_pos h8_dvd).trans (Subgroup.card_le_of_le hle_int)
      omega
    have j0 : Function.Surjective toSyl := by
      intro T
      -- `D'_N := D'_val.subgroupOf ND'` is normal in `ND'` and is a `2`-group (`|D'_N| = 4`), so `D'_N ≤ T` (`sub_normal_le`)!
      let D'_N : Subgroup ND' := D'_val.subgroupOf ND'
      have hD'_N_norm : D'_N.Normal := Subgroup.normal_in_normalizer
      have hD'_pg : IsPGroup 2 D'_N :=
        z4 P₁.isPGroup' inf_le_left D'_val.le_normalizer
      obtain ⟨T_ext, hD'_le_Text⟩ := hD'_pg.exists_le_sylow
      have hD'_le_T : D'_N ≤ T.toSubgroup := by
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq ND' T_ext T
        intro z hz
        have hgz : g⁻¹ * z * g ∈ D'_N := hD'_N_norm.conj_mem' z hz g
        have h1 : g⁻¹ * z * g ∈ T_ext.toSubgroup := hD'_le_Text hgz
        exact ⟨g⁻¹ * z * g, h1, by simp [MulAut.conj_apply]; group⟩
      obtain ⟨R_syl, hT_le_Rsyl⟩ := (T.isPGroup'.map ND'.subtype).exists_le_sylow
      have hD'_le_Rsyl : D'_val ≤ R_syl.toSubgroup := by
        intro z hz
        exact hT_le_Rsyl ⟨⟨z, D'_val.le_normalizer hz⟩, hD'_le_T hz, rfl⟩
      have hRsyl_F : R_syl ∈ F := (ze d R_syl).mpr (hD'_le_Rsyl hd_mem_D')
      let R_good : GoodF := ⟨⟨R_syl, hRsyl_F⟩, hD'_le_Rsyl⟩
      refine ⟨R_good, ?_⟩
      have qz : T.toSubgroup ≤ (R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND' := by
        intro z hz
        exact ⟨hT_le_Rsyl ⟨z, hz, rfl⟩, z.2⟩
      have q8 : Nat.card T = 8 :=
        z1 2 3 3 (by decide) (by decide) (by decide) hND'_card24 T
      have qe : Nat.card (toSyl R_good) = 8 :=
        z1 2 3 3 (by decide) (by decide) (by decide) hND'_card24 (toSyl R_good)
      have hRN_eq := (zi R_good).choose_spec.1
      change ((R_syl.toSubgroup ⊓ ND' : Subgroup S).subgroupOf ND') = (toSyl R_good).toSubgroup at hRN_eq
      rw [hRN_eq] at qz
      exact (Sylow.ext (z2 qz (q8.trans qe.symm))).symm
    have qv : Fintype.card GoodF = 3 := by
      rw [Fintype.card_of_bijective ⟨j1, j0⟩, ← Nat.card_eq_fintype_card, hn2_ND'_eq3]
    -- Equivalence `{pq : FPairs // q6 pq = ⟨D'_val, ...⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2}`!
    let eFib : {pq : FPairs // q6 pq = ⟨D'_val, pq₀, rfl⟩} ≃ {ab : GoodF × GoodF // ab.1 ≠ ab.2} :=
      { toFun := fun ⟨pq, hpq⟩ =>
          have heqD : pq.1.1.1.toSubgroup ⊓ pq.1.2.1.toSubgroup = D'_val := congrArg Subtype.val hpq
          ⟨(⟨pq.1.1, heqD ▸ inf_le_left⟩, ⟨pq.1.2, heqD ▸ inf_le_right⟩),
            fun h => pq.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ =>
          have hab_F : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have hab_syl : a.1.1 ≠ b.1.1 := fun h => hab_F (Subtype.ext h)
          ⟨⟨(a.1, b.1), hab_F⟩, Subtype.ext (by
            change a.1.1.toSubgroup ⊓ b.1.1.toSubgroup = D'_val
            exact (z2 (le_inf a.2 b.2)
              (hD'_card4.trans (zh a.1.1 b.1.1 hab_syl).1.symm)).symm)⟩
        left_inv := fun ⟨⟨⟨a, b⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, _⟩ => rfl }
    have j8 : Fintype.card {ab : GoodF × GoodF // ab.1 ≠ ab.2} = 6 := by
      have hsum : Fintype.card ({ab : GoodF × GoodF // ab.1 = ab.2} ⊕ {ab : GoodF × GoodF // ab.1 ≠ ab.2}) =
          Fintype.card (GoodF × GoodF) :=
        Fintype.card_congr (Equiv.sumCompl (fun ab : GoodF × GoodF => ab.1 = ab.2))
      have hdiag : Fintype.card {ab : GoodF × GoodF // ab.1 = ab.2} = Fintype.card GoodF :=
        Fintype.card_congr
          { toFun := fun ab => ab.1.1
            invFun := fun u => ⟨(u, u), rfl⟩
            left_inv := fun ⟨⟨u, v⟩, huv⟩ => by have h : u = v := huv; subst h; rfl
            right_inv := fun _ => rfl }
      rw [Fintype.card_sum, hdiag, Fintype.card_prod, qv] at hsum
      omega
    exact (Fintype.card_congr eFib).trans j8
  have hdiv6 : 6 ∣ 20 := by
    have hsig : Fintype.card (Σ D_im : Im, {pq : FPairs // q6 pq = D_im}) = Fintype.card FPairs :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv q6)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun D_im _ => j5 D_im,
      Finset.sum_const, smul_eq_mul, qo] at hsig
    exact ⟨(Finset.univ : Finset Im).card, by rw [mul_comm]; exact hsig.symm⟩
  exact absurd hdiv6 (by decide)

/- Master Theorem: No Nonabelian Simple Group of Order `168 < |S| < 360` Divisible by `4` -/

theorem zk (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hdvd4 : 4 ∣ Nat.card S)
    (hgt168 : 168 < Nat.card S) (hlt360 : Nat.card S < 360) : False := by
  obtain ⟨q, hq⟩ := hdvd4
  have hq_gt : 42 < q := by omega
  have hq_lt : q < 90 := by omega
  interval_cases q
  · exact z0 hnc 43 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 11 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact q3 hnc (by omega)
  · exact z0 hnc 23 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 47 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 2 6 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 7 2 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 5 2 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 17 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 13 1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 53 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 3 3 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 11 1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 2 5 7 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 19 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 29 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 59 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zz hnc (by omega)
  · exact z0 hnc 61 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 31 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zb hnc 7 36 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zg hnc 2 8 (by decide) (by omega)
  · exact z3 hnc 13 1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zx hnc (by omega)
  · exact z0 hnc 67 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 17 1 16 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 23 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zb hnc 5 56 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 71 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact zy hnc (by omega)
  · exact z0 hnc 73 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 37 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact q2 hnc (by omega)
  · exact z0 hnc 19 1 16 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 11 1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 13 1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 79 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 2 6 5 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 3 4 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 41 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 83 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact q0 hnc (by omega)
  · exact z3 hnc 17 1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 43 1 8 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 29 1 12 (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z3 hnc 11 1 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  · exact z0 hnc 89 1 4 (by decide) (by decide) (by decide) (by decide) (by omega)

end OMA.EvenSimple172To356

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro S _ _ _ hnc hdvd4 hgt168 hlt360
  exact OMA.EvenSimple172To356.zk S hnc hdvd4 hgt168 hlt360
