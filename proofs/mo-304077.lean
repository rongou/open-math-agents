import OMAStatements.S_mo_304077
import Mathlib

-- Problem: mo-304077
-- Upstream: https://mathoverflow.net/questions/304077
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304077
open OMA.S_mo_304077

lemma geom_id (c m : ℕ) :
    (1 + c) ^ m = 1 + c * geomSum (1 + c) m := by
  induction m with
  | zero => simp [geomSum]
  | succ m ih =>
    rw [pow_succ, geomSum]
    calc
      (1 + c) ^ m * (1 + c) = (1 + c) ^ m + c * (1 + c) ^ m := by ring
      _ = 1 + c * (geomSum (1 + c) m + (1 + c) ^ m) := by
        rw [ih]
        ring

lemma geom_pos (q m : ℕ) (hm : m ≠ 0) : 0 < geomSum q m := by
  cases m with
  | zero => contradiction
  | succ m =>
    induction m with
    | zero => simp [geomSum]
    | succ m ih =>
      rw [geomSum]
      exact lt_of_lt_of_le (ih (Nat.succ_ne_zero _)) (Nat.le_add_right ..)

lemma geom_fact (p e n u : ℕ) (hp : Nat.Prime p) (he : 1 ≤ e)
    (he2 : p = 2 → 2 ≤ e) (hu : ¬ p ∣ u) :
    ∃ t : ℕ, geomSum (1 + u * p ^ e) (p ^ n) = p ^ n * t ∧ Nat.Coprime t p := by
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hc0 : u * p ^ e ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  have hn0 : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hgeom := (geom_pos (1 + u * p ^ e) (p ^ n) hn0).ne'
  have hd : p ∣ u * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) u
  have hq : ¬ p ∣ 1 + u * p ^ e := by
    intro h
    have hd1 : p ∣ 1 := (Nat.dvd_add_iff_left hd).mpr h
    exact hp.not_dvd_one hd1
  have hq1 : 1 < 1 + u * p ^ e := by omega
  have hsub : (1 + u * p ^ e) ^ (p ^ n) - 1 =
      u * p ^ e * geomSum (1 + u * p ^ e) (p ^ n) := by
    rw [geom_id]
    omega
  have hcval : padicValNat p (u * p ^ e) = e := by
    rw [padicValNat.mul hu0 (pow_ne_zero _ hp.ne_zero),
      padicValNat.eq_zero_of_not_dvd hu, padicValNat.prime_pow, zero_add]
  have hval : padicValNat p (geomSum (1 + u * p ^ e) (p ^ n)) = n := by
    by_cases hp2 : p = 2
    · subst p
      cases n with
      | zero => simp [geomSum]
      | succ n =>
        have h4 : 4 ∣ u * 2 ^ e := by
          apply dvd_mul_of_dvd_right
          change 2 ^ 2 ∣ 2 ^ e
          exact pow_dvd_pow _ (he2 rfl)
        have hplus : padicValNat 2 (1 + u * 2 ^ e + 1) = 1 := by
          have hne : ¬ 4 ∣ 1 + u * 2 ^ e + 1 := by
            obtain ⟨k, hk⟩ := h4
            rw [hk]
            omega
          have hd2 : 2 ∣ 1 + u * 2 ^ e + 1 := by
            obtain ⟨k, hk⟩ := h4
            rw [hk]
            omega
          have hpos : 1 + u * 2 ^ e + 1 ≠ 0 := by omega
          have hlo := (padicValNat_dvd_iff_le (p := 2) (n := 1) hpos).mp (by simpa using hd2)
          have hhi : ¬ 2 ≤ padicValNat 2 (1 + u * 2 ^ e + 1) :=
            fun h => hne ((padicValNat_dvd_iff_le hpos).mpr h)
          omega
        have h := padicValNat.pow_two_sub_one hq1 hq hn0
          (by rw [pow_succ]; exact even_two.mul_left _)
        rw [hsub, padicValNat.mul hc0 hgeom, hcval, hplus,
          Nat.add_sub_cancel_left, hcval, padicValNat.prime_pow] at h
        omega
    · have hpodd : Odd p := hp.odd_of_ne_two hp2
      have h := padicValNat.pow_sub_pow (p := p) hpodd (x := 1 + u * p ^ e) (y := 1)
        hq1 (by simpa using hd) hq hn0
      rw [one_pow, hsub, padicValNat.mul hc0 hgeom, hcval,
        Nat.add_sub_cancel_left, hcval, padicValNat.prime_pow] at h
      omega
  have hdiv : p ^ n ∣ geomSum (1 + u * p ^ e) (p ^ n) :=
    (padicValNat_dvd_iff_le hgeom).mpr hval.ge
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨t, ht, hp.coprime_iff_not_dvd.mpr ?_ |>.symm⟩
  intro hpt
  have hnext : p ^ (n + 1) ∣ geomSum (1 + u * p ^ e) (p ^ n) := by
    rw [ht, pow_succ]
    exact Nat.mul_dvd_mul_left _ hpt
  have := (padicValNat_dvd_iff_le hgeom).mp hnext
  omega

lemma iter_pow {G : Type*} [CommGroup G] (σ : G →* G) (x : G) (q : ℕ)
    (h : σ x = x ^ q) (m : ℕ) : iterHom σ m x = x ^ (q ^ m) := by
  induction m with
  | zero => simp [iterHom]
  | succ m ih =>
    simp only [iterHom, MonoidHom.comp_apply, ih, map_pow, h, ← pow_mul, pow_succ, mul_comm]

lemma norm_pow_base {G : Type*} [CommGroup G] (σ : G →* G) (x : G) (q : ℕ)
    (h : σ x = x ^ q) (m : ℕ) : normOp σ m x = x ^ geomSum q m := by
  induction m with
  | zero => simp [normOp, geomSum]
  | succ m ih => rw [normOp, ih, iter_pow σ x q h, geomSum, pow_add]

lemma norm_fixed {G : Type*} [CommGroup G] (σ : G →* G) (x : G)
    (h : σ x = x) (m : ℕ) : normOp σ m x = x ^ m := by
  induction m with
  | zero => simp [normOp]
  | succ m ih =>
    rw [normOp, ih, iter_pow σ x 1 (by simpa using h), one_pow, pow_one, pow_succ]

lemma norm_mul {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x y : G) :
    normOp σ m (x * y) = normOp σ m x * normOp σ m y := by
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, ih, map_mul]; ac_rfl

lemma norm_pow {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) (r : ℕ) :
    normOp σ m (x ^ r) = normOp σ m x ^ r := by
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, ih, map_pow, mul_pow]

lemma norm_inv {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) :
    normOp σ m x⁻¹ = (normOp σ m x)⁻¹ := by
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, ih, map_inv, mul_inv_rev]; exact mul_comm _ _

lemma pow_surj {G : Type*} [CommGroup G] (x : G) (k s : ℕ)
    (hc : Nat.Coprime k s) (hx : x ^ s = 1) :
    ∃ m : ℕ, (x ^ k) ^ m = x :=
  exists_pow_eq_self_of_coprime (hc.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx))

lemma primary_surj {G : Type*} [CommGroup G] (σ : G →* G) (p e n u : ℕ) (ζ : G)
    (hp : Nat.Prime p) (he : 1 ≤ e) (he2 : p = 2 → 2 ≤ e) (hu : ¬ p ∣ u)
    (hz : ζ ^ (p ^ (e + n)) = 1) (hσ : σ ζ = ζ ^ (1 + u * p ^ e)) (r : ℕ) :
    ∃ m : ℕ, normOp σ (p ^ n) (ζ ^ m) = (ζ ^ (p ^ n)) ^ r := by
  obtain ⟨t, ht, htc⟩ := geom_fact p e n u hp he he2 hu
  have hz' : (ζ ^ (p ^ n)) ^ (p ^ e) = 1 := by
    rw [← pow_mul, ← pow_add, add_comm n e, hz]
  obtain ⟨m, hm⟩ := pow_surj (ζ ^ (p ^ n)) t (p ^ e) (htc.pow_right _) hz'
  refine ⟨m * r, ?_⟩
  rw [norm_pow, norm_pow_base σ ζ _ hσ, ht, pow_mul, pow_mul, hm]

lemma prime_to_surj {G : Type*} [CommGroup G] (σ : G →* G) (p n s : ℕ) (a : G)
    (hc : Nat.Coprime p s) (hσ : σ a = a) (ha : a ^ s = 1) :
    ∃ m : ℕ, normOp σ (p ^ n) (a ^ m) = a := by
  obtain ⟨m, hm⟩ := pow_surj a (p ^ n) s (hc.pow_left _) ha
  exact ⟨m, by rw [norm_pow, norm_fixed σ a hσ, hm]⟩

end OMA.Aux_mo_304077

namespace OMA.Aux_mo_304077
open OMA.S_mo_304077

lemma full_surj {G H : Type*} [CommGroup G] [CommGroup H] (pr : G →* H)
    (σ : G →* G) (p e n u s : ℕ) (ζ a : G)
    (hp : Nat.Prime p) (he : 1 ≤ e) (he2 : p = 2 → 2 ≤ e) (hu : ¬ p ∣ u)
    (hc : Nat.Coprime p s)
    (hz : ζ ^ (p ^ (e + n)) = 1) (hζ : σ ζ = ζ ^ (1 + u * p ^ e))
    (ha : σ a = a) (haord : a ^ (s * p ^ e) = 1)
    (hprA : pr a = 1) (_hprZ : pr ζ = 1)
    (hgen : ∀ y : G, pr y = 1 → σ y = y → y ^ (p ^ e) = 1 →
      ∃ r : ℕ, y = (ζ ^ (p ^ n)) ^ r) :
    ∃ m₁ m₂ : ℕ, normOp σ (p ^ n) (a ^ (p ^ e * m₁) * ζ ^ m₂) = a := by
  have haord' : (a ^ (p ^ e)) ^ s = 1 := by
    rw [← pow_mul, mul_comm, haord]
  obtain ⟨m₁, hm₁⟩ := pow_surj (a ^ (p ^ e)) (p ^ (e + n)) s (hc.pow_left _) haord'
  let v := normOp σ (p ^ n) (a ^ (p ^ e * m₁))
  have hv : v = (a ^ (p ^ n)) ^ (p ^ e * m₁) := by
    dsimp only [v]
    rw [norm_pow, norm_fixed σ a ha]
  have hvord : v ^ (p ^ e) = a ^ (p ^ e) := by
    rw [hv, ← hm₁]
    simp only [← pow_mul]
    rw [pow_add]
    congr 1
    ring
  have hvpr : pr v = 1 := by simp [hv, hprA]
  have hvfix : σ v = v := by simp [hv, ha]
  let y := a * v⁻¹
  have hypr : pr y = 1 := by simp [y, hprA, hvpr]
  have hyfix : σ y = y := by simp [y, ha, hvfix]
  have hyord : y ^ (p ^ e) = 1 := by simp [y, mul_pow, hvord]
  obtain ⟨r, hr⟩ := hgen y hypr hyfix hyord
  obtain ⟨m₂, hm₂⟩ := primary_surj σ p e n u ζ hp he he2 hu hz hζ r
  refine ⟨m₁, m₂, ?_⟩
  rw [norm_mul, hm₂, ← hr]
  change v * y = a
  simp [y, mul_left_comm]

lemma iter_comm {G H : Type*} [CommGroup G] [CommGroup H] (pr : G →* H)
    (σ : G →* G) (τ : H →* H) (h : ∀ x, pr (σ x) = τ (pr x)) (m : ℕ) (x : G) :
    pr (iterHom σ m x) = iterHom τ m (pr x) := by
  induction m with
  | zero => simp [iterHom]
  | succ m ih => simp only [iterHom, MonoidHom.comp_apply, h, ih]

lemma norm_comm {G H : Type*} [CommGroup G] [CommGroup H] (pr : G →* H)
    (σ : G →* G) (τ : H →* H) (h : ∀ x, pr (σ x) = τ (pr x)) (m : ℕ) (x : G) :
    pr (normOp σ m x) = normOp τ m (pr x) := by
  induction m with
  | zero => simp [normOp]
  | succ m ih => simp only [normOp, map_mul, ih, iter_comm pr σ τ h]

lemma norm_tel {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G) :
    normOp σ m (σ x * x⁻¹) = iterHom σ m x * x⁻¹ := by
  induction m with
  | zero => simp [normOp, iterHom]
  | succ m ih =>
    simp only [normOp, ih, map_mul, map_inv, ← iter_comm σ σ σ (fun _ => rfl),
      iterHom, MonoidHom.comp_apply]
    calc
      _ = (iterHom σ m x * (iterHom σ m x)⁻¹) *
          (σ (iterHom σ m x) * x⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by simp

lemma norm_fix {G : Type*} [CommGroup G] (σ : G →* G) (m : ℕ) (x : G)
    (h : iterHom σ m x = x) : σ (normOp σ m x) = normOp σ m x := by
  have ht := norm_tel σ m x
  rw [h, mul_inv_cancel, norm_mul, norm_inv,
    ← norm_comm σ σ σ (fun _ => rfl)] at ht
  exact mul_inv_eq_one.mp ht

lemma iter_two {G : Type*} [CommGroup G] (σ : G →* G)
    (h : ∀ x, σ (σ x) = x) (k : ℕ) (x : G) :
    iterHom σ (2*k+1) x = σ x := by
  induction k with
  | zero => simp [iterHom]
  | succ k ih =>
    have hm : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
    rw [hm]
    simp only [iterHom, MonoidHom.comp_apply, h]
    exact ih

lemma part_one : Part1 := by
  refine ⟨geom_fact, ?_, ?_, ?_⟩
  · intro G _ σ p e n u ζ hp he he2 hu hz hσ r
    exact primary_surj σ p e n u ζ hp he he2 hu hz hσ r
  · intro G _ σ p n s a hc _ hσ ha
    exact prime_to_surj σ p n s a hc hσ ha
  · intro G _ σ p e n u s ζ a hp he he2 hu hc _ hz hζ ha haord hgen
    exact full_surj (1 : G →* G) σ p e n u s ζ a hp he he2 hu hc hz hζ ha haord
      (by simp) (by simp) (fun y _ => hgen y)

lemma part_two : Part2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ J hJ hc x
    rw [hc, hJ]
  · intro G _ σ J hJ hc ha x
    simpa only [hc, hJ] using ha x
  · intro G _ σ J p n x hp hp2 _ hJ hc hiter hx ha
    have h2 : ∀ y, σ (σ y) = y := fun y => by simpa only [hc, hJ] using ha y
    have ho : Odd (p ^ n) := (hp.odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := ho
    apply hx
    have hi := hiter x
    rw [hk, iter_two σ h2 k x] at hi
    exact hi

lemma part_three : Part3 := by
  intro K I _ _ pr σK JK σI JI p e n u s ζ hp he he2 hu hc _ hiterK hJK hcK
    hiterI _ hcI hprσ hprJ hprζ hζpow hζσ htors hgen h90 a α hα
  dsimp only
  let β := α * (JK α)⁻¹
  let b := a * (JI a)⁻¹
  change σI b * b⁻¹ = pr β ∧
    pr (normOp σK (p ^ n) β) = 1 ∧
    σK (normOp σK (p ^ n) β) = normOp σK (p ^ n) β ∧
    normOp σK (p ^ n) β * JK (normOp σK (p ^ n) β) = 1 ∧ _
  have hb : σI b * b⁻¹ = pr β := by
    simp only [b, β, map_mul, map_inv, hprJ, ← hα, ← hcI]
    simp only [mul_inv_rev, inv_inv]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hnormpr : pr (normOp σK (p ^ n) β) = 1 := by
    rw [norm_comm pr σK σI hprσ, ← hb, norm_tel, hiterI, mul_inv_cancel]
  have hnormfix := norm_fix σK (p ^ n) β (hiterK β)
  have hβanti : JK β = β⁻¹ := by
    simp only [β, map_mul, map_inv, hJK, mul_inv_rev, inv_inv]
  have hnormanti : normOp σK (p ^ n) β * JK (normOp σK (p ^ n) β) = 1 := by
    rw [norm_comm JK σK σK hcK, hβanti, norm_inv, mul_inv_cancel]
  refine ⟨hb, hnormpr, hnormfix, hnormanti, ?_⟩
  let a₀ := normOp σK (p ^ n) β
  have ha₀ : a₀ ^ (s * p ^ e) = 1 := htors a₀ hnormpr hnormfix hnormanti
  obtain ⟨m₁, m₂, hm⟩ := full_surj pr σK p e n u s ζ a₀ hp he he2 hu hc
    hζpow hζσ hnormfix ha₀ hnormpr hprζ hgen
  let w := a₀ ^ (p ^ e * m₁) * ζ ^ m₂
  have hwpr : pr w = 1 := by simp [w, a₀, hnormpr, hprζ]
  have hwnorm : normOp σK (p ^ n) w = a₀ := hm
  have hz : normOp σK (p ^ n) (β * w⁻¹) = 1 := by
    rw [norm_mul, norm_inv, hwnorm]
    exact mul_inv_cancel a₀
  obtain ⟨γ, hγ⟩ := h90 _ hz
  have hβ : β = w * (σK γ * γ⁻¹) := by
    rw [← hγ]
    simp [mul_left_comm, mul_comm]
  have hγpr : σI b * b⁻¹ = σI (pr γ) * (pr γ)⁻¹ := by
    rw [hb, hβ]
    simp [hwpr, hprσ]
  refine ⟨w, γ, hwpr, hwnorm, hβ, hγpr, ?_⟩
  have hh : σI b = σI (pr γ) * (pr γ)⁻¹ * b := by
    rw [← hγpr]
    group
  change σI (b * (pr γ)⁻¹) = b * (pr γ)⁻¹
  rw [map_mul, map_inv, hh]
  calc
    _ = (σI (pr γ) * (σI (pr γ))⁻¹) * (b * (pr γ)⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by simp

lemma part_four : Part4 := by
  constructor
  · intro K I _ _ pr σ J a α δ hα hδ
    dsimp only
    rw [← hα, ← hδ]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, pow_two]
    symm
    calc
      _ = ((σ a * (σ a)⁻¹) * (a * a⁻¹)) *
          (σ a * (σ (J a))⁻¹ * (J a * a⁻¹)) := by simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by simp [mul_assoc]
  · intro K I _ _ pr JK σ J a α δ hc hprJ hα hδ
    have hh : σ (pr δ) * (pr δ)⁻¹ = pr (α * JK α) := by
      simp only [← hδ, map_mul, hprJ, ← hα, map_inv, hc]
      simp only [mul_inv_rev]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    refine ⟨hh, ?_⟩
    have hδ' : pr δ * (σ (pr δ))⁻¹ = (pr (α * JK α))⁻¹ := by
      rw [← hh, mul_inv_rev, inv_inv]
    rw [hδ', map_mul, map_mul, map_inv]
    rw [pow_two, mul_inv_rev]
    calc
      _ = (pr α * (pr α)⁻¹) * (pr α * (pr (JK α))⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by simp

end OMA.Aux_mo_304077

theorem OMA.solution : type_of% @OMA.S_mo_304077.main := by
  exact ⟨OMA.Aux_mo_304077.part_one, OMA.Aux_mo_304077.part_two,
    OMA.Aux_mo_304077.part_three, OMA.Aux_mo_304077.part_four⟩
