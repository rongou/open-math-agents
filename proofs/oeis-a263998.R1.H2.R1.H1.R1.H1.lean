import OMAReductions.R_oeis_a263998_R1_H2_R1_H1_R1

/-! Representation counts for `x^2 + 2y^2 = r` via Euclidean arithmetic in `Z[sqrt(-2)]`. -/

open Finset

section

private abbrev A : Type := Zsqrtd (-2)

private def N (z : A) : ℕ := z.norm.natAbs

private lemma N_cast (z : A) : (N z : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) z)

private lemma N_eq (z : A) : (N z : ℤ) = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [N_cast, Zsqrtd.norm_def]
  ring

@[simp]
private lemma N_zero : N 0 = 0 := by simp [N]

@[simp]
private lemma N_one : N 1 = 1 := by simp [N]

@[simp]
private lemma N_neg (z : A) : N (-z) = N z := by simp [N]

@[simp]
private lemma N_star (z : A) : N (star z) = N z := by simp [N]

private lemma N_mul (x y : A) : N (x * y) = N x * N y := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma N_pow (x : A) : ∀ k : ℕ, N (x ^ k) = N x ^ k
  | 0 => N_one
  | k + 1 => by rw [pow_succ, N_mul, N_pow x k, pow_succ]

@[simp]
private lemma N_natCast (n : ℕ) : N (n : A) = n * n := by
  unfold N
  rw [Zsqrtd.norm_natCast, ← Int.natCast_mul, Int.natAbs_natCast]

private lemma N_eq_zero (z : A) : N z = 0 ↔ z = 0 := by
  rw [← Int.natCast_inj, Int.natCast_zero, N_cast, Zsqrtd.norm_eq_zero_iff (by decide)]

private lemma N_pos_of_ne_zero {z : A} (hz : z ≠ 0) : 0 < N z :=
  Nat.pos_of_ne_zero fun h => hz ((N_eq_zero z).mp h)

private lemma N_eq_one_iff (z : A) : N z = 1 ↔ IsUnit z := by
  rw [← Int.natCast_inj, Int.natCast_one, N_cast, Zsqrtd.norm_eq_one_iff' (by decide)]

private lemma dvd_norm_self (z : A) : z ∣ ((N z : ℕ) : A) :=
  ⟨star z, by rw [← Int.cast_natCast, N_cast, Zsqrtd.norm_eq_mul_conj]⟩

private lemma mul_eq_zero_A {x y : A} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : N x * N y = 0 := by rw [← N_mul, h, N_zero]
  rcases Nat.mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((N_eq_zero x).mp hx)
  · exact Or.inr ((N_eq_zero y).mp hy)

local instance : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero := mul_eq_zero_A

local instance : IsDomain A := NoZeroDivisors.to_isDomain _

private lemma isUnit_A_iff {u : A} : IsUnit u ↔ u = 1 ∨ u = -1 := by
  rw [← N_eq_one_iff]
  constructor
  · intro h
    have hz : u.re ^ 2 + 2 * u.im ^ 2 = 1 := by rw [← N_eq, h]; rfl
    have him0 : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    have hre1 : u.re = 1 ∨ u.re = -1 := by
      have : u.re ^ 2 = 1 := by rw [him0] at hz; linarith
      exact sq_eq_one_iff.mp this
    rcases hre1 with h1 | h1
    · left; ext <;> simp [h1, him0]
    · right; ext <;> simp [h1, him0]
  · rintro (rfl | rfl) <;> simp

private def div_A (a b : A) : A :=
  if b = 0 then 0
  else
    let c := a * star b
    let n := (N b : ℤ)
    ⟨(c.re + n / 2) / n, (c.im + n / 2) / n⟩

private lemma ediv_round_bound (u n : ℤ) (hn : 0 < n) :
    4 * (u - n * ((u + n / 2) / n)) ^ 2 ≤ n ^ 2 := by
  set k := (u + n / 2) % n
  have hdiv : n * ((u + n / 2) / n) + k = u + n / 2 := Int.mul_ediv_add_emod _ _
  have hk0 : 0 ≤ k := Int.emod_nonneg _ hn.ne'
  have hk1 : k < n := Int.emod_lt_of_pos _ hn
  have hsub : u - n * ((u + n / 2) / n) = k - n / 2 := by omega
  have h1 : -n ≤ 2 * (k - n / 2) := by omega
  have h2 : 2 * (k - n / 2) ≤ n := by omega
  rw [hsub]
  nlinarith

private lemma N_mod_lt_A (a : A) {b : A} (hb : b ≠ 0) : N (a - b * div_A a b) < N b := by
  let q := div_A a b
  let r := a - b * q
  let c := a * star b
  let n : ℤ := N b
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (N_pos_of_ne_zero hb)
  have hq : q = ⟨(c.re + n / 2) / n, (c.im + n / 2) / n⟩ := if_neg hb
  have hmul_b : b * star b = (n : A) := by
    change b * star b = ((N b : ℤ) : A)
    rw [N_cast, Zsqrtd.norm_eq_mul_conj]
  have hr_mul : r * star b = c - (n : A) * q := by
    dsimp [r, c]
    rw [sub_mul, mul_right_comm, hmul_b]
  have hre : (r * star b).re = c.re - n * ((c.re + n / 2) / n) := by
    rw [hr_mul, Zsqrtd.re_sub, hq, Zsqrtd.re_smul]
  have him : (r * star b).im = c.im - n * ((c.im + n / 2) / n) := by
    rw [hr_mul, Zsqrtd.im_sub, hq, Zsqrtd.im_smul]
  have hb_re : 4 * (r * star b).re ^ 2 ≤ n ^ 2 := by
    rw [hre]; exact ediv_round_bound c.re n hn
  have hb_im : 4 * (r * star b).im ^ 2 ≤ n ^ 2 := by
    rw [him]; exact ediv_round_bound c.im n hn
  have hN_mul : (4 : ℤ) * ((N r : ℤ) * n) ≤ 3 * n ^ 2 := by
    have heq : (N r : ℤ) * n = (N (r * star b) : ℤ) := by
      change (N r : ℤ) * (N b : ℤ) = (N (r * star b) : ℤ)
      rw [← N_star b, ← Int.natCast_mul, N_mul]
    rw [heq, N_eq]
    linarith
  have hlt : (N r : ℤ) * n < n * n := by nlinarith
  have hlt2 : (N r : ℤ) < n := lt_of_mul_lt_mul_right hlt hn.le
  change N r < N b
  exact Int.ofNat_lt.mp hlt2

local instance : EuclideanDomain A :=
  { Zsqrtd.commRing with
    exists_pair_ne := ⟨0, 1, by decide⟩
    quotient := div_A
    remainder := fun a b => a - b * div_A a b
    quotient_zero := fun a => by simp [div_A]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun x y => N x < N y
    r_wellFounded := (measure N).wf
    remainder_lt := fun a b hb => N_mod_lt_A a hb
    mul_left_not_lt := fun a b hb0 => by
      change ¬ N (a * b) < N a
      rw [N_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (N_pos_of_ne_zero hb0)) }

private lemma irreducible_of_norm_prime {π : A} {p : ℕ} (hp : p.Prime) (hN : N π = p) :
    Irreducible π := by
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · rw [← N_eq_one_iff, hN]; exact hp.ne_one
  · have hmul : N x * N y = p := by rw [← N_mul, ← hxy, hN]
    rcases hp.eq_one_or_self_of_dvd (N x) ⟨N y, hmul.symm⟩ with hx | hx
    · exact Or.inl ((N_eq_one_iff x).mp hx)
    · have hy : N y = 1 := by
        have hp0 : 0 < p := hp.pos
        rw [hx] at hmul
        nlinarith
      exact Or.inr ((N_eq_one_iff y).mp hy)

private lemma prime_of_norm_prime {π : A} {p : ℕ} (hp : p.Prime) (hN : N π = p) : Prime π := by
  have hirr := irreducible_of_norm_prime hp hN
  refine ⟨fun h0 => hp.ne_zero (by rw [← hN, h0, N_zero]), hirr.1, fun a b hab => ?_⟩
  by_cases ha : π ∣ a
  · exact Or.inl ha
  · right
    let g := EuclideanDomain.gcd π a
    have hgπ : g ∣ π := EuclideanDomain.gcd_dvd_left π a
    have hga : g ∣ a := EuclideanDomain.gcd_dvd_right π a
    have hgu : IsUnit g := by
      rcases hgπ with ⟨w, hw⟩
      rcases hirr.isUnit_or_isUnit hw with hg_unit | hw_unit
      · exact hg_unit
      · exfalso
        obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hw_unit
        have hπg : π ∣ g := ⟨u, by
          calc g = g * 1 := (mul_one g).symm
            _ = g * (w * u) := by rw [← hu]
            _ = (g * w) * u := (mul_assoc _ _ _).symm
            _ = π * u := by rw [← hw]⟩
        exact ha (hπg.trans hga)
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hgu
    have hbez : g = π * EuclideanDomain.gcdA π a + a * EuclideanDomain.gcdB π a :=
      EuclideanDomain.gcd_eq_gcd_ab π a
    obtain ⟨q, hq⟩ := hab
    refine ⟨EuclideanDomain.gcdA π a * u * b + q * (EuclideanDomain.gcdB π a * u), ?_⟩
    calc b = 1 * b := (one_mul b).symm
      _ = (g * u) * b := by rw [← hu]
      _ = (π * EuclideanDomain.gcdA π a + a * EuclideanDomain.gcdB π a) * u * b := by rw [hbez]
      _ = π * (EuclideanDomain.gcdA π a * u * b) + (a * b) * (EuclideanDomain.gcdB π a * u) := by ring
      _ = π * (EuclideanDomain.gcdA π a * u * b) + (π * q) * (EuclideanDomain.gcdB π a * u) := by rw [hq]
      _ = π * (EuclideanDomain.gcdA π a * u * b + q * (EuclideanDomain.gcdB π a * u)) := by ring

section ClassicalDec
open scoped Classical

private def Pos (z : A) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

private lemma ne_zero_of_Pos {z : A} (h : Pos z) : z ≠ 0 := by
  intro hz
  rcases h with h | h <;> simp [hz] at h

private lemma Pos_neg_iff {z : A} (hz : z ≠ 0) : Pos (-z) ↔ ¬ Pos z := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Zsqrtd.ext h.1 h.2)
  dsimp [Pos]
  omega

private noncomputable def canon (z : A) : A := if Pos z then z else -z

private lemma Pos_canon {z : A} (hz : z ≠ 0) : Pos (canon z) := by
  dsimp [canon]
  split_ifs with h
  · exact h
  · exact (Pos_neg_iff hz).mpr h

@[simp]
private lemma N_canon (z : A) : N (canon z) = N z := by
  dsimp [canon]
  split_ifs <;> simp

private lemma canon_eq_self_or_neg (z : A) : canon z = z ∨ canon z = -z := by
  dsimp [canon]
  split_ifs <;> simp

private lemma canon_eq_of_Pos {z : A} (hz : Pos z) : canon z = z := if_pos hz

private lemma canon_neg (z : A) : canon (-z) = canon z := by
  by_cases hz : z = 0
  · subst hz; simp [canon]
  · dsimp [canon]
    rw [Pos_neg_iff hz]
    split_ifs <;> simp

private lemma canon_eq_iff {u v : A} : canon u = canon v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    rcases canon_eq_self_or_neg u with hu | hu <;>
      rcases canon_eq_self_or_neg v with hv | hv <;>
      rw [hu, hv] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl (neg_inj.mp h)
  · rintro (rfl | rfl)
    · rfl
    · exact canon_neg v

private lemma eq_of_Pos_of_eq_or_neg {u v : A} (hu : Pos u) (hv : Pos v) (h : u = v ∨ u = -v) :
    u = v := by
  rcases h with rfl | rfl
  · rfl
  · exfalso
    exact (Pos_neg_iff (ne_zero_of_Pos hv)).mp hu hv

private noncomputable def solSet (r : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)).filter
    (fun xy => xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))

private noncomputable def posSet (r : ℕ) : Finset A :=
  ((solSet r).image (fun xy => (⟨xy.1, xy.2⟩ : A))).filter Pos

private lemma mem_solSet_iff {r : ℕ} {x y : ℤ} :
    (x, y) ∈ solSet r ↔ x ^ 2 + 2 * y ^ 2 = (r : ℤ) := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro heq
    have hx2 : (x.natAbs : ℤ) ^ 2 ≤ (r : ℤ) := by
      rw [Int.natAbs_sq]; nlinarith [sq_nonneg y]
    have hy2 : (y.natAbs : ℤ) ^ 2 ≤ (r : ℤ) := by
      rw [Int.natAbs_sq]; nlinarith [sq_nonneg x]
    have hx_nat : x.natAbs ≤ r :=
      (Nat.le_self_pow (by decide) x.natAbs).trans (Int.ofNat_le.mp hx2)
    have hy_nat : y.natAbs ≤ r :=
      (Nat.le_self_pow (by decide) y.natAbs).trans (Int.ofNat_le.mp hy2)
    have hxI : -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) := by
      have : (x.natAbs : ℤ) ≤ r := by exact_mod_cast hx_nat
      rcases Int.natAbs_eq x with h | h <;> omega
    have hyI : -(r : ℤ) ≤ y ∧ y ≤ (r : ℤ) := by
      have : (y.natAbs : ℤ) ≤ r := by exact_mod_cast hy_nat
      rcases Int.natAbs_eq y with h | h <;> omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hxI, mem_Icc.mpr hyI⟩, heq⟩

private lemma mem_posSet_iff {r : ℕ} {z : A} :
    z ∈ posSet r ↔ Pos z ∧ N z = r := by
  rw [posSet, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy, rfl⟩, hpos⟩
    refine ⟨hpos, ?_⟩
    have hsol : x ^ 2 + 2 * y ^ 2 = (r : ℤ) := mem_solSet_iff.mp hxy
    exact_mod_cast (by rw [N_eq]; exact hsol : (N ⟨x, y⟩ : ℤ) = r)
  · rintro ⟨hpos, hN⟩
    refine ⟨⟨(z.re, z.im), mem_solSet_iff.mpr ?_, Zsqrtd.ext rfl rfl⟩, hpos⟩
    rw [← N_eq, hN]

private lemma card_solSet_eq_two_mul_posSet {r : ℕ} (hr : 0 < r) :
    ((solSet r).card : ℤ) = 2 * ((posSet r).card : ℤ) := by
  let S := solSet r
  let Spos := S.filter (fun xy : ℤ × ℤ => Pos ⟨xy.1, xy.2⟩)
  let Sneg := S.filter (fun xy : ℤ × ℤ => ¬ Pos ⟨xy.1, xy.2⟩)
  have hpart : Spos.card + Sneg.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun xy : ℤ × ℤ => Pos ⟨xy.1, xy.2⟩)
  have hpos_eq : Spos.card = (posSet r).card := by
    refine card_bij (fun xy _ => (⟨xy.1, xy.2⟩ : A)) ?_ ?_ ?_
    · intro xy hxy
      rw [mem_filter] at hxy
      exact mem_posSet_iff.mpr ⟨hxy.2, by
        exact_mod_cast (by rw [N_eq]; exact (mem_filter.mp hxy.1).2 : (N ⟨xy.1, xy.2⟩ : ℤ) = r)⟩
    · intro xy₁ _ xy₂ _ h
      rw [Zsqrtd.ext_iff] at h
      exact Prod.ext h.1 h.2
    · intro z hz
      obtain ⟨hz_pos, hz_N⟩ := mem_posSet_iff.mp hz
      refine ⟨(z.re, z.im), mem_filter.mpr ⟨mem_solSet_iff.mpr ?_, hz_pos⟩, Zsqrtd.ext rfl rfl⟩
      rw [← N_eq, hz_N]
  have hneg_eq : Sneg.card = Spos.card := by
    refine card_bij (fun xy _ => (-xy.1, -xy.2)) ?_ ?_ ?_
    · intro xy hxy
      rw [mem_filter] at hxy
      have hsol : xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ) := mem_solSet_iff.mp hxy.1
      have hne : (⟨xy.1, xy.2⟩ : A) ≠ 0 := by
        intro h0
        have hre : xy.1 = 0 := congrArg Zsqrtd.re h0
        have him : xy.2 = 0 := congrArg Zsqrtd.im h0
        rw [hre, him] at hsol
        omega
      have hsol' : (-xy.1) ^ 2 + 2 * (-xy.2) ^ 2 = (r : ℤ) := by linear_combination hsol
      have hpos' : Pos ⟨-xy.1, -xy.2⟩ := by
        change Pos (-(⟨xy.1, xy.2⟩ : A))
        exact (Pos_neg_iff hne).mpr hxy.2
      exact mem_filter.mpr ⟨mem_solSet_iff.mpr hsol', hpos'⟩
    · intro xy₁ _ xy₂ _ h
      simp only [Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 h.2
    · intro xy hxy
      rw [mem_filter] at hxy
      have hsol : xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ) := mem_solSet_iff.mp hxy.1
      have hne : (⟨xy.1, xy.2⟩ : A) ≠ 0 := by
        intro h0
        have hre : xy.1 = 0 := congrArg Zsqrtd.re h0
        have him : xy.2 = 0 := congrArg Zsqrtd.im h0
        rw [hre, him] at hsol
        omega
      have hsol' : (-xy.1) ^ 2 + 2 * (-xy.2) ^ 2 = (r : ℤ) := by linear_combination hsol
      have hnot : ¬ Pos (⟨-xy.1, -xy.2⟩ : A) := by
        change ¬ Pos (-(⟨xy.1, xy.2⟩ : A))
        rw [Pos_neg_iff hne]
        exact not_not.mpr hxy.2
      refine ⟨(-xy.1, -xy.2), mem_filter.mpr ⟨mem_solSet_iff.mpr hsol', hnot⟩,
        Prod.ext (neg_neg _) (neg_neg _)⟩
  have hcard : S.card = 2 * (posSet r).card := by omega
  change (S.card : ℤ) = 2 * ((posSet r).card : ℤ)
  exact_mod_cast hcard

private lemma isCoprime_cast_A {u v : ℕ} (h : Nat.Coprime u v) : IsCoprime (u : A) (v : A) := by
  simpa only [map_natCast] using IsCoprime.map h.isCoprime (Int.castRingHom A)

private lemma coprime_mul_inj {u v : ℕ} (hcop : Nat.Coprime u v) {a₁ a₂ b₁ b₂ : A}
    (ha₁ : a₁ ∈ posSet u) (ha₂ : a₂ ∈ posSet u) (hb₁ : b₁ ∈ posSet v) (hb₂ : b₂ ∈ posSet v)
    (heq : canon (a₁ * b₁) = canon (a₂ * b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨ha₁_pos, ha₁_N⟩ := mem_posSet_iff.mp ha₁
  obtain ⟨ha₂_pos, ha₂_N⟩ := mem_posSet_iff.mp ha₂
  obtain ⟨hb₁_pos, hb₁_N⟩ := mem_posSet_iff.mp hb₁
  obtain ⟨hb₂_pos, hb₂_N⟩ := mem_posSet_iff.mp hb₂
  have h1 : a₁ * b₁ = a₂ * b₂ ∨ a₁ * b₁ = a₂ * (-b₂) := by
    rcases canon_eq_iff.mp heq with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; ring)
  have hcop_ab : IsCoprime a₁ b₂ :=
    (isCoprime_cast_A hcop).of_isCoprime_of_dvd_left (ha₁_N ▸ dvd_norm_self a₁) |>.of_isCoprime_of_dvd_right
      (hb₂_N ▸ dvd_norm_self b₂)
  have hdvd : a₁ ∣ a₂ := by
    rcases h1 with h | h
    · exact hcop_ab.dvd_of_dvd_mul_right ⟨b₁, by rw [← h, mul_comm]⟩
    · exact hcop_ab.neg_right.dvd_of_dvd_mul_right ⟨b₁, by rw [← h, mul_comm]⟩
  obtain ⟨t, ht⟩ := hdvd
  have hNt : N t = 1 := by
    have hN2 : N a₂ = N a₁ * N t := by rw [ht, N_mul]
    rw [ha₁_N, ha₂_N] at hN2
    have hu0 : 0 < u := by
      rw [← ha₁_N]
      exact N_pos_of_ne_zero (ne_zero_of_Pos ha₁_pos)
    nlinarith
  have ha_eq : a₁ = a₂ := by
    rcases isUnit_A_iff.mp ((N_eq_one_iff t).mp hNt) with rfl | rfl
    · exact (mul_one a₁ ▸ ht).symm
    · have ha_neg : a₂ = -a₁ := by rw [ht]; ring
      exact eq_of_Pos_of_eq_or_neg ha₁_pos ha₂_pos (Or.inr (by rw [ha_neg, neg_neg]))
  subst ha_eq
  have ha1_ne : a₁ ≠ 0 := ne_zero_of_Pos ha₁_pos
  have hb_eq : b₁ = b₂ := by
    apply eq_of_Pos_of_eq_or_neg hb₁_pos hb₂_pos
    rcases h1 with h | h
    · exact Or.inl (mul_left_cancel₀ ha1_ne h)
    · exact Or.inr (mul_left_cancel₀ ha1_ne h)
  exact ⟨rfl, hb_eq⟩

private lemma strip_two_step {z : A} (hz : 2 ∣ N z) :
    ∃ w : A, z = ⟨0, 1⟩ * w ∧ N z = 2 * N w := by
  have hN : (N z : ℤ) = z.re ^ 2 + 2 * z.im ^ 2 := N_eq z
  have h2z : (2 : ℤ) ∣ z.re ^ 2 + 2 * z.im ^ 2 := by
    rw [← hN]; exact_mod_cast hz
  have h2re : (2 : ℤ) ∣ z.re := by
    rcases Int.even_or_odd z.re with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, by omega⟩
    · exfalso
      obtain ⟨q, hq⟩ := h2z
      have hsq : z.re ^ 2 + 2 * z.im ^ 2 = 2 * (2 * a ^ 2 + 2 * a + z.im ^ 2) + 1 := by
        rw [ha]; ring
      omega
  obtain ⟨a, ha⟩ := h2re
  refine ⟨⟨z.im, -a⟩, ?_, ?_⟩
  · ext <;> simp [ha]
  · have : N ⟨0, 1⟩ = 2 := by simp [N, Zsqrtd.norm_def]
    calc N z = N (⟨0, 1⟩ * ⟨z.im, -a⟩) := by congr 1; ext <;> simp [ha]
      _ = 2 * N ⟨z.im, -a⟩ := by rw [N_mul, this]

private lemma strip_two_pow : ∀ (e m : ℕ) (z : A), N z = 2 ^ e * m →
    ∃ w : A, z = ⟨0, 1⟩ ^ e * w ∧ N w = m
  | 0, m, z, hN => ⟨z, by simp, by simpa using hN⟩
  | e + 1, m, z, hN => by
    have h2 : 2 ∣ N z := ⟨2 ^ e * m, by rw [hN, pow_succ']; ring⟩
    obtain ⟨w₁, hw₁, hNw₁⟩ := strip_two_step h2
    have hNw₁' : N w₁ = 2 ^ e * m := by
      rw [hN, pow_succ', mul_assoc] at hNw₁
      omega
    obtain ⟨w, hw, hNw⟩ := strip_two_pow e m w₁ hNw₁'
    exact ⟨w, by rw [hw₁, hw, pow_succ']; ring, hNw⟩

private lemma strip_inert_step {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7)
    {z : A} (hdvd : p ∣ N z) : ∃ w : A, z = (p : A) * w ∧ N z = p * p * N w := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have hp_im : (p : ℤ) ∣ z.im := by
    by_contra hnim
    have him0 : (z.im : ZMod p) ≠ 0 := by
      intro hz
      exact hnim ((ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hz)
    have hmod_eq : (z.re : ZMod p) ^ 2 + 2 * (z.im : ZMod p) ^ 2 = 0 := by
      have hcast : ((N z : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (N z) p).mpr hdvd
      have hz_eq : ((N z : ℕ) : ℤ) = z.re ^ 2 + 2 * z.im ^ 2 := N_eq z
      have h2 := congrArg (Int.cast (R := ZMod p)) hz_eq
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h2
      rw [hcast] at h2
      exact h2.symm
    apply hnsq
    refine ⟨(z.re : ZMod p) / (z.im : ZMod p), ?_⟩
    field_simp [him0]
    linear_combination -hmod_eq
  obtain ⟨b, hb⟩ := hp_im
  have hp_re2 : (p : ℤ) ∣ z.re ^ 2 := by
    have hNz : (p : ℤ) ∣ z.re ^ 2 + 2 * z.im ^ 2 := by
      rw [← N_eq]; exact_mod_cast hdvd
    have him2 : (p : ℤ) ∣ 2 * z.im ^ 2 := by
      rw [hb]; exact ⟨2 * p * b ^ 2, by ring⟩
    exact (Int.dvd_add_left him2).mp hNz
  have hp_re : (p : ℤ) ∣ z.re := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [sq] at hp_re2
    exact hp_int.dvd_or_dvd hp_re2 |>.elim id id
  obtain ⟨a, ha⟩ := hp_re
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · ext <;> simp [ha, hb]
  · calc N z = N ((p : A) * ⟨a, b⟩) := by congr 1; ext <;> simp [ha, hb]
      _ = p * p * N ⟨a, b⟩ := by rw [N_mul, N_natCast]

private lemma strip_inert_pow {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ (e m : ℕ) (z : A), ¬ p ∣ m → N z = p ^ e * m →
      ∃ k : ℕ, ∃ w : A, e = 2 * k ∧ z = (p : A) ^ k * w ∧ N w = m
  | 0, m, z, _, hN => ⟨0, z, rfl, by simp, by simpa using hN⟩
  | 1, m, z, hndvd, hN => by
    exfalso
    have hpz : p ∣ N z := ⟨m, by simpa using hN⟩
    obtain ⟨w, _, hNw⟩ := strip_inert_step hp hmod hpz
    rw [hN, pow_one] at hNw
    have hp0 : 0 < p := hp.pos
    have : p ∣ m := ⟨N w, by nlinarith⟩
    exact hndvd this
  | e + 2, m, z, hndvd, hN => by
    have hpz : p ∣ N z := ⟨p ^ (e + 1) * m, by rw [hN, pow_succ']; ring⟩
    obtain ⟨w₁, hw₁, hNw₁⟩ := strip_inert_step hp hmod hpz
    have hNw₁' : N w₁ = p ^ e * m := by
      have hp2 : 0 < p * p := mul_pos hp.pos hp.pos
      have : p ^ (e + 2) * m = p * p * (p ^ e * m) := by ring
      rw [hN, this] at hNw₁
      exact mul_left_cancel₀ hp2.ne' hNw₁.symm
    obtain ⟨k, w, he, hw, hNw⟩ := strip_inert_pow hp hmod e m w₁ hndvd hNw₁'
    refine ⟨k + 1, w, by omega, ?_, hNw⟩
    rw [hw₁, hw, pow_succ']
    ring

private lemma exists_split_prime {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : A, N π = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hmod
  let k : ℕ := t.val
  have hk_dvd : (p : ℤ) ∣ (k : ℤ) ^ 2 + 2 := by
    have hcast : (((k : ℤ) ^ 2 + 2 : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, k,
        ZMod.natCast_zmod_val]
      linear_combination -ht
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  let c : A := ⟨k, 1⟩
  let π : A := EuclideanDomain.gcd (p : A) c
  have hπp : π ∣ (p : A) := EuclideanDomain.gcd_dvd_left (p : A) c
  have hπc : π ∣ c := EuclideanDomain.gcd_dvd_right (p : A) c
  have hnotUnit : ¬ IsUnit π := by
    intro hunit
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hunit
    have hbez : π = (p : A) * EuclideanDomain.gcdA (p : A) c +
        c * EuclideanDomain.gcdB (p : A) c := EuclideanDomain.gcd_eq_gcd_ab (p : A) c
    have h1 : (1 : A) = (p : A) * (EuclideanDomain.gcdA (p : A) c * u) +
        c * (EuclideanDomain.gcdB (p : A) c * u) := by
      calc (1 : A) = π * u := hu
        _ = (p * EuclideanDomain.gcdA (p : A) c + c * EuclideanDomain.gcdB (p : A) c) * u := by
          rw [hbez]
        _ = _ := by ring
    let c' : A := ⟨k, -1⟩
    have hcc' : c * c' = (((k : ℤ) ^ 2 + 2 : ℤ) : A) := by
      ext <;> simp [c, c', sq]
    have hpc' : (p : A) ∣ c * c' := by
      rw [hcc']
      obtain ⟨q, hq⟩ := hk_dvd
      refine ⟨(q : A), ?_⟩
      have hq' : (((k : ℤ) ^ 2 + 2 : ℤ) : A) = (p : A) * (q : A) := by
        calc (((k : ℤ) ^ 2 + 2 : ℤ) : A) = (((p : ℤ) * q : ℤ) : A) := by rw [hq]
          _ = (p : A) * (q : A) := by push_cast; rfl
      exact hq'
    have hc' : (p : A) ∣ c' := by
      have h1' : c' = (p : A) * (EuclideanDomain.gcdA (p : A) c * u * c') +
          (c * c') * (EuclideanDomain.gcdB (p : A) c * u) := by
        calc c' = 1 * c' := (one_mul c').symm
          _ = ((p : A) * (EuclideanDomain.gcdA (p : A) c * u) +
              c * (EuclideanDomain.gcdB (p : A) c * u)) * c' := by rw [← h1]
          _ = _ := by ring
      rw [h1']
      exact dvd_add (dvd_mul_of_dvd_left dvd_rfl _) (dvd_mul_of_dvd_left hpc' _)
    have hdiv1 : (p : ℤ) ∣ (-1 : ℤ) := by
      have := (Zsqrtd.intCast_dvd (p : ℤ) c').mp (by simpa using hc')
      exact this.2
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one (dvd_neg.mp hdiv1)
    have hp2' : 2 ≤ p := hp.two_le
    omega
  have hN_dvd : N π ∣ p ^ 2 := by
    obtain ⟨w, hw⟩ := hπp
    refine ⟨N w, ?_⟩
    rw [← N_mul, ← hw, N_natCast, sq]
  have hN_ne1 : N π ≠ 1 := fun h1 => hnotUnit ((N_eq_one_iff π).mp h1)
  have hN_ne_pp : N π ≠ p * p := by
    intro hpp
    obtain ⟨w, hw⟩ := hπp
    have hNw : N w = 1 := by
      have hp2_pos : 0 < p * p := mul_pos hp.pos hp.pos
      have : p * p = N π * N w := by rw [← N_mul, ← hw, N_natCast]
      rw [hpp] at this
      nlinarith
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp ((N_eq_one_iff w).mp hNw)
    have hpπ : (p : A) ∣ π := ⟨u, by
      calc π = π * 1 := (mul_one π).symm
        _ = π * (w * u) := by rw [← hu]
        _ = (π * w) * u := (mul_assoc _ _ _).symm
        _ = (p : A) * u := by rw [← hw]⟩
    have hpc : (p : A) ∣ c := hpπ.trans hπc
    have hdiv1 : (p : ℤ) ∣ (1 : ℤ) :=
      ((Zsqrtd.intCast_dvd (p : ℤ) c).mp (by simpa using hpc)).2
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdiv1
    have hp2' : 2 ≤ p := hp.two_le
    omega
  refine ⟨π, ?_⟩
  obtain ⟨j, hj, hNj⟩ := (Nat.dvd_prime_pow hp).mp hN_dvd
  interval_cases j
  · exact absurd (by simpa using hNj) hN_ne1
  · simpa using hNj
  · exact absurd (by simpa [sq] using hNj) hN_ne_pp

private lemma strip_split_step {p : ℕ} (hp : p.Prime) {π z : A} (hπ : N π = p) (hdvd : p ∣ N z) :
    (∃ w : A, z = π * w ∧ N z = p * N w) ∨ (∃ w : A, z = star π * w ∧ N z = p * N w) := by
  have hπ_prime : Prime π := prime_of_norm_prime hp hπ
  have hπp : π ∣ (p : A) := by
    simpa [hπ] using dvd_norm_self π
  have hpz : (p : A) ∣ z * star z := by
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(m : A), ?_⟩
    rw [← Int.cast_natCast, ← Zsqrtd.norm_eq_mul_conj, ← N_cast, hm]
    push_cast; ring
  have hπ_mul : π ∣ z * star z := hπp.trans hpz
  rcases hπ_prime.dvd_or_dvd hπ_mul with h1 | h2
  · obtain ⟨w, hw⟩ := h1
    left
    exact ⟨w, hw, by rw [hw, N_mul, hπ]⟩
  · obtain ⟨w, hw⟩ := h2
    right
    refine ⟨star w, ?_, ?_⟩
    · calc z = star (star z) := (star_star z).symm
        _ = star (π * w) := by rw [hw]
        _ = star w * star π := star_mul π w
        _ = star π * star w := mul_comm _ _
    · rw [← N_star z, hw, N_mul, hπ, N_star]

private lemma strip_split_pow {p : ℕ} (hp : p.Prime) {π : A} (hπ : N π = p) :
    ∀ (e m : ℕ) (z : A), N z = p ^ e * m →
      ∃ a b : ℕ, ∃ w : A, a + b = e ∧ z = π ^ a * star π ^ b * w ∧ N w = m
  | 0, m, z, hN => ⟨0, 0, z, rfl, by simp, by simpa using hN⟩
  | e + 1, m, z, hN => by
    have hpz : p ∣ N z := ⟨p ^ e * m, by rw [hN, pow_succ']; ring⟩
    rcases strip_split_step hp hπ hpz with ⟨w₁, hw₁, hNw₁⟩ | ⟨w₁, hw₁, hNw₁⟩
    · have hNw₁' : N w₁ = p ^ e * m := by
        have : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
        rw [hN, this] at hNw₁
        exact mul_left_cancel₀ hp.pos.ne' hNw₁.symm
      obtain ⟨a, b, w, hab, hw, hNw⟩ := strip_split_pow hp hπ e m w₁ hNw₁'
      refine ⟨a + 1, b, w, by omega, ?_, hNw⟩
      rw [hw₁, hw, pow_succ']; ring
    · have hNw₁' : N w₁ = p ^ e * m := by
        have : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
        rw [hN, this] at hNw₁
        exact mul_left_cancel₀ hp.pos.ne' hNw₁.symm
      obtain ⟨a, b, w, hab, hw, hNw⟩ := strip_split_pow hp hπ e m w₁ hNw₁'
      refine ⟨a, b + 1, w, by omega, ?_, hNw⟩
      rw [hw₁, hw, pow_succ']; ring

private lemma split_prime_not_associated {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : A} (hπ : N π = p) :
    ¬ π ∣ star π := by
  rintro ⟨u, hu⟩
  have hNu : N u = 1 := by
    have : N (star π) = N π * N u := by rw [hu, N_mul]
    rw [N_star, hπ] at this
    nlinarith [hp.pos]
  rcases isUnit_A_iff.mp ((N_eq_one_iff u).mp hNu) with rfl | rfl
  · rw [mul_one] at hu
    have him : π.im = 0 := by
      have := congrArg Zsqrtd.im hu
      simp only [Zsqrtd.im_star] at this
      omega
    have hsq : (p : ℤ) = π.re ^ 2 := by
      rw [← hπ, N_eq, him]; ring
    have hnat : p = π.re.natAbs * π.re.natAbs := by
      exact_mod_cast (by rw [hsq, ← Int.natAbs_sq, sq] : (p : ℤ) = (π.re.natAbs : ℤ) * π.re.natAbs)
    have : π.re.natAbs = 1 ∨ π.re.natAbs = p :=
      hp.eq_one_or_self_of_dvd _ ⟨π.re.natAbs, hnat⟩
    rcases this with h1 | hp'
    · rw [h1, mul_one] at hnat; exact hp.ne_one hnat
    · rw [hp'] at hnat
      have : p * p = p * 1 := by linarith
      exact hp.ne_one (mul_left_cancel₀ hp.pos.ne' this)
  · have hre : π.re = 0 := by
      have := congrArg Zsqrtd.re hu
      simp only [mul_neg, mul_one, Zsqrtd.re_neg, Zsqrtd.re_star] at this
      omega
    have h2 : (p : ℤ) = 2 * π.im ^ 2 := by
      rw [← hπ, N_eq, hre]; ring
    have hdvd2Z : (2 : ℤ) ∣ p := ⟨π.im ^ 2, h2⟩
    have hdvd2 : 2 ∣ p := by exact_mod_cast hdvd2Z
    exact hp2 ((Nat.dvd_prime hp).mp hdvd2 |>.resolve_left (by decide)).symm

private lemma split_canon_inj {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : A} (hπ : N π = p) (e : ℕ)
    {a c : ℕ} (ha : a ≤ e) (hc : c ≤ e)
    (heq : canon (π ^ a * star π ^ (e - a)) = canon (π ^ c * star π ^ (e - c))) : a = c := by
  have hπ_prime : Prime π := prime_of_norm_prime hp hπ
  wlog hac : a ≤ c generalizing a c
  · exact (this hc ha heq.symm (le_of_not_ge hac)).symm
  rcases eq_or_lt_of_le hac with rfl | hlt
  · rfl
  · exfalso
    have hπ_ne : π ≠ 0 := fun h => hp.ne_zero (by rw [← hπ, h, N_zero])
    have hrel : π ^ a * star π ^ (e - a) = π ^ c * star π ^ (e - c) ∨
        π ^ a * star π ^ (e - a) = -(π ^ c * star π ^ (e - c)) := canon_eq_iff.mp heq
    have hdvd : π ^ (c - a) ∣ star π ^ (e - a) := by
      rcases hrel with h | h
      · refine ⟨star π ^ (e - c), ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero a hπ_ne)
        calc π ^ a * star π ^ (e - a) = π ^ c * star π ^ (e - c) := h
          _ = π ^ a * (π ^ (c - a) * star π ^ (e - c)) := by
            rw [← mul_assoc, ← pow_add, show a + (c - a) = c by omega]
      · refine ⟨-(star π ^ (e - c)), ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero a hπ_ne)
        have hc_eq : π ^ c = π ^ a * π ^ (c - a) := by
          rw [← pow_add, show a + (c - a) = c by omega]
        calc π ^ a * star π ^ (e - a) = -(π ^ c * star π ^ (e - c)) := h
          _ = π ^ a * (π ^ (c - a) * -(star π ^ (e - c))) := by rw [hc_eq]; ring
    have hdvd1 : π ∣ star π ^ (e - a) :=
      (dvd_pow_self π (by omega : c - a ≠ 0)).trans hdvd
    exact split_prime_not_associated hp hp2 hπ (hπ_prime.dvd_of_dvd_pow hdvd1)

private lemma posSet_one : (posSet 1).card = 1 := by
  have heq : posSet 1 = {1} := by
    ext z
    rw [mem_posSet_iff, mem_singleton]
    constructor
    · rintro ⟨hz, hN⟩
      rcases isUnit_A_iff.mp ((N_eq_one_iff z).mp hN) with rfl | rfl
      · rfl
      · exfalso; exact (Pos_neg_iff one_ne_zero).mp hz (Or.inl Int.zero_lt_one)
    · rintro rfl
      exact ⟨Or.inl Int.zero_lt_one, N_one⟩
  rw [heq, card_singleton]

private lemma posSet_two_pow (e : ℕ) : (posSet (2 ^ e)).card = 1 := by
  have heq : posSet (2 ^ e) = {canon (⟨0, 1⟩ ^ e)} := by
    ext z
    rw [mem_posSet_iff, mem_singleton]
    have hN2 : N (⟨0, 1⟩ : A) = 2 := by simp [N, Zsqrtd.norm_def]
    have h2pow : N (⟨0, 1⟩ ^ e) = 2 ^ e := by rw [N_pow, hN2]
    have hne : (⟨0, 1⟩ : A) ^ e ≠ 0 := by
      intro h0
      have : N (⟨0, 1⟩ ^ e) = 0 := by rw [h0, N_zero]
      rw [h2pow] at this
      exact (pow_ne_zero e two_ne_zero) this
    constructor
    · rintro ⟨hz, hN⟩
      obtain ⟨w, hw, hNw⟩ := strip_two_pow e 1 z (by simpa using hN)
      rcases isUnit_A_iff.mp ((N_eq_one_iff w).mp hNw) with rfl | rfl
      · have hz' : z = (⟨0, 1⟩ : A) ^ e := by rw [hw, mul_one]
        rw [← hz', canon_eq_of_Pos hz]
      · have hz' : z = -((⟨0, 1⟩ : A) ^ e) := by rw [hw, mul_neg_one]
        rw [← canon_neg, ← hz', canon_eq_of_Pos hz]
    · rintro rfl
      exact ⟨Pos_canon hne, by rw [N_canon, h2pow]⟩
  rw [heq, card_singleton]

private lemma posSet_inert_pow {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7) (e : ℕ) :
    ((posSet (p ^ e)).card : ℤ) = if Even e then 1 else 0 := by
  by_cases he : Even e
  · rw [if_pos he]
    obtain ⟨k, rfl⟩ := he
    have heq : posSet (p ^ (k + k)) = {(p : A) ^ k} := by
      ext z
      rw [mem_posSet_iff, mem_singleton]
      have hNp : N ((p : A) ^ k) = p ^ (k + k) := by
        rw [N_pow, N_natCast, ← sq, ← pow_mul, two_mul]
      have hpos_p : Pos ((p : A) ^ k) := by
        have hnat : ((p : A) ^ k) = ((p ^ k : ℕ) : A) := by push_cast; rfl
        rw [hnat]
        left
        rw [Zsqrtd.re_natCast]
        exact_mod_cast pow_pos hp.pos k
      constructor
      · rintro ⟨hz, hN⟩
        obtain ⟨k', w, hk', hw, hNw⟩ :=
          strip_inert_pow hp hmod (k + k) 1 z (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.one_lt)
            (by simpa using hN)
        have hkk : k' = k := by omega
        rw [hkk] at hw
        rcases isUnit_A_iff.mp ((N_eq_one_iff w).mp hNw) with rfl | rfl
        · simpa using hw
        · have hz_neg : z = -((p : A) ^ k) := by rw [hw]; ring
          exfalso
          have hne : ((p : A) ^ k) ≠ 0 := by
            intro h0
            have : N ((p : A) ^ k) = 0 := by rw [h0, N_zero]
            rw [hNp] at this
            exact pow_ne_zero _ hp.ne_zero this
          exact (Pos_neg_iff hne).mp (hz_neg ▸ hz) hpos_p
      · rintro rfl
        exact ⟨hpos_p, hNp⟩
    rw [heq, card_singleton]; rfl
  · rw [if_neg he]
    have hem : posSet (p ^ e) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨_, hN⟩ := mem_posSet_iff.mp hz
      obtain ⟨k, _, hk, _, _⟩ :=
        strip_inert_pow hp hmod e 1 z (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.one_lt)
          (by simpa using hN)
      exact he ⟨k, by omega⟩
    rw [hem, card_empty]; rfl

private lemma posSet_split_pow {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1 ∨ p % 8 = 3) (e : ℕ) :
    ((posSet (p ^ e)).card : ℤ) = e + 1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨π, hπ⟩ := exists_split_prime hp hmod
  let f : ℕ → A := fun a => canon (π ^ a * star π ^ (e - a))
  have heq : posSet (p ^ e) = (range (e + 1)).image f := by
    ext z
    rw [mem_posSet_iff, mem_image]
    constructor
    · rintro ⟨hz, hN⟩
      obtain ⟨a, b, w, hab, hw, hNw⟩ := strip_split_pow hp hπ e 1 z (by simpa using hN)
      have hba : b = e - a := by omega
      subst hba
      refine ⟨a, mem_range.mpr (by omega), ?_⟩
      dsimp [f]
      rcases isUnit_A_iff.mp ((N_eq_one_iff w).mp hNw) with rfl | rfl
      · rw [mul_one] at hw
        rw [← hw, canon_eq_of_Pos hz]
      · rw [mul_neg_one] at hw
        rw [← neg_neg (π ^ a * star π ^ (e - a)), canon_neg, ← hw, canon_eq_of_Pos hz]
    · rintro ⟨a, ha, rfl⟩
      have hae : a ≤ e := Nat.lt_succ_iff.mp (mem_range.mp ha)
      have hNf : N (f a) = p ^ e := by
        dsimp [f]
        rw [N_canon, N_mul, N_pow, N_pow, hπ, N_star, hπ, ← pow_add]
        congr 1; omega
      have hne : π ^ a * star π ^ (e - a) ≠ 0 := by
        intro h0
        have hN0 : N (π ^ a * star π ^ (e - a)) = 0 := by rw [h0, N_zero]
        rw [← N_canon] at hN0
        change N (f a) = 0 at hN0
        rw [hNf] at hN0
        exact pow_ne_zero e hp.ne_zero hN0
      exact ⟨Pos_canon hne, hNf⟩
  rw [heq, card_image_of_injOn ?_, card_range]
  · push_cast; rfl
  · intro a ha c hc hac
    exact split_canon_inj hp hp2 hπ e
      (Nat.lt_succ_iff.mp (mem_range.mp ha)) (Nat.lt_succ_iff.mp (mem_range.mp hc)) hac

private lemma sum_neg_one_pow_range (e : ℕ) :
    (∑ i ∈ range (e + 1), (-1 : ℤ) ^ i) = if Even e then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have hk' : ¬ Even (k + 1) := by
        rintro ⟨m, hm⟩
        rcases hk with ⟨n, hn⟩
        omega
      rw [if_pos hk, if_neg hk', pow_succ, hk.neg_one_pow]
      ring
    · have hk' : Even (k + 1) := by
        rcases hk with ⟨n, hn⟩
        exact ⟨n + 1, by omega⟩
      rw [if_neg (Nat.not_even_iff_odd.mpr hk), if_pos hk', pow_succ, hk.neg_one_pow]
      ring

private lemma posSet_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((posSet (p ^ e)).card : ℤ) = ∑ d ∈ (p ^ e).divisors, ZMod.χ₈' d := by
  rw [Nat.divisors_prime_pow hp e, sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, map_pow]
  have h8 : ZMod.χ₈' (p : ZMod 8) =
      if p % 2 = 0 then 0 else if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1 :=
    ZMod.χ₈'_nat_eq_if_mod_eight p
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [posSet_two_pow e]
    have h2 : ZMod.χ₈' ((2 : ℕ) : ZMod 8) = 0 := by decide
    simp only [h2]
    induction e with
    | zero => simp
    | succ k ih => rw [sum_range_succ', ih]; simp
  · have hmod_cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod_cases with h1 | h3 | h5 | h7
    · have hc : ZMod.χ₈' (p : ZMod 8) = 1 := by
        rw [h8, if_neg (by omega), if_pos (Or.inl h1)]
      rw [posSet_split_pow hp (Or.inl h1) e]
      simp [hc]
    · have hc : ZMod.χ₈' (p : ZMod 8) = 1 := by
        rw [h8, if_neg (by omega), if_pos (Or.inr h3)]
      rw [posSet_split_pow hp (Or.inr h3) e]
      simp [hc]
    · have hc : ZMod.χ₈' (p : ZMod 8) = -1 := by
        rw [h8, if_neg (by omega), if_neg (by omega)]
      rw [posSet_inert_pow hp (Or.inl h5) e]
      simp only [hc]
      exact (sum_neg_one_pow_range e).symm
    · have hc : ZMod.χ₈' (p : ZMod 8) = -1 := by
        rw [h8, if_neg (by omega), if_neg (by omega)]
      rw [posSet_inert_pow hp (Or.inr h7) e]
      simp only [hc]
      exact (sum_neg_one_pow_range e).symm

private lemma posSet_prime_pow_mul_card {p : ℕ} (hp : p.Prime) {e m : ℕ}
    (hm : 0 < m) (hndvd : ¬ p ∣ m) :
    (posSet (p ^ e * m)).card = (posSet (p ^ e)).card * (posSet m).card := by
  have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hndvd)
  rw [← card_product]
  refine (card_bij (fun uv _ => canon (uv.1 * uv.2)) ?_ ?_ ?_).symm
  · intro uv huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨hu_pos, hu_N⟩ := mem_posSet_iff.mp hu
    obtain ⟨hv_pos, hv_N⟩ := mem_posSet_iff.mp hv
    have hne : uv.1 * uv.2 ≠ 0 :=
      mul_ne_zero (ne_zero_of_Pos hu_pos) (ne_zero_of_Pos hv_pos)
    exact mem_posSet_iff.mpr ⟨Pos_canon hne, by rw [N_canon, N_mul, hu_N, hv_N]⟩
  · intro uv₁ huv₁ uv₂ huv₂ heq
    obtain ⟨hu₁, hv₁⟩ := mem_product.mp huv₁
    obtain ⟨hu₂, hv₂⟩ := mem_product.mp huv₂
    obtain ⟨ha, hb⟩ := coprime_mul_inj hcop hu₁ hu₂ hv₁ hv₂ heq
    exact Prod.ext ha hb
  · intro w hw
    obtain ⟨hw_pos, hw_N⟩ := mem_posSet_iff.mp hw
    have hfact : ∃ u₀ v₀ : A, w = u₀ * v₀ ∧ N u₀ = p ^ e ∧ N v₀ = m := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · obtain ⟨v₀, hv₀, hNv₀⟩ := strip_two_pow e m w hw_N
        have hN2 : N (⟨0, 1⟩ : A) = 2 := by simp [N, Zsqrtd.norm_def]
        exact ⟨⟨0, 1⟩ ^ e, v₀, hv₀, by rw [N_pow, hN2], hNv₀⟩
      · have hmod_cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hmod_cases with h1 | h3 | h5 | h7
        · obtain ⟨π, hπ⟩ := exists_split_prime hp (Or.inl h1)
          obtain ⟨a, b, v₀, hab, hv₀, hNv₀⟩ := strip_split_pow hp hπ e m w hw_N
          exact ⟨π ^ a * star π ^ b, v₀, hv₀, by
            rw [N_mul, N_pow, N_pow, hπ, N_star, hπ, ← pow_add, hab], hNv₀⟩
        · obtain ⟨π, hπ⟩ := exists_split_prime hp (Or.inr h3)
          obtain ⟨a, b, v₀, hab, hv₀, hNv₀⟩ := strip_split_pow hp hπ e m w hw_N
          exact ⟨π ^ a * star π ^ b, v₀, hv₀, by
            rw [N_mul, N_pow, N_pow, hπ, N_star, hπ, ← pow_add, hab], hNv₀⟩
        · obtain ⟨k, v₀, hk, hv₀, hNv₀⟩ := strip_inert_pow hp (Or.inl h5) e m w hndvd hw_N
          exact ⟨(p : A) ^ k, v₀, hv₀, by
            rw [N_pow, N_natCast, ← sq, ← pow_mul, ← hk], hNv₀⟩
        · obtain ⟨k, v₀, hk, hv₀, hNv₀⟩ := strip_inert_pow hp (Or.inr h7) e m w hndvd hw_N
          exact ⟨(p : A) ^ k, v₀, hv₀, by
            rw [N_pow, N_natCast, ← sq, ← pow_mul, ← hk], hNv₀⟩
    obtain ⟨u₀, v₀, hw_eq, hNu, hNv⟩ := hfact
    have hu_ne : u₀ ≠ 0 := by
      intro h0
      have hNu0 : N u₀ = 0 := by rw [h0, N_zero]
      rw [hNu] at hNu0
      exact pow_ne_zero e hp.ne_zero hNu0
    have hv_ne : v₀ ≠ 0 := by
      intro h0
      have hNv0 : N v₀ = 0 := by rw [h0, N_zero]
      rw [hNv] at hNv0
      omega
    refine ⟨(canon u₀, canon v₀),
      mem_product.mpr ⟨mem_posSet_iff.mpr ⟨Pos_canon hu_ne, by rw [N_canon, hNu]⟩,
        mem_posSet_iff.mpr ⟨Pos_canon hv_ne, by rw [N_canon, hNv]⟩⟩, ?_⟩
    dsimp only
    rw [← canon_eq_of_Pos hw_pos, canon_eq_iff]
    rcases canon_eq_self_or_neg u₀ with hu | hu <;>
      rcases canon_eq_self_or_neg v₀ with hv | hv <;> rw [hu, hv, hw_eq]
    · left; rfl
    · right; ring
    · right; ring
    · left; ring

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, ZMod.χ₈' d =
      (∑ d₁ ∈ a.divisors, ZMod.χ₈' d₁) * (∑ d₂ ∈ b.divisors, ZMod.χ₈' d₂) := by
  have hprod : (∑ d₁ ∈ a.divisors, ZMod.χ₈' d₁) * (∑ d₂ ∈ b.divisors, ZMod.χ₈' d₂) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, ZMod.χ₈' (p.1 : ZMod 8) * ZMod.χ₈' (p.2 : ZMod 8) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hprod]
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    rw [Nat.mem_divisors] at hp1 hp2 ⊢
    exact ⟨mul_dvd_mul hp1.1 hp2.1, (mul_pos ha hb).ne'⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hp11, hp12⟩ := mem_product.mp hp₁
    obtain ⟨hp21, hp22⟩ := mem_product.mp hp₂
    have h11 : p₁.1 ∣ a := (Nat.mem_divisors.mp hp11).1
    have h12 : p₁.2 ∣ b := (Nat.mem_divisors.mp hp12).1
    have h21 : p₂.1 ∣ a := (Nat.mem_divisors.mp hp21).1
    have h22 : p₂.2 ∣ b := (Nat.mem_divisors.mp hp22).1
    have hc12 : Nat.Coprime p₁.1 p₂.2 := hcop.coprime_dvd_left h11 |>.coprime_dvd_right h22
    have hc21 : Nat.Coprime p₂.1 p₁.2 := hcop.coprime_dvd_left h21 |>.coprime_dvd_right h12
    have hd1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
    have hd2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors hp11
    have hsnd : p₁.2 = p₂.2 := by
      rw [hfst] at heq
      have hp2_pos : 0 < p₂.1 := hfst ▸ hp1_pos
      exact mul_left_cancel₀ hp2_pos.ne' heq
    exact Prod.ext hfst hsnd
  · intro d hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    let d₁ := d.gcd a
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (fun h0 => ha.ne' (eq_zero_of_zero_dvd (h0 ▸ hd₁_dvd_a)))
    have hd₁_cop : Nat.Coprime (d / d₁) (a / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
    have hd₂_dvd_b : d / d₁ ∣ b := by
      have hmul : d₁ * (d / d₁) ∣ d₁ * ((a / d₁) * b) := by
        rw [Nat.mul_div_cancel' hd₁_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hd₁_dvd_a]
        exact hd_dvd
      have hmul' : (d / d₁) ∣ (a / d₁) * b := Nat.dvd_of_mul_dvd_mul_left hd₁_pos hmul
      exact hd₁_cop.dvd_of_dvd_mul_left hmul'
    refine ⟨(d₁, d / d₁), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb.ne'⟩⟩, Nat.mul_div_cancel' hd₁_dvd_d⟩
  · intro p _
    simp [Nat.cast_mul, map_mul]

private lemma split_prime_factor {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → p ∣ m → ∃ e k : ℕ, 1 ≤ e ∧ 0 < k ∧ ¬ p ∣ k ∧ p ^ e * k = m := by
  intro m hm hdvd
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨m', hm'⟩ := hdvd
    have hm'_pos : 0 < m' := by
      by_contra! h0
      have : m' = 0 := by omega
      rw [this, mul_zero] at hm'
      omega
    have hm'_lt : m' < m := by
      calc m' = 1 * m' := (one_mul m').symm
        _ < p * m' := mul_lt_mul_of_pos_right hp.one_lt hm'_pos
        _ = m := hm'.symm
    by_cases hpm' : p ∣ m'
    · obtain ⟨e, k, he, hk, hndvd, hmul⟩ := ih m' hm'_lt hm'_pos hpm'
      refine ⟨e + 1, k, by omega, hk, hndvd, ?_⟩
      rw [pow_succ', mul_assoc, hmul, ← hm']
    · exact ⟨1, m', le_rfl, hm'_pos, hpm', by rw [pow_one, ← hm']⟩

private lemma posSet_card_eq_sum : ∀ (r : ℕ), 0 < r →
    ((posSet r).card : ℤ) = ∑ d ∈ r.divisors, ZMod.χ₈' d := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hm1
    · simp [posSet_one]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1.ne'
      obtain ⟨e, k, he, hk_pos, hndvd, hqk⟩ :=
        split_prime_factor hp m (by omega) (Nat.minFac_dvd m)
      have hq_gt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
      have hkm : k < m := by
        calc k = 1 * k := (one_mul k).symm
          _ < p ^ e * k := mul_lt_mul_of_pos_right hq_gt hk_pos
          _ = m := hqk
      have hcop : Nat.Coprime (p ^ e) k := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hndvd)
      have hmul_card : (posSet m).card = (posSet (p ^ e)).card * (posSet k).card := by
        rw [← hqk]
        exact posSet_prime_pow_mul_card hp hk_pos hndvd
      have hk_eq : ((posSet k).card : ℤ) = ∑ d ∈ k.divisors, ZMod.χ₈' d := ih k hkm hk_pos
      have hq_eq : ((posSet (p ^ e)).card : ℤ) = ∑ d ∈ (p ^ e).divisors, ZMod.χ₈' d :=
        posSet_prime_pow_eq_sum hp e
      rw [hmul_card, Nat.cast_mul, hq_eq, hk_eq,
        ← sum_divisors_mul_of_coprime (pow_pos hp.pos e) hk_pos hcop, hqk]

theorem OMA.solution : OMA.R_oeis_a263998_R1_H2_R1_H1_R1.H1 := by
  intro r hr
  change ((solSet r).card : ℤ) = 2 * ∑ d ∈ r.divisors, ZMod.χ₈' d
  rw [card_solSet_eq_two_mul_posSet hr, posSet_card_eq_sum r hr]

end ClassicalDec

end
