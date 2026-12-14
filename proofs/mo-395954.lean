import OMAStatements.S_mo_395954
import Mathlib

-- Problem: mo-395954
-- Upstream: https://mathoverflow.net/questions/395954
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_395954

open OMA.S_mo_395954

lemma amgm_min (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) :
    27 * x * y * z ≤ (x + y + z)^3 ∧
      (27 * x * y * z = (x + y + z)^3 → x = y ∧ y = z) := by
  have hs : 0 ≤ y + z - 2*x := by linarith
  have h₁ := mul_nonneg hx (add_nonneg (add_nonneg (sq_nonneg (y-x))
    (sq_nonneg (z-x))) (sq_nonneg (y-z)))
  have h₂ := pow_nonneg hs 3
  constructor
  · nlinarith only [h₁, h₂]
  · intro he
    have hzero : (y+z-2*x)^3 = 0 := by nlinarith only [he, h₁, h₂]
    have hbase : y + z - 2*x = 0 := by
      by_contra hn
      exact (pow_ne_zero 3 hn) hzero
    constructor <;> linarith

lemma amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z)^3 ∧
      (27 * x * y * z = (x + y + z)^3 ↔ x = y ∧ y = z) := by
  have h : 27 * x * y * z ≤ (x + y + z)^3 ∧
      (27 * x * y * z = (x + y + z)^3 → x = y ∧ y = z) := by
    rcases le_total x y with hxy | hyx
    · rcases le_total x z with hxz | hzx
      · exact amgm_min x y z hx hxy hxz
      · obtain ⟨hb, he⟩ := amgm_min z x y hz hzx (hzx.trans hxy)
        refine ⟨by nlinarith only [hb], fun heq => ?_⟩
        have hh := he (by nlinarith only [heq])
        exact ⟨hh.2, hh.2.symm.trans hh.1.symm⟩
    · rcases le_total y z with hyz | hzy
      · obtain ⟨hb, he⟩ := amgm_min y x z hy hyx hyz
        refine ⟨by nlinarith only [hb], fun heq => ?_⟩
        have hh := he (by nlinarith only [heq])
        exact ⟨hh.1.symm, hh.1.trans hh.2⟩
      · obtain ⟨hb, he⟩ := amgm_min z x y hz (hzy.trans hyx) hzy
        refine ⟨by nlinarith only [hb], fun heq => ?_⟩
        have hh := he (by nlinarith only [heq])
        exact ⟨hh.2, hh.2.symm.trans hh.1.symm⟩
  refine ⟨h.1, h.2, ?_⟩
  rintro ⟨rfl, rfl⟩
  ring

lemma box_bound (a b c A : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A) (hS : boxSurface a b c ≤ A) :
    (boxVolume a b c)^2 ≤ (A/6)^3 ∧
      ((boxVolume a b c)^2 = (A/6)^3 ↔
        a = Real.sqrt (A/6) ∧ b = Real.sqrt (A/6) ∧ c = Real.sqrt (A/6)) := by
  obtain ⟨h₁, heq⟩ := amgm3 (a*b) (b*c) (c*a)
    (by positivity) (by positivity) (by positivity)
  let t := (a*b+b*c+c*a)/3
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htA : t ≤ A/6 := by
    unfold boxSurface at hS
    dsimp [t]
    linarith
  have hp₁ : (boxVolume a b c)^2 ≤ t^3 := by
    unfold boxVolume
    dsimp [t]
    nlinarith only [h₁]
  have hp₂ : t^3 ≤ (A/6)^3 := pow_le_pow_left₀ ht htA 3
  refine ⟨hp₁.trans hp₂, ?_⟩
  constructor
  · intro h
    have he₁ : (boxVolume a b c)^2 = t^3 := le_antisymm hp₁ (h ▸ hp₂)
    have he₂ : t^3 = (A/6)^3 := le_antisymm hp₂ (h ▸ hp₁)
    have hte : t = A/6 := by
      apply le_antisymm htA
      exact (pow_le_pow_iff_left₀ (by positivity : 0 ≤ A/6) ht (by decide : (3:ℕ) ≠ 0)).mp he₂.ge
    have hh := heq.mp (by unfold boxVolume at he₁; dsimp [t] at he₁; nlinarith only [he₁])
    have hab : a = b := mul_right_cancel₀ hc.ne' (by nlinarith only [hh.2])
    have hac : a = c := mul_left_cancel₀ hb.ne' (by nlinarith only [hh.1])
    have hbc : b = c := hab.symm.trans hac
    have hasq : a^2 = A/6 := by
      dsimp [t] at hte
      rw [← hbc, ← hab] at hte
      nlinarith only [hte]
    have hae : a = Real.sqrt (A/6) := by rw [← hasq, Real.sqrt_sq ha.le]
    exact ⟨hae, hab.symm.trans hae, hac.symm.trans hae⟩
  · rintro ⟨hae, hbe, hce⟩
    unfold boxVolume
    rw [hae, hbe, hce]
    calc
      (Real.sqrt (A/6) * Real.sqrt (A/6) * Real.sqrt (A/6))^2 =
          (Real.sqrt (A/6)^2)^3 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ A/6)]

lemma net_inside (x y : ℝ) (h : inCubeNet x y) : inTiltedSquare x y := by
  unfold inCubeNet at h
  unfold inTiltedSquare
  rcases h with h | (h | h) | (h | h) <;> rcases h with ⟨h₁, h₂⟩
  · linarith
  all_goals rcases h₂ with ⟨h₂, h₃⟩; linarith

lemma net_right (u v : ℝ) (hu : |u| ≤ 1/2) (hv : |v| ≤ |u|) (hp : 0 ≤ u) :
    inCubeNet (2-u) v := by
  rw [abs_of_nonneg hp] at hu hv
  have h : 0 ≤ 2-u := by linarith
  unfold inCubeNet
  right; right; left
  rw [abs_of_nonneg h]
  constructor
  · linarith
  constructor <;> linarith

lemma net_left (u v : ℝ) (hu : |u| ≤ 1/2) (hv : |v| ≤ |u|) (hp : u ≤ 0) :
    inCubeNet (-2-u) v := by
  rw [abs_of_nonpos hp] at hu hv
  have h : -2-u ≤ 0 := by linarith
  unfold inCubeNet
  right; right; left
  rw [abs_of_nonpos h]
  constructor
  · linarith
  constructor <;> linarith

lemma net_swap (x y : ℝ) : inCubeNet x y → inCubeNet y x := by
  unfold inCubeNet
  tauto

lemma top_covered (u v : ℝ) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) :
    inCubeNet (2-u) v ∨ inCubeNet (-2-u) v ∨
      inCubeNet u (2-v) ∨ inCubeNet u (-2-v) := by
  rcases le_total |v| |u| with h | h
  · rcases le_total 0 u with hp | hp
    · exact Or.inl (net_right u v hu h hp)
    · exact Or.inr (Or.inl (net_left u v hu h hp))
  · rcases le_total 0 v with hp | hp
    · exact Or.inr (Or.inr (Or.inl (net_swap _ _ (net_right v u hv h hp))))
    · exact Or.inr (Or.inr (Or.inr (net_swap _ _ (net_left v u hv h hp))))

lemma strip_exists (a b c ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < ε) :
    ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      c ≤ (N : ℝ)*w ∧ a ≤ (M : ℝ)*w ∧
      stripWrapArea a b w N M < boxSurface a b c + ε := by
  let K : ℝ := 4*(a+b)+2
  have hK : 0 < K := by dsimp [K]; positivity
  let w : ℝ := min 1 (ε/K) / 2
  have hm : 0 < min 1 (ε/K) := lt_min (by norm_num) (div_pos he hK)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := by
    have hh := min_le_left (1:ℝ) (ε/K)
    dsimp [w]
    linarith
  have hw₂ : w*K < ε := by
    apply (lt_div_iff₀ hK).mp
    have hh := min_le_right (1:ℝ) (ε/K)
    dsimp [w]
    linarith
  let N := ⌈c/w⌉₊
  let M := ⌈a/w⌉₊
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (div_pos hc hw)
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (div_pos ha hw)
  have hNc : c ≤ (N:ℝ)*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hMa : a ≤ (M:ℝ)*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hNup : (N:ℝ)*w < c+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hc.le hw.le)) hw
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
    exact h
  have hMup : (M:ℝ)*w < a+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ha.le hw.le)) hw
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
    exact h
  refine ⟨w, N, M, hw, hN, hM, hNc, hMa, ?_⟩
  have h₁ := mul_lt_mul_of_pos_left hNup (show 0 < 2*(a+b) by positivity)
  have h₂ := mul_lt_mul_of_pos_right hMup (show 0 < 2*(b+w) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hw₁ hw.le
  dsimp [K] at hw₂
  unfold stripWrapArea boxSurface
  nlinarith only [h₁, h₂, h₃, hw₂]

lemma cube_exists (A ε : ℝ) (hA : 0 < A) (he : 0 < ε) :
    ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      s ≤ (N : ℝ)*w ∧ s ≤ (M : ℝ)*w ∧
      stripWrapArea s s w N M ≤ A ∧
      (A/6)*Real.sqrt (A/6)-ε < boxVolume s s s := by
  let T := Real.sqrt (A/6)
  have ht : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hT : T^2 = A/6 := Real.sq_sqrt (by positivity)
  let d := min (T/2) (ε/(6*T^2))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : d ≤ T/2 := min_le_left _ _
  have hd₂ : d * (6*T^2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let s := T-d
  have hs : 0 < s := by dsimp [s]; linarith
  have hst : s < T := by dsimp [s]; linarith
  have hs₂ : s^2 < T^2 := pow_lt_pow_left₀ hst hs.le (by decide)
  have hS : boxSurface s s s < A := by unfold boxSurface; nlinarith only [hT, hs₂]
  obtain ⟨w,N,M,hw,hN,hM,hNs,hMs,hWrap⟩ :=
    strip_exists s s s (A-boxSurface s s s) hs hs hs (sub_pos.mpr hS)
  refine ⟨s,w,N,M,hs,hw,hN,hM,hNs,hMs,by linarith,?_⟩
  have hst₁ := mul_le_mul_of_nonneg_right hst.le ht.le
  have hdiff := mul_nonneg hd.le
    (show 0 ≤ 3*T^2-(T^2+T*s+s^2) by nlinarith only [hs₂, hst₁])
  have hds : d = T-s := by dsimp [s]; ring
  rw [hds] at hdiff hd₂
  have hvol : T^3-ε < s^3 := by nlinarith only [hdiff, hd₂, he]
  unfold boxVolume
  change (A/6)*T-ε < s*s*s
  rw [← hT]
  nlinarith only [hvol]

lemma triangle_data (a b c : ℝ) (h : IsTriangle a b c) :
    0 < semiperimeter a b c ∧
    0 < semiperimeter a b c-a ∧
    0 < semiperimeter a b c-b ∧
    0 < semiperimeter a b c-c ∧
    0 < heronArea a b c ∧
    (heronArea a b c)^2 =
      semiperimeter a b c * (semiperimeter a b c-a) *
        (semiperimeter a b c-b) * (semiperimeter a b c-c) := by
  rcases h with ⟨ha,hb,hc,hab,hbc,hca⟩
  have hs : 0 < semiperimeter a b c := by unfold semiperimeter; linarith
  have hx : 0 < semiperimeter a b c-a := by unfold semiperimeter; linarith
  have hy : 0 < semiperimeter a b c-b := by unfold semiperimeter; linarith
  have hz : 0 < semiperimeter a b c-c := by unfold semiperimeter; linarith
  have hp : 0 < semiperimeter a b c * (semiperimeter a b c-a) *
      (semiperimeter a b c-b) * (semiperimeter a b c-c) := by positivity
  refine ⟨hs,hx,hy,hz,?_,?_⟩
  · exact Real.sqrt_pos.mpr hp
  · exact Real.sq_sqrt hp.le

lemma minimax (a b c da db dc : ℝ) (ht : IsTriangle a b c)
    (h : a*da+b*db+c*dc = 2*heronArea a b c) :
    min da (min db dc) ≤ inradius a b c ∧
      (min da (min db dc) = inradius a b c ↔
        da = inradius a b c ∧ db = inradius a b c ∧ dc = inradius a b c) := by
  obtain ⟨hs,_,_,_,_,_⟩ := triangle_data a b c ht
  rcases ht with ⟨ha,hb,hc,_,_,_⟩
  let r := inradius a b c
  let m := min da (min db dc)
  have hr : r * semiperimeter a b c = heronArea a b c := div_mul_cancel₀ _ hs.ne'
  have hrs : r * (a+b+c) = 2*heronArea a b c := by
    unfold semiperimeter at hr
    linarith
  have hma : m ≤ da := min_le_left _ _
  have hmb : m ≤ db := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m ≤ dc := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := mul_nonneg ha.le (sub_nonneg.mpr hma)
  have h₂ := mul_nonneg hb.le (sub_nonneg.mpr hmb)
  have h₃ := mul_nonneg hc.le (sub_nonneg.mpr hmc)
  change m ≤ r ∧ (m = r ↔ da = r ∧ db = r ∧ dc = r)
  constructor
  · by_contra hn
    have hmr := mul_pos (show 0 < a+b+c by positivity) (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [h,h₁,h₂,h₃,hrs,hmr]
  · constructor
    · intro heq
      have hsum : a*(da-m)+b*(db-m)+c*(dc-m) = 0 := by
        rw [heq]
        nlinarith only [h,hrs]
      have ha' : a*(da-m) = 0 := by nlinarith only [hsum,h₁,h₂,h₃]
      have hb' : b*(db-m) = 0 := by nlinarith only [hsum,h₁,h₂,h₃]
      have hc' : c*(dc-m) = 0 := by nlinarith only [hsum,h₁,h₂,h₃]
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ha').resolve_left ha.ne')).trans heq,
        (sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_left hb.ne')).trans heq,
        (sub_eq_zero.mp ((mul_eq_zero.mp hc').resolve_left hc.ne')).trans heq⟩
    · rintro ⟨hda,hdb,hdc⟩
      dsimp [m]
      rw [hda,hdb,hdc,min_self,min_self]

lemma area_gap (a b c : ℝ) (ht : IsTriangle a b c) :
    3*Real.sqrt 3*(inradius a b c)^2 ≤ heronArea a b c ∧
    (3*Real.sqrt 3*(inradius a b c)^2 = heronArea a b c ↔ a = b ∧ b = c) := by
  obtain ⟨hs,hx,hy,hz,hD,hD₂⟩ := triangle_data a b c ht
  let s := semiperimeter a b c
  let D := heronArea a b c
  let k := 3*Real.sqrt 3
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₂ : k^2 = 27 := by
    dsimp [k]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hsum : (s-a)+(s-b)+(s-c) = s := by dsimp [s,semiperimeter]; ring
  obtain ⟨hgm,heq⟩ := amgm3 (s-a) (s-b) (s-c) hx.le hy.le hz.le
  rw [hsum] at hgm heq
  change D^2 = s*(s-a)*(s-b)*(s-c) at hD₂
  have hmul : (k*D)^2 = s*(27*(s-a)*(s-b)*(s-c)) := by
    rw [mul_pow,hk₂,hD₂]
    ring
  have hle : (k*D)^2 ≤ (s^2)^2 := by
    rw [hmul]
    calc
      _ ≤ s*s^3 := mul_le_mul_of_nonneg_left hgm hs.le
      _ = _ := by ring
  have hle' : k*D ≤ s^2 :=
    (pow_le_pow_iff_left₀ (mul_nonneg hk.le hD.le) (sq_nonneg s) (by decide : (2:ℕ) ≠ 0)).mp hle
  have hf : 0 < D/s^2 := div_pos hD (by positivity)
  have hleft : k*(inradius a b c)^2 = (k*D)*(D/s^2) := by
    change k*(D/s)^2 = _
    rw [div_pow]
    ring
  have hright : D = s^2*(D/s^2) := by
    symm
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (show s ≠ 0 from hs.ne'))]
  change k*(inradius a b c)^2 ≤ D ∧ (k*(inradius a b c)^2 = D ↔ _)
  refine ⟨?_,?_⟩
  · calc
      k*(inradius a b c)^2 = (k*D)*(D/s^2) := hleft
      _ ≤ s^2*(D/s^2) := mul_le_mul_of_nonneg_right hle' hf.le
      _ = D := hright.symm
  · constructor
    · intro he
      have h := mul_right_cancel₀ hf.ne' (hleft.symm.trans (he.trans hright))
      have hh : s*(27*(s-a)*(s-b)*(s-c)) = s*s^3 := by
        rw [← hmul,h]; ring
      have he' := heq.mp (mul_left_cancel₀ (show s ≠ 0 from hs.ne') hh)
      constructor <;> linarith [he'.1,he'.2]
    · rintro ⟨hab,hbc⟩
      have hg := heq.mpr ⟨by linarith, by linarith⟩
      have hh : (k*D)^2 = (s^2)^2 := by rw [hmul,hg]; ring
      have hh' : k*D = s^2 := le_antisymm hle'
        ((pow_le_pow_iff_left₀ (sq_nonneg s) (mul_nonneg hk.le hD.le)
          (by decide : (2:ℕ) ≠ 0)).mp hh.ge)
      calc
        k*(inradius a b c)^2 = (k*D)*(D/s^2) := hleft
        _ = s^2*(D/s^2) := by rw [hh']
        _ = D := hright.symm

lemma skinny (M : ℝ) (hM : 0 < M) :
    ∃ a b c : ℝ, IsTriangle a b c ∧ M*(inradius a b c)^2 < heronArea a b c := by
  let t := 1/(M^2+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have htM : M^2*t < 1 := by
    dsimp [t]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity : 0 < M^2+1)).mpr
    linarith
  let a := 1+t
  let b := 1+t
  let c : ℝ := 2
  have htri : IsTriangle a b c := by
    unfold IsTriangle
    dsimp [a,b,c]
    exact ⟨by linarith,by linarith,by norm_num,by linarith,by linarith,by linarith⟩
  refine ⟨a,b,c,htri,?_⟩
  obtain ⟨hs,_,_,_,hD,hD₂⟩ := triangle_data a b c htri
  let s := semiperimeter a b c
  let D := heronArea a b c
  have hst : s = 2+t := by dsimp [s,semiperimeter,a,b,c]; ring
  have hsa : s-a = 1 := by dsimp [a]; linarith
  have hsc : s-c = t := by dsimp [c]; linarith
  change D^2 = s*(s-a)*(s-b)*(s-c) at hD₂
  rw [hsa,hsc,mul_one,mul_one] at hD₂
  have hss : 1 < s^3 := by
    have hh : (1:ℝ)^3 < s^3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    simpa only [one_pow] using hh
  have hcmp : (M*D)^2 < (s^2)^2 := by
    rw [mul_pow,hD₂]
    calc
      M^2*(s*t) = s*(M^2*t) := by ring
      _ < s*s^3 := mul_lt_mul_of_pos_left (htM.trans hss) hs
      _ = _ := by ring
  have hcmp' : M*D < s^2 :=
    (pow_lt_pow_iff_left₀ (mul_nonneg hM.le hD.le) (sq_nonneg s) (by decide : (2:ℕ) ≠ 0)).mp hcmp
  have hf : 0 < D/s^2 := div_pos hD (by positivity)
  have hleft : M*(inradius a b c)^2 = (M*D)*(D/s^2) := by
    change M*(D/s)^2 = _
    rw [div_pow]
    ring
  have hright : D = s^2*(D/s^2) := by
    symm
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 (show s ≠ 0 from hs.ne'))]
  change M*(inradius a b c)^2 < D
  calc
    M*(inradius a b c)^2 = (M*D)*(D/s^2) := hleft
    _ < s^2*(D/s^2) := mul_lt_mul_of_pos_right hcmp' hf
    _ = D := hright.symm

end OMA.Aux_mo_395954

theorem OMA.solution : type_of% @OMA.S_mo_395954.main := by
  open OMA.Aux_mo_395954 OMA.S_mo_395954 in
  refine ⟨box_bound, ⟨?_,net_inside,top_covered⟩, ⟨strip_exists,cube_exists⟩, ?_, ⟨area_gap,skinny⟩⟩
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · intro a b c da db dc ht _ _ _ h
    exact minimax a b c da db dc ht h
