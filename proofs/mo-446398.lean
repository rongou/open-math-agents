import OMAStatements.S_mo_446398
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_446398

theorem x191_ext {x y : V} (h1 : x.t = y.t) (h2 : x.a = y.a) (h3 : x.b = y.b) (h4 : x.c = y.c)
    (h5 : x.d = y.d) (h6 : x.e = y.e) (h7 : x.f = y.f) : x = y := by
  cases x; cases y; simp_all

theorem x191_part1 : exceptionalExample := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro s t x y; apply x191_ext <;> simp [D, lin] <;> ring
  · intro x y; simp [D, scalarPart]; ring
  · intro x y; apply x191_ext <;> simp [D, lin, crossPart] <;> ring
  · intro x; apply x191_ext <;> simp [D, zeroV]
  · refine ⟨⟨0,0,0,0,1,0,0⟩, ?_⟩
    intro h
    have := congrArg V.a h
    simp [D, zeroV] at this
  · intro p q r s u w
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro s' t x y; apply x191_ext <;> simp [central, lin] <;> ring
    · intro x y; simp [central, scalarPart]; ring
    · intro x y; apply x191_ext <;> simp [central, lin, crossPart] <;> ring
    · intro x; apply x191_ext <;> simp [central, D] <;> ring
  · intro p q r s u w h
    have hb := h ⟨0,0,1,0,0,0,0⟩
    have hc := h ⟨0,0,0,1,0,0,0⟩
    simp only [central, zeroV, V.mk.injEq] at hb hc
    simp at hb hc
    refine ⟨hb.1, hc.1, hb.2.1, hc.2.1, hb.2.2.1, hc.2.2.2⟩


theorem x191_lin_lin (s t α β γ δ : ℂ) (u v : V) :
    lin s t (lin α β u v) (lin γ δ u v) = lin (s*α + t*γ) (s*β + t*δ) u v := by
  apply x191_ext <;> simp [lin] <;> ring

theorem x191_plane_eq (u v x y : V) (α β γ δ : ℂ) (hx : x = lin α β u v) (hy : y = lin γ δ u v)
    (hdet : α*δ - β*γ ≠ 0) : plane x y = plane u v := by
  ext z
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨s*α + t*γ, s*β + t*δ, by rw [hx, hy, x191_lin_lin]⟩
  · rintro ⟨s, t, rfl⟩
    refine ⟨(s*δ - t*γ)/(α*δ - β*γ), (t*α - s*β)/(α*δ - β*γ), ?_⟩
    rw [hx, hy, x191_lin_lin]
    have e1 : (s*δ - t*γ)/(α*δ - β*γ)*α + (t*α - s*β)/(α*δ - β*γ)*γ = s := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
    have e2 : (s*δ - t*γ)/(α*δ - β*γ)*β + (t*α - s*β)/(α*δ - β*γ)*δ = t := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
    rw [e1, e2]

theorem x191_D_sm (s : ℂ) (x : V) : D (sm s x) = sm s (D x) := by
  apply x191_ext <;> simp [D, sm] <;> ring

theorem x191_D_lin (s t : ℂ) (x y : V) : D (lin s t x y) = lin s t (D x) (D y) := by
  apply x191_ext <;> simp [D, lin] <;> ring

theorem x191_sm_eq_zero {c : ℂ} {x : V} (h : sm c x = zeroV) (hx : x ≠ zeroV) : c = 0 := by
  by_contra hc
  apply hx
  have h1 := congrArg V.t h; have h2 := congrArg V.a h; have h3 := congrArg V.b h
  have h4 := congrArg V.c h; have h5 := congrArg V.d h; have h6 := congrArg V.e h
  have h7 := congrArg V.f h
  simp [sm, zeroV, hc] at h1 h2 h3 h4 h5 h6 h7
  apply x191_ext <;> simp [zeroV, *]

theorem x191_lin_frame {x y : V} (hf : frame x y) {α β : ℂ} (h : lin α β x y = zeroV) :
    β = 0 := by
  by_contra hb
  apply hf.2 (-α/β)
  have h1 := congrArg V.t h; have h2 := congrArg V.a h; have h3 := congrArg V.b h
  have h4 := congrArg V.c h; have h5 := congrArg V.d h; have h6 := congrArg V.e h
  have h7 := congrArg V.f h
  simp only [lin, zeroV] at h1 h2 h3 h4 h5 h6 h7
  apply x191_ext <;> simp only [sm]
  · field_simp; first | linear_combination h1 | linear_combination -h1
  · field_simp; first | linear_combination h2 | linear_combination -h2
  · field_simp; first | linear_combination h3 | linear_combination -h3
  · field_simp; first | linear_combination h4 | linear_combination -h4
  · field_simp; first | linear_combination h5 | linear_combination -h5
  · field_simp; first | linear_combination h6 | linear_combination -h6
  · field_simp; first | linear_combination h7 | linear_combination -h7

theorem x191_mem_line (x : V) : x ∈ line x := ⟨1, by apply x191_ext <;> simp [sm]⟩
theorem x191_mem_plane1 (x y : V) : x ∈ plane x y := ⟨1, 0, by apply x191_ext <;> simp [lin]⟩
theorem x191_mem_plane2 (x y : V) : y ∈ plane x y := ⟨0, 1, by apply x191_ext <;> simp [lin]⟩


theorem x191_D_zero : D zeroV = zeroV := by
  apply x191_ext <;> simp [D, zeroV]

theorem x191_nf {x y : V} (h : springer x y) : ∃ k : ℂ, x.t = 0 ∧ x.b = 0 ∧ x.c = 0 ∧
    x.d = 0 ∧ y.t = 0 ∧ y.d = 0 ∧ y.b = -(k*x.f) ∧ y.c = k*x.e ∧ k*x.a = 0 ∧
    x.e*y.f = x.f*y.e := by
  obtain ⟨-, -, hsy, ⟨-, -, a3, -, -, -, -, -⟩, hDx, k, hDy⟩ := h
  have d1 := congrArg V.t hDx; have d2 := congrArg V.a hDx; have d3 := congrArg V.e hDx
  have d4 := congrArg V.f hDx
  have k1 := congrArg V.t hDy; have k2 := congrArg V.a hDy; have k3 := congrArg V.e hDy
  have k4 := congrArg V.f hDy
  simp only [D, zeroV, sm] at d1 d2 d3 d4 k1 k2 k3 k4
  have xt : x.t = 0 := by linear_combination (-1/2 : ℂ) * d2
  have xb : x.b = 0 := by linear_combination -d4
  have yb : y.b = -(k*x.f) := by linear_combination -k4
  rw [xt] at k1 a3
  rw [mul_zero] at k1
  unfold sqZero at hsy
  rw [k1, yb, k3] at hsy
  have hT : 3 * y.t ^ 2 = 0 := by linear_combination hsy + k * a3 - y.t * k2
  have yt : y.t = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination hT / 3 : y.t ^ 2 = 0)
    exact this
  refine ⟨k, xt, xb, d3, d1, yt, k1, yb, k3, ?_, ?_⟩
  · linear_combination -k2 - 2 * yt
  · rw [yt] at a3; linear_combination -a3

theorem x191_springer_stable {x y : V} (h : springer x y) :
    stableFlag (line x) (plane x y) := by
  obtain ⟨k, xt, xb, xc, xd, yt, yd, yb, yc, hka, hef⟩ := x191_nf h
  have hf := h.1
  have hDx := h.2.2.2.2.1
  obtain ⟨k', hDy⟩ := h.2.2.2.2.2
  refine ⟨⟨x, y, hf, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro z ⟨s, t, rfl⟩ w ⟨s2, t2, rfl⟩
    simp only [annihilate, lin]
    rw [xt, xb, xc, xd, yt, yd, yb, yc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (k*t*t2) * hef
    · linear_combination (k*t*t2) * hef
    · linear_combination (-s*t2 + s2*t) * hef
    · ring
    · ring
    · ring
    · linear_combination (-x.e*(s*t2 - s2*t)) * hka
    · linear_combination (-x.f*(s*t2 - s2*t)) * hka
  · rintro z ⟨s, rfl⟩
    refine ⟨0, ?_⟩
    rw [x191_D_sm, hDx]
    apply x191_ext <;> simp [sm, zeroV]
  · rintro z ⟨s, t, rfl⟩
    refine ⟨t * k', 0, ?_⟩
    rw [x191_D_lin, hDx, hDy]
    apply x191_ext <;> simp [sm, lin, zeroV] <;> ring

theorem x191_stable_springer {L P : Set V} (h : stableFlag L P) :
    ∃ x y, springer x y ∧ L = line x ∧ P = plane x y := by
  obtain ⟨⟨x, y, hf, rfl, rfl⟩, hann, hL, hP⟩ := h
  refine ⟨x, y, ⟨hf, ?_, ?_, hann x (x191_mem_plane1 x y) y (x191_mem_plane2 x y), ?_⟩, rfl, rfl⟩
  · have := (hann x (x191_mem_plane1 x y) x (x191_mem_plane1 x y)).1
    unfold sqZero; linear_combination this
  · have := (hann y (x191_mem_plane2 x y) y (x191_mem_plane2 x y)).1
    unfold sqZero; linear_combination this
  obtain ⟨c, hc⟩ := hL x (x191_mem_line x)
  have h3 : D (D (D x)) = zeroV := x191_part1.2.1 x
  simp only [hc, x191_D_sm] at h3
  have hsm : sm (c^3) x = zeroV := by
    rw [← h3]; apply x191_ext <;> simp [sm] <;> ring
  have hc0 : c = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (x191_sm_eq_zero hsm hf.1)
  have hDx : D x = zeroV := by
    rw [hc, hc0]; apply x191_ext <;> simp [sm, zeroV]
  refine ⟨hDx, ?_⟩
  obtain ⟨s, t, hst⟩ := hP y (x191_mem_plane2 x y)
  have h3y : D (D (D y)) = zeroV := x191_part1.2.1 y
  simp only [hst, x191_D_lin, hDx, x191_D_zero] at h3y
  have hlin : lin (t*(t*s)) (t^3) x y = zeroV := by
    rw [← h3y]; apply x191_ext <;> simp [lin, zeroV] <;> ring
  have ht : t = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (x191_lin_frame hf hlin)
  refine ⟨s, ?_⟩
  rw [hst, ht]; apply x191_ext <;> simp [lin, sm]


noncomputable def x191_den (e f : ℂ) : ℂ := e * starRingEnd ℂ e + f * starRingEnd ℂ f
noncomputable def x191_ip (p q e f : ℂ) : ℂ :=
  (p * starRingEnd ℂ e + q * starRingEnd ℂ f) / x191_den e f

theorem x191_den_ne {e f : ℂ} (h : nz e f) : x191_den e f ≠ 0 := by
  unfold x191_den
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  intro h0
  have h0' : Complex.normSq e + Complex.normSq f = 0 := by exact_mod_cast h0
  have he := Complex.normSq_nonneg e
  have hf := Complex.normSq_nonneg f
  rcases h with h | h
  · have := Complex.normSq_pos.2 h; linarith
  · have := Complex.normSq_pos.2 h; linarith

theorem x191_ip_prop {p q e f : ℂ} (hn : nz e f) (h : p * f = q * e) :
    p = x191_ip p q e f * e ∧ q = x191_ip p q e f * f := by
  have hd := x191_den_ne hn
  unfold x191_ip
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff hd]; unfold x191_den
    linear_combination (starRingEnd ℂ f) * h
  · rw [div_mul_eq_mul_div, eq_div_iff hd]; unfold x191_den
    linear_combination (-(starRingEnd ℂ e)) * h

theorem x191_ip_self {k e f : ℂ} (hn : nz e f) : x191_ip (k * e) (k * f) e f = k := by
  have hd := x191_den_ne hn
  unfold x191_ip
  rw [div_eq_iff hd]; unfold x191_den; ring

theorem x191_coord1 {X Y : V} (h : springer X Y) (hn : nz X.e X.f) :
    atlas X.e X.f X.a 1 (Y.a - x191_ip Y.e Y.f X.e X.f * X.a) (x191_ip Y.c (-Y.b) X.e X.f) ∧
    flag X.e X.f X.a 1 (Y.a - x191_ip Y.e Y.f X.e X.f * X.a) (x191_ip Y.c (-Y.b) X.e X.f) =
      (line X, plane X Y) := by
  obtain ⟨k, xt, xb, xc, xd, yt, yd, yb, yc, hka, hef⟩ := x191_nf h
  set lam := x191_ip Y.e Y.f X.e X.f with hlam
  obtain ⟨hYe, hYf⟩ := x191_ip_prop (p := Y.e) (q := Y.f) hn (by linear_combination -hef)
  rw [← hlam] at hYe hYf
  have hl : x191_ip Y.c (-Y.b) X.e X.f = k := by
    rw [yc, yb, neg_neg]; exact x191_ip_self hn
  rw [hl]
  set b := Y.a - lam * X.a with hb
  have hX : X = vec X.e X.f X.a 1 0 := by
    apply x191_ext <;> simp [vec, xt, xb, xc, xd]
  have hnz : nz b k := by
    by_contra hc
    simp only [nz, not_or, not_not] at hc
    apply h.1.2 lam
    apply x191_ext <;> simp [sm, xt, xb, xc, xd, yt, yd, yb, yc, hc.2, hYe, hYf]
    have hc1 : Y.a - lam * X.a = 0 := hc.1
    linear_combination hc1
  refine ⟨⟨hn, Or.inr one_ne_zero, hnz, ?_⟩, ?_⟩
  · by_cases ha : X.a = 0
    · exact Or.inr ha
    · left
      rcases mul_eq_zero.1 hka with hk | hk
      · exact hk
      · exact absurd hk ha
  simp only [flag]
  rw [← hX]
  congr 1
  symm
  by_cases ha : X.a = 0
  · apply x191_plane_eq _ _ _ _ 1 0 lam 1 _ _ (by norm_num)
    · apply x191_ext <;> simp [lin, vec, xt, xb, xc, xd, ha]
    · apply x191_ext <;> simp [lin, vec, xt, xb, xc, xd, yt, yd, yb, yc, ha, hYe, hYf, hb]
      all_goals ring
  · have hk : k = 0 := by
      rcases mul_eq_zero.1 hka with hk | hk
      · exact hk
      · exact absurd hk ha
    have hb0 : b ≠ 0 := by
      rcases hnz with h1 | h1
      · exact h1
      · exact absurd hk h1
    apply x191_plane_eq _ _ _ _ 1 (X.a / b) lam (lam * (X.a / b) + 1) _ _ (by ring_nf; norm_num)
    · apply x191_ext <;> simp [lin, vec, xt, xb, xc, xd, hk]
      field_simp
    · apply x191_ext <;> simp [lin, vec, xt, xb, xc, xd, yt, yd, yb, yc, hk, hYe, hYf]
      field_simp
      rw [hb]; ring

theorem x191_coord2 {X Y : V} (h : springer X Y) (ha : X.a ≠ 0) (hn : nz Y.e Y.f) :
    atlas Y.e Y.f X.a (x191_ip X.e X.f Y.e Y.f) 1 0 ∧
    flag Y.e Y.f X.a (x191_ip X.e X.f Y.e Y.f) 1 0 = (line X, plane X Y) := by
  obtain ⟨k, xt, xb, xc, xd, yt, yd, yb, yc, hka, hef⟩ := x191_nf h
  have hk : k = 0 := by
    rcases mul_eq_zero.1 hka with hk | hk
    · exact hk
    · exact absurd hk ha
  rw [hk] at yb yc
  simp only [zero_mul, neg_zero] at yb yc
  set ρ := x191_ip X.e X.f Y.e Y.f with hρ
  obtain ⟨hXe, hXf⟩ := x191_ip_prop (p := X.e) (q := X.f) hn hef
  rw [← hρ] at hXe hXf
  have hX : X = vec Y.e Y.f X.a ρ 0 := by
    apply x191_ext <;> simp [vec, xt, xb, xc, xd, hXe, hXf]
  refine ⟨⟨hn, Or.inl ha, Or.inl one_ne_zero, Or.inl rfl⟩, ?_⟩
  simp only [flag]
  rw [← hX]
  congr 1
  symm
  have hdet : ρ * Y.a - X.a * 1 ≠ 0 := by
    intro h0
    by_cases hr : ρ = 0
    · apply ha; rw [hr] at h0; linear_combination -h0
    · apply h.1.2 (1/ρ)
      apply x191_ext <;> simp [sm, xt, xb, xc, xd, yt, yd, yb, yc, hXe, hXf] <;> field_simp
      linear_combination h0
  apply x191_plane_eq _ _ _ _ ρ X.a 1 Y.a _ _ hdet
  · apply x191_ext <;> simp [lin, vec, xt, xb, xc, xd, hXe, hXf]
  · apply x191_ext <;> simp [lin, vec, yt, yd, yb, yc]


theorem x191_nz_mul {m n c : ℂ} (h : nz m n) (h1 : c * m = 0) (h2 : c * n = 0) : c = 0 := by
  rcases h with h | h
  · exact (mul_eq_zero.1 h1).resolve_right h
  · exact (mul_eq_zero.1 h2).resolve_right h

theorem x191_al {m n a r b l : ℂ} (h : atlas m n a r b l) : a * l = 0 := by
  rcases h.2.2.2 with h | h <;> simp [h]

theorem x191_L9a {m n a r b l : ℂ} (h : atlas m n a r b l) (hr : r ≠ 0) :
    springer (vec m n a r 0) (vec m n b 0 l) ∧
    plane (vec m n a r 0) (vec m n b 0 l) = plane (vec m n 0 1 0) (vec m n b 0 l) := by
  have hal := x191_al h
  obtain ⟨hmn, har, hbl, -⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, l / r, ?_⟩, ?_⟩
  · intro h0
    have h1 := congrArg V.e h0; have h2 := congrArg V.f h0
    simp [vec, zeroV] at h1 h2
    rcases hmn with h | h
    · exact h (h1.resolve_left hr)
    · exact h (h2.resolve_left hr)
  · intro s h0
    have h1 := congrArg V.e h0; have h2 := congrArg V.f h0
    have h3 := congrArg V.a h0; have h4 := congrArg V.b h0; have h5 := congrArg V.c h0
    simp only [vec, sm] at h1 h2 h3 h4 h5
    have hs : s * r = 0 := x191_nz_mul hmn (by linear_combination -h1) (by linear_combination -h2)
    have hs0 : s = 0 := (mul_eq_zero.1 hs).resolve_right hr
    rw [hs0] at h3 h4 h5
    have hb : b = 0 := by linear_combination h3
    have hl : l = 0 := x191_nz_mul hmn (by linear_combination h5) (by linear_combination -h4)
    rcases hbl with h | h
    · exact h hb
    · exact h hl
  · simp [sqZero, vec]
  · simp [sqZero, vec]
  · simp only [annihilate, vec]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
    · linear_combination (-m) * hal
    · linear_combination (-n) * hal
  · apply x191_ext <;> simp [D, vec, zeroV]
  · apply x191_ext
    · simp [D, vec, sm]
    · simp only [D, vec, sm]; rw [div_mul_eq_mul_div, mul_comm l a, hal, zero_div]; ring
    · simp [D, vec, sm]
    · simp [D, vec, sm]
    · simp [D, vec, sm]
    · simp only [D, vec, sm]; field_simp
    · simp only [D, vec, sm]; field_simp
  · by_cases ha : a = 0
    · apply x191_plane_eq _ _ _ _ r 0 0 1 _ _ (by simpa using hr)
      · apply x191_ext <;> simp [lin, vec, ha]
      · apply x191_ext <;> simp [lin, vec]
    · have hl : l = 0 := (mul_eq_zero.1 hal).resolve_left ha
      have hb : b ≠ 0 := by
        rcases hbl with h | h
        · exact h
        · exact absurd hl h
      apply x191_plane_eq _ _ _ _ r (a / b) 0 1 _ _ (by simpa using hr)
      · apply x191_ext <;> simp [lin, vec, hl]
        field_simp
      · apply x191_ext <;> simp [lin, vec]

theorem x191_L9b {m n a r b l : ℂ} (h : atlas m n a r b l) (ha : a ≠ 0) :
    springer (vec m n a r 0) (vec m n 0 1 0) ∧
    plane (vec m n a r 0) (vec m n 0 1 0) = plane (vec m n 0 1 0) (vec m n b 0 l) := by
  have hal := x191_al h
  obtain ⟨hmn, har, hbl, -⟩ := h
  have hl : l = 0 := (mul_eq_zero.1 hal).resolve_left ha
  have hb : b ≠ 0 := by
    rcases hbl with h | h
    · exact h
    · exact absurd hl h
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, 0, ?_⟩, ?_⟩
  · intro h0
    have h1 := congrArg V.a h0
    simp [vec, zeroV] at h1
    exact ha h1
  · intro s h0
    have h1 := congrArg V.e h0; have h2 := congrArg V.f h0
    have h3 := congrArg V.a h0
    simp only [vec, sm] at h1 h2 h3
    have hs0 : s = 0 := by
      have : s * a = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 this).resolve_right ha
    rw [hs0] at h1 h2
    have : (1:ℂ) = 0 := x191_nz_mul hmn (by linear_combination h1) (by linear_combination h2)
    exact one_ne_zero this
  · simp [sqZero, vec]
  · simp [sqZero, vec]
  · simp only [annihilate, vec]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · apply x191_ext <;> simp [D, vec, zeroV]
  · apply x191_ext <;> simp [D, vec, sm]
  · apply x191_plane_eq _ _ _ _ r (a / b) 1 0 _ _ (by simp [ha, hb])
    · apply x191_ext <;> simp [lin, vec, hl]
      field_simp
    · apply x191_ext <;> simp [lin, vec]

theorem x191_flag_frame {m n a r b l : ℂ} (h : atlas m n a r b l) :
    ∃ x y, springer x y ∧ flag m n a r b l = (line x, plane x y) := by
  by_cases hr : r = 0
  · have ha : a ≠ 0 := by
      rcases h.2.1 with h | h
      · exact h
      · exact absurd hr h
    obtain ⟨hs, hp⟩ := x191_L9b h ha
    exact ⟨_, _, hs, by simp only [flag]; rw [hp]⟩
  · obtain ⟨hs, hp⟩ := x191_L9a h hr
    exact ⟨_, _, hs, by simp only [flag]; rw [hp]⟩

theorem x191_springer_atlas {x y : V} (h : springer x y) :
    ∃ m n a r b l, atlas m n a r b l ∧ (line x, plane x y) = flag m n a r b l := by
  by_cases hn : nz x.e x.f
  · obtain ⟨h1, h2⟩ := x191_coord1 h hn
    exact ⟨_, _, _, _, _, _, h1, h2.symm⟩
  · simp only [nz, not_or, not_not] at hn
    obtain ⟨k, xt, xb, xc, xd, yt, yd, yb, yc, hka, hef⟩ := x191_nf h
    have ha : x.a ≠ 0 := by
      intro ha
      apply h.1.1
      apply x191_ext <;> simp [zeroV, *]
    have hn2 : nz y.e y.f := by
      by_contra hc
      simp only [nz, not_or, not_not] at hc
      apply h.1.2 (y.a / x.a)
      apply x191_ext <;> simp [sm, xt, xb, xc, xd, yt, yd, yb, yc, hn.1, hn.2, hc.1, hc.2]
      field_simp
    obtain ⟨h1, h2⟩ := x191_coord2 h ha hn2
    exact ⟨_, _, _, _, _, _, h1, h2.symm⟩


theorem x191_line_sm {c : ℂ} (hc : c ≠ 0) (x : V) : line (sm c x) = line x := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * c, by apply x191_ext <;> simp [sm] <;> ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t / c, by apply x191_ext <;> simp [sm] <;> field_simp⟩

theorem x191_trans_iff (m n a r b l M N A R B K : ℂ) (h1 : atlas m n a r b l)
    (h2 : atlas M N A R B K) :
    (flag m n a r b l = flag M N A R B K ↔ transition m n a r b l M N A R B K) := by
  constructor
  · intro hEq
    have hL := congrArg Prod.fst hEq
    have hP := congrArg Prod.snd hEq
    simp only [flag] at hL hP
    have mu : vec M N 0 1 0 ∈ plane (vec m n 0 1 0) (vec m n b 0 l) := by
      rw [hP]; exact x191_mem_plane1 _ _
    have mv : vec M N B 0 K ∈ plane (vec m n 0 1 0) (vec m n b 0 l) := by
      rw [hP]; exact x191_mem_plane2 _ _
    have mx : vec M N A R 0 ∈ line (vec m n a r 0) := by
      rw [hL]; exact x191_mem_line _
    obtain ⟨s, t, hst⟩ := mu
    obtain ⟨s', t', hst'⟩ := mv
    obtain ⟨γ, hγ⟩ := mx
    have u2 := congrArg V.a hst; have u3 := congrArg V.b hst; have u4 := congrArg V.c hst
    have u6 := congrArg V.e hst; have u7 := congrArg V.f hst
    have v2 := congrArg V.a hst'; have v3 := congrArg V.b hst'; have v4 := congrArg V.c hst'
    have v6 := congrArg V.e hst'; have v7 := congrArg V.f hst'
    have x2 := congrArg V.a hγ; have x6 := congrArg V.e hγ; have x7 := congrArg V.f hγ
    simp only [vec, lin, sm] at u2 u3 u4 u6 u7 v2 v3 v4 v6 v7 x2 x6 x7
    have htl : t * l = 0 := x191_nz_mul h1.1 (by linear_combination -u4) (by linear_combination u3)
    have ht : t = 0 := x191_nz_mul h1.2.2.1 (by linear_combination -u2) htl
    rw [ht] at u6 u7
    have hM : M = s * m := by linear_combination u6
    have hN : N = s * n := by linear_combination u7
    have hs : s ≠ 0 := by
      intro hs; rw [hs] at hM hN
      rcases h2.1 with h | h
      · exact h (by rw [hM]; ring)
      · exact h (by rw [hN]; ring)
    have hs' : s' = 0 := x191_nz_mul h1.1 (by linear_combination -v6) (by linear_combination -v7)
    have hKt : K * s - t' * l = 0 := by
      apply x191_nz_mul h1.1
      · rw [hM] at v4; linear_combination v4
      · rw [hN] at v3; linear_combination -v3
    have hRg : R * s - γ * r = 0 := by
      apply x191_nz_mul h1.1
      · rw [hM] at x6; linear_combination x6
      · rw [hN] at x7; linear_combination x7
    refine ⟨s, hs, hM, hN, ⟨γ, ?_, by linear_combination x2, by linear_combination hRg⟩,
      ⟨t', ?_, by rw [hs'] at v2; linear_combination v2, by linear_combination hKt⟩⟩
    · intro hg
      rw [hg] at x2 hRg
      have hA : A = 0 := by linear_combination x2
      have hR : R = 0 := by
        have : R * s = 0 := by linear_combination hRg
        exact (mul_eq_zero.1 this).resolve_right hs
      rcases h2.2.1 with h | h
      · exact h hA
      · exact h hR
    · intro hg
      rw [hg] at v2 hKt
      have hB : B = 0 := by rw [hs'] at v2; linear_combination v2
      have hK : K = 0 := by
        have : K * s = 0 := by linear_combination hKt
        exact (mul_eq_zero.1 this).resolve_right hs
      rcases h2.2.2.1 with h | h
      · exact h hB
      · exact h hK
  · rintro ⟨z, hz, hM, hN, ⟨s, hs, hA, hR⟩, ⟨s', hs', hB, hK⟩⟩
    simp only [flag]
    congr 1
    · have : vec M N A R 0 = sm s (vec m n a r 0) := by
        apply x191_ext <;> simp [vec, sm, hA, hM, hN]
        · linear_combination m * hR
        · linear_combination n * hR
      rw [this, x191_line_sm hs]
    · symm
      apply x191_plane_eq _ _ _ _ z 0 0 s' _ _ (by simp [hz, hs'])
      · apply x191_ext <;> simp [vec, lin, hM, hN]
      · apply x191_ext <;> simp [vec, lin, hM, hN, hB]
        · linear_combination n * hK
        · linear_combination m * hK

theorem x191_s5 (m n a r b l : ℂ) (h : atlas m n a r b l) :
    (killed (flag m n a r b l).2 ↔ l = 0) ∧ (lowerLine (flag m n a r b l).1 ↔ a = 0) := by
  simp only [flag]
  refine ⟨⟨fun hk => ?_, fun hl => ?_⟩, ⟨fun hl => ?_, fun ha => ?_⟩⟩
  · have h0 := hk _ (x191_mem_plane2 _ _)
    have h6 := congrArg V.e h0; have h7 := congrArg V.f h0
    simp [D, vec, zeroV] at h6 h7
    rcases h.1 with h | h
    · exact h6.resolve_right h
    · exact h7.resolve_right h
  · rintro z ⟨s, t, rfl⟩
    rw [x191_D_lin]
    apply x191_ext <;> simp [D, vec, lin, zeroV, hl]
  · have := hl _ (x191_mem_line _)
    simpa [vec] using this
  · rintro z ⟨s, rfl⟩
    simp [sm, vec, ha]


theorem x191_s2 (L P : Set V) : stableFlag L P ↔ fibre L P := by
  constructor
  · intro h
    obtain ⟨x, y, hs, rfl, rfl⟩ := x191_stable_springer h
    exact ⟨x, y, hs, rfl, rfl⟩
  · rintro ⟨x, y, hs, rfl, rfl⟩
    exact x191_springer_stable hs

theorem x191_s3 (L P : Set V) : stableFlag L P ↔
    ∃ m n a r b l, atlas m n a r b l ∧ (L,P) = flag m n a r b l := by
  constructor
  · intro h
    obtain ⟨x, y, hs, rfl, rfl⟩ := x191_stable_springer h
    exact x191_springer_atlas hs
  · rintro ⟨m, n, a, r, b, l, ha, hLP⟩
    obtain ⟨x, y, hs, hf⟩ := x191_flag_frame ha
    rw [hf] at hLP
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLP
    exact x191_springer_stable hs

theorem x191_s6 (L P : Set V) : stableFlag L P ∧ killed P ∧ lowerLine L ↔
    ∃ m n, nz m n ∧ (L,P) = flag m n 0 1 1 0 := by
  constructor
  · rintro ⟨hs, hk, hl⟩
    obtain ⟨m, n, a, r, b, l, ha, hLP⟩ := (x191_s3 L P).1 hs
    have h5 := x191_s5 m n a r b l ha
    have hP : P = (flag m n a r b l).2 := congrArg Prod.snd hLP
    have hL : L = (flag m n a r b l).1 := congrArg Prod.fst hLP
    rw [hP] at hk
    rw [hL] at hl
    have hl0 : l = 0 := h5.1.1 hk
    have ha0 : a = 0 := h5.2.1 hl
    subst hl0 ha0
    have hr : r ≠ 0 := by
      rcases ha.2.1 with h | h
      · exact absurd rfl h
      · exact h
    have hb : b ≠ 0 := by
      rcases ha.2.2.1 with h | h
      · exact h
      · exact absurd rfl h
    refine ⟨m, n, ha.1, ?_⟩
    rw [hLP]
    apply (x191_trans_iff m n 0 r b 0 m n 0 1 1 0 ha
      ⟨ha.1, Or.inr one_ne_zero, Or.inl one_ne_zero, Or.inl rfl⟩).2
    refine ⟨1, one_ne_zero, by ring, by ring, ⟨1/r, by simpa using hr, by ring, by field_simp⟩,
      ⟨1/b, by simpa using hb, by field_simp, by ring⟩⟩
  · rintro ⟨m, n, hmn, hLP⟩
    have ha : atlas m n 0 1 1 0 := ⟨hmn, Or.inr one_ne_zero, Or.inl one_ne_zero, Or.inl rfl⟩
    have h5 := x191_s5 m n 0 1 1 0 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hLP
    exact ⟨(x191_s3 _ _).2 ⟨m, n, 0, 1, 1, 0, ha, rfl⟩, h5.1.2 rfl, h5.2.2 rfl⟩


open Filter Topology

theorem x191_tends_vec {M N A R L : ℕ → ℂ} {m n a r l : ℂ}
    (hM : Tendsto M atTop (𝓝 m)) (hN : Tendsto N atTop (𝓝 n)) (hA : Tendsto A atTop (𝓝 a))
    (hR : Tendsto R atTop (𝓝 r)) (hL : Tendsto L atTop (𝓝 l)) :
    tends (fun i => vec (M i) (N i) (A i) (R i) (L i)) (vec m n a r l) :=
  ⟨tendsto_const_nhds, hA, hL.neg.mul hN, hL.mul hM, tendsto_const_nhds, hR.mul hM, hR.mul hN⟩

theorem x191_ev_nz {E F : ℕ → ℂ} {e f : ℂ} (hE : Tendsto E atTop (𝓝 e))
    (hF : Tendsto F atTop (𝓝 f)) (h : nz e f) : ∀ᶠ i in atTop, nz (E i) (F i) := by
  rcases h with h | h
  · exact (hE.eventually_ne h).mono fun i hi => Or.inl hi
  · exact (hF.eventually_ne h).mono fun i hi => Or.inr hi

theorem x191_ip_tendsto {P Q E F : ℕ → ℂ} {p q e f : ℂ} (hP : Tendsto P atTop (𝓝 p))
    (hQ : Tendsto Q atTop (𝓝 q)) (hE : Tendsto E atTop (𝓝 e)) (hF : Tendsto F atTop (𝓝 f))
    (h : nz e f) : Tendsto (fun i => x191_ip (P i) (Q i) (E i) (F i)) atTop
      (𝓝 (x191_ip p q e f)) := by
  have cE : Tendsto (fun i => starRingEnd ℂ (E i)) atTop (𝓝 (starRingEnd ℂ e)) :=
    (Complex.continuous_conj.tendsto e).comp hE
  have cF : Tendsto (fun i => starRingEnd ℂ (F i)) atTop (𝓝 (starRingEnd ℂ f)) :=
    (Complex.continuous_conj.tendsto f).comp hF
  unfold x191_ip x191_den
  exact ((hP.mul cE).add (hQ.mul cF)).div ((hE.mul cE).add (hF.mul cF)) (x191_den_ne h)

theorem x191_case2_cond {x y : V} (h : springer x y) (hn : ¬ nz x.e x.f) :
    x.a ≠ 0 ∧ nz y.e y.f := by
  simp only [nz, not_or, not_not] at hn
  obtain ⟨k, xt, xb, xc, xd, yt, yd, yb, yc, hka, hef⟩ := x191_nf h
  have ha : x.a ≠ 0 := by
    intro ha
    apply h.1.1
    apply x191_ext <;> simp [zeroV, *]
  refine ⟨ha, ?_⟩
  by_contra hc
  simp only [nz, not_or, not_not] at hc
  apply h.1.2 (y.a / x.a)
  apply x191_ext <;> simp [sm, xt, xb, xc, xd, yt, yd, yb, yc, hn.1, hn.2, hc.1, hc.2]
  field_simp

theorem x191_flag_eq_a {m n a r b l : ℂ} (h : atlas m n a r b l) (hr : r ≠ 0) :
    springer (vec m n a r 0) (vec m n b 0 l) ∧
    flag m n a r b l = (line (vec m n a r 0), plane (vec m n a r 0) (vec m n b 0 l)) := by
  obtain ⟨hs, hp⟩ := x191_L9a h hr
  exact ⟨hs, by simp only [flag]; rw [hp]⟩

theorem x191_flag_eq_b {m n a r b l : ℂ} (h : atlas m n a r b l) (ha : a ≠ 0) :
    springer (vec m n a r 0) (vec m n 0 1 0) ∧
    flag m n a r b l = (line (vec m n a r 0), plane (vec m n a r 0) (vec m n 0 1 0)) := by
  obtain ⟨hs, hp⟩ := x191_L9b h ha
  exact ⟨hs, by simp only [flag]; rw [hp]⟩

theorem x191_topo (U : Set (Set V × Set V)) : frameOpen U ↔ atlasOpen U := by
  constructor
  · intro hF m n a r b l hat hU M N A R B K hM hN hA hR hB hK hev
    by_cases hr : r ≠ 0
    · obtain ⟨hs, hfl⟩ := x191_flag_eq_a hat hr
      rw [hfl] at hU
      have ev2 := hR.eventually_ne hr
      have := hF _ _ hs hU (fun i => vec (M i) (N i) (A i) (R i) 0)
        (fun i => vec (M i) (N i) (B i) 0 (K i))
        (x191_tends_vec hM hN hA hR tendsto_const_nhds)
        (x191_tends_vec hM hN hB tendsto_const_nhds hK)
        (by filter_upwards [hev, ev2] with i h1 h2; exact (x191_flag_eq_a h1 h2).1)
      filter_upwards [this, hev, ev2] with i h1 h2 h3
      rw [(x191_flag_eq_a h2 h3).2]; exact h1
    · have ha : a ≠ 0 := by
        rcases hat.2.1 with h | h
        · exact h
        · exact absurd h hr
      obtain ⟨hs, hfl⟩ := x191_flag_eq_b hat ha
      rw [hfl] at hU
      have ev2 := hA.eventually_ne ha
      have := hF _ _ hs hU (fun i => vec (M i) (N i) (A i) (R i) 0)
        (fun i => vec (M i) (N i) 0 1 0)
        (x191_tends_vec hM hN hA hR tendsto_const_nhds)
        (x191_tends_vec hM hN tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds)
        (by filter_upwards [hev, ev2] with i h1 h2; exact (x191_flag_eq_b h1 h2).1)
      filter_upwards [this, hev, ev2] with i h1 h2 h3
      rw [(x191_flag_eq_b h2 h3).2]; exact h1
  · intro hA x y hs hU X Y hX hY hev
    obtain ⟨hXt, hXa, hXb, hXc, hXd, hXe, hXf⟩ := hX
    obtain ⟨hYt, hYa, hYb, hYc, hYd, hYe, hYf⟩ := hY
    by_cases hn : nz x.e x.f
    · obtain ⟨hat, hfl⟩ := x191_coord1 hs hn
      rw [← hfl] at hU
      have evn := x191_ev_nz hXe hXf hn
      have := hA _ _ _ _ _ _ hat hU (fun i => (X i).e) (fun i => (X i).f) (fun i => (X i).a)
        (fun _ => 1) (fun i => (Y i).a - x191_ip (Y i).e (Y i).f (X i).e (X i).f * (X i).a)
        (fun i => x191_ip (Y i).c (-(Y i).b) (X i).e (X i).f)
        hXe hXf hXa tendsto_const_nhds
        (hYa.sub ((x191_ip_tendsto hYe hYf hXe hXf hn).mul hXa))
        (x191_ip_tendsto hYc hYb.neg hXe hXf hn)
        (by filter_upwards [hev, evn] with i h1 h2; exact (x191_coord1 h1 h2).1)
      filter_upwards [this, hev, evn] with i h1 h2 h3
      rw [← (x191_coord1 h2 h3).2]; exact h1
    · obtain ⟨ha, hn2⟩ := x191_case2_cond hs hn
      obtain ⟨hat, hfl⟩ := x191_coord2 hs ha hn2
      rw [← hfl] at hU
      have evn := x191_ev_nz hYe hYf hn2
      have eva := hXa.eventually_ne ha
      have := hA _ _ _ _ _ _ hat hU (fun i => (Y i).e) (fun i => (Y i).f) (fun i => (X i).a)
        (fun i => x191_ip (X i).e (X i).f (Y i).e (Y i).f) (fun _ => 1) (fun _ => 0)
        hYe hYf hXa (x191_ip_tendsto hXe hXf hYe hYf hn2) tendsto_const_nhds tendsto_const_nhds
        (by filter_upwards [hev, eva, evn] with i h1 h2 h3; exact (x191_coord2 h1 h2 h3).1)
      filter_upwards [this, hev, eva, evn] with i h1 h2 h3 h4
      rw [← (x191_coord2 h2 h3 h4).2]; exact h1


open MvPolynomial

abbrev X191R := TrivSqZeroExt (TrivSqZeroExt ℤ ℤ) (TrivSqZeroExt ℤ ℤ)
noncomputable def x191_e1 : X191R := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
noncomputable def x191_e2 : X191R := TrivSqZeroExt.inr 1

theorem x191_coeffs (c0 c1 c2 c4 : ℤ)
    (h : (c0 : X191R) + (c1 : X191R) * (x191_e1 + x191_e1) + (c2 : X191R) * (x191_e1 + x191_e2) +
      (c4 : X191R) * ((x191_e1 + x191_e1) * (x191_e1 + x191_e2)) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c4 = 0 := by
  have h1 := congrArg (fun x : X191R => x.fst.fst) h
  have h2 := congrArg (fun x : X191R => x.fst.snd) h
  have h3 := congrArg (fun x : X191R => x.snd.fst) h
  have h4 := congrArg (fun x : X191R => x.snd.snd) h
  simp [x191_e1, x191_e2] at h1 h2 h3 h4
  omega

theorem x191_sq0 : (x191_e1 + x191_e1) * (x191_e1 + x191_e1) = 0 := by
  ext <;> simp [x191_e1]

theorem x191_sq1 : (x191_e1 + x191_e2) * (x191_e1 + x191_e2) =
    (x191_e1 + x191_e1) * (x191_e1 + x191_e2) := by
  ext <;> simp [x191_e1, x191_e2]

noncomputable def x191_psiA : Poly →+* X191R :=
  eval₂Hom (Int.castRingHom X191R) ![x191_e1 + x191_e1, x191_e1 + x191_e2, 0]
noncomputable def x191_psiB : Poly →+* X191R :=
  eval₂Hom (Int.castRingHom X191R) ![x191_e1 + x191_e1, 0, x191_e1 + x191_e2]

theorem x191_A_ker : surfaceA ≤ RingHom.ker x191_psiA := by
  unfold surfaceA base u v
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> simp only [SetLike.mem_coe, RingHom.mem_ker, x191_psiA,
    map_pow, map_sub, map_mul, eval₂Hom_X']
  · simp [pow_two, x191_sq0]
  · simp [pow_two, x191_sq1]
  · simp

theorem x191_B_ker : surfaceB ≤ RingHom.ker x191_psiB := by
  unfold surfaceB base u v
  rw [Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> simp only [SetLike.mem_coe, RingHom.mem_ker, x191_psiB,
    map_pow, map_sub, map_mul, eval₂Hom_X']
  · simp [pow_two, x191_sq0]
  · simp [pow_two, x191_sq1]
  · simp

theorem x191_memT (a b c d : Poly) : a * X 0 ^ 2 + b * (X 1 ^ 2 - X 0 * X 1) +
    c * (X 2 ^ 2 - X 0 * X 2) + d * (X 1 * X 2) ∈ totalIdeal := by
  unfold totalIdeal base u v
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> apply Ideal.mul_mem_left <;>
    apply Ideal.subset_span
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

noncomputable def x191_nfp (c0 c1 c2 c3 c4 c5 : ℤ) : Poly :=
  C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 + C c4 * (X 0 * X 1) + C c5 * (X 0 * X 2)

theorem x191_normal (p : Poly) : ∃ c0 c1 c2 c3 c4 c5 : ℤ,
    p - x191_nfp c0 c1 c2 c3 c4 c5 ∈ totalIdeal := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, 0, 0, 0, 0, ?_⟩
    have : C a - x191_nfp a 0 0 0 0 0 = 0 := by simp [x191_nfp]
    rw [this]; exact zero_mem _
  | add p q hp hq =>
    obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hp
    obtain ⟨d0, d1, d2, d3, d4, d5, hd⟩ := hq
    refine ⟨c0 + d0, c1 + d1, c2 + d2, c3 + d3, c4 + d4, c5 + d5, ?_⟩
    have : p + q - x191_nfp (c0 + d0) (c1 + d1) (c2 + d2) (c3 + d3) (c4 + d4) (c5 + d5) =
        (p - x191_nfp c0 c1 c2 c3 c4 c5) + (q - x191_nfp d0 d1 d2 d3 d4 d5) := by
      simp only [x191_nfp, map_add]; ring
    rw [this]; exact add_mem hc hd
  | mul_X p n hp =>
    obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hp
    fin_cases n
    · refine ⟨0, c0, 0, 0, c2, c3, ?_⟩
      have : p * X 0 - x191_nfp 0 c0 0 0 c2 c3 = (p - x191_nfp c0 c1 c2 c3 c4 c5) * X 0 +
          ((C c1 + C c4 * X 1 + C c5 * X 2) * X 0 ^ 2 + 0 * (X 1 ^ 2 - X 0 * X 1) +
            0 * (X 2 ^ 2 - X 0 * X 2) + 0 * (X 1 * X 2)) := by
        simp only [x191_nfp, map_add, map_zero]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (x191_memT _ _ _ _)
    · refine ⟨0, 0, c0, 0, c1 + c2, 0, ?_⟩
      have : p * X 1 - x191_nfp 0 0 c0 0 (c1 + c2) 0 = (p - x191_nfp c0 c1 c2 c3 c4 c5) * X 1 +
          ((C c4 * X 1) * X 0 ^ 2 + (C c2 + C c4 * X 0) * (X 1 ^ 2 - X 0 * X 1) +
            0 * (X 2 ^ 2 - X 0 * X 2) + (C c3 + C c5 * X 0) * (X 1 * X 2)) := by
        simp only [x191_nfp, map_add, map_zero]; ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (x191_memT _ _ _ _)
    · refine ⟨0, 0, 0, c0, 0, c1 + c3, ?_⟩
      have : p * X 2 - x191_nfp 0 0 0 c0 0 (c1 + c3) = (p - x191_nfp c0 c1 c2 c3 c4 c5) * X 2 +
          ((C c5 * X 2) * X 0 ^ 2 + 0 * (X 1 ^ 2 - X 0 * X 1) +
            (C c3 + C c5 * X 0) * (X 2 ^ 2 - X 0 * X 2) + (C c2 + C c4 * X 0) * (X 1 * X 2)) := by
        simp only [x191_nfp, map_add, map_zero]; ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [this]; exact add_mem (Ideal.mul_mem_right _ _ hc) (x191_memT _ _ _ _)


theorem x191_inter (p : Poly) (hA : p ∈ surfaceA) (hB : p ∈ surfaceB) : p ∈ totalIdeal := by
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := x191_normal p
  have hTA : totalIdeal ≤ surfaceA := by
    unfold totalIdeal surfaceA base u v
    rw [Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have : X 2 ∈ Ideal.span {(X 0 : Poly) ^ 2, X 1 ^ 2 - X 0 * X 1, X 2} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have h2 : (X 2 : Poly) ^ 2 - X 0 * X 2 = X 2 * (X 2 - X 0) := by ring
      rw [SetLike.mem_coe, h2]; exact Ideal.mul_mem_right _ _ this
    · have : X 2 ∈ Ideal.span {(X 0 : Poly) ^ 2, X 1 ^ 2 - X 0 * X 1, X 2} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      exact Ideal.mul_mem_left _ _ this
  have hTB : totalIdeal ≤ surfaceB := by
    unfold totalIdeal surfaceB base u v
    rw [Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have : X 1 ∈ Ideal.span {(X 0 : Poly) ^ 2, X 2 ^ 2 - X 0 * X 2, X 1} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have h2 : (X 1 : Poly) ^ 2 - X 0 * X 1 = X 1 * (X 1 - X 0) := by ring
      rw [SetLike.mem_coe, h2]; exact Ideal.mul_mem_right _ _ this
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have : X 1 ∈ Ideal.span {(X 0 : Poly) ^ 2, X 2 ^ 2 - X 0 * X 2, X 1} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      exact Ideal.mul_mem_right _ _ this
  have hNA : x191_nfp c0 c1 c2 c3 c4 c5 ∈ surfaceA := by
    have := sub_mem hA (hTA hc); simpa using this
  have hNB : x191_nfp c0 c1 c2 c3 c4 c5 ∈ surfaceB := by
    have := sub_mem hB (hTB hc); simpa using this
  have kA := x191_A_ker hNA
  have kB := x191_B_ker hNB
  rw [RingHom.mem_ker] at kA kB
  simp only [x191_nfp, x191_psiA, x191_psiB, map_add, map_mul, eval₂Hom_C, eval₂Hom_X',
    eq_intCast] at kA kB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero, zero_mul] at kA kB
  obtain ⟨h0, h1, h2, h4⟩ := x191_coeffs c0 c1 c2 c4 (by simpa using kA)
  obtain ⟨-, -, h3, h5⟩ := x191_coeffs c0 c1 c3 c5 (by
    have : ((c0 : X191R) + (c1 : X191R) * (x191_e1 + x191_e1) + (c3 : X191R) * (x191_e1 + x191_e2) +
      (c5 : X191R) * ((x191_e1 + x191_e1) * (x191_e1 + x191_e2))) =
      ((c0 : X191R) + (c1 : X191R) * (x191_e1 + x191_e1) + (c2 : X191R) * 0 +
        (c3 : X191R) * (x191_e1 + x191_e2) + (c4 : X191R) * ((x191_e1 + x191_e1) * 0) +
        (c5 : X191R) * ((x191_e1 + x191_e1) * (x191_e1 + x191_e2))) := by ring
    rw [this]; simpa using kB)
  have : p = (p - x191_nfp c0 c1 c2 c3 c4 c5) + x191_nfp c0 c1 c2 c3 c4 c5 := by ring
  rw [this]
  refine add_mem hc ?_
  simp [x191_nfp, h0, h1, h2, h3, h4, h5]


theorem x191_T_le (I : Ideal Poly) (h0 : X 0 ^ 2 ∈ I) (h1 : X 1 ^ 2 - X 0 * X 1 ∈ I)
    (h2 : X 2 ^ 2 - X 0 * X 2 ∈ I) (h3 : X 1 * X 2 ∈ I) : totalIdeal ≤ I := by
  unfold totalIdeal base u v
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> assumption

theorem x191_gluing : gluing := by
  have hA2 : (X 2 : Poly) ∈ surfaceA :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hB1 : (X 1 : Poly) ∈ surfaceB :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hTA : totalIdeal ≤ surfaceA := x191_T_le _
    (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (by rw [show (X 2 : Poly) ^ 2 - X 0 * X 2 = X 2 * (X 2 - X 0) by ring]
        exact Ideal.mul_mem_right _ _ hA2)
    (Ideal.mul_mem_left _ _ hA2)
  have hTB : totalIdeal ≤ surfaceB := x191_T_le _
    (Ideal.subset_span (Set.mem_insert _ _))
    (by rw [show (X 1 : Poly) ^ 2 - X 0 * X 1 = X 1 * (X 1 - X 0) by ring]
        exact Ideal.mul_mem_right _ _ hB1)
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Ideal.mul_mem_right _ _ hB1)
  let g : Poly →+* (Poly ⧸ surfaceA) × (Poly ⧸ surfaceB) :=
    RingHom.prod (Ideal.Quotient.mk surfaceA) (Ideal.Quotient.mk surfaceB)
  have hg : ∀ p ∈ totalIdeal, g p = 0 := by
    intro p hp
    simp only [g, RingHom.prod_apply, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨hTA hp, hTB hp⟩
  refine ⟨Ideal.Quotient.lift totalIdeal g hg, fun p => rfl, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk] at hq
    simp only [g, RingHom.prod_apply, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact x191_inter p hq.1 hq.2
  · have hAS : surfaceA ≤ sectionIdeal := by
      unfold surfaceA sectionIdeal base u v
      rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      have hX1 : (X 1 : Poly) ∈ Ideal.span {(X 0 : Poly) ^ 2, X 1, X 2} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      rcases hq with rfl | rfl | rfl
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [SetLike.mem_coe, show (X 1 : Poly) ^ 2 - X 0 * X 1 = X 1 * (X 1 - X 0) by ring]
        exact Ideal.mul_mem_right _ _ hX1
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hBS : surfaceB ≤ sectionIdeal := by
      unfold surfaceB sectionIdeal base u v
      rw [Ideal.span_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      have hX2 : (X 2 : Poly) ∈ Ideal.span {(X 0 : Poly) ^ 2, X 1, X 2} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      rcases hq with rfl | rfl | rfl
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [SetLike.mem_coe, show (X 2 : Poly) ^ 2 - X 0 * X 2 = X 2 * (X 2 - X 0) by ring]
        exact Ideal.mul_mem_right _ _ hX2
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    intro p q
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [Ideal.Quotient.lift_mk] at hr
      simp only [g, RingHom.prod_apply, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := hr
      rw [Ideal.Quotient.eq] at h1 h2 ⊢
      have e1 := hAS h1
      have e2 := hBS h2
      have := sub_mem e1 e2
      rwa [show s - p - (s - q) = -(p - q) by ring, neg_mem_iff] at this
    · intro h
      rw [Ideal.Quotient.eq] at h
      unfold sectionIdeal base u v at h
      rw [Ideal.mem_span_insert] at h
      obtain ⟨α, z, hz, hpq⟩ := h
      rw [Ideal.mem_span_insert] at hz
      obtain ⟨β, z', hz', hz2⟩ := hz
      rw [Ideal.mem_span_singleton] at hz'
      obtain ⟨γ, rfl⟩ := hz'
      refine ⟨Ideal.Quotient.mk totalIdeal (p - X 2 * γ), ?_⟩
      rw [Ideal.Quotient.lift_mk]
      simp only [g, RingHom.prod_apply, Prod.mk.injEq]
      rw [Ideal.Quotient.eq, Ideal.Quotient.eq]
      constructor
      · rw [show p - X 2 * γ - p = -(X 2 * γ) by ring, neg_mem_iff]
        exact Ideal.mul_mem_right _ _ hA2
      · have hb0 : (X 0 : Poly) ^ 2 ∈ surfaceB := Ideal.subset_span (Set.mem_insert _ _)
        rw [show p - X 2 * γ - q = α * X 0 ^ 2 + β * X 1 by linear_combination hpq + hz2]
        exact add_mem (Ideal.mul_mem_left _ _ hb0) (Ideal.mul_mem_left _ _ hB1)

end OMA.S_mo_446398

theorem OMA.solution : type_of% @OMA.S_mo_446398.main :=
  ⟨OMA.S_mo_446398.x191_part1, OMA.S_mo_446398.x191_s2, OMA.S_mo_446398.x191_s3,
    fun m n a r b l M N A R B K h1 h2 => OMA.S_mo_446398.x191_trans_iff m n a r b l M N A R B K h1 h2,
    OMA.S_mo_446398.x191_s5, OMA.S_mo_446398.x191_s6, OMA.S_mo_446398.x191_topo,
    OMA.S_mo_446398.x191_gluing⟩
