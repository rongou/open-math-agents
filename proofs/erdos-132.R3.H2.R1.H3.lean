import OMAReductions.R_erdos_132_R3_H2_R1
import Mathlib

-- Credit: @RGerhardt-Pressmind


namespace Erdos132.H3Geometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def along (a b p : Plane) : ℝ :=
  (b 0 - a 0) * (p 0 - a 0) + (b 1 - a 1) * (p 1 - a 1)

private noncomputable def across (a b p : Plane) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

private noncomputable def radius (a b p : Plane) : ℝ := dist a b * dist a p

/-- Stereographic coordinate on the forward semicircle with axis from a to b. -/
noncomputable def key (a b p : Plane) : ℝ := across a b p / (radius a b p + along a b p)

private theorem norm_coords (a b p : Plane) :
    radius a b p ^ 2 = along a b p ^ 2 + across a b p ^ 2 := by
  simp only [radius, mul_pow, along, across, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Real.dist_eq, sq_abs]
  ring

private theorem metric_coords (a b p q : Plane) :
    dist a b ^ 2 * dist p q ^ 2 =
      (along a b p - along a b q)^2 + (across a b p - across a b q)^2 := by
  simp only [along, across, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

private theorem along_pos {a b p : Plane} (hp : p ≠ a) (hb : dist b p ≤ dist a b) :
    0 < along a b p := by
  have id : 2 * along a b p = dist a b ^ 2 + dist a p ^ 2 - dist b p ^ 2 := by
    simp only [along, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  have h := (sq_le_sq₀ dist_nonneg dist_nonneg).2 hb
  have hp' : 0 < dist a p := dist_pos.mpr (Ne.symm hp)
  nlinarith [sq_pos_of_pos hp']

private theorem rad_pos {a b p : Plane} (hp : p ≠ a) (hb : dist b p ≤ dist a b) :
    0 < radius a b p := by
  have hn := norm_coords a b p
  have hu := along_pos hp hb
  have hr : 0 ≤ radius a b p := mul_nonneg dist_nonneg dist_nonneg
  exact lt_of_le_of_ne hr (by
    intro hz
    nlinarith [sq_pos_of_pos hu, sq_nonneg (across a b p)])

private theorem coord_params {a b p : Plane} (hp : p ≠ a) (hb : dist b p ≤ dist a b) :
    along a b p = radius a b p * (1 - key a b p ^ 2) / (1 + key a b p ^ 2) ∧
    across a b p = radius a b p * (2 * key a b p) / (1 + key a b p ^ 2) ∧
    -1 < key a b p ∧ key a b p < 1 := by
  let r := radius a b p
  let u := along a b p
  let v := across a b p
  let k := key a b p
  have hr : 0 < r := rad_pos hp hb
  have hu : 0 < u := along_pos hp hb
  have hnorm : r ^ 2 = u ^ 2 + v ^ 2 := norm_coords a b p
  have hden : 0 < r + u := add_pos hr hu
  have hkey : k * (r + u) = v := div_mul_cancel₀ _ (ne_of_gt hden)
  have heq : k ^ 2 * (r + u) = r - u := by
    apply mul_right_cancel₀ (ne_of_gt hden)
    calc
      k ^ 2 * (r + u) * (r + u) = (k * (r + u)) ^ 2 := by ring
      _ = v ^ 2 := by rw [hkey]
      _ = (r - u) * (r + u) := by linear_combination -hnorm
  have hkden : 0 < 1 + k ^ 2 := by positivity
  have hk2 : k ^ 2 < 1 := by
    apply (lt_of_mul_lt_mul_right (a := r+u) · hden.le)
    rw [heq, one_mul]
    linarith
  change u = r * (1-k^2)/(1+k^2) ∧ v = r*(2*k)/(1+k^2) ∧ -1 < k ∧ k < 1
  refine ⟨(eq_div_iff (ne_of_gt hkden)).2 (by linear_combination heq), ?_, ?_, ?_⟩
  · apply (eq_div_iff (ne_of_gt hkden)).2
    rw [← hkey]
    calc
      k*(r+u)*(1+k^2) = k*((r+u) + k^2*(r+u)) := by ring
      _ = r*(2*k) := by rw [heq]; ring
  · by_contra! h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k+1 ≤ 0 by linarith) (show k-1 ≤ 0 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ k+1 by linarith) (show 0 ≤ k-1 by linarith)]

private noncomputable def separation (s t : ℝ) : ℝ := (s-t)^2 / (1+s^2)

private theorem distance_formula {a b p q : Plane} (hp : p ≠ a) (hq : q ≠ a)
    (hbp : dist b p ≤ dist a b) (hbq : dist b q ≤ dist a b) :
    dist a b ^ 2 * dist p q ^ 2 =
      (radius a b p - radius a b q)^2 +
      (4 * radius a b p * radius a b q / (1+key a b q ^ 2)) *
        separation (key a b p) (key a b q) := by
  obtain ⟨up,vp,_,_⟩ := coord_params hp hbp
  obtain ⟨uq,vq,_,_⟩ := coord_params hq hbq
  rw [metric_coords, up, vp, uq, vq]
  unfold separation
  have h₁ : 0 < 1 + key a b p ^ 2 := by positivity
  have h₂ : 0 < 1 + key a b q ^ 2 := by positivity
  field_simp
  ring

/-- Each circle around a is linearly ordered by key on the diameter disk. -/
theorem key_injective {a b x y : Plane} (hx : x ≠ a) (hy : y ≠ a)
    (hbx : dist b x ≤ dist a b) (hby : dist b y ≤ dist a b)
    (he : dist a x = dist a y) (hk : key a b x = key a b y) : x = y := by
  obtain ⟨ux,vx,_,_⟩ := coord_params hx hbx
  obtain ⟨uy,vy,_,_⟩ := coord_params hy hby
  have hr : radius a b x = radius a b y := by simp only [radius, he]
  have hm := metric_coords a b x y
  rw [ux, vx, uy, vy, hr, hk] at hm
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at hm
  have hp := rad_pos hx hbx
  have hab : dist a b ≠ 0 := by intro hz; simp [radius,hz] at hp
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hab)))

private theorem key_prod_pos {s t : ℝ} (hs₁ : -1 < s) (hs₂ : s < 1)
    (ht₁ : -1 < t) (ht₂ : t < 1) : 0 < 1+s*t := by
  by_cases h : 0 ≤ s
  · nlinarith [mul_nonneg h (le_of_lt (show 0 < t+1 by linarith))]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_of_lt (show t-1 < 0 by linarith))]

private theorem separation_right {s t v : ℝ} (hts : t ≤ s) (hsv : s < v)
    (h₁ : 0 < 1+s*t) (h₂ : 0 < 1+v*t) : separation s t < separation v t := by
  apply (div_lt_div_iff₀ (show 0 < 1+s^2 by positivity) (show 0 < 1+v^2 by positivity)).2
  have pos := mul_pos (sub_pos.mpr hsv)
    (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_lt hts hsv)) h₁)
      (mul_nonneg (sub_nonneg.mpr hts) h₂.le))
  linarith only [pos]

private theorem compare {a b q x y : Plane} (hq : q ≠ a) (hx : x ≠ a) (hy : y ≠ a)
    (hbq : dist b q ≤ dist a b) (hbx : dist b x ≤ dist a b) (hby : dist b y ≤ dist a b)
    (he : dist a x = dist a y)
    (h : separation (key a b x) (key a b q) < separation (key a b y) (key a b q)) :
    dist x q < dist y q := by
  have hr : radius a b x = radius a b y := by simp only [radius, he]
  have hpos : 0 < 4 * radius a b y * radius a b q / (1+key a b q^2) := by
    have := rad_pos hy hby
    have := rad_pos hq hbq
    positivity
  have hxy := add_lt_add_right (mul_lt_mul_of_pos_left h hpos)
    ((radius a b y - radius a b q)^2)
  have fx := distance_formula hx hq hbx hbq
  rw [hr] at fx
  rw [← fx, ← distance_formula hy hq hby hbq] at hxy
  have hs : dist x q ^ 2 < dist y q ^ 2 := lt_of_mul_lt_mul_left hxy (sq_nonneg _)
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hs

theorem dist_lt_right {a b q x y : Plane} (hq : q ≠ a) (hx : x ≠ a) (hy : y ≠ a)
    (hbq : dist b q ≤ dist a b) (hbx : dist b x ≤ dist a b) (hby : dist b y ≤ dist a b)
    (he : dist a x = dist a y) (hqx : key a b q ≤ key a b x) (hxy : key a b x < key a b y) :
    dist x q < dist y q := by
  obtain ⟨_,_,xl,xr⟩ := coord_params hx hbx
  obtain ⟨_,_,yl,yr⟩ := coord_params hy hby
  obtain ⟨_,_,ql,qr⟩ := coord_params hq hbq
  exact compare hq hx hy hbq hbx hby he (separation_right hqx hxy
    (key_prod_pos xl xr ql qr) (key_prod_pos yl yr ql qr))

theorem dist_lt_left {a b q x y : Plane} (hq : q ≠ a) (hx : x ≠ a) (hy : y ≠ a)
    (hbq : dist b q ≤ dist a b) (hbx : dist b x ≤ dist a b) (hby : dist b y ≤ dist a b)
    (he : dist a x = dist a y) (hxq : key a b x ≤ key a b q) (hyx : key a b y < key a b x) :
    dist x q < dist y q := by
  obtain ⟨_,_,xl,xr⟩ := coord_params hx hbx
  obtain ⟨_,_,yl,yr⟩ := coord_params hy hby
  obtain ⟨_,_,ql,qr⟩ := coord_params hq hbq
  apply compare hq hx hy hbq hbx hby he
  have h := separation_right (neg_le_neg hxq) (neg_lt_neg hyx)
    (by simpa using key_prod_pos xl xr ql qr) (by simpa using key_prod_pos yl yr ql qr)
  have hneg (s t : ℝ) : separation (-s) (-t) = separation s t := by
    unfold separation
    rw [show -s - -t = -(s-t) by ring, neg_sq, neg_sq]
  simpa only [hneg] using h

end Erdos132.H3Geometry


namespace Erdos132.H3Extrema

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The first J values of an injective key, retaining the actual points. -/
noncomputable def low {P : Type*} (F : Finset P) (k : P → ℝ) (J : ℕ) : Finset P := by
  classical
  exact F.filter fun x => (F.filter fun z => k z < k x).card < J

theorem low_card {P : Type*} (F : Finset P) (k : P → ℝ) (J : ℕ)
    (hinj : Set.InjOn k (↑F : Set P)) : (low F k J).card ≤ J := by
  classical
  let E := low F k J
  by_cases hn : E.Nonempty
  · obtain ⟨x, hx, hmax⟩ := E.exists_max_image k hn
    have hFx := (Finset.mem_filter.mp (show x ∈ F.filter _ from hx)).1
    have hcount := (Finset.mem_filter.mp (show x ∈ F.filter _ from hx)).2
    have hsub : E.erase x ⊆ F.filter (fun z => k z < k x) := by
      intro z hz
      obtain ⟨hzx, hzE⟩ := Finset.mem_erase.mp hz
      have hFz := (Finset.mem_filter.mp (show z ∈ F.filter _ from hzE)).1
      exact Finset.mem_filter.mpr ⟨hFz, lt_of_le_of_ne (hmax z hzE)
        (fun h => hzx (hinj hFz hFx h))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at hle
    change E.card ≤ J
    have hpos := Finset.card_pos.mpr hn
    change (F.filter fun z => k z < k x).card < J at hcount
    omega
  · change E.card ≤ J
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- On one side of x every earlier key has a different larger distance. -/
theorem mem_low_of_rank {P : Type*} {F : Finset P} {k g : P → ℝ} {x : P}
    {L : Finset ℝ} {J : ℕ} (hx : x ∈ F) (hinj : Set.InjOn k (↑F : Set P))
    (larger : ∀ z ∈ F, g x < g z → g z ∈ L)
    (mono : ∀ u ∈ F, ∀ v ∈ F, k u < k v → k v ≤ k x → g v < g u)
    (rank : (L.filter (fun s => g x < s)).card < J) : x ∈ low F k J := by
  classical
  let E := F.filter fun z => k z < k x
  have maps : Set.MapsTo g (↑E : Set P) (↑(L.filter fun s => g x < s) : Set ℝ) := by
    intro z hz
    obtain ⟨hF, hlt⟩ := Finset.mem_filter.mp (show z ∈ E from hz)
    have hdist := mono z hF x hx hlt le_rfl
    exact Finset.mem_filter.mpr ⟨larger z hF hdist, hdist⟩
  have inj : Set.InjOn g (↑E : Set P) := by
    intro u hu v hv he
    obtain ⟨hFu, hux⟩ := Finset.mem_filter.mp (show u ∈ E from hu)
    obtain ⟨hFv, hvx⟩ := Finset.mem_filter.mp (show v ∈ E from hv)
    rcases lt_trichotomy (k u) (k v) with h | h | h
    · exact False.elim ((ne_of_gt (mono u hFu v hFv h hvx.le)) he)
    · exact hinj hFu hFv h
    · exact False.elim ((ne_of_lt (mono v hFv u hFu h hux.le)) he)
  exact Finset.mem_filter.mpr ⟨hx, lt_of_le_of_lt (Finset.card_le_card_of_injOn g maps inj) rank⟩

/-- If one center accounts for x, its at most M fibers contribute at most 2MJ
extremal points. The other point y can be anywhere in the original set. -/
theorem one_pencil {A : Finset Plane} {c : Plane} {T : Finset ℝ} {M J : ℕ}
    (k : Plane → ℝ) (sizeT : T.card ≤ M)
    (inj : ∀ x ∈ A, ∀ z ∈ A, x ≠ c → z ≠ c →
      dist c x = dist c z → k x = k z → x = z)
    (left : ∀ q ∈ A, ∀ x ∈ A, ∀ z ∈ A, q ≠ c → x ≠ c → z ≠ c →
      dist c x = dist c z → k x ≤ k q → k z < k x → dist x q < dist z q)
    (right : ∀ q ∈ A, ∀ x ∈ A, ∀ z ∈ A, q ≠ c → x ≠ c → z ≠ c →
      dist c x = dist c z → k q ≤ k x → k x < k z → dist x q < dist z q) :
    ∃ B : Finset Plane, B.card ≤ 2*J*M ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ c →
      dist c x ∈ T → dist x y ∉ T →
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun s => dist x y < s)).card < J →
      x ∈ B := by
  classical
  let F (t : ℝ) := A.filter fun p => p ≠ c ∧ dist c p = t
  let E (t : ℝ) := low (F t) k J ∪ low (F t) (fun u => -k u) J
  have info {t : ℝ} {p : Plane} (hp : p ∈ F t) :
      p ∈ A ∧ p ≠ c ∧ dist c p = t := Finset.mem_filter.mp hp
  have hi (t : ℝ) : Set.InjOn k (↑(F t) : Set Plane) := by
    intro x hx z hz hk
    exact inj x (info hx).1 z (info hz).1 (info hx).2.1 (info hz).2.1
      ((info hx).2.2.trans (info hz).2.2.symm) hk
  have hn (t : ℝ) : Set.InjOn (fun u => -k u) (↑(F t) : Set Plane) := by
    intro x hx z hz h
    exact hi t hx hz (neg_inj.mp h)
  refine ⟨T.biUnion E, ?_, ?_⟩
  · calc
      (T.biUnion E).card ≤ T.card * (J+J) := T.card_biUnion_le_card_mul E (J+J) fun t _ =>
        (Finset.card_union_le _ _).trans (Nat.add_le_add (low_card _ _ _ (hi t)) (low_card _ _ _ (hn t)))
      _ ≤ M*(J+J) := Nat.mul_le_mul_right _ sizeT
      _ = 2*J*M := by ring
  · intro x hx y hy hxc hT he hrank
    let t := dist c x
    have hFx : x ∈ F t := Finset.mem_filter.mpr ⟨hx,hxc,rfl⟩
    have hyc : y ≠ c := by
      intro e
      apply he
      simpa [e, dist_comm] using hT
    have larger : ∀ z ∈ F t, dist x y < dist z y →
        dist z y ∈ A.offDiag.image (fun p => dist p.1 p.2) := by
      intro z hz hbig
      have hzy : z ≠ y := by
        rintro rfl
        exact (not_lt_of_ge dist_nonneg) (by simpa using hbig)
      exact Finset.mem_image.mpr ⟨(z,y),Finset.mem_offDiag.mpr ⟨(info hz).1,hy,hzy⟩,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨t,hT,?_⟩
    rcases le_total (k x) (k y) with hxy | hyx
    · apply Finset.mem_union.mpr
      left
      apply mem_low_of_rank (g := fun z => dist z y) (L := A.offDiag.image (fun p => dist p.1 p.2)) hFx (hi t) larger _ hrank
      intro u hu v hv huv hvx
      exact left y hy v (info hv).1 u (info hu).1 hyc (info hv).2.1 (info hu).2.1
        ((info hv).2.2.trans (info hu).2.2.symm) (hvx.trans hxy) huv
    · apply Finset.mem_union.mpr
      right
      apply mem_low_of_rank (g := fun z => dist z y) (L := A.offDiag.image (fun p => dist p.1 p.2)) hFx (hn t) larger _ hrank
      intro u hu v hv huv hvx
      exact right y hy v (info hv).1 u (info hu).1 hyc (info hv).2.1 (info hu).2.1
        ((info hv).2.2.trans (info hu).2.2.symm)
        (hyx.trans (neg_le_neg_iff.mp hvx)) (neg_lt_neg_iff.mp huv)

/-- A single common kernel controls both endpoints of every top-J edge outside T.
The three geometric inputs are the circle-fiber theorems for the key. -/
theorem common_core
    (key : Plane → Plane → Plane → ℝ)
    (key_injective : ∀ {a b x y : Plane}, x ≠ a → y ≠ a → dist b x ≤ dist a b →
      dist b y ≤ dist a b → dist a x = dist a y → key a b x = key a b y → x = y)
    (dist_lt_left : ∀ {a b q x y : Plane}, q ≠ a → x ≠ a → y ≠ a →
      dist b q ≤ dist a b → dist b x ≤ dist a b → dist b y ≤ dist a b →
      dist a x = dist a y → key a b x ≤ key a b q → key a b y < key a b x → dist x q < dist y q)
    (dist_lt_right : ∀ {a b q x y : Plane}, q ≠ a → x ≠ a → y ≠ a →
      dist b q ≤ dist a b → dist b x ≤ dist a b → dist b y ≤ dist a b →
      dist a x = dist a y → key a b q ≤ key a b x → key a b x < key a b y → dist x q < dist y q)
    {A : Finset Plane} {a b : Plane} {T : Finset ℝ} {D : ℝ} {J M : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = D)
    (diam : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (sizeT : T.card ≤ M) (cover : ∀ x ∈ A, dist a x ∈ T ∨ dist b x ∈ T) :
    ∃ C : Finset Plane, C.card ≤ 4*J*M+2 ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ∉ T →
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun s => dist x y < s)).card < J →
      x ∈ C := by
  classical
  have single (c d : Plane) (hd : d ∈ A) (hcd : dist c d = D) :=
    one_pencil (A := A) (c := c) (J := J) (key c d) sizeT
      (fun x hx z hz hxc hzc =>
        key_injective hxc hzc (hcd ▸ diam d hd x hx) (hcd ▸ diam d hd z hz))
      (fun q hq x hx z hz hqc hxc hzc =>
        dist_lt_left hqc hxc hzc (hcd ▸ diam d hd q hq) (hcd ▸ diam d hd x hx)
          (hcd ▸ diam d hd z hz))
      (fun q hq x hx z hz hqc hxc hzc =>
        dist_lt_right hqc hxc hzc (hcd ▸ diam d hd q hq) (hcd ▸ diam d hd x hx)
          (hcd ▸ diam d hd z hz))
  obtain ⟨Ea, ca, hEa⟩ := single a b hb hab
  obtain ⟨Eb, cb, hEb⟩ := single b a ha ((dist_comm b a).trans hab)
  refine ⟨insert a (insert b (Ea ∪ Eb)), ?_, ?_⟩
  · have u := Finset.card_union_le (s := Ea) (t := Eb)
    have i := Finset.card_insert_le b (Ea ∪ Eb)
    have j := Finset.card_insert_le a (insert b (Ea ∪ Eb))
    calc
      _ ≤ 2*J*M + 2*J*M + 2 := by omega
      _ = 4*J*M+2 := by ring
  · intro x hx y hy he hr
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    rcases cover x hx with ht | ht
    · exact Finset.mem_union_left _ (hEa x hx y hy hxa ht he hr)
    · exact Finset.mem_union_right _ (hEb x hx y hy hxb ht he hr)

end Erdos132.H3Extrema


namespace Erdos132.H3Count

open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem fiber_two (A : Finset Plane) {a b : Plane} (hab : a ≠ b) (u : ℝ × ℝ) :
    (A.filter (fun x => (dist x a, dist x b) = u)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
  have H (p : Plane) (hp : p ∈ A.filter (fun t => (dist t a,dist t b)=u)) :
      dist p a = u.1 ∧ dist p b = u.2 := by
    have e := (Finset.mem_filter.mp hp).2
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have e := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := Plane) (by simp) hab hxy (H x hx).1 (H y hy).1 (H z hz).1
      (H x hx).2 (H y hy).2 (H z hz).2
  exact e.elim (Ne.symm hxz) (Ne.symm hyz)

/-- Two distances to distinct anchors specify at most two points of a planar configuration. -/
theorem points_le_distances (A : Finset Plane) (h : 2 ≤ A.card) :
    let L := A.offDiag.image (fun p => dist p.1 p.2)
    A.card ≤ 2 * (L.card + 1)^2 := by
  classical
  let L := A.offDiag.image (fun p => dist p.1 p.2)
  change A.card ≤ 2 * (L.card+1)^2
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
  let S := insert 0 L
  have covers (x y : Plane) (hx : x ∈ A) (hy : y ∈ A) : dist x y ∈ S := by
    by_cases e : x=y
    · simp [S,e]
    · have off : (x,y) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hx,hy,e⟩
      have hm : dist x y ∈ L := Finset.mem_image.mpr ⟨(x,y),off,rfl⟩
      exact Finset.mem_insert_of_mem hm
  let f := fun x : Plane => (dist x a, dist x b)
  have incl (x) (hx : x ∈ A) : f x ∈ S ×ˢ S :=
    Finset.mem_product.mpr ⟨covers x a hx ha,covers x b hx hb⟩
  have sc : S.card ≤ L.card+1 := Finset.card_insert_le _ _
  calc
    A.card = ∑ t ∈ S ×ˢ S, (A.filter (fun x => f x=t)).card :=
      Finset.card_eq_sum_card_fiberwise (f:=f) incl
    _ ≤ ∑ _t ∈ S ×ˢ S, 2 := Finset.sum_le_sum (fun t _ => fiber_two A hab t)
    _ = 2 * (S.card*S.card) := by simp [Nat.mul_comm]
    _ ≤ 2 * (L.card+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul sc sc)

/-- At least J elements have fewer than J strictly larger elements. -/
theorem top_card {L : Finset ℝ} {J : ℕ} (h : J ≤ L.card) :
    J ≤ (L.filter (fun r => (L.filter (fun s => r<s)).card < J)).card := by
  classical
  let U := L.filter (fun r => (L.filter (fun s => r<s)).card < J)
  change J ≤ U.card
  by_contra! small
  have rem : (L \ U).Nonempty := by
    by_contra hn
    have sub : L ⊆ U := by
      intro z hz
      by_contra hu
      exact hn ⟨z,Finset.mem_sdiff.mpr ⟨hz,hu⟩⟩
    exact (Nat.not_le_of_lt small) (h.trans (Finset.card_le_card sub))
  let r := (L \ U).max' rem
  have hr : r ∈ L \ U := (L \ U).max'_mem rem
  have inc : L.filter (fun s => r < s) ⊆ U := by
    intro s hs
    obtain ⟨hs,hrs⟩ := Finset.mem_filter.mp hs
    by_contra hsu
    exact hrs.not_ge ((L \ U).le_max' s (Finset.mem_sdiff.mpr ⟨hs,hsu⟩))
  exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp hr).1, (Finset.card_le_card inc).trans_lt small⟩)

theorem finish {A C : Finset Plane} {T : Finset ℝ} {M J : ℕ}
    (hJ : J = 2*M+1) (hT : T.card ≤ M)
    (hsize : 2 * (J+1)^2 < A.card) (hC : C.card^2 ≤ A.card)
    (hcore : ∀ x ∈ A, ∀ y ∈ A, dist x y ∉ T →
      ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun s => dist x y < s)).card < J → x ∈ C) :
    let mult := fun r : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card / 2
    M ≤ ((A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun r => 1 ≤ mult r ∧ mult r ≤ A.card)).card := by
  classical
  let L := A.offDiag.image (fun p => dist p.1 p.2)
  let mult := fun r : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card / 2
  let R := L.filter (fun r => 1 ≤ mult r ∧ mult r ≤ A.card)
  change M ≤ R.card
  have ha : 2 ≤ A.card := by
    have : 0 < (J+1)^2 := pow_pos (Nat.succ_pos J) _
    omega
  have hL : J ≤ L.card := by
    by_contra! hl
    have small : L.card+1 ≤ J+1 := by omega
    have hi := points_le_distances A ha
    change A.card ≤ 2*(L.card+1)^2 at hi
    have lo := Nat.pow_le_pow_left small 2
    omega
  let U := L.filter (fun r => (L.filter (fun s => r<s)).card < J)
  have hU : J ≤ U.card := top_card hL
  have inc : U \ T ⊆ R := by
    intro r hr
    obtain ⟨hu,ht⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hrL,hrank⟩ := Finset.mem_filter.mp hu
    obtain ⟨⟨x,y⟩,hp,hxy⟩ := Finset.mem_image.mp hrL
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
    let B := A.offDiag.filter (fun p => dist p.1 p.2 = r)
    have hpos : 1 < B.card := by
      exact Finset.one_lt_card.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨hp,hxy⟩,
        (y,x), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy,hx,hne.symm⟩,
        (dist_comm y x).trans hxy⟩, fun e => hne (congrArg Prod.fst e)⟩
    have sub : B ⊆ C ×ˢ C := by
      rintro ⟨p,q⟩ hpq
      obtain ⟨hmem,epq⟩ := Finset.mem_filter.mp hpq
      obtain ⟨pc,qc,_⟩ := Finset.mem_offDiag.mp hmem
      change dist p q = r at epq
      have eqp : dist q p = r := (dist_comm q p).trans epq
      exact Finset.mem_product.mpr ⟨hcore p pc q qc (epq ▸ ht) (epq ▸ hrank),
        hcore q qc p pc (eqp ▸ ht) (eqp ▸ hrank)⟩
    have upper := Finset.card_le_card sub
    rw [Finset.card_product, ← pow_two] at upper
    have : B.card ≤ A.card := upper.trans hC
    apply Finset.mem_filter.mpr
    refine ⟨hrL, ?_⟩
    change 1 ≤ B.card/2 ∧ B.card/2 ≤ A.card
    omega
  have hc := Finset.card_le_card inc
  have hd := Finset.card_le_card_sdiff_add_card (s:=U) (t:=T)
  omega

end Erdos132.H3Count


open Filter
open scoped Classical
open Erdos132

theorem OMA.solution : OMA.R_erdos_132_R3_H2_R1.H3 := by
  classical
  intro M
  let J := 2*M+1
  let K := 4*J*M+2
  filter_upwards [eventually_ge_atTop (2*(J+1)^2 + K^2 + 1)] with n hn
  intro A a b D T hAn ha hb hab diam _middle hT cover
  obtain ⟨C, hC, hcore⟩ := H3Extrema.common_core (J := J) (M := M)
    H3Geometry.key H3Geometry.key_injective H3Geometry.dist_lt_left H3Geometry.dist_lt_right
    ha hb hab diam hT cover
  have large : 2*(J+1)^2 < A.card := by omega
  have ck : C.card ≤ K := hC
  have core_bound := Nat.pow_le_pow_left ck 2
  have core_size : C.card^2 ≤ A.card := by omega
  exact H3Count.finish (T := T) (J := J) rfl hT large core_size hcore
