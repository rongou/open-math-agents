import OMAStatements.S_mo_324056
import Mathlib.Tactic

open OMA.S_mo_324056

namespace OMA.P_mo_324056

variable {F : Type} [Field F] [LinearOrder F] [IsOrderedRing F]

abbrev Roots (F : Type) [Field F] [LinearOrder F] :=
  ∀ a : F, 0 ≤ a → ∃ r : F, 0 ≤ r ∧ r * r = a

theorem norm_nonneg (p : F × F) : 0 ≤ normSq p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

noncomputable def len (h : Roots F) (p : F × F) : F :=
  Classical.choose (h _ (norm_nonneg p))

theorem len_nonneg (h : Roots F) (p : F × F) : 0 ≤ len h p :=
  (Classical.choose_spec (h _ (norm_nonneg p))).1

theorem len_sq (h : Roots F) (p : F × F) : len h p ^ 2 = normSq p := by
  unfold len
  simpa only [pow_two] using (Classical.choose_spec (h _ (norm_nonneg p))).2

theorem triangle (h : Roots F) (p q : F × F) :
    len h (p + q) ≤ len h p + len h q := by
  let a := len h p
  let b := len h q
  let dot := p.1 * q.1 + p.2 * q.2
  have ha : 0 ≤ a := len_nonneg h p
  have hb : 0 ≤ b := len_nonneg h q
  have hd : dot ^ 2 ≤ (a * b) ^ 2 := by
    have he : (a * b) ^ 2 - dot ^ 2 = (p.1 * q.2 - p.2 * q.1) ^ 2 := by
      change (len h p * len h q) ^ 2 - dot ^ 2 = _
      rw [mul_pow, len_sq, len_sq]
      unfold dot normSq
      ring
    linarith [sq_nonneg (p.1 * q.2 - p.2 * q.1)]
  have hdot : dot ≤ a * b := by
    by_contra! hn
    exact (not_lt_of_ge hd) ((sq_lt_sq₀ (mul_nonneg ha hb)
      ((mul_nonneg ha hb).trans hn.le)).2 hn)
  apply (sq_le_sq₀ (len_nonneg h _) (add_nonneg ha hb)).1
  rw [len_sq]
  have he : normSq (p + q) = a ^ 2 + b ^ 2 + 2 * dot := by
    change _ = len h p ^ 2 + len h q ^ 2 + _
    rw [len_sq, len_sq]
    simp only [normSq, Prod.fst_add, Prod.snd_add, dot]
    ring
  rw [he]
  change a ^ 2 + b ^ 2 + 2 * dot ≤ (a + b) ^ 2
  nlinarith only [hdot]

theorem len_sub_neg (h : Roots F) (p q : F × F) :
    len h (p - q) = len h (q - p) := by
  apply le_antisymm <;>
    apply (sq_le_sq₀ (len_nonneg h _) (len_nonneg h _)).1 <;>
    rw [len_sq, len_sq] <;>
    simp only [normSq, Prod.fst_sub, Prod.snd_sub] <;> nlinarith only

theorem len_sub_bound (h : Roots F) (p q : F × F) :
    len h p ≤ len h q + len h (p - q) := by
  simpa only [add_sub_cancel] using triangle h q (p - q)

theorem disk_iff (h : Roots F) {p q : F × F} {d : F} (hd : 0 ≤ d) :
    p ∈ openDisk q d ↔ len h (p - q) < d := by
  rw [← sq_lt_sq₀ (len_nonneg h _) hd, len_sq, pow_two]
  rfl

theorem arc_eqs (z : F × F) {R r t : F} (hR : R ≠ 0)
    (hz : normSq z = R * R) :
    normSq (circleArcPt z R r t) = r * r ∧
    distSq (circleArcPt z R r t) z = (r - R)^2 + 4*r*R*t^2/(1+t*t) ∧
    distSq (circleArcPt z R r t) (circleArcPt z R r (-t)) =
      (4*r*t/(1+t*t))^2 := by
  have ht : 0 < 1 + t*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t)
  have ht' : 1 + (-t)*(-t) = 1 + t*t := by ring
  have hnorm (a b : F) :
      normSq (a*z.1-b*z.2, a*z.2+b*z.1) = (a*a+b*b)*(R*R) := by
    rw [← hz]
    unfold normSq
    ring
  let a := (r/R)*((1-t*t)/(1+t*t))
  let b := (r/R)*((2*t)/(1+t*t))
  have hp : circleArcPt z R r t = (a*z.1-b*z.2, a*z.2+b*z.1) := by
    simp only [circleArcPt]
    apply Prod.ext <;> dsimp [a, b] <;> ring
  have hm : circleArcPt z R r (-t) = (a*z.1+b*z.2, a*z.2-b*z.1) := by
    simp only [circleArcPt, ht']
    apply Prod.ext <;> dsimp [a, b] <;> ring
  have hd : distSq (circleArcPt z R r t) z =
      normSq ((a-1)*z.1-b*z.2, (a-1)*z.2+b*z.1) := by
    rw [hp]
    unfold distSq
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  have hc : distSq (circleArcPt z R r t) (circleArcPt z R r (-t)) =
      normSq (0*z.1-(2*b)*z.2, 0*z.2+(2*b)*z.1) := by
    rw [hp, hm]
    unfold distSq
    congr 1
    apply Prod.ext <;> dsimp <;> ring
  rw [hd, hc, hp, hnorm, hnorm, hnorm]
  dsimp [a, b]
  constructor
  · field_simp [hR, ht.ne'] <;> ring
  constructor <;> field_simp [hR, ht.ne'] <;> ring

end OMA.P_mo_324056

open OMA.P_mo_324056

theorem OMA.solution : type_of% @OMA.S_mo_324056.main := by
  intro F _ _ _ h K rot closed
  have arc (z : F × F) (R d : F) (hR : 0 < R) (hz : normSq z = R*R)
      (bd : IsBoundaryPt K z) (hd : 0 < d) (hdR : d ≤ R) :
      ∃ r u : F, 0 < r ∧ 0 < u ∧
        (∀ t : F, -u ≤ t → t ≤ u → circleArcPt z R r t ∈ openDisk z d \ K) ∧
        d*d < distSq (circleArcPt z R r u) (circleArcPt z R r (-u)) := by
    obtain ⟨w, hw, hwK⟩ := (bd (d/16) (by positivity)).2
    let r := len h w
    let u := d/(3*R)
    have hr0 : 0 ≤ r := len_nonneg h w
    have hrw : normSq w = r*r := by simpa [r, pow_two] using (len_sq h w).symm
    have hRz : len h z = R := by
      apply le_antisymm
      · apply (sq_le_sq₀ (len_nonneg h _) hR.le).1
        rw [len_sq, hz, pow_two]
      · apply (sq_le_sq₀ hR.le (len_nonneg h _)).1
        rw [len_sq, hz, pow_two]
    have he := (disk_iff h (by positivity : 0 ≤ d/16)).1 hw
    have hwz := len_sub_bound h w z
    have hzw := len_sub_bound h z w
    rw [len_sub_neg h z w] at hzw
    rw [hRz] at hwz hzw
    change r ≤ _ at hwz
    change R ≤ r + _ at hzw
    have hnear₁ : r - R < d/16 := by linarith
    have hnear₂ : -(d/16) < r - R := by linarith
    have hrlo : 15*R/16 ≤ r := by linarith
    have hrhi : r ≤ 17*R/16 := by linarith
    have hr : 0 < r := by linarith
    have hu : 0 < u := by dsimp [u]; positivity
    have huR : R*u = d/3 := by dsimp [u]; field_simp [hR.ne'] <;> ring
    have hule : u ≤ 1/3 := by
      apply (div_le_iff₀ (show 0 < 3*R by positivity)).2
      linarith
    refine ⟨r, u, hr, hu, ?_, ?_⟩
    · intro t ht₁ ht₂
      obtain ⟨hn, hdist, _⟩ := arc_eqs z hR.ne' hz (r := r) (t := t)
      refine ⟨?_, fun hk => hwK (rot _ _ (hn.trans hrw.symm) hk)⟩
      change distSq _ _ < _
      rw [hdist]
      have hts : t^2 ≤ u^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht₂) (show 0 ≤ u+t by linarith)]
      have herr : (r-R)^2 < (d/16)^2 := by
        nlinarith only [mul_pos (sub_pos.mpr hnear₁)
          (show 0 < d/16+(r-R) by linarith)]
      have hb : 4*r*R*t^2/(1+t*t) ≤ 4*r*R*u^2 := by
        apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t))).2
        calc
          _ ≤ 4*r*R*u^2 := mul_le_mul_of_nonneg_left hts (by positivity)
          _ ≤ _ := by
            have hn := mul_nonneg (show 0 ≤ 4*r*R*u^2 by positivity) (mul_self_nonneg t)
            nlinarith only [hn]
      have hb' : 4*r*R*u^2 ≤ 17/4*(R*u)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hrhi
          (show 0 ≤ 4*R*u^2 by positivity)]
      rw [huR] at hb'
      nlinarith only [herr, hb, hb', sq_pos_of_pos hd]
    · rw [(arc_eqs z hR.ne' hz (r := r) (t := u)).2.2, ← pow_two d]
      apply (sq_lt_sq₀ hd.le (by positivity)).2
      apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg u))).2
      have hus : u*u ≤ (1/3:F)^2 := by
        simpa [pow_two] using (sq_le_sq₀ hu.le (by positivity : 0 ≤ (1/3:F))).2 hule
      have hupper := mul_le_mul_of_nonneg_left hus hd.le
      have hlower := mul_le_mul_of_nonneg_right hrlo (show 0 ≤ 4*u by positivity)
      nlinarith only [hupper, hlower, huR, hd]
  refine ⟨arc, ?_, ?_⟩
  · intro cap z R d hR hz bd hd hdR
    obtain ⟨r, u, hr, hu, hsub, hch⟩ := arc z R d hR hz bd hd hdR
    have hopen : IsPlaneOpen (openDisk z d \ K) := by
      intro w hw
      obtain ⟨e, he, hes⟩ := closed w hw.2
      have hw' := (disk_iff h hd.le).1 hw.1
      have hg : 0 < d - len h (w-z) := sub_pos.mpr hw'
      let ε := min e (d - len h (w-z))
      have hε : 0 < ε := lt_min he hg
      refine ⟨ε, hε, ?_⟩
      intro v hv
      have hv' := (disk_iff h hε.le).1 hv
      have hv₁ : len h (v-w) < e := hv'.trans_le (min_le_left _ _)
      have hv₂ : len h (v-w) < d - len h (w-z) := hv'.trans_le (min_le_right _ _)
      have ht := triangle h (v-w) (w-z)
      rw [sub_add_sub_cancel] at ht
      exact ⟨(disk_iff h hd.le).2 (by linarith), hes ((disk_iff h he.le).2 hv₁)⟩
    have hlow : d/4 ≤ cap.α (openDisk z d \ K) := by
      rw [cap.alpha_eq_gamma_open _ hopen]
      exact (cap.gamma_arc_ge z R r u d hR hr hu hd hch.le).trans
        (cap.gamma_mono (fun _ ⟨t, ht₁, ht₂, hw⟩ => hw ▸ hsub t ht₁ ht₂))
    refine ⟨hlow, ?_⟩
    apply (div_le_iff₀ (show 0 < cap.α (openDisk z d \ K) by linarith)).2
    have hupper := (cap.alpha_mono
      (show openDisk z d \ planeInterior K ⊆ openDisk z d from fun _ hv => hv.1)).trans
        (cap.alpha_disk_le z d hd)
    linarith
  · intro d hd
    classical
    by_cases H : ∃ w : F × F, (d/2)*(d/2) < normSq w ∧ normSq w < d*d ∧ w ∉ K
    · obtain ⟨w, hw₁, hw₂, hwK⟩ := H
      let r := len h w
      have hrw : r^2 = normSq w := len_sq h w
      have h₁ : d/2 < r := (sq_lt_sq₀ (by positivity) (len_nonneg h w)).1
        (by rw [hrw, pow_two]; exact hw₁)
      have h₂ : r < d := (sq_lt_sq₀ (len_nonneg h w) hd.le).1
        (by rw [hrw, pow_two]; exact hw₂)
      refine Or.inl ⟨r, h₁, h₂, ?_⟩
      intro v hv
      refine ⟨?_, fun hvK => hwK (rot _ _ (hv.trans (by simpa [pow_two] using hrw)) hvK)⟩
      change distSq v (0, 0) < d*d
      have hvd : distSq v (0, 0) = normSq v := by simp [distSq, normSq]
      rw [hvd, hv]
      simpa [pow_two] using (sq_lt_sq₀ (len_nonneg h w) hd.le).2 h₂
    · refine Or.inr ?_
      intro w hw₁ hw₂
      have h₁ : d/2 < len h w := (sq_lt_sq₀ (by positivity) (len_nonneg h w)).1
        (by rw [len_sq, pow_two]; exact hw₁)
      have h₂ : len h w < d := (sq_lt_sq₀ (len_nonneg h w) hd.le).1
        (by rw [len_sq, pow_two]; exact hw₂)
      let e := min (len h w - d/2) (d - len h w)
      have he : 0 < e := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
      refine ⟨e, he, ?_⟩
      intro v hv
      have hv' := (disk_iff h he.le).1 hv
      have hv₁ := hv'.trans_le (min_le_left (len h w - d/2) (d - len h w))
      have hv₂ := hv'.trans_le (min_le_right (len h w - d/2) (d - len h w))
      have hb₁ := len_sub_bound h w v
      rw [len_sub_neg h w v] at hb₁
      have hb₂ := len_sub_bound h v w
      by_contra hvK
      apply H
      refine ⟨v, ?_, ?_, hvK⟩
      · rw [← len_sq h v, ← pow_two]
        exact (sq_lt_sq₀ (by positivity : 0 ≤ d/2) (len_nonneg h v)).2 (by linarith)
      · rw [← len_sq h v, ← pow_two]
        exact (sq_lt_sq₀ (len_nonneg h v) hd.le).2 (by linarith)
