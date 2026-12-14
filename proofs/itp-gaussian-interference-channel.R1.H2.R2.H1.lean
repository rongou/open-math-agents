import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R2

/-!
Use coordinates w, wc, wp, wC and wP for each of the at most ten phases.
The weighted Gaussian log bounds are continuous even at w = 0. A limiting
zero-weight phase can discard its residual energy, without affecting its rate.
The resulting compact parameter boxes and finite constraint lists show that
the coded region is closed. Elementary logarithmic estimates bound both rates.
-/


open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators Topology
open Filter

namespace GaussianCompact

private noncomputable def cap (x : ℝ) : ℝ := (1/2:ℝ) * log2 (1+x)

private noncomputable def perspective (w noise signal : ℝ) : ℝ :=
  (w * Real.log (w + noise + signal) - w * Real.log (w + noise)) / (2 * Real.log 2)

private theorem continuous_weight_log {X : Type*} [TopologicalSpace X] {w x : X → ℝ}
    (hw : Continuous w) (hx : Continuous x) (hw₀ : ∀ z, 0 ≤ w z) (hx₀ : ∀ z, 0 ≤ x z) :
    Continuous (fun z => w z * Real.log (w z+x z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : w z+x z=0
  · have hwz : w z=0 := by linarith [hw₀ z,hx₀ z]
    change Tendsto _ (𝓝 z) (𝓝 (w z * Real.log (w z+x z)))
    rw [hwz,zero_mul]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have major := ((Real.continuous_mul_log.comp (hw.add hx)).norm.tendsto z)
    apply squeeze_zero (fun t => norm_nonneg _) (g:=fun t => ‖(w t+x t)*Real.log (w t+x t)‖) ?_ ?_
    · intro t
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw₀ t),abs_of_nonneg (add_nonneg (hw₀ t) (hx₀ t))]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hx₀ t)) (abs_nonneg _)
    · simpa only [Function.comp_apply,Pi.add_apply,hz,zero_mul,norm_zero] using major
  · exact hw.continuousAt.mul ((hw.add hx).continuousAt.log hz)

private theorem continuous_perspective {X : Type*} [TopologicalSpace X] {w n s : X → ℝ}
    (hw : Continuous w) (hn : Continuous n) (hs : Continuous s)
    (hw₀ : ∀ z, 0≤w z) (hn₀ : ∀ z, 0≤n z) (hs₀ : ∀ z, 0 ≤ s z) :
    Continuous (fun z => perspective (w z) (n z) (s z)) := by
  have a := continuous_weight_log hw (hn.add hs) hw₀ (fun z => add_nonneg (hn₀ z) (hs₀ z))
  have b := continuous_weight_log hw hn hw₀ hn₀
  simpa only [perspective,Pi.add_apply,Pi.sub_apply,← add_assoc] using (a.sub b).div_const (2*Real.log 2)

private theorem perspective_scale {w n s : ℝ} (hw : 0 ≤ w) (hn : 0 ≤ n) (hs : 0 ≤ s) :
    perspective w (w*n) (w*s) = w * cap (s/(1+n)) := by
  rcases hw.eq_or_lt with he | hp
  · subst w; simp [perspective]
  have hn' : 0 < 1+n := by linarith
  have hs' : 0 < 1+n+s := by linarith
  have eq : 1 + s/(1+n) = (1+n+s)/(1+n) := by field_simp
  simp only [perspective,cap,log2,eq,show w+w*n=w*(1+n) by ring,
    show w*(1+n)+w*s=w*(1+n+s) by ring,Real.log_mul hp.ne' hn'.ne',
    Real.log_mul hp.ne' hs'.ne',Real.log_div hs'.ne' hn'.ne']
  ring

private noncomputable def vector (a b c p C P : ℝ) (A B : ℝ → ℝ) : Fin 9 → ℝ :=
  ![-(c+p), -(C+P), A (c+p), B (C+P),
    A (c+p+a^2*C)+B P, A p+B (C+P+b^2*c), A (p+a^2*C)+B (P+b^2*c),
    A (c+p+a^2*C)+A p+B (P+b^2*c), B (C+P+b^2*c)+B P+A (p+a^2*C)]

private noncomputable def raw (a b c p C P : ℝ) : Fin 9 → ℝ :=
  vector a b c p C P (fun z => cap (z/(1+a^2*P))) (fun z => cap (z/(1+b^2*p)))

private noncomputable def mass (a b w c p C P : ℝ) : Fin 9 → ℝ :=
  vector a b c p C P (perspective w (a^2*P)) (perspective w (b^2*p))

private noncomputable def lower (P₁ P₂ : ℝ) (r : ℝ × ℝ) : Fin 9 → ℝ :=
  ![-P₁,-P₂,r.1,r.2,r.1+r.2,r.1+r.2,r.1+r.2,2*r.1+r.2,r.1+2*r.2]

private theorem mass_scaling (a b : ℝ) {w c p C P : ℝ}
    (hw : 0≤w) (hc : 0≤c) (hp : 0≤p) (hC : 0≤C) (hP : 0≤P) (j : Fin 9) :
    mass a b w (w*c) (w*p) (w*C) (w*P) j = w * raw a b c p C P j := by
  have A {x : ℝ} (hx : 0≤x) :
      perspective w (a^2*(w*P)) (w*x) = w*cap (x/(1+a^2*P)) := by
    rw [show a^2*(w*P)=w*(a^2*P) by ring]; exact perspective_scale hw (by positivity) hx
  have B {x : ℝ} (hx : 0≤x) :
      perspective w (b^2*(w*p)) (w*x) = w*cap (x/(1+b^2*p)) := by
    rw [show b^2*(w*p)=w*(b^2*p) by ring]; exact perspective_scale hw (by positivity) hx
  fin_cases j <;> dsimp [mass,raw,vector] <;>
    simp only [show a^2*(w*C)=w*(a^2*C) by ring,show b^2*(w*c)=w*(b^2*c) by ring,← mul_add] <;>
    try simp (disch := positivity) only [A,B]
  all_goals ring

private theorem mass_recover (a b : ℝ) {w c p C P : ℝ}
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hp : 0 ≤ p) (hC : 0 ≤ C) (hP : 0 ≤ P) (j : Fin 9) :
    mass a b w c p C P j ≤ w * raw a b (c/w) (p/w) (C/w) (P/w) j := by
  rcases hw.eq_or_lt with he | hw'
  · subst w
    fin_cases j <;> dsimp [mass,vector,perspective] <;> simp <;> linarith
  · have cancel (t : ℝ) : w*(t/w)=t := by field_simp
    simpa only [cancel] using (mass_scaling a b hw'.le (div_nonneg hc hw'.le)
      (div_nonneg hp hw'.le) (div_nonneg hC hw'.le) (div_nonneg hP hw'.le) j).le

private theorem neg_sum_iff {k : ℕ} (L : ℝ) (w c p : Fin k → ℝ) :
    (-L ≤ ∑ i,w i * -(c i+p i)) ↔ ∑ i,w i * (c i+p i) ≤ L := by
  simp only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff]

private theorem raw_encode {a b P₁ P₂ : ℝ} {r : ℝ × ℝ}
    (h : InGaussianHKRegion a b P₁ P₂ r.1 r.2) :
    ∃ (k : Fin 11) (w c p C P : Fin k.val → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i,w i)=1 ∧ (∀ i, 0 ≤ c i ∧ 0 ≤ p i ∧ 0 ≤ C i ∧ 0 ≤ P i) ∧
      (∀ j, lower P₁ P₂ r j ≤ ∑ i,w i * raw a b (c i) (p i) (C i) (P i) j) := by
  obtain ⟨_,_,k,hk,w,c,p,C,P,hw,hws,hpos,hp,hP,b1,b2,b3,b4,b5,b6,b7⟩ :=
    (OMA.R_itp_gaussian_interference_channel_R1.hk_ten_phases a b P₁ P₂ r).mp h
  refine ⟨⟨k,by omega⟩,w,c,p,C,P,fun i => (hw i).le,hws,hpos,?_⟩
  intro j
  fin_cases j
  · exact (neg_sum_iff _ _ _ _).mpr hp
  · exact (neg_sum_iff _ _ _ _).mpr hP
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7

private theorem raw_decode {a b P₁ P₂ : ℝ} {r : ℝ × ℝ}
    (h₁ : 0≤r.1) (h₂ : 0≤r.2) {k : ℕ} (w c p C P : Fin k → ℝ)
    (hw : ∀ i, 0≤w i) (hws : ∑ i,w i=1)
    (hpos : ∀ i, 0≤c i ∧ 0≤p i ∧ 0≤C i ∧ 0≤P i)
    (h : ∀ j, lower P₁ P₂ r j ≤ ∑ i,w i * raw a b (c i) (p i) (C i) (P i) j) :
    InGaussianHKRegion a b P₁ P₂ r.1 r.2 := by
  refine ⟨h₁,h₂,k,w,c,p,C,P,hw,hws,hpos,?_,?_,h 2,h 3,h 4,h 5,h 6,h 7,h 8⟩
  · exact (neg_sum_iff _ _ _ _).mp (h 0)
  · exact (neg_sum_iff _ _ _ _).mp (h 1)

private noncomputable def bound (P₁ P₂ : ℝ) := max 1 (max P₁ P₂)

private abbrev Box (P₁ P₂ : ℝ) (k : ℕ) := Fin k → Fin 5 → Set.Icc (0:ℝ) (bound P₁ P₂)

private noncomputable def stats {P₁ P₂ : ℝ} {k : ℕ} (a b : ℝ) (z : Box P₁ P₂ k)
    (i : Fin k) (j : Fin 9) :=
  mass a b (z i 0) (z i 1) (z i 2) (z i 3) (z i 4) j

private def feasible {P₁ P₂ : ℝ} {k : ℕ} (a b : ℝ) (z : Box P₁ P₂ k) (r : ℝ × ℝ) : Prop :=
  (∑ i,(z i 0:ℝ))=1 ∧ ∀ j, lower P₁ P₂ r j ≤ ∑ i,stats a b z i j

private theorem budget_individual {k : ℕ} {w c p : Fin k → ℝ} {L : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i,w i*(c i+p i) ≤ L) (i : Fin k) :
    w i * c i ≤ L ∧ w i * p i ≤ L := by
  have total : w i*(c i+p i) ≤ L := (Finset.single_le_sum (f:=fun i => w i*(c i+p i))
    (fun j _ => mul_nonneg (hw j) (add_nonneg (hc j) (hp j))) (Finset.mem_univ i)).trans h
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp i)) (hw i)).trans total,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hc i)) (hw i)).trans total⟩

private theorem feasible_iff (a b P₁ P₂ : ℝ) (r : ℝ × ℝ) :
    InGaussianHKRegion a b P₁ P₂ r.1 r.2 ↔
      0≤r.1 ∧ 0≤r.2 ∧ ∃ (k : Fin 11) (z : Box P₁ P₂ k.val), feasible a b z r := by
  constructor
  · intro h
    obtain ⟨k,w,c,p,C,P,hw,hws,hpos,hj⟩ := raw_encode h
    have B₁ : P₁ ≤ bound P₁ P₂ := (le_max_left P₁ P₂).trans (le_max_right _ _)
    have B₂ : P₂ ≤ bound P₁ P₂ := (le_max_right P₁ P₂).trans (le_max_right _ _)
    have wB (i) : w i ≤ bound P₁ P₂ := by
      have wi := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => hw j) (Finset.mem_univ i)
      rw [hws] at wi
      exact wi.trans (le_max_left _ _)
    have bs₁ : ∑ i,w i*(c i+p i) ≤ P₁ := (neg_sum_iff _ _ _ _).mp (hj 0)
    have bs₂ : ∑ i,w i*(C i+P i) ≤ P₂ := (neg_sum_iff _ _ _ _).mp (hj 1)
    have cp := budget_individual hw (fun i => (hpos i).1) (fun i => (hpos i).2.1) bs₁
    have CP := budget_individual hw (fun i => (hpos i).2.2.1) (fun i => (hpos i).2.2.2) bs₂
    let z : Box P₁ P₂ k.val := fun i =>
      ![⟨w i,hw i,wB i⟩,⟨w i*c i,mul_nonneg (hw i) (hpos i).1,(cp i).1.trans B₁⟩,
        ⟨w i*p i,mul_nonneg (hw i) (hpos i).2.1,(cp i).2.trans B₁⟩,
        ⟨w i*C i,mul_nonneg (hw i) (hpos i).2.2.1,(CP i).1.trans B₂⟩,
        ⟨w i*P i,mul_nonneg (hw i) (hpos i).2.2.2,(CP i).2.trans B₂⟩]
    refine ⟨h.1,h.2.1,k,z,hws,fun j => (hj j).trans_eq ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    exact (mass_scaling a b (hw i) (hpos i).1 (hpos i).2.1 (hpos i).2.2.1 (hpos i).2.2.2 j).symm
  · rintro ⟨hr₁,hr₂,k,z,hws,hj⟩
    let w := fun i => (z i 0:ℝ)
    let X := fun (t : Fin 5) i => (z i t:ℝ)/w i
    have hn (t i) : 0 ≤ X t i := div_nonneg (z i t).2.1 (z i 0).2.1
    apply raw_decode hr₁ hr₂ w (X 1) (X 2) (X 3) (X 4) (fun i => (z i 0).2.1) hws
      (fun i => ⟨hn _ _,hn _ _,hn _ _,hn _ _⟩)
    intro j
    apply (hj j).trans (Finset.sum_le_sum ?_)
    intro i _
    exact mass_recover a b (z i 0).2.1 (z i 1).2.1 (z i 2).2.1 (z i 3).2.1 (z i 4).2.1 j

private theorem coord_cont {P₁ P₂ : ℝ} {k : ℕ} (i : Fin k) (t : Fin 5) :
    Continuous (fun z : Box P₁ P₂ k => (z i t : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply t).comp (continuous_apply i))

private theorem stats_cont {P₁ P₂ : ℝ} {k : ℕ} (a b : ℝ) (i : Fin k) (j : Fin 9) :
    Continuous (fun z : Box P₁ P₂ k => stats a b z i j) := by
  let T (t : Fin 5) (z : Box P₁ P₂ k) := (z i t : ℝ)
  have hc : ∀ t, Continuous (T t) := coord_cont i
  have hn : ∀ t z, 0 ≤ T t z := fun t z => (z i t).2.1
  let A (f : Box P₁ P₂ k → ℝ) := fun z => perspective (T 0 z) (a^2*T 4 z) (f z)
  let B (f : Box P₁ P₂ k → ℝ) := fun z => perspective (T 0 z) (b^2*T 2 z) (f z)
  have cA (f) (cf : Continuous f) (nf : ∀ z,0 ≤ f z) : Continuous (A f) :=
    continuous_perspective (hc 0) (continuous_const.mul (hc 4)) cf (hn 0)
      (fun z => mul_nonneg (sq_nonneg a) (hn _ z)) nf
  have cB (f) (cf : Continuous f) (nf : ∀ z,0 ≤ f z) : Continuous (B f) :=
    continuous_perspective (hc 0) (continuous_const.mul (hc 2)) cf (hn 0)
      (fun z => mul_nonneg (sq_nonneg b) (hn _ z)) nf
  have aCP := cA (fun z => T 1 z + T 2 z) ((hc 1).add (hc 2)) (fun z => add_nonneg (hn _ z) (hn _ z))
  have bCP := cB (fun z => T 3 z + T 4 z) ((hc 3).add (hc 4)) (fun z => add_nonneg (hn _ z) (hn _ z))
  have ap := cA _ (hc 2) (hn 2)
  have bp := cB _ (hc 4) (hn 4)
  have apC := cA (fun z => T 2 z + a^2*T 3 z)
    ((hc 2).add (continuous_const.mul (hc 3))) (fun z => add_nonneg (hn _ z) (mul_nonneg (sq_nonneg _) (hn _ z)))
  have bPc := cB (fun z => T 4 z + b^2*T 1 z)
    ((hc 4).add (continuous_const.mul (hc 1))) (fun z => add_nonneg (hn _ z) (mul_nonneg (sq_nonneg _) (hn _ z)))
  have acpC := cA (fun z => T 1 z + T 2 z + a^2*T 3 z)
    (((hc 1).add (hc 2)).add (continuous_const.mul (hc 3)))
    (fun z => add_nonneg (add_nonneg (hn _ z) (hn _ z)) (mul_nonneg (sq_nonneg _) (hn _ z)))
  have bCPc := cB (fun z => T 3 z + T 4 z + b^2*T 1 z)
    (((hc 3).add (hc 4)).add (continuous_const.mul (hc 1)))
    (fun z => add_nonneg (add_nonneg (hn _ z) (hn _ z)) (mul_nonneg (sq_nonneg _) (hn _ z)))
  fin_cases j
  · exact ((hc 1).add (hc 2)).neg
  · exact ((hc 3).add (hc 4)).neg
  · exact aCP
  · exact bCP
  · exact acpC.add bp
  · exact ap.add bCPc
  · exact apC.add bPc
  · exact (acpC.add ap).add bPc
  · exact (bCPc.add bp).add apC

private theorem fixed_closed (a b P₁ P₂ : ℝ) (k : ℕ) :
    IsClosed {r : ℝ × ℝ | ∃ z : Box P₁ P₂ k, feasible a b z r} := by
  let E := {v : Box P₁ P₂ k × (ℝ × ℝ) | feasible a b v.1 v.2}
  have eq : {r : ℝ × ℝ | ∃ z : Box P₁ P₂ k, feasible a b z r} = Prod.snd '' E := by
    ext r
    constructor
    · rintro ⟨z,hz⟩; exact ⟨(z,r),hz,rfl⟩
    · rintro ⟨⟨z,r⟩,hz,rfl⟩; exact ⟨z,hz⟩
  rw [eq]
  apply isClosedMap_snd_of_compactSpace
  change IsClosed ({v : Box P₁ P₂ k × (ℝ × ℝ) | ∑ i,(v.1 i 0:ℝ)=1} ∩
    {v | ∀ j, lower P₁ P₂ v.2 j ≤ ∑ i,stats a b v.1 i j})
  apply IsClosed.inter
  · exact isClosed_eq (continuous_finsetSum _ (fun i _ => (coord_cont i 0).comp continuous_fst)) continuous_const
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_le
    · fin_cases j <;> dsimp [lower] <;> fun_prop
    · exact continuous_finsetSum _ (fun i _ => (stats_cont a b i j).comp continuous_fst)

theorem hk_closed (a b P₁ P₂ : ℝ) :
    IsClosed {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2} := by
  have eq : {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2} =
      {r | 0 ≤ r.1} ∩ {r | 0 ≤ r.2} ∩
        ⋃ k : Fin 11, {r | ∃ z : Box P₁ P₂ k.val, feasible a b z r} := by
    ext r
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion,feasible_iff]
    tauto
  rw [eq]
  exact ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_iUnion_of_finite (fun k => fixed_closed a b P₁ P₂ k.val))

private theorem rate_bound {k : ℕ} (w s n : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i) (hn : ∀ i, 0 ≤ n i) {L : ℝ}
    (ht : ∑ i,w i*s i ≤ L) :
    ∑ i,w i * cap (s i/(1+n i)) ≤ L/(2*Real.log 2) := by
  have K : 0 ≤ 2*Real.log 2 := by positivity
  calc ∑ i,w i * cap (s i/(1+n i))
      ≤ ∑ i,w i * (s i/(2*Real.log 2)) := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw i)
          have d : 0 < 1+n i := by linarith [hn i]
          have e : 0 ≤ s i/(1+n i) := div_nonneg (hs i) d.le
          have b := Real.log_le_sub_one_of_pos (show 0 < 1+s i/(1+n i) by linarith)
          have u : s i/(1+n i) ≤ s i := (div_le_iff₀ d).mpr (by nlinarith [mul_nonneg (hs i) (hn i)])
          calc cap (s i/(1+n i)) = Real.log (1+s i/(1+n i))/(2*Real.log 2) := by unfold cap log2; ring
               _ ≤ s i/(2*Real.log 2) := div_le_div_of_nonneg_right (by linarith) K
    _ = (∑ i,w i*s i)/(2*Real.log 2) := by simp only [← mul_div_assoc,Finset.sum_div]
    _ ≤ L/(2*Real.log 2) := div_le_div_of_nonneg_right ht K

theorem hk_compact (a b P₁ P₂ : ℝ) :
    IsCompact {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2} := by
  apply (isCompact_Icc (a:=((0,0):ℝ × ℝ))
    (b:=(P₁/(2*Real.log 2),P₂/(2*Real.log 2)))).of_isClosed_subset (hk_closed a b P₁ P₂)
  intro r h
  obtain ⟨h₁,h₂,k,w,c,p,C,P,hw,_,hpos,hp,hP,b1,b2,_⟩ := h
  refine ⟨⟨h₁,h₂⟩,⟨b1.trans ?_,b2.trans ?_⟩⟩
  · exact rate_bound w (fun i => c i+p i) (fun i => a^2*P i) hw
      (fun i => add_nonneg (hpos i).1 (hpos i).2.1)
      (fun i => mul_nonneg (sq_nonneg a) (hpos i).2.2.2) hp
  · exact rate_bound w (fun i => C i+P i) (fun i => b^2*p i) hw
      (fun i => add_nonneg (hpos i).2.2.1 (hpos i).2.2.2)
      (fun i => mul_nonneg (sq_nonneg b) (hpos i).2.1) hP

end GaussianCompact

private theorem hk_convex : ∀ a b P₁ P₂ : ℝ,
    Convex ℝ {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2} := by
  intro a b P₁ P₂ x hx y hy s t hs ht hst
  obtain ⟨hx1,hx2,m,w,c,p,C,P,hw,hws,hpos,hp,hP,x1,x2,x3,x4,x5,x6,x7⟩ := hx
  obtain ⟨hy1,hy2,n,v,d,q,D,Q,hv,hvs,hpos',hq,hQ,y1,y2,y3,y4,y5,y6,y7⟩ := hy
  let W := Fin.append (fun i => s * w i) (fun j => t * v j)
  have mix {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) :
      s*a+t*c ≤ s*b+t*d := add_le_add (mul_le_mul_of_nonneg_left h hs) (mul_le_mul_of_nonneg_left h' ht)
  have power {a b M : ℝ} (h : a≤M) (h' : b≤M) : s*a+t*b≤M := by
    calc s*a+t*b ≤ s*M+t*M := mix h h'
         _ = M := by rw [← add_mul, hst, one_mul]
  refine ⟨add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1),
    add_nonneg (mul_nonneg hs hx2) (mul_nonneg ht hy2), m+n,W,
    Fin.append c d,Fin.append p q,Fin.append C D,Fin.append P Q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fin.forall_fin_add]
    simp only [W, Fin.append_left, Fin.append_right]
    exact ⟨fun i => mul_nonneg hs (hw i), fun j => mul_nonneg ht (hv j)⟩
  · simp only [W,Fin.sum_univ_add,Fin.append_left,Fin.append_right,← Finset.mul_sum,hws,hvs,mul_one,hst]
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left,Fin.append_right] using And.intro hpos hpos'
  all_goals simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    W,Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_assoc,← Finset.mul_sum]
  · exact power hp hq
  · exact power hP hQ
  · exact mix x1 y1
  · exact mix x2 y2
  · convert mix x3 y3 using 1
    ring
  · convert mix x4 y4 using 1
    ring
  · convert mix x5 y5 using 1
    ring
  · convert mix x6 y6 using 1
    ring
  · convert mix x7 y7 using 1
    ring

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R1_H2_R2.H1 := by
  intro a b P₁ P₂
  exact ⟨GaussianCompact.hk_compact a b P₁ P₂,hk_convex a b P₁ P₂⟩
