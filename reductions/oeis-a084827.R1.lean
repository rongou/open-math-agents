import OMAStatements.S_oeis_a084827
import Mathlib

/-!
Exact integer-coordinate packings establish the lower bounds in the entire
85-entry source table. Rational coordinates were selected using the public
Packomania sphere-in-sphere configurations (Eckard Specht and contributors,
https://www.packomania.com/ssp/), then rounded and certified here. For thirteen
spheres the explicit rational icosahedral configuration includes the origin.
Simplex estimates and a Radon partition give exact answers through volume 14.
-/

namespace OMA.R_oeis_a084827_R1

open OMA.S_oeis_a084827

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Triple := ℤ × ℤ × ℤ
/-- Radius of a container whose volume is n times the unit sphere volume. -/
private noncomputable def rad (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ)/3)

private lemma rad_nonneg (n : ℕ) : 0 ≤ rad n := Real.rpow_nonneg (by positivity) _
private lemma rad_cube (n : ℕ) : rad n ^ 3 = n := by
  rw [rad, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
private lemma rad_mono {m n : ℕ} (h : m ≤ n) : rad m ≤ rad n :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

private def normNum (u : Triple) : ℤ := u.1^2 + u.2.1^2 + u.2.2^2
private def diffNum (u v : Triple) : ℤ :=
  (u.1-v.1)^2 + (u.2.1-v.2.1)^2 + (u.2.2-v.2.2)^2
private noncomputable def point (u : Triple) : Space :=
  WithLp.toLp 2 ![(u.1 : ℝ)/100000, (u.2.1 : ℝ)/100000, (u.2.2 : ℝ)/100000]

private theorem point_norm (u : Triple) :
    ‖point u‖^2 = (normNum u : ℝ)/100000^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [point,normNum,Fin.sum_univ_three]
  ring

private theorem point_dist (u v : Triple) :
    dist (point u) (point v) ^ 2 = (diffNum u v : ℝ)/100000^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [point,diffNum,Fin.sum_univ_three,Real.dist_eq,sq_abs]
  ring

private theorem pack_list (n b : ℕ) (ps : List Triple)
    (vol : (100000+b)^3 ≤ n * 100000^3)
    (inside : ps.all (fun u => decide (normNum u ≤ (b:ℤ)^2)) = true)
    (apart : ps.Pairwise (fun u v => 4*100000^2 ≤ diffNum u v)) :
    Packable (rad n) ps.length := by
  refine ⟨fun i => point (ps.get i), ?_, ?_⟩
  · intro i
    have h := of_decide_eq_true ((List.all_eq_true.mp inside) _ (ps.get_mem i))
    have hr : ((100000 + b : ℕ) : ℝ) ^ 3 ≤ (n:ℝ)*100000^3 := by exact_mod_cast vol
    push_cast at hr
    have rn := rad_nonneg n
    have rb : (100000+(b:ℝ))/100000 ≤ rad n := by
      apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) rn
      rw [rad_cube]
      rw [div_pow,div_le_iff₀ (by norm_num)]
      exact hr
    have hf : (normNum (ps.get i):ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast h
    have hh := point_norm (ps.get i)
    have zero : 0 ≤ (b:ℝ) := by positivity
    have : ‖point (ps.get i)‖ ≤ (b:ℝ)/100000 := by nlinarith
    linarith
  · intro i j hij
    have sep (u v : Fin ps.length) (lt : u < v) : 2 ≤ dist (point (ps.get u)) (point (ps.get v)) := by
      have z := List.pairwise_iff_get.mp apart u v lt
      have hz : (4:ℝ)*100000^2 ≤ (diffNum (ps.get u) (ps.get v):ℝ) := by exact_mod_cast z
      have eq := point_dist (ps.get u) (ps.get v)
      have := dist_nonneg (x:=point (ps.get u)) (y:=point (ps.get v))
      nlinarith
    rcases lt_or_gt_of_ne hij with lt|lt
    · exact sep _ _ lt
    · rw [dist_comm]; exact sep _ _ lt

private theorem grow {m n k : ℕ} (hm : m ≤ n) (h : Packable (rad m) k) :
    Packable (rad n) k := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨c,fun i => (hc i).trans (rad_mono hm),hd⟩

private theorem trim {r : ℝ} {j k : ℕ} (hj : j ≤ k) (h : Packable r k) : Packable r j := by
  obtain ⟨c,hc,hd⟩ := h
  exact ⟨fun i => c (Fin.castLE hj i),fun i => hc _,fun i j hij => hd _ _ (fun eq => hij (Fin.ext (congrArg (fun u : Fin k => u.val) eq)))⟩

/-- Move one center farther along its own ray. When the other center is within
two units of the origin, an existing two-unit clearance is preserved. -/
private theorem push_point (x y : Space) (t : ℝ) (ht : 1 ≤ t)
    (hy : ‖y‖ ≤ 2) (hd : 2 ≤ dist x y) : 2 ≤ dist (t • x) y := by
  have old := norm_sub_sq_real x y
  have new := norm_sub_sq_real (t • x) y
  rw [← dist_eq_norm] at old new
  rw [norm_smul_of_nonneg (by linarith : 0 ≤ t),real_inner_smul_left] at new
  have y2 : ‖y‖^2 ≤ 4 := by nlinarith [norm_nonneg y]
  have d2 : 4 ≤ dist x y ^ 2 := by nlinarith
  have core : 0 ≤ ‖x‖^2-2*(inner ℝ x y) := by linarith
  have slack := mul_nonneg (show 0 ≤ t-1 by linarith) core
  have sq := sq_nonneg ((t-1)*‖x‖)
  nlinarith [dist_nonneg (x:=t • x) (y:=y),mul_nonneg (show 0 ≤ t-1 by linarith) (sq_nonneg ‖x‖)]

/-- Centers on the sphere of radius equal to the container radius minus one. -/
private def Surface (n k : ℕ) : Prop :=
  ∃ c : Fin k → Space, (∀ i, ‖c i‖ = rad n - 1) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

private theorem surface_of_pack {n k : ℕ} (hn : n < 27) (hk : 2 ≤ k)
    (pack : Packable (rad n) k) : Surface n k := by
  let r := rad n - 1
  have lt : r < 2 := by
    dsimp [r]
    have h : (n:ℝ) < 27 := by exact_mod_cast hn
    by_contra! high
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith : 3 ≤ rad n) 3
    rw [rad_cube] at this
    norm_num at this
    linarith
  obtain ⟨c,hc,hd⟩ := pack
  have bound (i) : ‖c i‖ ≤ r := by dsimp [r]; linarith [hc i]
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have pos (i) : 0 < ‖c i‖ := by
    obtain ⟨j,ne⟩ := exists_ne i
    by_contra! h
    have e := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have sep := hd j i ne
    rw [e,dist_zero_right] at sep
    linarith [bound j]
  let t (i : Fin k) := r/‖c i‖
  have ge (i) : 1 ≤ t i := (one_le_div (pos i)).mpr (bound i)
  have eq (i) : ‖t i • c i‖ = r := by
    rw [norm_smul_of_nonneg (show 0 ≤ t i by linarith [ge i])]
    exact div_mul_cancel₀ _ (pos i).ne'
  refine ⟨fun i => t i • c i, eq, ?_⟩
  intro i j ne
  have sep := push_point (c i) (c j) (t i) (ge _) ((bound j).trans lt.le) (hd i j ne)
  rw [dist_comm] at sep ⊢
  exact push_point _ _ _ (ge j) (by rw [eq]; exact lt.le) sep
private theorem upper7 : ¬ Packable (rad 7) 2 := by
  rintro ⟨c,hc,hd⟩
  have cut : rad 7 ≤ 1 + 999/1000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [rad_cube]; norm_num
  have bound (i : Fin 2) : ‖c i‖^2 ≤ (999/1000:ℝ)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hc i]) 2
  have sep (i j : Fin 2) (ne : i ≠ j) :
      4 ≤ ‖c i‖^2 - 2*inner ℝ (c i) (c j) + ‖c j‖^2 := by
    rw [← norm_sub_sq_real,← dist_eq_norm]
    nlinarith [hd i j ne]
  have pos := sq_nonneg ‖c 0+c 1‖
  simp only [norm_add_sq_real] at pos
  linarith only [pos,bound 0,bound 1,sep 0 1 (by decide)]

private theorem upper10 : ¬ Packable (rad 10) 3 := by
  rintro ⟨c,hc,hd⟩
  have cut : rad 10 ≤ 1 + 11546/10000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [rad_cube]; norm_num
  have bound (i : Fin 3) : ‖c i‖^2 ≤ (11546/10000:ℝ)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hc i]) 2
  have sep (i j : Fin 3) (ne : i ≠ j) :
      4 ≤ ‖c i‖^2 - 2*inner ℝ (c i) (c j) + ‖c j‖^2 := by
    rw [← norm_sub_sq_real,← dist_eq_norm]
    nlinarith [hd i j ne]
  have pos := sq_nonneg ‖c 0+c 1+c 2‖
  simp only [norm_add_sq_real,inner_add_left] at pos
  linarith only [pos,bound 0,bound 1,bound 2,sep 0 1 (by decide),sep 0 2 (by decide),sep 1 2 (by decide)]

private theorem upper11 : ¬ Packable (rad 11) 4 := by
  rintro ⟨c,hc,hd⟩
  have cut : rad 11 ≤ 1 + 12246/10000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [rad_cube]; norm_num
  have bound (i : Fin 4) : ‖c i‖^2 ≤ (12246/10000:ℝ)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hc i]) 2
  have sep (i j : Fin 4) (ne : i ≠ j) :
      4 ≤ ‖c i‖^2 - 2*inner ℝ (c i) (c j) + ‖c j‖^2 := by
    rw [← norm_sub_sq_real,← dist_eq_norm]
    nlinarith [hd i j ne]
  have pos := sq_nonneg ‖c 0+c 1+c 2+c 3‖
  simp only [norm_add_sq_real,inner_add_left] at pos
  linarith only [pos,bound 0,bound 1,bound 2,bound 3,sep 0 1 (by decide),sep 0 2 (by decide),sep 0 3 (by decide),sep 1 2 (by decide),sep 1 3 (by decide),sep 2 3 (by decide)]
/-- Five centers in three dimensions cannot have all their pairwise inner
products strictly negative. This rules out five unit balls up to volume 14. -/
private theorem upper14 : ¬ Packable (rad 14) 5 := by
  rintro ⟨c,hc,hd⟩
  have cut : rad 14 ≤ 1+(1414:ℝ)/1000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [rad_cube]; norm_num
  have bound (i : Fin 5) : ‖c i‖^2 < 2 := by
    have := pow_le_pow_left₀ (norm_nonneg (c i)) (show ‖c i‖ ≤ 1414/1000 by linarith [hc i]) 2
    linarith
  have neg {i j : Fin 5} (ne : i ≠ j) : inner ℝ (c i) (c j) < 0 := by
    have old := norm_sub_sq_real (c i) (c j)
    rw [← dist_eq_norm] at old
    nlinarith [hd i j ne, bound i, bound j]
  have dep : ¬ AffineIndependent ℝ c := by
    intro ind
    have h := ind.card_le_finrank_succ
    simp at h
    have hdim := Submodule.finrank_le (vectorSpan ℝ (Set.range c))
    rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨I,p,hp,hq⟩ := Convex.radon_partition dep
  have convex (x : Space) : Convex ℝ {v : Space | inner ℝ x v < 0} :=
    convex_halfSpace_lt (innerSL ℝ x).toLinearMap.isLinear _
  have all (i : Fin 5) (hi : i ∈ I) : inner ℝ (c i) p < 0 := by
    apply convexHull_min _ (convex (c i)) hq
    rintro _ ⟨j,hj,rfl⟩
    exact neg (fun e => hj (e ▸ hi))
  have bad : inner ℝ p p < 0 := by
    apply convexHull_min _ (convex p) hp
    rintro _ ⟨i,hi,rfl⟩
    change inner ℝ p (c i) < 0
    rw [real_inner_comm (c i) p]
    exact all i hi
  rw [real_inner_self_eq_norm_sq] at bad
  nlinarith [sq_nonneg ‖p‖]
private def config1 : List Triple :=
  [(0, 0, 0)]

set_option maxRecDepth 16000 in
private theorem pack1 : Packable (rad 1) 1 :=
  pack_list 1 0 config1 (by decide) (by decide) (by decide)

private def config2 : List Triple :=
  [(-100000, 0, 0),
    (100000, 0, 0)]

set_option maxRecDepth 16000 in
private theorem pack2 : Packable (rad 8) 2 :=
  pack_list 8 100000 config2 (by decide) (by decide) (by decide)

private def config3 : List Triple :=
  [(-59467, 103000, 0),
    (-59467, -103000, 0),
    (118934, 0, 0)]

set_option maxRecDepth 16000 in
private theorem pack3 : Packable (rad 11) 3 :=
  pack_list 11 118935 config3 (by decide) (by decide) (by decide)

private def config4 : List Triple :=
  [(0, 0, 125709),
    (-59260, 102641, -41903),
    (-59260, -102641, -41903),
    (118519, 0, -41903)]

set_option maxRecDepth 16000 in
private theorem pack4 : Packable (rad 12) 4 :=
  pack_list 12 125710 config4 (by decide) (by decide) (by decide)

private def config6 : List Triple :=
  [(0, -144021, 0),
    (0, 0, 144021),
    (0, 0, -144021),
    (0, 144021, 0),
    (-144021, 0, 0),
    (144021, 0, 0)]

set_option maxRecDepth 16000 in
private theorem pack6 : Packable (rad 15) 6 :=
  pack_list 15 144022 config6 (by decide) (by decide) (by decide)

private def config7 : List Triple :=
  [(9106, -132528, -90253),
    (157692, -10656, -28496),
    (40280, 153493, -24694),
    (-138476, -73763, 34290),
    (46225, -110545, 106936),
    (-41145, 68519, 139300),
    (-91154, 38901, -126372)]

set_option maxRecDepth 16000 in
private theorem pack7 : Packable (rad 18) 7 :=
  pack_list 18 160601 config7 (by decide) (by decide) (by decide)

private def config8 : List Triple :=
  [(100471, 100965, 84638),
    (142543, -24, -84460),
    (-142282, -305, -84898),
    (271, -142577, -84402),
    (100670, -100437, 85030),
    (-10, 142248, -84956),
    (-100732, -100636, 84720),
    (-100931, 100766, 84328)]

set_option maxRecDepth 16000 in
private theorem pack8 : Packable (rad 19) 8 :=
  pack_list 19 165687 config8 (by decide) (by decide) (by decide)

private def config9 : List Triple :=
  [(-125394, 51406, -110004),
    (63997, 120349, -109031),
    (170891, -27208, -22872),
    (34948, -169929, 19235),
    (-147593, -86078, 35695),
    (-110594, 106223, 83384),
    (90447, 118523, 90769),
    (-3699, -41334, 169544),
    (26997, -71952, -156720)]

set_option maxRecDepth 16000 in
private theorem pack9 : Packable (rad 21) 9 :=
  pack_list 21 174550 config9 (by decide) (by decide) (by decide)

private def config10 : List Triple :=
  [(64167, 89107, -147415),
    (-131565, 63780, -111406),
    (171978, -46092, -45692),
    (-141558, -115277, -21471),
    (-22142, 182308, 7870),
    (41433, -175785, 34226),
    (-152687, 52615, 87789),
    (128814, 86333, 98702),
    (-1731, -43360, 178621),
    (11388, -104418, -150850)]

set_option maxRecDepth 16000 in
private theorem pack10 : Packable (rad 23) 10 :=
  pack_list 23 183817 config10 (by decide) (by decide) (by decide)

private def config12 : List Triple :=
  [(-91346, -56690, -158242),
    (95971, -117196, -116845),
    (-114914, 128404, -83098),
    (188170, 30503, -16118),
    (-57836, -182293, -4739),
    (57836, 182293, 4739),
    (-188170, -30503, 16118),
    (114914, -128404, 83098),
    (-95971, 117196, 116845),
    (91346, 56690, 158242),
    (-60695, -74825, 165274),
    (60695, 74825, -165274)]

set_option maxRecDepth 16000 in
private theorem pack12 : Packable (rad 25) 12 :=
  pack_list 25 191308 config12 (by decide) (by decide) (by decide)

private def config13 : List Triple :=
  [(0, 0, 0),
    (0, -120000, -160000),
    (-120000, -160000, 0),
    (-160000, 0, -120000),
    (0, -120000, 160000),
    (-120000, 160000, 0),
    (160000, 0, -120000),
    (0, 120000, -160000),
    (120000, -160000, 0),
    (-160000, 0, 120000),
    (0, 120000, 160000),
    (120000, 160000, 0),
    (160000, 0, 120000)]

set_option maxRecDepth 16000 in
private theorem pack13 : Packable (rad 27) 13 :=
  pack_list 27 200000 config13 (by decide) (by decide) (by decide)

private def config14 : List Triple :=
  [(-141965, 0, -154634),
    (141965, 0, -154634),
    (0, 141965, -154634),
    (0, -141965, -154634),
    (147831, 147831, -18915),
    (-147831, 147831, -18915),
    (147831, -147831, -18915),
    (-147831, -147831, -18915),
    (0, -176325, 113910),
    (-176325, 0, 113910),
    (176325, 0, 113910),
    (0, 176325, 113910),
    (0, 0, 209919),
    (0, 0, -12669)]

set_option maxRecDepth 16000 in
private theorem pack14 : Packable (rad 30) 14 :=
  pack_list 30 209920 config14 (by decide) (by decide) (by decide)

private def config15 : List Triple :=
  [(115549, -166654, 73852),
    (58708, 154403, 138897),
    (-101825, -92216, -166455),
    (44726, -34290, 208334),
    (7677, 73007, -202954),
    (85601, -153680, -125037),
    (83975, 190220, -57827),
    (196899, 17302, 86664),
    (-115549, 166654, -73852),
    (-66571, -205271, -3367),
    (-138005, 114962, 119656),
    (-214302, -2250, -25470),
    (-138530, -85368, 141778),
    (181647, 23182, -114220),
    (13227, 11862, 3859)]

set_option maxRecDepth 16000 in
private theorem pack15 : Packable (rad 32) 15 :=
  pack_list 32 215823 config15 (by decide) (by decide) (by decide)

private def config16 : List Triple :=
  [(163310, 72494, -133037),
    (0, 0, 222765),
    (-169739, 134048, -53326),
    (217877, 0, 46407),
    (155857, -125378, -98046),
    (-176327, -101946, -90221),
    (-205840, -7517, 84837),
    (-25183, 111409, -191254),
    (-16439, -216694, -48967),
    (114822, -165800, 94607),
    (-94038, 152820, 132012),
    (9538, 221003, -26279),
    (106855, 144150, 132012),
    (-82641, -159272, 132012),
    (-11068, -88769, -204014),
    (22990, 17629, 131)]

set_option maxRecDepth 16000 in
private theorem pack16 : Packable (rad 34) 16 :=
  pack_list 34 222766 config16 (by decide) (by decide) (by decide)

private def config17 : List Triple :=
  [(-107078, 177400, 96686),
    (136286, -92584, -158554),
    (189656, -49387, 117798),
    (-144817, 146855, -98724),
    (-218864, -35430, -55930),
    (215330, 57910, -50638),
    (-181125, -4885, 139480),
    (110612, -199880, 9882),
    (32638, 222556, -41091),
    (-130804, -179798, 53366),
    (-38153, -187469, -125237),
    (136319, 144711, 112962),
    (77418, 97037, -192029),
    (-90733, -12331, -209524),
    (20748, -139796, 179754),
    (-7433, 55090, 221799),
    (20459, 23482, -13458)]

set_option maxRecDepth 16000 in
private theorem pack17 : Packable (rad 36) 17 :=
  pack_list 36 228660 config17 (by decide) (by decide) (by decide)

private def config18 : List Triple :=
  [(180964, 0, 146070),
    (118749, 95931, -175443),
    (220470, -36522, -64368),
    (80950, -100205, -193624),
    (-80950, 100205, -193624),
    (-118749, -95931, -175443),
    (38040, 176921, 146070),
    (141680, -175380, 57036),
    (-141680, 175380, 57036),
    (0, 0, 232561),
    (10638, 223222, -64368),
    (-220470, 36522, -64368),
    (-10638, -223222, -64368),
    (-38040, -176921, 146070),
    (180782, 146043, 8593),
    (-180782, -146043, 8593),
    (-180964, 0, 146070),
    (25084, 20264, 21493)]

set_option maxRecDepth 16000 in
private theorem pack18 : Packable (rad 37) 18 :=
  pack_list 37 232562 config18 (by decide) (by decide) (by decide)

private def config19 : List Triple :=
  [(108943, 147071, -153481),
    (-202814, -53395, 114326),
    (-116476, 41655, -204335),
    (-107758, 182115, 110803),
    (-60521, 27858, 229381),
    (197901, -75728, 110250),
    (96552, -218116, 12572),
    (122018, 95098, 181996),
    (-100703, -211597, 46262),
    (220299, 92249, 3623),
    (-74115, 205297, -97031),
    (-220339, 88547, -25791),
    (-27052, -189868, -142384),
    (-197837, -100169, -88778),
    (73490, 224258, 36910),
    (26965, -147010, 186321),
    (204746, -84221, -89670),
    (67303, -34626, -226553),
    (29004, 34412, -8550)]

set_option maxRecDepth 16000 in
private theorem pack19 : Packable (rad 39) 19 :=
  pack_list 39 238862 config19 (by decide) (by decide) (by decide)

private def config20 : List Triple :=
  [(-182108, 63588, 153309),
    (145946, -198097, 26515),
    (155655, 122107, 148684),
    (-134178, 29907, -205785),
    (245650, -24877, 16813),
    (147663, -74687, 184019),
    (48370, -192292, -148086),
    (-39670, 205594, 131920),
    (-161489, -147027, -116404),
    (57787, -14891, -240176),
    (-49207, -241755, 19462),
    (-38591, -146944, 195355),
    (-2175, 43819, 243558),
    (-199455, -123596, 78659),
    (-135241, 202563, -43856),
    (-242304, 33635, -37455),
    (98007, 226943, -11710),
    (186448, 94293, -132633),
    (7175, 169248, -180414),
    (-18056, 26745, 44821)]

set_option maxRecDepth 16000 in
private theorem pack20 : Packable (rad 42) 20 :=
  pack_list 42 247479 config20 (by decide) (by decide) (by decide)

private def config21 : List Triple :=
  [(-145987, 120217, 162206),
    (146022, -120217, -162206),
    (113322, 214782, -57192),
    (104222, -226648, 3552),
    (-74171, -218397, 95107),
    (229570, -79321, 57009),
    (73006, 99829, -216676),
    (-230636, 93318, -18511),
    (27907, 214447, 124409),
    (199964, 115641, 94264),
    (224921, 52212, -94491),
    (-223078, -85971, 71338),
    (-85989, 230756, -40018),
    (-125792, 102756, -189371),
    (70575, 51607, 233666),
    (-33623, -68917, -237411),
    (-64084, -216899, -105319),
    (88335, -142262, 184939),
    (-201657, -72520, -127747),
    (-92791, -64412, 222452),
    (37053, 1386, -45529)]

set_option maxRecDepth 16000 in
private theorem pack21 : Packable (rad 43) 21 :=
  pack_list 43 249488 config21 (by decide) (by decide) (by decide)

private def config22 : List Triple :=
  [(141252, 211954, -41972),
    (-236937, -100046, 22130),
    (29061, 224959, 123237),
    (95801, -89320, 222446),
    (-101632, -233975, -39557),
    (-195196, 33006, 165672),
    (194065, -61144, -158866),
    (168583, 90502, 173285),
    (46548, -235494, 94943),
    (-116766, -150928, 173853),
    (-171604, -96451, -166996),
    (-93623, 77565, -227721),
    (253128, 50510, -3641),
    (88643, -220795, -100151),
    (-47167, 230187, -106899),
    (103082, 109697, -209712),
    (-157502, 196530, 56635),
    (212919, -141634, 35270),
    (-232438, 74992, -83590),
    (14107, -90539, -241334),
    (-16900, 74272, 246650),
    (-10674, -17554, 68945)]

set_option maxRecDepth 16000 in
private theorem pack22 : Packable (rad 46) 22 :=
  pack_list 46 258145 config22 (by decide) (by decide) (by decide)

private def config23 : List Triple :=
  [(-112296, 135929, -195264),
    (-215623, -150615, 6085),
    (-32757, -46198, -256920),
    (157969, -209216, 22132),
    (-27506, 12590, 261343),
    (64251, 212957, -140487),
    (-97705, 242825, -26554),
    (-201523, 36432, 165155),
    (-69386, 186757, 171821),
    (78632, -154703, 197735),
    (-206836, -36711, -158387),
    (103050, -167983, -174292),
    (229467, -49152, 118930),
    (84508, 242651, 56517),
    (-120850, -146039, 182436),
    (243179, -59902, -80566),
    (221267, 135612, -43193),
    (-92194, -200237, -143599),
    (141183, 44835, -217422),
    (-35550, -257634, 39703),
    (135546, 109495, 197112),
    (-241180, 103303, -19393),
    (-14969, 60771, -37210)]

set_option maxRecDepth 16000 in
private theorem pack23 : Packable (rad 48) 23 :=
  pack_list 48 263089 config23 (by decide) (by decide) (by decide)

private def config25 : List Triple :=
  [(267888, 30986, 8011),
    (134524, -159247, 171266),
    (-63171, -193903, 176633),
    (182123, 155989, -123639),
    (-176992, 197796, -48360),
    (-176758, -30228, 201571),
    (57806, 68142, -254565),
    (205937, -37880, -170127),
    (-156518, 162266, 148189),
    (-225420, -69535, -130916),
    (186860, 33514, 191699),
    (-264971, 37389, 34360),
    (33089, 160639, 214215),
    (171751, 194805, 73081),
    (12850, -31855, 267597),
    (47036, -264539, 24390),
    (-4568, 225990, -147295),
    (-104012, -226892, -102419),
    (-137441, 90872, -213636),
    (-14940, 264806, 49425),
    (-214219, -156256, 49825),
    (-62268, -92531, -245660),
    (215552, -161775, -12422),
    (85863, -198553, -161222),
    (67788, 41624, -4639)]

set_option maxRecDepth 16000 in
private theorem pack25 : Packable (rad 51) 25 :=
  pack_list 51 269794 config25 (by decide) (by decide) (by decide)

private def config26 : List Triple :=
  [(-44363, -57630, 68870),
    (160739, -223211, 8153),
    (-80408, 262597, -17431),
    (-216405, 150898, 78264),
    (159773, -114070, 192839),
    (-272682, -32603, -17557),
    (-114076, 10329, -250213),
    (193316, -115924, -157851),
    (226985, 136345, 74931),
    (-88974, 121933, 230092),
    (-211653, 127928, -120681),
    (-23935, -268607, -54810),
    (120954, 77977, 234556),
    (267319, -55616, 34264),
    (9306, -162825, -221648),
    (-176620, -150290, -148138),
    (46360, 235138, 135230),
    (-212249, -25400, 173297),
    (10475, -236714, 139941),
    (85814, 18118, -260834),
    (-183131, -200241, 45748),
    (-36730, 187579, -197969),
    (-18642, -61872, 267490),
    (115960, 243995, -52404),
    (238504, 74534, -115269),
    (44363, 57630, -68870)]

set_option maxRecDepth 16000 in
private theorem pack26 : Packable (rad 53) 26 :=
  pack_list 53 275186 config26 (by decide) (by decide) (by decide)

private def config27 : List Triple :=
  [(-96706, -52425, -10678),
    (36720, 47733, -121779),
    (189306, -71168, -192528),
    (49021, 247766, -125350),
    (202439, -117648, 157101),
    (-125317, -44137, 248699),
    (34193, -276378, 44154),
    (-212652, 163295, 87278),
    (-261119, -30650, 101889),
    (-264544, 60333, -76682),
    (152227, 232873, 45833),
    (281691, -12254, -1983),
    (216058, 137192, -118325),
    (-155258, -199238, 125312),
    (202268, -194434, -28050),
    (-43161, 269195, 71938),
    (21117, -177532, 218037),
    (-147071, 221940, -92825),
    (52023, -228932, -156165),
    (66125, 9624, 273932),
    (-120687, 87656, -239280),
    (-191848, -91741, -185153),
    (215644, 82300, 161951),
    (-71749, 148009, 229017),
    (-127844, -241760, -68641),
    (-11267, -77275, -270934),
    (34307, 71177, 77273)]

set_option maxRecDepth 16000 in
private theorem pack27 : Packable (rad 56) 27 :=
  pack_list 56 281965 config27 (by decide) (by decide) (by decide)

private def config28 : List Triple :=
  [(-72527, -69784, -69422),
    (29215, -76422, 102918),
    (180562, -204375, -81070),
    (40316, 255199, -119132),
    (-1355, -226141, -172635),
    (14355, 151827, 240181),
    (-152845, 228371, -73684),
    (-270719, 87308, 5711),
    (60033, -270515, 64515),
    (113760, 110352, -236274),
    (-118312, -192003, 173440),
    (-85154, 133373, -236442),
    (264000, -23717, -103372),
    (-59509, -30713, 276513),
    (159613, 206318, 113582),
    (-229773, -25828, 165775),
    (214767, -151455, 108999),
    (129901, -89237, -236869),
    (-261266, -111679, -14569),
    (-24507, 273851, 73141),
    (216588, 168700, -74661),
    (-168462, 164693, 159502),
    (268088, 40222, 86342),
    (-65949, -63194, -269447),
    (-226383, 6793, -172188),
    (-122667, -256194, -16184),
    (148521, 3200, 242643),
    (21032, 93924, -2021)]

set_option maxRecDepth 16000 in
private theorem pack28 : Packable (rad 57) 28 :=
  pack_list 57 284508 config28 (by decide) (by decide) (by decide)

private def config29 : List Triple :=
  [(-82640, -23397, 63572),
    (56370, 119916, 44615),
    (-60169, -276325, -24522),
    (-215562, 185554, 15540),
    (272368, 90888, 8901),
    (156346, -237657, 48061),
    (4104, 92684, 273180),
    (104071, -226517, -145238),
    (254303, -113544, -75317),
    (-98206, -79261, 259438),
    (-67090, 235813, 152073),
    (-226263, -160213, -79823),
    (188350, 100023, 194305),
    (82050, -69285, -267772),
    (50278, 143523, -245169),
    (-251198, 29870, -138715),
    (102322, -81437, 257163),
    (-23901, 285059, -37482),
    (-1055, -231482, 172191),
    (-132402, 187336, -174957),
    (-192811, 86039, 196611),
    (-77938, -177458, -213703),
    (250152, -76427, 121728),
    (-100524, 13678, -270079),
    (-282882, -20770, 52735),
    (217297, 51833, -182565),
    (-187935, -186048, 115331),
    (157604, 222152, -95102),
    (65987, -44818, -69367)]

set_option maxRecDepth 16000 in
private theorem pack29 : Packable (rad 59) 29 :=
  pack_list 59 288505 config29 (by decide) (by decide) (by decide)

private def config30 : List Triple :=
  [(78345, -83793, 22858),
    (-108528, -11443, 42100),
    (-72685, -233005, 160369),
    (259286, 119269, 64726),
    (175055, 43617, 230428),
    (104567, 219140, 163362),
    (-195604, 81662, -201777),
    (-47542, -39211, -286087),
    (-198566, -117798, -179830),
    (-224182, 111188, 151734),
    (-53265, 134828, 254220),
    (30816, -205662, -205906),
    (198532, -192120, -96532),
    (278667, -8282, -88994),
    (-221690, 188060, -33628),
    (156330, -53194, -241609),
    (-108570, -261808, -72888),
    (-91090, 259045, 101203),
    (8774, -53076, 287662),
    (-289247, -601, -44491),
    (264176, -78503, 98447),
    (65082, 284452, -22246),
    (64571, 124640, -256786),
    (-234146, -167628, 52155),
    (121837, -186737, 189549),
    (-179154, -72126, 219876),
    (66250, -284114, 23107),
    (202106, 174703, -119481),
    (-72452, 234388, -159551),
    (28884, 91136, -62162)]

set_option maxRecDepth 16000 in
private theorem pack30 : Packable (rad 61) 30 :=
  pack_list 61 292650 config30 (by decide) (by decide) (by decide)

private def config31 : List Triple :=
  [(54944, 101096, -24422),
    (73851, -88107, 45425),
    (-73183, 28473, 115332),
    (173620, 115889, 206565),
    (100347, 263846, 87155),
    (-36934, 197239, 216824),
    (70358, -286848, -6967),
    (-82270, -251364, -131636),
    (-185854, 197460, -117251),
    (246880, 162219, -3932),
    (129570, -21455, -264635),
    (234674, -175964, -35282),
    (-94367, 276749, 42249),
    (-122127, -261197, 64352),
    (-263659, -62704, 117611),
    (2387, 263991, -132601),
    (-243023, -157898, -57344),
    (-234005, 147247, 104116),
    (-288024, 37197, -54212),
    (-12895, 119157, -270029),
    (268830, 1013, -122513),
    (105619, -203963, -185807),
    (164526, 159542, -186435),
    (170478, -87009, 225049),
    (-50013, -109896, -269633),
    (284901, -17290, 76242),
    (-118215, -118833, 243278),
    (-186864, 29890, -226867),
    (36822, -229771, 182016),
    (16330, 20430, 294272),
    (-81129, -41007, -72301)]

set_option maxRecDepth 16000 in
private theorem pack31 : Packable (rad 62) 31 :=
  pack_list 62 295433 config31 (by decide) (by decide) (by decide)

private def config32 : List Triple :=
  [(-104788, 56417, 1162),
    (85649, 52853, 63526),
    (42272, 14134, -128275),
    (-92680, -30991, 281263),
    (104751, -128665, 249191),
    (-230962, 74483, 175306),
    (135183, -249244, -96057),
    (244146, -89387, -148413),
    (-68521, -214788, 196963),
    (-236104, -122285, 137569),
    (84944, 68570, 278758),
    (-59001, 110450, -271925),
    (-299263, 8012, -1003),
    (80385, -137767, -253342),
    (-177811, 232262, 63730),
    (-60542, -245580, -160152),
    (-149505, -258674, 18963),
    (241986, -2119, 176244),
    (100503, -263353, 100835),
    (-135159, 232175, -132099),
    (-235753, -141273, -118684),
    (255358, -150466, 42144),
    (-230241, 56616, -182777),
    (113430, 226810, 159105),
    (212070, 105376, -183155),
    (61028, 236707, -172827),
    (2826, 299239, 8476),
    (-111973, -82721, -265034),
    (295505, 46775, -10607),
    (194862, 225998, -24025),
    (-70518, 183452, 225823),
    (-6864, -117964, 14218)]

set_option maxRecDepth 16000 in
private theorem pack32 : Packable (rad 64) 32 :=
  pack_list 64 299373 config32 (by decide) (by decide) (by decide)

private def config33 : List Triple :=
  [(-28247, -105681, -42244),
    (4143, 12991, 116568),
    (-130412, 69151, -20370),
    (-131059, 260839, -77521),
    (-289928, -50097, -68227),
    (115009, -245374, 133369),
    (-182462, 214059, 110043),
    (-240458, -157122, 93357),
    (208800, -81628, 202391),
    (7582, 274388, 126004),
    (-76831, -225028, 186232),
    (113665, 91218, 264542),
    (-278350, 38514, 110729),
    (-177443, -80272, -230853),
    (131996, -252514, -100183),
    (-29195, -213219, -211916),
    (158018, 91158, -240715),
    (238923, 168822, -75084),
    (-29936, -300462, 7008),
    (-6664, 203341, -223229),
    (77072, 285540, -61233),
    (27927, -88030, 287565),
    (-164986, -53903, 247178),
    (-186448, -220514, -88509),
    (137152, -107691, -246606),
    (256914, -157056, 23488),
    (193228, 200452, 117068),
    (-82912, 128009, 260696),
    (-18744, 19374, -300826),
    (-186742, 117985, -205985),
    (293064, 35492, 63850),
    (273444, -24965, -125810),
    (64566, 71312, -64977)]

set_option maxRecDepth 16000 in
private theorem pack33 : Packable (rad 65) 33 :=
  pack_list 65 302032 config33 (by decide) (by decide) (by decide)

private def config34 : List Triple :=
  [(-73365, -85822, 50499),
    (-44315, 27778, -112083),
    (112803, -48779, -13927),
    (29415, 44560, 300761),
    (-135402, -64169, 266189),
    (293242, 73532, 43705),
    (211306, 22622, 219422),
    (-193205, 230931, 51487),
    (-147096, 225987, -143529),
    (14566, -296656, -71351),
    (-120850, -207271, -189056),
    (97096, -138348, 254441),
    (-268701, -109856, -95076),
    (113406, -265341, 100206),
    (74691, -188114, -228784),
    (46654, 274321, -126013),
    (138028, -3018, -272483),
    (-295375, 74769, -21701),
    (-240871, 77365, 171183),
    (187365, 240912, 12788),
    (202469, 155359, -167862),
    (-55156, -51026, -296078),
    (199338, -219013, -74869),
    (-168152, -255015, -205),
    (-264590, -110473, 105335),
    (259728, -128374, 96796),
    (476, 142773, -270043),
    (-65196, -233727, 185550),
    (-220099, 50000, -205826),
    (-83963, 190653, 223404),
    (120339, 199858, 197189),
    (275670, -27109, -128760),
    (-4936, 298159, 66215),
    (4472, 97949, 69239)]

set_option maxRecDepth 16000 in
private theorem pack34 : Packable (rad 67) 34 :=
  pack_list 67 305464 config34 (by decide) (by decide) (by decide)

private def config35 : List Triple :=
  [(-2528, 108818, -50668),
    (106552, -17092, 61005),
    (-62286, 61954, 134954),
    (74321, -57211, -132836),
    (106604, -269493, 108049),
    (152902, 79405, -256868),
    (36925, 213914, 220325),
    (98165, 260529, -134737),
    (-155425, 238946, 120057),
    (-121266, -258101, 119767),
    (-183746, -108617, -223842),
    (4188, -177022, 253597),
    (197947, 225138, 76129),
    (17310, 305787, 43131),
    (-201153, -226485, -62513),
    (-297614, -29859, -78741),
    (274841, -53699, -131318),
    (256369, 143086, -97299),
    (194062, 89337, 223661),
    (27982, 14632, 307682),
    (-207176, 90851, -210926),
    (-261776, 161713, -31427),
    (260711, -162326, 36681),
    (-27786, 166405, -259235),
    (-262214, 71444, 147666),
    (-267127, -122425, 96544),
    (-17610, -305461, -45264),
    (300917, 32276, 63821),
    (-20125, -28142, -307357),
    (-12800, -213498, -223429),
    (-161120, -63493, 256270),
    (157442, -239058, -117171),
    (-109901, 268445, -107354),
    (190074, -111078, 217254),
    (-71577, -87397, 1422)]

set_option maxRecDepth 16000 in
private theorem pack35 : Packable (rad 69) 35 :=
  pack_list 69 309300 config35 (by decide) (by decide) (by decide)

private def config36 : List Triple :=
  [(-73169, -88628, -39959),
    (-39589, 108650, -49709),
    (118961, -13790, -46243),
    (-309006, 39519, 10918),
    (-94733, 81354, -285609),
    (249337, 173648, 69592),
    (-235235, 55823, 196758),
    (71803, -303242, -7360),
    (77725, -230943, -194395),
    (145377, 265196, -75513),
    (-256954, -155682, -83088),
    (48399, -247286, 183501),
    (219008, -59715, -213623),
    (94733, -81354, 285609),
    (230564, -198018, -69244),
    (-220328, 209398, 69090),
    (-126527, -270673, 88839),
    (-98189, -274887, -109367),
    (309744, -32913, 11857),
    (-79654, 214649, 211533),
    (243320, 16905, 194101),
    (-65618, 304334, -15519),
    (-253455, 19304, -180425),
    (39418, -66436, -301990),
    (225757, -171749, 129234),
    (-114261, -150014, 248205),
    (-196363, 204430, -129675),
    (-140415, -133135, -244385),
    (125396, 110233, -263230),
    (-66173, 36690, 302391),
    (-261480, -124994, 114762),
    (84076, 277360, 114753),
    (-11508, 240824, -197578),
    (99886, 140235, 259851),
    (265357, 111141, -119994),
    (5261, 7528, 117233)]

set_option maxRecDepth 16000 in
private theorem pack36 : Packable (rad 70) 36 :=
  pack_list 70 311715 config36 (by decide) (by decide) (by decide)

private def config38 : List Triple :=
  [(109745, -17225, 86773),
    (88725, 34391, -105388),
    (-8292, 136666, 37617),
    (-88725, -34391, 105388),
    (8292, -136666, -37617),
    (122488, -238456, -167101),
    (184054, 202853, -157361),
    (-142723, 281718, 7284),
    (-89676, -302346, 18247),
    (308556, -5728, 67439),
    (-88795, 233168, 193742),
    (-284129, -76291, 115058),
    (224607, -171948, 140617),
    (167040, -66764, -259669),
    (131228, -63299, 280286),
    (-200733, 72053, 233028),
    (64488, 110765, -288722),
    (215177, 102921, 207108),
    (-275462, 142028, 61125),
    (-76918, -247244, -180947),
    (255726, 183262, 28410),
    (267468, -159029, -54390),
    (-246083, -193427, -42623),
    (34902, 111570, 293465),
    (-150361, -208141, 184002),
    (55983, 307634, -44887),
    (46644, -230721, 210665),
    (-56286, 240886, -196452),
    (-26908, -94569, -300200),
    (-231688, 169204, -132206),
    (-67566, -60031, 302686),
    (287207, 25557, -129022),
    (109786, -294484, 31838),
    (-307894, -5179, -70441),
    (-131890, 74206, -277284),
    (109854, 260010, 141825),
    (-208096, -100177, -215519),
    (-109745, 17225, -86773)]

set_option maxRecDepth 16000 in
private theorem pack38 : Packable (rad 72) 38 :=
  pack_list 72 315893 config38 (by decide) (by decide) (by decide)

private def config39 : List Triple :=
  [(2054, -52125, -126567),
    (-126567, 62176, -21561),
    (137388, -42504, 21142),
    (13659, 79969, 120726),
    (58989, 131008, -67863),
    (7119, -296401, 128131),
    (-206252, 217538, -120246),
    (236976, -194330, -101980),
    (315968, -13833, -65533),
    (215673, -46765, -235838),
    (-99869, 129874, 278353),
    (-136364, -103919, -273728),
    (-51933, -61606, 312777),
    (-227901, -15906, 228319),
    (-56619, 316475, -30978),
    (103674, -172559, 252580),
    (-253176, -160019, -120904),
    (260297, -73343, 176602),
    (36910, -14850, -320529),
    (152043, 198700, 204261),
    (88495, -201597, -236324),
    (-150202, -199142, 205192),
    (-310367, 67593, 58524),
    (195711, -241258, 88394),
    (290550, 106173, 92897),
    (144666, 139843, -252661),
    (-289630, 36237, -138286),
    (-285828, -130617, 74588),
    (133290, 292831, 28377),
    (-27697, 277244, 163372),
    (-204956, 236733, 79197),
    (-87511, -264211, -163877),
    (-150291, 95916, -269322),
    (129514, 21533, 295100),
    (77583, -307915, -59085),
    (-161711, -278749, 21677),
    (251944, 181614, -88667),
    (-23826, 241029, -213680),
    (-49381, -103726, 60085)]

set_option maxRecDepth 16000 in
private theorem pack39 : Packable (rad 76) 39 :=
  pack_list 76 322990 config39 (by decide) (by decide) (by decide)

private def config40 : List Triple :=
  [(15919, 65508, -115667),
    (116495, 56477, 58771),
    (78849, -112481, -45058),
    (-75048, 119164, 56009),
    (-25418, -58066, 153089),
    (-303259, -68093, -98864),
    (-176068, 272281, -37413),
    (-47050, 260829, -190503),
    (-146979, -211784, 200203),
    (1917, -294979, -139716),
    (-241717, 142211, 166991),
    (156248, -190651, -213952),
    (-191588, -26607, 262912),
    (118832, -92417, 289611),
    (-180570, -215881, -165308),
    (-29069, -158840, -283658),
    (218238, 229468, 79077),
    (-71663, -315134, 45738),
    (-68589, 221983, 229251),
    (48642, -255768, 196859),
    (-307976, -40566, 100209),
    (124941, 172627, 247238),
    (124191, 173221, -247200),
    (126323, -300456, 17466),
    (254718, 26483, 202371),
    (269467, -27061, -182187),
    (-303450, 118145, -22279),
    (112011, -18096, -306044),
    (228080, -181444, 146950),
    (-9940, 319842, 64335),
    (325970, 3889, 16290),
    (269718, -177121, -49165),
    (-189712, -40697, -262468),
    (-51674, 97746, -307103),
    (268319, 156183, -100740),
    (-244216, -215122, 24855),
    (-212628, 147992, -198556),
    (120777, 291077, -84992),
    (-16691, 51836, 321825),
    (-113645, -59252, -27004)]

set_option maxRecDepth 16000 in
private theorem pack40 : Packable (rad 78) 40 :=
  pack_list 78 326401 config40 (by decide) (by decide) (by decide)

private def config42 : List Triple :=
  [(82874, 29914, 110728),
    (32822, -138717, 15057),
    (112067, 25845, -87327),
    (-109717, -22217, 93830),
    (-29788, 143765, -9438),
    (-128840, 62014, -298356),
    (-49919, -255603, -204052),
    (51185, 219595, 242116),
    (-231302, 169864, -164644),
    (169183, -263756, 106170),
    (36243, -146578, 294387),
    (116163, 298526, -82770),
    (-257082, -196342, -69430),
    (-7329, -95819, -316587),
    (-62245, 276609, -170514),
    (-304210, 127948, 23401),
    (-607, 321526, 77993),
    (-316465, -66113, 70294),
    (186666, 254526, 99170),
    (-250671, 65545, 205742),
    (320756, -55937, 58724),
    (-307585, -9929, -121470),
    (303294, 131978, -7549),
    (-80705, 85092, 309367),
    (-21005, -286753, 163687),
    (-191417, -119414, -241996),
    (-156505, -96784, 274956),
    (47008, 156722, -287560),
    (300429, -20421, -137067),
    (219129, -108995, 222631),
    (140280, -196265, -226415),
    (-141546, 232273, 188351),
    (-177026, 279434, -6349),
    (167321, -3443, -285401),
    (-103908, -313666, -16689),
    (113613, 37675, 308439),
    (219616, 162457, -186652),
    (260863, 88815, 183096),
    (-207444, -223326, 128665),
    (88642, -310799, -70773),
    (255422, -200657, -62916),
    (-80671, -24960, -104053)]

set_option maxRecDepth 16000 in
private theorem pack42 : Packable (rad 80) 42 :=
  pack_list 80 330852 config42 (by decide) (by decide) (by decide)

private def config43 : List Triple :=
  [(-82253, 90490, 87936),
    (96074, 121449, -11321),
    (-43275, -104631, 110695),
    (-114316, -80492, -74993),
    (-77424, 113033, -111007),
    (145792, -40263, 95858),
    (262212, -181698, -104677),
    (112892, 170072, 266566),
    (300005, 149514, -19205),
    (272477, 95122, 171566),
    (-6748, -295435, 159370),
    (332127, -43711, 22529),
    (-195290, 259281, 85800),
    (-316986, 109189, 18000),
    (-25406, -98218, -320053),
    (148887, -300096, 22390),
    (-98495, -245930, -206261),
    (-266695, 103461, -175772),
    (-307579, -63750, 118566),
    (-319146, -65200, -81369),
    (-211481, -74164, -250003),
    (96332, -273625, -169044),
    (204342, 185202, -191497),
    (5364, -152460, 299088),
    (-196576, -227592, 149286),
    (169660, -209719, 199900),
    (-26906, 42444, 331965),
    (-181035, -71349, 273609),
    (97311, 67414, -314185),
    (-101960, 86454, -307988),
    (-5345, 322202, 94252),
    (291197, 6412, -167003),
    (-40488, -331484, -34722),
    (101091, 311248, -75044),
    (158790, -22795, 294945),
    (185254, 261096, 101176),
    (-244330, 105684, 204598),
    (-81200, 214561, 245146),
    (-99047, 310060, -82332),
    (16319, 234684, -239548),
    (167228, -114415, -267713),
    (-221745, -247411, -48409),
    (84116, -60762, -93577)]

set_option maxRecDepth 16000 in
private theorem pack43 : Packable (rad 83) 43 :=
  pack_list 83 335749 config43 (by decide) (by decide) (by decide)

private def config44 : List Triple :=
  [(82112, -123034, 33526),
    (-117790, -101228, -12282),
    (3019, 126043, -92417),
    (23733, -64957, -149474),
    (-126098, 93770, 57427),
    (-48024, -53036, 169311),
    (180736, 23474, -61750),
    (-39405, 70275, 329269),
    (-174938, 155333, -245311),
    (-213666, -181881, 190199),
    (-129454, 306715, 63853),
    (182540, -282267, -43749),
    (21846, -331929, 65233),
    (270634, -125801, -160750),
    (-217355, -40191, -257004),
    (-38227, 1140, -336819),
    (207144, 140746, -228454),
    (-27914, -240992, 236756),
    (35478, 242674, 234009),
    (254518, -66806, 213699),
    (-256921, 213059, -59218),
    (162673, -240630, 174769),
    (-216357, 5630, 260898),
    (-322450, 28256, -100684),
    (19569, 185376, -283130),
    (155415, 91154, 287136),
    (304488, -144599, 35887),
    (69749, 327057, 55485),
    (213528, 219821, 144892),
    (-41744, -312772, -123857),
    (-170858, -291439, 27933),
    (-91101, 298340, -132678),
    (326637, 55143, 71950),
    (-159001, 194718, 227405),
    (-312949, -127920, 24679),
    (266377, 204129, -47790),
    (-79164, -184439, -273176),
    (111005, -229538, -223382),
    (-229900, -204260, -142594),
    (154445, -39209, -299197),
    (83610, -93898, 314805),
    (-319340, 58736, 97374),
    (109081, 290004, -137507),
    (71110, 88797, 92784)]

set_option maxRecDepth 16000 in
private theorem pack44 : Packable (rad 85) 44 :=
  pack_list 85 338984 config44 (by decide) (by decide) (by decide)
private theorem lower (i : Fin 85) : Packable (rad (i.val+1)) (data.getD i.val 0) := by
  fin_cases i
  · exact grow (m:=1) (n:=1) (by decide) pack1
  · exact grow (m:=1) (n:=2) (by decide) pack1
  · exact grow (m:=1) (n:=3) (by decide) pack1
  · exact grow (m:=1) (n:=4) (by decide) pack1
  · exact grow (m:=1) (n:=5) (by decide) pack1
  · exact grow (m:=1) (n:=6) (by decide) pack1
  · exact grow (m:=1) (n:=7) (by decide) pack1
  · exact grow (m:=8) (n:=8) (by decide) pack2
  · exact grow (m:=8) (n:=9) (by decide) pack2
  · exact grow (m:=8) (n:=10) (by decide) pack2
  · exact grow (m:=11) (n:=11) (by decide) pack3
  · exact grow (m:=12) (n:=12) (by decide) pack4
  · exact grow (m:=12) (n:=13) (by decide) pack4
  · exact grow (m:=12) (n:=14) (by decide) pack4
  · exact grow (m:=15) (n:=15) (by decide) pack6
  · exact grow (m:=15) (n:=16) (by decide) pack6
  · exact grow (m:=15) (n:=17) (by decide) pack6
  · exact grow (m:=18) (n:=18) (by decide) pack7
  · exact grow (m:=19) (n:=19) (by decide) pack8
  · exact grow (m:=19) (n:=20) (by decide) pack8
  · exact grow (m:=21) (n:=21) (by decide) pack9
  · exact grow (m:=21) (n:=22) (by decide) pack9
  · exact grow (m:=23) (n:=23) (by decide) pack10
  · exact grow (m:=23) (n:=24) (by decide) pack10
  · exact grow (m:=25) (n:=25) (by decide) pack12
  · exact grow (m:=25) (n:=26) (by decide) pack12
  · exact grow (m:=27) (n:=27) (by decide) pack13
  · exact grow (m:=27) (n:=28) (by decide) pack13
  · exact grow (m:=27) (n:=29) (by decide) pack13
  · exact grow (m:=30) (n:=30) (by decide) pack14
  · exact grow (m:=30) (n:=31) (by decide) pack14
  · exact grow (m:=32) (n:=32) (by decide) pack15
  · exact grow (m:=32) (n:=33) (by decide) pack15
  · exact grow (m:=34) (n:=34) (by decide) pack16
  · exact grow (m:=34) (n:=35) (by decide) pack16
  · exact grow (m:=36) (n:=36) (by decide) pack17
  · exact grow (m:=37) (n:=37) (by decide) pack18
  · exact grow (m:=37) (n:=38) (by decide) pack18
  · exact grow (m:=39) (n:=39) (by decide) pack19
  · exact grow (m:=39) (n:=40) (by decide) pack19
  · exact grow (m:=39) (n:=41) (by decide) pack19
  · exact grow (m:=42) (n:=42) (by decide) pack20
  · exact grow (m:=43) (n:=43) (by decide) pack21
  · exact grow (m:=43) (n:=44) (by decide) pack21
  · exact grow (m:=43) (n:=45) (by decide) pack21
  · exact grow (m:=46) (n:=46) (by decide) pack22
  · exact grow (m:=46) (n:=47) (by decide) pack22
  · exact grow (m:=48) (n:=48) (by decide) pack23
  · exact grow (m:=48) (n:=49) (by decide) pack23
  · exact grow (m:=48) (n:=50) (by decide) pack23
  · exact grow (m:=51) (n:=51) (by decide) pack25
  · exact grow (m:=51) (n:=52) (by decide) pack25
  · exact grow (m:=53) (n:=53) (by decide) pack26
  · exact grow (m:=53) (n:=54) (by decide) pack26
  · exact grow (m:=53) (n:=55) (by decide) pack26
  · exact grow (m:=56) (n:=56) (by decide) pack27
  · exact grow (m:=57) (n:=57) (by decide) pack28
  · exact grow (m:=57) (n:=58) (by decide) pack28
  · exact grow (m:=59) (n:=59) (by decide) pack29
  · exact grow (m:=59) (n:=60) (by decide) pack29
  · exact grow (m:=61) (n:=61) (by decide) pack30
  · exact grow (m:=62) (n:=62) (by decide) pack31
  · exact grow (m:=62) (n:=63) (by decide) pack31
  · exact grow (m:=64) (n:=64) (by decide) pack32
  · exact grow (m:=65) (n:=65) (by decide) pack33
  · exact grow (m:=65) (n:=66) (by decide) pack33
  · exact grow (m:=67) (n:=67) (by decide) pack34
  · exact grow (m:=67) (n:=68) (by decide) pack34
  · exact grow (m:=69) (n:=69) (by decide) pack35
  · exact grow (m:=70) (n:=70) (by decide) pack36
  · exact grow (m:=70) (n:=71) (by decide) pack36
  · exact grow (m:=72) (n:=72) (by decide) pack38
  · exact grow (m:=72) (n:=73) (by decide) pack38
  · exact grow (m:=72) (n:=74) (by decide) pack38
  · exact grow (m:=72) (n:=75) (by decide) pack38
  · exact grow (m:=76) (n:=76) (by decide) pack39
  · exact grow (m:=76) (n:=77) (by decide) pack39
  · exact grow (m:=78) (n:=78) (by decide) pack40
  · exact grow (m:=78) (n:=79) (by decide) pack40
  · exact grow (m:=80) (n:=80) (by decide) pack42
  · exact grow (m:=80) (n:=81) (by decide) pack42
  · exact grow (m:=80) (n:=82) (by decide) pack42
  · exact grow (m:=83) (n:=83) (by decide) pack43
  · exact grow (m:=83) (n:=84) (by decide) pack43
  · exact grow (m:=85) (n:=85) (by decide) pack44

private def volumeEnd : ℕ → ℕ :=
  fun n => [7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 11, 14, 14, 14, 17, 17, 17, 18, 20, 20, 22, 22, 24, 24, 26, 26, 29, 29, 29, 31, 31, 33, 33, 35, 35, 36, 38, 38, 41, 41, 41, 42, 45, 45, 45, 47, 47, 50, 50, 50, 52, 52, 55, 55, 55, 56, 58, 58, 60, 60, 61, 63, 63, 64, 66, 66, 68, 68, 69, 71, 71, 75, 75, 75, 75, 77, 77, 79, 79, 82, 82, 82, 84, 84, 85].getD (n-1) n

/-- Rule out an additional center on the boundary sphere at each remaining
small-volume threshold. Here every packing projects radially to a spherical code. -/
def H1 : Prop := ∀ n ∈ ([17, 18, 20, 22, 24, 26] : List ℕ), ¬ ∃ c : Fin (data.getD (n-1) 0 + 1) → EuclideanSpace ℝ (Fin 3),
    (∀ i, ‖c i‖ = (n:ℝ)^((1:ℝ)/3) - 1) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- Rule out an additional unit sphere at the larger volume thresholds. -/
def H2 : Prop := ∀ n ∈ ([29, 31, 33, 35, 36, 38, 41, 42, 45, 47, 50, 52, 55, 56, 58, 60, 61, 63, 64, 66, 68, 69, 71, 75, 77, 79, 82, 84, 85] : List ℕ), ¬ Packable ((n:ℝ)^((1:ℝ)/3)) (data.getD (n-1) 0 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084827.main := by
  intro small large n hn hn'
  let i : Fin 85 := ⟨n-1,by omega⟩
  have idx : i.val+1=n := by dsimp [i]; omega
  have lo := lower i
  rw [idx] at lo
  change Packable (rad n) (data.getD (n-1) 0) at lo
  let t := volumeEnd n
  have table : ∀ j : Fin 85, let m := j.val+1; let t := volumeEnd m
      m ≤ t ∧ data.getD j.val 0 = data.getD (t-1) 0 ∧ 1 ≤ data.getD j.val 0 ∧
      (t=7 ∨ t=10 ∨ t=11 ∨ t=14 ∨ (t ∈ ([17, 18, 20, 22, 24, 26] : List ℕ) ∧ t < 27) ∨ t ∈ ([29, 31, 33, 35, 36, 38, 41, 42, 45, 47, 50, 52, 55, 56, 58, 60, 61, 63, 64, 66, 68, 69, 71, 75, 77, 79, 82, 84, 85] : List ℕ)) := by decide
  have entry := table i
  dsimp only at entry
  rw [idx] at entry
  obtain ⟨nt,et,nonempty,cases⟩ := entry
  change n ≤ t at nt
  change data.getD (n-1) 0 = data.getD (t-1) 0 at et
  change 1 ≤ data.getD (n-1) 0 at nonempty
  have bounded (k : ℕ) (pk : Packable (rad n) k) : k ≤ data.getD (n-1) 0 := by
    by_contra! bad
    have big := trim (show data.getD (n-1) 0+1 ≤ k by omega) (grow nt pk)
    rw [et] at big
    change Packable (rad t) (data.getD (t-1) 0+1) at big
    rcases cases with e | e | e | e | ⟨mem,lt⟩ | mem
    · change t=7 at e; rw [e] at big; exact upper7 big
    · change t=10 at e; rw [e] at big; exact upper10 big
    · change t=11 at e; rw [e] at big; exact upper11 big
    · change t=14 at e; rw [e] at big; exact upper14 big
    · exact small t mem (surface_of_pack lt (by omega) big)
    · exact large t mem big
  apply le_antisymm
  · exact csSup_le ⟨_,lo⟩ (fun k hk => bounded k hk)
  · exact le_csSup ⟨_,fun k hk => bounded k hk⟩ lo

end OMA.R_oeis_a084827_R1
