import OMAStatements.S_mo_442266

section
open OMA.S_mo_442266
lemma omHome : ∃ H : P ≃ₜ P, ∀ x, H x = bend x := by
  refine ⟨{ toFun := bend, invFun := fun v => (v.1,v.2.1,v.2.2 - 20000 * Real.sin (v.1/1000)), left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro x; simp [bend]
  · intro x; simp [bend]
  · unfold bend; fun_prop
  · fun_prop
end

section
open OMA.S_mo_442266
lemma omPlaceCont (R : ℝ) : Continuous (place R) := by
  unfold place curve bend flat off
  fun_prop (disch := continuity)
end

open OMA.S_mo_442266

lemma omBounds (R : ℝ) (p : C) (u v : ℝ) (h : sqLen (off R p u v) ≤ 1) :
    |(off R p u v).1| ≤ 1 ∧ |(off R p u v).2.1| ≤ 1 ∧ |v| ≤ 1 ∧ |u| ≤ 30 := by
  let x := (off R p u v).1
  let y := (off R p u v).2.1
  change x^2 + y^2 + v^2 ≤ 1 at h
  have H (z : ℝ) (hz : z^2 ≤ 1) : |z| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hx := H x (by nlinarith [sq_nonneg y, sq_nonneg v])
  have hy := H y (by nlinarith [sq_nonneg x, sq_nonneg v])
  have hv := H v (by nlinarith [sq_nonneg x, sq_nonneg y])
  refine ⟨hx, hy, hv, ?_⟩
  have hcos := Real.abs_cos_le_one (R*p.1.1)
  have hw : |20 * Real.cos (R*p.1.1) * v| ≤ 20 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 20)]
    calc
      _ ≤ (20*1)*1 := mul_le_mul (by linarith) hv (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hux : |u*p.1.1| ≤ 21 := by
    have he : u*p.1.1 = x + 20*Real.cos (R*p.1.1)*v := by dsimp [x,off]; ring
    rw [he]; linarith [abs_add_le x (20*Real.cos (R*p.1.1)*v)]
  have Hsq (a b : ℝ) (hab : |a| ≤ b) : a^2 ≤ b^2 := by nlinarith [sq_abs a, mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+|a| by linarith [abs_nonneg a])]
  have hu1 := Hsq _ _ hux
  have hu2 := Hsq _ _ hy
  change (u*p.1.2)^2 ≤ 1^2 at hu2
  have hh := congrArg (fun z : ℝ => u^2*z) p.property
  apply abs_le.mpr
  constructor <;> nlinarith only [hu1, hu2, hh, sq_nonneg (u+30), sq_nonneg (u-30), mul_self_nonneg u]

open OMA.S_mo_442266

lemma omDot (R : ℝ) (hR : 1 ≤ R) (p q : C) (u v X Y Z : ℝ)
    (hu : |u| ≤ 30) (hv : |v| ≤ 1)
    (hx : X = 1000*R*(q.1.1-p.1.1)) (hy : Y = 1000*R*(q.1.2-p.1.2))
    (hz : |Z-20*Real.cos (R*p.1.1)*X| ≤ X^2/50) :
    |(off R p u v).1*X + (off R p u v).2.1*Y + v*Z| ≤ (X^2+Y^2)/20 := by
  let r := p.1.1*X + p.1.2*Y
  have he : 2000*R*r = -(X^2+Y^2) := by
    dsimp [r]; rw [hx,hy]; linear_combination (1000*R)^2 * q.property - (1000*R)^2 * p.property
  have hpos : 0 ≤ 2000*R := by linarith
  have ha := congrArg abs he
  rw [abs_mul, abs_of_nonneg hpos, abs_neg, abs_of_nonneg (by positivity : 0 ≤ X^2+Y^2)] at ha
  have hr : 2000*|r| ≤ X^2+Y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (abs_nonneg r)]
  have hru : |u*r| ≤ 30*|r| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  let e := Z-20*Real.cos (R*p.1.1)*X
  have hev : |v*e| ≤ X^2/50 := by rw [abs_mul]; calc
    _ ≤ 1 * |e| := mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    _ ≤ _ := by simpa [e] using hz
  have eqn : (off R p u v).1*X + (off R p u v).2.1*Y + v*Z = u*r+v*e := by dsimp [off,r,e]; ring
  rw [eqn]
  calc
    |u*r + v*e| ≤ |u*r| + |v*e| := abs_add_le _ _
    _ ≤ 30*|r| + X^2/50 := add_le_add hru hev
    _ ≤ (X^2+Y^2)/20 := by
      have hnon : 0 ≤ X^2 + Y^2 := add_nonneg (sq_nonneg X) (sq_nonneg Y)
      nlinarith [hr]

lemma omTrig (a b X Z : ℝ) (hx : X = 1000*(b-a))
    (hz : Z = 20000*(Real.sin b - Real.sin a))
    (ht : |Real.sin b - Real.sin a - Real.cos a*(b-a)| ≤ (b-a)^2) :
    |Z-20*Real.cos a*X| ≤ X^2/50 := by
  rw [hx,hz,show 20000*(Real.sin b - Real.sin a)-20*Real.cos a*(1000*(b-a)) =
      20000*(Real.sin b - Real.sin a - Real.cos a*(b-a)) by ring,abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 20000)]
  linarith only [mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 20000)]

lemma omPlaceCoords (R : ℝ) (k : Fin 10) (p : C) (u v : ℝ) (h) :
    place R ⟨(k,p,u,v),h⟩ = (1000*R*p.1.1 + (off R p u v).1, 1000*R*p.1.2 + (off R p u v).2.1,
      1000*(k:ℝ)+20000*Real.sin (R*p.1.1)+v) := by
  simp [place,curve,flat,bend,off,mul_assoc,Prod.mk_add_mk]

section
open OMA.S_mo_442266
lemma omCircleCompact : CompactSpace C := by
  change CompactSpace ↥({p : ℝ × ℝ | p.1^2 + p.2^2 = 1} : Set (ℝ × ℝ))
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact ((Set.Icc (-1 : ℝ) 1) ×ˢ (Set.Icc (-1 : ℝ) 1))).of_isClosed_subset
  · apply isClosed_eq <;> fun_prop
  · rintro ⟨x,y⟩ (h : x^2+y^2=1)
    change (-1 ≤ x ∧ x ≤ 1) ∧ -1 ≤ y ∧ y ≤ 1
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
end

section
open OMA.S_mo_442266
lemma omTubeCompact (R : ℝ) : CompactSpace (Tube R) := by
  letI : CompactSpace C := omCircleCompact
  let S := {x : Fin 10 × C × ℝ × ℝ | sqLen (off R x.2.1 x.2.2.1 x.2.2.2) ≤ 1}
  change CompactSpace ↥S
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)) : IsCompact ((Set.univ : Set (Fin 10)) ×ˢ ((Set.univ : Set C) ×ˢ ((Set.Icc (-30 : ℝ) 30) ×ˢ (Set.Icc (-1 : ℝ) 1))))).of_isClosed_subset
  · dsimp only [S]; apply isClosed_le
    · unfold sqLen off; fun_prop
    · fun_prop
  · rintro ⟨k,p,u,v⟩ h
    obtain ⟨_,_,hv,hu⟩ := omBounds R p u v h
    exact ⟨Set.mem_univ _, Set.mem_univ _, abs_le.mp hu, abs_le.mp hv⟩
end

section
open OMA.S_mo_442266
lemma omClosed (R : ℝ) (hi : Function.Injective (place R)) : Topology.IsClosedEmbedding (place R) := by
  letI := omTubeCompact R
  exact (omPlaceCont R).isClosedEmbedding hi
end

section
open OMA.S_mo_442266
lemma omTaylor (a b : ℝ) : |Real.sin b - Real.sin a - Real.cos a*(b-a)| ≤ (b-a)^2 := by
  have mvt (x y : ℝ) (h : x < y) : ∃ c ∈ Set.Ioo x y, Real.sin y - Real.sin x = Real.cos c * (y-x) := by
    obtain ⟨c,hc,hd⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos h Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    exact ⟨c,hc,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hd).symm⟩
  have aux (c : ℝ) (hd : Real.sin b - Real.sin a = Real.cos c * (b-a)) (hc : |c-a| ≤ |b-a|) : |Real.sin b - Real.sin a - Real.cos a*(b-a)| ≤ (b-a)^2 := by
    have hh : |Real.cos c - Real.cos a| ≤ |c-a| := by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul c a
    rw [hd, ← sub_mul, abs_mul]
    calc |Real.cos c - Real.cos a| * |b-a| ≤ |b-a| * |b-a| := mul_le_mul_of_nonneg_right (hh.trans hc) (abs_nonneg _)
         _ = (b-a)^2 := by rw [←sq, sq_abs]
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c,hc,hd⟩ := mvt a b h
    apply aux c hd
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr h.le)]; linarith [hc.2]
  · simp
  · obtain ⟨c,hc,hd⟩ := mvt b a h
    apply aux c (by linarith only [hd])
    rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr h.le)]; linarith [hc.1]
end

open OMA.S_mo_442266

lemma omLayer (k l : Fin 10) (a b x y v w : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) (he : 1000*a+x=1000*b+y)
    (hf : 1000*(k:ℝ)+20000*Real.sin a+v = 1000*(l:ℝ)+20000*Real.sin b+w) : k=l := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  have hab : |a-b| ≤ 2/1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((Real.abs_sin_sub_sin_le a b).trans hab)
  apply Fin.ext
  rcases lt_trichotomy k.val l.val with hk | hk | hk
  · have h : (k.val:ℝ)+1 ≤ (l.val:ℝ) := by exact_mod_cast hk
    linarith
  · exact hk
  · have h : (l.val:ℝ)+1 ≤ (k.val:ℝ) := by exact_mod_cast hk
    linarith

lemma omChordZero (a b c d u v X Y Z : ℝ) (hx : a-c=X) (hy : b-d=Y) (hz : u-v=Z)
    (hh : |a*X+b*Y+u*Z| ≤ (X^2+Y^2)/20)
    (hi : |c*(-X)+d*(-Y)+v*(-Z)| ≤ ((-X)^2+(-Y)^2)/20) : X=0 ∧ Y=0 := by
  have H := (abs_le.mp hh).2
  have I := (abs_le.mp hi).2
  have E : X^2+Y^2+Z^2 = (a*X+b*Y+u*Z)+(c*(-X)+d*(-Y)+v*(-Z)) := by linear_combination -X*hx - Y*hy - Z*hz
  constructor <;> nlinarith only [E,H,I,sq_nonneg X,sq_nonneg Y,sq_nonneg Z]

lemma omSameUV (R : ℝ) (p : C) (u s v : ℝ) (hx : (off R p u v).1 = (off R p s v).1)
    (hy : (off R p u v).2.1 = (off R p s v).2.1) : u=s := by
  dsimp [off] at hx hy
  linear_combination p.1.1 * hx + p.1.2 * hy - (u-s) * p.property

open OMA.S_mo_442266

lemma omInjective (R : ℝ) (hR : 1 ≤ R) : Function.Injective (place R) := by
  rintro ⟨⟨k,p,u,v⟩,h⟩ ⟨⟨l,q,s,w⟩,g⟩ he
  rw [omPlaceCoords,omPlaceCoords] at he
  obtain ⟨hx,hy,hz⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
  obtain ⟨ha,_,hv,hu⟩ := omBounds R p u v h
  obtain ⟨hc,_,hw,hs⟩ := omBounds R q s w g
  have hk := omLayer k l (R*p.1.1) (R*q.1.1) _ _ _ _ ha hc hv hw (by linarith only [hx]) hz
  subst l
  let X := 1000*R*(q.1.1-p.1.1)
  let Y := 1000*R*(q.1.2-p.1.2)
  let Z := 20000*(Real.sin (R*q.1.1)-Real.sin (R*p.1.1))
  have ht := omTrig _ _ X Z (by dsimp [X]; ring : X=1000*(R*q.1.1 - R*p.1.1)) rfl (omTaylor _ _)
  have ht' := omTrig _ _ (-X) (-Z) (by dsimp [X]; ring : -X=1000*(R*p.1.1 - R*q.1.1)) (by dsimp [Z]; ring) (omTaylor _ _)
  have d₁ := omDot R hR p q u v X Y Z hu hv rfl rfl ht
  have d₂ := omDot R hR q p s w (-X) (-Y) (-Z) hs hw (by dsimp [X]; ring) (by dsimp [Y]; ring) ht'
  obtain ⟨hX,hY⟩ := omChordZero _ _ _ _ _ _ X Y Z (by dsimp [X]; linarith only [hx]) (by dsimp [Y]; linarith only [hy]) (by dsimp [Z]; linarith only [hz]) d₁ d₂
  have hne : 1000*R ≠ 0 := by positivity
  have hp : p=q := by
    apply Subtype.ext
    apply Prod.ext <;> apply Eq.symm <;> apply sub_eq_zero.mp
    · exact (mul_eq_zero.mp hX).resolve_left hne
    · exact (mul_eq_zero.mp hY).resolve_left hne
  subst q
  have hvw : v=w := by linarith only [hz]
  subst w
  have hus : u=s := omSameUV R p u s v (by linarith only [hx]) (by linarith only [hy])
  subst s
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_442266.main := by
  exact ⟨omHome,fun R hR => omClosed R (omInjective R hR)⟩
