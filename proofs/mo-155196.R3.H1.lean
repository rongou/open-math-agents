import OMAReductions.R_mo_155196_R3

/- Credit: @bigdegenenergy. -/
open OMA.S_mo_155196 Set
namespace FourLines
noncomputable section
abbrev F := Plane →ᵃ[ℝ] ℝ
private lemma dimP : Module.finrank ℝ Plane = 2 := by simp [Plane]
private lemma dimF : Module.finrank ℝ F = 3 := by rw [AffineMap.finrank_eq, dimP]; simp
private def Tri (S : Set Plane) := ∃ v : Fin 3 → Plane, AffineIndependent ℝ v ∧ S = interior (convexHull ℝ (range v))
private lemma shift (f : F) (x v : Plane) (t : ℝ) : f (t • v + x) = t * f.linear v + f x := by
  simpa [vadd_eq_add] using f.map_vadd x (t • v)
private lemma diff (f : F) (x y : Plane) : f.linear (x-y) = f x - f y := by
  exact (f.linearMap_vsub x y)
private lemma ray {S : Set Plane} (hb : Bornology.IsBounded S) {x v : Plane}
    (h : ∀ t : ℝ, 0 ≤ t → t • v + x ∈ S) : v = 0 := by
  by_contra hn
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  let t := (max C 0 + ‖x‖ + 1) / ‖v‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hd := hC _ (h t ht)
  have he := norm_sub_le (t • v + x) x
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      show t * ‖v‖ = _ from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)] at he
  linarith [le_max_left C 0]
private def pos3 (f : Fin 3 → F) := {y : Plane | ∀ i, 0 < f i y}
private lemma noDir {f : Fin 3 → F} {x : Plane} (hx : x ∈ pos3 f)
    (hb : Bornology.IsBounded (pos3 f)) {v : Plane} (hv : ∀ i, 0 ≤ (f i).linear v) : v = 0 := by
  apply ray hb (x := x)
  intro t ht i
  rw [shift]; exact add_pos_of_nonneg_of_pos (mul_nonneg ht (hv i)) (hx i)
private lemma vertex {a b c : F} {x : Plane} (ha : 0 < a x) (hb : 0 < b x) (hc : 0 < c x)
    (h : ∀ v, 0 ≤ a.linear v → 0 ≤ b.linear v → 0 ≤ c.linear v → v = 0) :
    ∃ p, a p = 0 ∧ b p = 0 ∧ 0 < c p := by
  let T := a.linear.prod b.linear
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h₁ : a.linear v = 0 := congrArg Prod.fst hv
    have h₂ : b.linear v = 0 := congrArg Prod.snd hv
    rcases le_total 0 (c.linear v) with h₃ | h₃
    · exact h v h₁.ge h₂.ge h₃
    · simpa using h (-v) (by simp [h₁]) (by simp [h₂]) (by simpa using h₃)
  have sur : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dimP, Module.finrank_prod]) : Function.Injective T ↔ _).mp inj
  obtain ⟨v,hv⟩ := sur (-a x, -b x)
  have h₁ : a.linear v = -a x := congrArg Prod.fst hv
  have h₂ : b.linear v = -b x := congrArg Prod.snd hv
  let p := v + x
  have hp (f : F) : f p = f.linear v + f x := by simpa [p] using shift f x v 1
  have hp₁ : a p = 0 := by rw [hp,h₁]; ring
  have hp₂ : b p = 0 := by rw [hp,h₂]; ring
  refine ⟨p,hp₁,hp₂,?_⟩
  by_contra! hh
  have hz := h (x-p) (by rw [diff,hp₁]; linarith) (by rw [diff,hp₂]; linarith) (by rw [diff]; linarith)
  have he := sub_eq_zero.mp hz
  rw [he,hp₁] at ha
  exact lt_irrefl _ ha
private lemma three {f : Fin 3 → F} {x : Plane} (hx : x ∈ pos3 f)
    (hb : Bornology.IsBounded (pos3 f)) : Tri (pos3 f) := by
  classical
  have V (i j k : Fin 3) (hh : ∀ l, l = i ∨ l = j ∨ l = k) := vertex (hx i) (hx j) (hx k)
    (fun v a b c => noDir hx hb (v := v) (fun l => by rcases hh l with rfl|rfl|rfl <;> assumption))
  have pts (k : Fin 3) : ∃ p, 0 < f k p ∧ ∀ j, j ≠ k → f j p = 0 := by
    fin_cases k
    · obtain ⟨p,a,b,c⟩ := V 1 2 0 (by decide)
      exact ⟨p,c,by intro j hj; fin_cases j <;> simp_all⟩
    · obtain ⟨p,a,b,c⟩ := V 0 2 1 (by decide)
      exact ⟨p,c,by intro j hj; fin_cases j <;> simp_all⟩
    · obtain ⟨p,a,b,c⟩ := V 0 1 2 (by decide)
      exact ⟨p,c,by intro j hj; fin_cases j <;> simp_all⟩
  choose p hp hz using pts
  let g (i : Fin 3) : F := (f i (p i))⁻¹ • f i
  have hg (i j) : g i (p j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j; simp [g,(hp i).ne']
    · simp [g,hij,hz j i hij]
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w z hw hz' he
    funext i
    have H := congrArg (g i) he
    rw [Finset.map_affineCombination _ _ _ hw, Finset.map_affineCombination _ _ _ hz',
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hz'] at H
    simpa [Function.comp_def,hg] using H
  let B : AffineBasis (Fin 3) ℝ Plane := ⟨p,hind,hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [dimP])⟩
  have hcoord (i) : B.coord i = g i := by
    apply AffineMap.ext_on B.tot
    rintro _ ⟨j,rfl⟩
    change B.coord i (B j) = g i (p j)
    by_cases hh : i = j <;> simp [hh,hg, Ne.symm]
  refine ⟨p,hind,?_⟩
  change pos3 f = interior (convexHull ℝ (range B))
  rw [B.interior_convexHull]
  ext y
  simp [pos3,hcoord,g,mul_pos_iff_of_pos_left (inv_pos.mpr (hp _))]

private lemma kerdim {f : Plane →ₗ[ℝ] ℝ} (h : f ≠ 0) : Module.finrank ℝ (LinearMap.ker f) = 1 := by
  have := Module.Dual.finrank_ker_add_one_of_ne_zero h
  rw [dimP] at this
  omega
private lemma equation {L : AffineSubspace ℝ Plane} (h : IsLine L) :
    ∃ f : F, ∀ x, x ∈ L ↔ f x = 0 := by
  obtain ⟨⟨p,hp⟩,hd⟩ := h
  have hlt : L.direction < ⊤ := lt_top_iff_ne_top.mpr (by intro hh; rw [hh,finrank_top,dimP] at hd; omega)
  obtain ⟨g,hg,hk⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have he : L.direction = LinearMap.ker g := Submodule.eq_of_le_of_finrank_le
    (fun v hv => show g v = 0 from (Submodule.mem_bot ℝ).mp (hk ▸ (Submodule.mem_map_of_mem hv : g v ∈ L.direction.map g))) (by rw [kerdim hg,hd])
  refine ⟨g.toAffineMap - AffineMap.const ℝ Plane (g p),fun x => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp,he]
  simp [LinearMap.mem_ker,vsub_eq_sub]
private lemma zeroLine {f : F} (h : f.linear ≠ 0) : ∃ L : AffineSubspace ℝ Plane,
    IsLine L ∧ ∀ x, x ∈ L ↔ f x = 0 := by
  obtain ⟨p,hp⟩ := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero h) (-f 0)
  have h0 : f p = 0 := by have := diff f p 0; simp [hp] at this; linarith
  refine ⟨AffineSubspace.mk' p (LinearMap.ker f.linear), ⟨⟨p,AffineSubspace.self_mem_mk' ..⟩,?_⟩,?_⟩
  · rw [AffineSubspace.direction_mk',kerdim h]
  · intro x; rw [AffineSubspace.mem_mk']; simp [vsub_eq_sub, LinearMap.mem_ker,diff,h0]
private def dom (s : List F) := {x : Plane | ∀ f ∈ s, f x ≠ 0}
private def Side (f : F) (x y : Plane) := 0 < f x * f y
private def cell (s : List F) (x : Plane) := {y : Plane | ∀ f ∈ s, Side f x y}
private lemma comp_dom (s : List F) {x : Plane} (hx : x ∈ dom s) : connectedComponentIn (dom s) x = cell s x := by
  have mem : x ∈ cell s x := fun f hf => mul_self_pos.mpr (hx f hf)
  apply Subset.antisymm
  · intro y hy f hf
    let g : F := f x • f
    by_contra! hn
    have hn' : g y ≤ 0 := le_of_not_gt hn
    have h0 : 0 ≤ g x := mul_self_nonneg _
    obtain ⟨z,hz,he⟩ := (isPreconnected_connectedComponentIn).intermediate_value hy (mem_connectedComponentIn hx) g.continuous_of_finiteDimensional.continuousOn (show (0:ℝ) ∈ Icc (g y) (g x) from ⟨hn',h0⟩)
    exact (mul_ne_zero (hx f hf) (connectedComponentIn_subset _ _ hz f hf)) he
  · have cv : Convex ℝ (cell s x) := by
      have he : cell s x = ⋂ f ∈ s, (f x • f : F) ⁻¹' Ioi 0 := by ext; simp [cell,Side]
      rw [he]; exact convex_iInter (fun f => convex_iInter (fun _ => (convex_Ioi _).affine_preimage _))
    apply cv.isPreconnected.subset_connectedComponentIn mem
    intro y hy f hf he
    have := hy f hf; simp [Side,he] at this
private def OK (D : Set Plane) := ∀ x ∈ D, Bornology.IsBounded (connectedComponentIn D x) → Tri (connectedComponentIn D x)
private def Aug (D : Set Plane) := ∃ e : F, e ≠ 0 ∧ OK (D ∩ {y | e y ≠ 0})
private lemma ok_of (s : List F) (h : ∀ x ∈ dom s, Bornology.IsBounded (cell s x) → Tri (cell s x)) : OK (dom s) := by
  intro x hx; rw [comp_dom _ hx]; exact h _ hx
private lemma aug_of_ok {s : List F} (h : OK (dom s)) : Aug (dom s) := by
  refine ⟨AffineMap.const ℝ Plane 1, ?_, ?_⟩
  · intro he; have := DFunLike.congr_fun he (0 : Plane); simp at this
  · simpa using h
private lemma cut3 {S : Set Plane} {x : Plane} (hx : x ∈ S) (hb : Bornology.IsBounded S) (a b c : F)
    (hh : ∀ y, y ∈ S ↔ 0 < a y ∧ 0 < b y ∧ 0 < c y) : Tri S := by
  have he : S = pos3 ![a,b,c] := by ext y; simpa [pos3,Fin.forall_fin_succ] using hh y
  rw [he] at hx hb ⊢; exact three hx hb
private lemma side3 {S : Set Plane} {x : Plane} (hx : x ∈ S) (hb : Bornology.IsBounded S) (a b c : F)
    (hh : ∀ y, y ∈ S ↔ Side a x y ∧ Side b x y ∧ Side c x y) : Tri S :=
  cut3 hx hb (a x • a) (b x • b) (c x • c) hh
private lemma mem_cell {s : List F} {x : Plane} (hx : x ∈ dom s) : x ∈ cell s x :=
  fun f hf => mul_self_pos.mpr (hx f hf)
private lemma nz_scale {r : ℝ} (h : r ≠ 0) (f : F) (x : Plane) : (r • f) x ≠ 0 ↔ f x ≠ 0 := by simp [h]

private lemma mixpos {p q r u v w : ℝ} (hs : p+q+r=0) (hr : r ≠ 0)
    (hsign : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) (he : p*u+q*v+r*w=0)
    (hu : 0<u) (hv : 0<v) : 0<w := by
  by_contra! hw
  rcases hsign with ⟨hp,hq⟩|⟨hp,hq⟩
  · have h : r < 0 := by rcases lt_or_gt_of_ne hr with h|h <;> linarith
    rcases lt_or_ge 0 p with hl|hl
    · linarith [mul_pos hl hu, mul_nonneg hq hv.le,mul_nonneg_of_nonpos_of_nonpos h.le hw]
    · have : 0 < q := by linarith
      linarith [mul_nonneg hp hu.le,mul_pos this hv,mul_nonneg_of_nonpos_of_nonpos h.le hw]
  · have h : 0 < r := by rcases lt_or_gt_of_ne hr with h|h <;> linarith
    rcases lt_or_ge p 0 with hl|hl
    · linarith [mul_neg_of_neg_of_pos hl hu, mul_nonpos_of_nonpos_of_nonneg hq hv.le,mul_nonpos_of_nonneg_of_nonpos h.le hw]
    · have : q < 0 := by linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hp hu.le,mul_neg_of_neg_of_pos this hv,mul_nonpos_of_nonneg_of_nonpos h.le hw]
private lemma drop_form {a b c : F} {x : Plane} {p q r : ℝ}
    (hx : a x ≠ 0 ∧ b x ≠ 0 ∧ c x ≠ 0) (he : ∀ y, p*a y + q*b y + r*c y = 0)
    (hr : r*c x ≠ 0) (hs : (0 ≤ p*a x ∧ 0 ≤ q*b x) ∨ (p*a x ≤ 0 ∧ q*b x ≤ 0))
    (y : Plane) (ha : Side a x y) (hb : Side b x y) : Side c x y := by
  have pos (f : F) (hn : f x ≠ 0) : Side f x y ↔ 0 < f y / f x := by
    simp only [Side,lt_div_iff₀] <;> first | rfl | skip
    exact (by rw [div_eq_mul_inv,mul_pos_iff,mul_pos_iff]; simp [and_comm,or_comm])
  apply (pos c hx.2.2).mpr
  apply mixpos (he x) hr hs _ ((pos a hx.1).mp ha) ((pos b hx.2.1).mp hb)
  field_simp [hx.1,hx.2.1,hx.2.2]
  linear_combination he y
private lemma dependent_three (a b c d : F) (p q r : ℝ) (hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0)
    (he : ∀ y, p*a y + q*b y + r*c y = 0) : Aug (dom [a,b,c,d]) := by
  apply aug_of_ok; apply ok_of
  intro x hx hb
  have H := mem_cell hx
  have X : a x ≠ 0 ∧ b x ≠ 0 ∧ c x ≠ 0 ∧ d x ≠ 0 := by simpa [dom] using hx
  have hn' : p*a x ≠ 0 ∨ q*b x ≠ 0 ∨ r*c x ≠ 0 := hn.imp (mul_ne_zero · X.1) (Or.imp (mul_ne_zero · X.2.1) (mul_ne_zero · X.2.2.1))
  have signs {u v w : ℝ} (hh : u+v+w=0) (hnn : u≠0 ∨ v≠0 ∨ w≠0) :
      (w≠0 ∧ ((0≤u ∧ 0≤v) ∨ (u≤0 ∧ v≤0))) ∨
      (v≠0 ∧ ((0≤u ∧ 0≤w) ∨ (u≤0 ∧ w≤0))) ∨
      (u≠0 ∧ ((0≤v ∧ 0≤w) ∨ (v≤0 ∧ w≤0))) := by
    rcases lt_trichotomy u 0 with h|h|h <;> rcases lt_trichotomy v 0 with k|k|k <;> rcases lt_trichotomy w 0 with l|l|l <;> first | linarith | simp_all [le_of_lt,ne_of_lt,ne_of_gt]
  rcases signs (he x) hn' with ⟨hr,hs⟩|⟨hq,hs⟩|⟨hp,hs⟩
  · have K := drop_form ⟨X.1,X.2.1,X.2.2.1⟩ he hr hs
    apply side3 H hb a b d; intro y; specialize K y; simp [cell]; tauto
  · have K := drop_form (a:=a) (b:=c) (c:=b) ⟨X.1,X.2.2.1,X.2.1⟩ (fun y => show p*a y+r*c y+q*b y=0 by linarith [he y]) hq hs
    apply side3 H hb a c d; intro y; specialize K y; simp [cell]; tauto
  · have K := drop_form (a:=b) (b:=c) (c:=a) ⟨X.2.1,X.2.2.1,X.1⟩ (fun y => show q*b y+r*c y+p*a y=0 by linarith [he y]) hp hs
    apply side3 H hb b c d; intro y; specialize K y; simp [cell]; tauto

private def pair (e a b : F) (x y : Plane) := 0 < e y ∧ Side a x y ∧ Side b x y
private lemma sidePos {f : F} {x y : Plane} (h : 0 < f x) : Side f x y ↔ 0 < f y := mul_pos_iff_of_pos_left h
private lemma sideNeg {f : F} {x y : Plane} (h : f x < 0) : Side f x y ↔ f y < 0 := by simp [Side,mul_pos_iff,h,not_lt_of_gt h]
private lemma splitPair {e a b : F} {x : Plane} (he : ∀ y, e y = a y + b y)
    (hp : 0 < e x) (ha : a x ≠ 0) (hb : b x ≠ 0) :
    (0 < a x ∧ 0 < b x ∧ ∀ y, pair e a b x y ↔ 0 < a y ∧ 0 < b y) ∨
    ∃ q : F, ∀ y, pair e a b x y ↔ 0 < e y ∧ 0 < q y := by
  rcases lt_or_gt_of_ne ha with h|h
  · have k : 0 < b x := by linarith [he x]
    right; refine ⟨-a,fun y => ?_⟩
    simp only [pair,sideNeg h,sidePos k,show (-a) y = -a y from rfl,neg_pos]
    constructor
    · tauto
    · rintro ⟨hy,hh⟩; exact ⟨hy,hh,by linarith [he y]⟩
  rcases lt_or_gt_of_ne hb with k|k
  · right; refine ⟨-b,fun y => ?_⟩
    simp only [pair,sideNeg k,sidePos h,show (-b) y = -b y from rfl,neg_pos]
    constructor
    · tauto
    · rintro ⟨hy,hh⟩; exact ⟨hy,by linarith [he y],hh⟩
  · left; refine ⟨h,k,fun y => ?_⟩
    simp only [pair,sidePos h,sidePos k]; constructor
    · tauto
    · rintro ⟨h1,h2⟩; exact ⟨by linarith [he y],h1,h2⟩
private lemma chamber {S : Set Plane} {x v : Plane} (hx : x ∈ S) (hb : Bornology.IsBounded S)
    (e a b c d : F) (h1 : ∀ y, e y = a y + b y) (h2 : ∀ y, e y = c y + d y)
    (hS : ∀ y, y ∈ S ↔ pair e a b x y ∧ pair e c d x y)
    (hv : v ≠ 0) (hva : 0 ≤ a.linear v) (hvb : 0 ≤ b.linear v) (hvc : 0 ≤ c.linear v) (hvd : 0 ≤ d.linear v) : Tri S := by
  obtain ⟨⟨hp,ha,hb'⟩,_,hc,hd⟩ := (hS x).mp hx
  rcases splitPair h1 hp (mul_self_pos.mp ha) (mul_self_pos.mp hb') with ⟨pa,pb,H⟩|⟨p,H⟩ <;>
    rcases splitPair h2 hp (mul_self_pos.mp hc) (mul_self_pos.mp hd) with ⟨pc,pd,K⟩|⟨q,K⟩
  · exfalso; apply hv; apply ray hb (x := x)
    intro t ht; rw [hS,H,K]; simp only [shift]
    exact ⟨⟨by positivity,by positivity⟩,by positivity,by positivity⟩
  · apply cut3 hx hb a b q
    intro y; rw [hS,H,K]; constructor
    · tauto
    · rintro ⟨ha,hb,hq⟩; exact ⟨⟨ha,hb⟩,by linarith [h1 y],hq⟩
  · apply cut3 hx hb c d p
    intro y; rw [hS,H,K]; constructor
    · tauto
    · rintro ⟨hc,hd,hp⟩; exact ⟨⟨by linarith [h2 y],hp⟩,hc,hd⟩
  · apply cut3 hx hb e p q; intro y; rw [hS,H,K]; tauto
private lemma side_scale (r : ℝ) (hr : r ≠ 0) (a : F) (x y : Plane) : Side (r • a) x y ↔ Side a x y := by
  change 0 < (r*a x)*(r*a y) ↔ _
  rw [show (r*a x)*(r*a y) = (r*r)*(a x*a y) by ring,mul_pos_iff_of_pos_left (mul_self_pos.mpr hr)]; rfl
private lemma paired (a b c d : F) (he : a+b = c+d) {v : Plane} (hv : v ≠ 0)
    (ha : 0 ≤ a.linear v) (hb : 0 ≤ b.linear v) (hc : 0 ≤ c.linear v) (hd : 0 ≤ d.linear v) : Aug (dom [a,b,c,d]) := by
  let e := a+b
  by_cases hn : e = 0
  · apply dependent_three a b c d 1 1 0 (by norm_num)
    intro y; simpa [e] using DFunLike.congr_fun hn y
  refine ⟨e,hn,?_⟩
  have heq : dom [a,b,c,d] ∩ {y | e y ≠ 0} = dom [e,a,b,c,d] := by ext y; simp [dom]; tauto
  rw [heq]; apply ok_of
  intro x hx hbnd
  let r := e x
  have hr : r ≠ 0 := hx e (by simp)
  have H1 (y) : e y = a y + b y := rfl
  have H2 (y) : e y = c y + d y := DFunLike.congr_fun he y
  refine chamber (mem_cell hx) hbnd (r • e) (r • a) (r • b) (r • c) (r • d)
    (fun y => by change r * e y = r * a y + r * b y; rw [H1,mul_add])
    (fun y => by change r * e y = r * c y + r * d y; rw [H2,mul_add]) ?_ (v := r • v) (smul_ne_zero hr hv) ?_ ?_ ?_ ?_
  · intro y; simp only [pair, side_scale _ hr]; change _ ↔ (Side e x y ∧ _) ∧ Side e x y ∧ _
    simp [cell]; tauto
  all_goals change 0 ≤ r * (_ : Plane →ₗ[ℝ] ℝ) (r • v)
  all_goals rw [map_smul]; simp only [smul_eq_mul,← mul_assoc]; apply mul_nonneg (mul_self_nonneg _) <;> assumption

private def OddSlope (u v w : ℝ) := (0≤u ∧ v≤0 ∧ w≤0) ∨ (u≤0 ∧ 0≤v ∧ 0≤w)
private lemma balance (a b c d : F) (he : a+b+c+d = 0) {v : Plane} (hv : v ≠ 0) (ha : a.linear v = 0)
    (hs : OddSlope (b.linear v) (c.linear v) (d.linear v)) : Aug (dom [a,b,c,d]) := by
  have heq : dom [a,b,c,d] = dom [a,b,-c,-d] := by ext y; simp [dom,show (-c) y = -c y from rfl,show (-d) y = -d y from rfl]
  rw [heq]
  have HE : a + b = -c + -d := by rw [← sub_eq_zero]; convert he using 1 <;> abel
  rcases hs with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
  · exact paired _ _ _ _ HE hv ha.ge h1 (neg_nonneg.mpr h2) (neg_nonneg.mpr h3)
  · apply paired _ _ _ _ HE (v := -v) (neg_ne_zero.mpr hv)
    · simp [ha]
    · simpa using h1
    · change 0 ≤ -c.linear (-v); simpa using h2
    · change 0 ≤ -d.linear (-v); simpa using h3
private lemma four_sum (a b c d : F) (he : a+b+c+d = 0) : Aug (dom [a,b,c,d]) := by
  obtain ⟨v,hv,ha⟩ : ∃ v : Plane, v ≠ 0 ∧ a.linear v = 0 := by
    by_cases h : a.linear = 0
    · obtain ⟨v,hv⟩ := exists_ne (0 : Plane); exact ⟨v,hv,by simp [h]⟩
    · obtain ⟨⟨v,hv⟩,hh⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker a.linear)).mp (by rw [kerdim h]; decide)
      exact ⟨v,fun he => hh (Subtype.ext he),hv⟩
  have H : a.linear v + b.linear v + c.linear v + d.linear v = 0 := congrArg (fun f : F => f.linear v) he
  have signs {u w z : ℝ} (hh : u+w+z=0) : OddSlope u w z ∨ OddSlope w u z ∨ OddSlope z u w := by
    unfold OddSlope; grind
  rcases signs (show b.linear v+c.linear v+d.linear v=0 by linarith) with hh|hh|hh
  · exact balance _ _ _ _ he hv ha hh
  · rw [show dom [a,b,c,d] = dom [a,c,b,d] by ext y; simp [dom]; tauto]
    apply balance _ _ _ _ _ hv ha hh; simpa only [add_assoc,add_left_comm,add_comm] using he
  · rw [show dom [a,b,c,d] = dom [a,d,b,c] by ext y; simp [dom]; tauto]
    apply balance _ _ _ _ _ hv ha hh; simpa only [add_assoc,add_left_comm,add_comm] using he
private lemma four (a b c d : F) : Aug (dom [a,b,c,d]) := by
  classical
  let f : Fin 4 → F := ![a,b,c,d]
  have hdep : ¬LinearIndependent ℝ f := by
    intro h; have := h.fintype_card_le_finrank; simp [dimF] at this
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let p := g 0; let q := g 1; let r := g 2; let s := g 3
  have he : p • a + q • b + r • c + s • d = 0 := by simpa [p,q,r,s,f,Fin.sum_univ_four,add_assoc] using hg
  have E (y : Plane) : p*a y + q*b y + r*c y + s*d y = 0 := DFunLike.congr_fun he y
  have hn : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0 := by by_contra! hh; fin_cases i <;> tauto
  by_cases hp : p = 0
  · rw [show dom [a,b,c,d] = dom [b,c,d,a] by ext y; simp [dom]; tauto]
    apply dependent_three _ _ _ _ q r s (by tauto); intro y; simpa [hp] using E y
  by_cases hq : q = 0
  · rw [show dom [a,b,c,d] = dom [a,c,d,b] by ext y; simp [dom]; tauto]
    apply dependent_three _ _ _ _ p r s (Or.inl hp); intro y; simpa [hq] using E y
  by_cases hr : r = 0
  · rw [show dom [a,b,c,d] = dom [a,b,d,c] by ext y; simp [dom]; tauto]
    apply dependent_three _ _ _ _ p q s (Or.inl hp); intro y; simpa [hr] using E y
  by_cases hs : s = 0
  · apply dependent_three _ _ _ _ p q r (Or.inl hp); intro y; simpa [hs] using E y
  rw [show dom [a,b,c,d] = dom [p • a,q • b,r • c,s • d] by ext y; simp [dom,hp,hq,hr,hs]]
  exact four_sum _ _ _ _ he
end
end FourLines

open FourLines in
theorem OMA.solution : OMA.R_mo_155196_R3.H1 := by
  classical
  intro lines _ hcard hlines _
  obtain ⟨A,B,C,D,_,_,_,_,_,_,rfl⟩ := Set.ncard_eq_four.mp hcard
  obtain ⟨a,ha⟩ := equation (hlines A (by simp))
  obtain ⟨b,hb⟩ := equation (hlines B (by simp))
  obtain ⟨c,hc⟩ := equation (hlines C (by simp))
  obtain ⟨d,hd⟩ := equation (hlines D (by simp))
  have H : OMA.S_mo_155196.Complement {A,B,C,D} = dom [a,b,c,d] := by
    ext x; simp [OMA.S_mo_155196.Complement,dom,ha,hb,hc,hd]
  obtain ⟨e,hn,good⟩ := four a b c d
  have hi (L : AffineSubspace ℝ Plane) : OMA.S_mo_155196.Complement (insert L {A,B,C,D}) = dom [a,b,c,d] ∩ (L : Set Plane)ᶜ := by
    rw [← H]; ext x; simp [OMA.S_mo_155196.Complement]; tauto
  by_cases he : e.linear = 0
  · have hconst (y : Plane) : e y = e 0 := by have HH := diff e y 0; simp [he] at HH; linarith
    have h0 : e 0 ≠ 0 := by intro h; apply hn; ext y; exact (hconst y).trans h
    have heq : {y | e y ≠ 0} = univ := by ext y; simp [hconst y,h0]
    rw [heq,inter_univ] at good
    refine ⟨A,hlines A (by simp),?_⟩
    rw [Set.insert_eq_of_mem (show A ∈ ({A,B,C,D} : Set _) by simp),H]; exact good
  · obtain ⟨L,hL,eqL⟩ := zeroLine he
    refine ⟨L,hL,?_⟩; rw [hi,show (L : Set Plane)ᶜ = {y | e y ≠ 0} by ext y; exact not_congr (eqL y)]
    exact good
