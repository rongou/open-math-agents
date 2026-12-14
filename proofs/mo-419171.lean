import OMAStatements.S_mo_419171
import Mathlib

private lemma mixBound {u v F G p : ℝ} (hu : u < 0) (hv : 0 < v)
    (h : p ≤ (v / (v-u))*F + (-u / (v-u))*G) : (p-G)/v ≤ (p-F)/u := by
  have hd : 0 < v-u := by linarith
  field_simp [ne_of_gt hd] at h
  apply (le_div_iff_of_neg hu).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  nlinarith

private lemma scalarBound {X : Type} {s : X → Prop} {q F : X → ℝ} {p : ℝ}
    (neg : ∃ x, s x ∧ q x < 0) (base : ∀ x, s x → q x ≤ 0 → p ≤ F x)
    (mix : ∀ x y, s x → s y → q x < 0 → 0 < q y → (p-F y)/q y ≤ (p-F x)/q x) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x, s x → p ≤ F x + k*q x := by
  let T : Set ℝ := insert 0 {t | ∃ y, s y ∧ 0 < q y ∧ t = (p-F y)/q y}
  have ub (x) (hx : s x) (hn : q x < 0) : (p-F x)/q x ∈ upperBounds T := by
    intro z hz
    rcases hz with rfl | ⟨y,hy,hp,rfl⟩
    · apply (le_div_iff_of_neg hn).2
      linarith [base x hx hn.le]
    · exact mix x y hx hy hn hp
  obtain ⟨w,hw,hn⟩ := neg
  have hb : BddAbove T := ⟨_,ub w hw hn⟩
  have hz : 0 ∈ T := Set.mem_insert ..
  refine ⟨sSup T, le_csSup hb hz, ?_⟩
  intro x hx
  rcases lt_trichotomy (q x) 0 with hn | he | hp
  · have h := (le_div_iff_of_neg hn).mp (csSup_le ⟨0,hz⟩ (ub x hx hn))
    linarith
  · simpa [he] using base x hx he.le
  · have hm : (p-F x)/q x ∈ T := Set.mem_insert_of_mem _ ⟨x,hx,hp,rfl⟩
    have h := (div_le_iff₀ hp).mp (le_csSup hb hm)
    linarith

private lemma removeOne {X : Type} [AddCommGroup X] [Module ℝ X] {s : Set X} (hs : Convex ℝ s) {q F : X → ℝ} (hq : ConvexOn ℝ Set.univ q) (hf : ConvexOn ℝ Set.univ F) {p : ℝ} (neg : ∃ x ∈ s, q x < 0) (base : ∀ x ∈ s, q x ≤ 0 → p ≤ F x) : ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ s, p ≤ F x + k*q x := by
  apply scalarBound neg base
  intro x y hx hy hn hp
  let A := q y / (q y-q x)
  let B := -q x / (q y-q x)
  have hd : 0 < q y-q x := by linarith
  have ha : 0 ≤ A := div_nonneg hp.le hd.le
  have hb : 0 ≤ B := div_nonneg (neg_nonneg.mpr hn.le) hd.le
  have hab : A+B=1 := by dsimp [A,B]; field_simp; ring
  have hz : A*q x+B*q y=0 := by dsimp [A,B]; field_simp; ring
  have hg := hq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hh := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  apply mixBound hn hp
  exact (base _ (hs hx hy ha hb hab) (hg.trans hz.le)).trans hh

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  intro X _ _ f g a b c d p hf hg
  rintro ⟨w,hw,ha,hb⟩ base
  have aff (t : X →ₗ[ℝ] ℝ) (e : ℝ) (x y : X) (A B : ℝ) (h : A+B=1) : t (A • x + B • y)+e = A*(t x+e)+B*(t y+e) := by
    simp only [map_add,map_smul,smul_eq_mul]; nlinarith [congrArg (· * e) h]
  have cv (t : X →ₗ[ℝ] ℝ) (e : ℝ) : ConvexOn ℝ Set.univ (fun x => t x+e) := ⟨convex_univ,fun {x} _ {y} _ {A B} _ _ h => (aff t e x y A B h).le⟩
  let E : Set X := {x | b x+d=0}
  have ce : Convex ℝ E := by
    intro x hx y hy A B _ _ h
    change b x+d=0 at hx; change b y+d=0 at hy
    change b _+d=0; rw [aff b d x y A B h,hx,hy]; ring
  let S : Set X := {x | a x+c ≤ 0} ∩ E
  have cs : Convex ℝ S := by
    intro x hx y hy A B hA hB h
    refine ⟨?_,ce hx.2 hy.2 hA hB h⟩
    change a _+c ≤ 0; rw [aff a c x y A B h]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hx.1) (mul_nonpos_of_nonneg_of_nonpos hB hy.1)
  obtain ⟨l,hl,H⟩ := removeOne cs hg hf ⟨w,⟨ha,hb⟩,hw⟩ (fun x hx h => base x h hx.1 hx.2)
  let F := fun x => f x+l*g x
  have cf : ConvexOn ℝ Set.univ F := hf.add (hg.smul hl)
  have step : ∃ m : ℝ, 0 ≤ m ∧ ∀ x ∈ E, p ≤ F x+m*(a x+c) := by
    by_cases h : ∃ x ∈ E, a x+c<0
    · exact removeOne ce (cv a c) cf h (fun x hx hq => H x ⟨hq,hx⟩)
    · refine ⟨0,le_rfl,fun x hx => ?_⟩
      have hn : ¬ a x+c>0 := by
        intro hp
        apply h; refine ⟨w+w-x,?_,?_⟩
        · change b x+d=0 at hx; change b _+d=0; simp; linarith
        · simp; linarith
      simpa [F] using H x ⟨le_of_not_gt hn,hx⟩
  obtain ⟨m,hm,Hm⟩ := step
  let G := fun x => F x+m*(a x+c)
  have cg : ConvexOn ℝ Set.univ G := cf.add ((cv a c).smul hm)
  let q := fun x => b x+d
  by_cases pos : ∃ y, 0 < q y
  · obtain ⟨y,hy⟩ := pos
    let T : Set ℝ := {t | ∃ z, 0 < q z ∧ t=(p-G z)/q z}
    have ub (x) (hn : q x < 0) : (p-G x)/q x ∈ upperBounds T := by
      rintro _ ⟨z,hz,rfl⟩
      apply mixBound hn hz
      let A := q z/(q z-q x); let B := -q x/(q z-q x)
      have hd : 0 < q z-q x := by linarith
      have hab : A+B=1 := by dsimp [A,B]; field_simp; ring
      have he : A • x+B • z ∈ E := by
        change b _+d=0; rw [aff b d x z A B hab]; change A*q x+B*q z=0; dsimp [A,B]; field_simp; ring
      exact (Hm _ he).trans (cg.2 (Set.mem_univ x) (Set.mem_univ z) (div_nonneg hz.le hd.le) (div_nonneg (neg_nonneg.mpr hn.le) hd.le) hab)
    have hn : q (w+w-y)<0 := by dsimp [q] at *; simp; linarith
    have bounded : BddAbove T := ⟨_,ub _ hn⟩
    refine ⟨l,m,sSup T,hl,hm,fun x => ?_⟩
    change p ≤ G x+sSup T*q x
    rcases lt_trichotomy (q x) 0 with hx|hx|hx
    · have h := (le_div_iff_of_neg hx).mp (csSup_le (show T.Nonempty from ⟨_,y,hy,rfl⟩) (ub x hx)); linarith
    · rw [hx,mul_zero,add_zero]; exact Hm x hx
    · have h := (div_le_iff₀ hx).mp (le_csSup bounded (show (p-G x)/q x ∈ T from ⟨x,hx,rfl⟩)); linarith
  · refine ⟨l,m,0,hl,hm,fun x => ?_⟩
    have h1 := not_exists.mp pos x
    have h2 := not_exists.mp pos (w+w-x)
    simp [q] at h1 h2
    simpa [G,F] using Hm x (show b x+d=0 by linarith)
