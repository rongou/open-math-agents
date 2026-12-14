import OMAStatements.S_mo_168266

open OMA.S_mo_168266

namespace OMA.P_mo_168266
open scoped Classical

def Agree {X : Type} (fs : List (X → ℝ)) (p q : X) : Prop :=
  ∀ f ∈ fs, SignType.sign (f p) = SignType.sign (f q)

lemma agree_refl {X : Type} (fs : List (X → ℝ)) (p : X) : Agree fs p p := fun _ _ => rfl

lemma agree_symm {X : Type} {fs : List (X → ℝ)} {p q : X} (h : Agree fs p q) : Agree fs q p :=
  fun f hf => (h f hf).symm

lemma agree_trans {X : Type} {fs : List (X → ℝ)} {p q r : X} (h : Agree fs p q)
    (h' : Agree fs q r) : Agree fs p r :=
  fun f hf => (h f hf).trans (h' f hf)

lemma agree_cons {X : Type} {g : X → ℝ} {fs : List (X → ℝ)} {p q : X}
    (h1 : SignType.sign (g p) = SignType.sign (g q)) (h2 : Agree fs p q) : Agree (g :: fs) p q := by
  intro f hf
  rcases List.mem_cons.1 hf with h | h
  · subst h; exact h1
  · exact h2 f h

lemma step_const {X : Type} (g : X → ℝ) (fs : List (X → ℝ)) (B : ℕ)
    (hW0 : ∃ W0 : Finset X, W0.card ≤ B ∧ ∀ p, ∃ w ∈ W0, Agree fs w p)
    (hc : ∀ p q, SignType.sign (g p) = SignType.sign (g q)) :
    ∃ W : Finset X, W.card ≤ B ∧ ∀ p, ∃ w ∈ W, Agree (g :: fs) w p := by
  obtain ⟨W0, hc0, hW⟩ := hW0
  refine ⟨W0, hc0, fun p => ?_⟩
  obtain ⟨w, hw, hag⟩ := hW p
  exact ⟨w, hw, agree_cons (hc w p) hag⟩

lemma step {X : Type} (g : X → ℝ) (fs : List (X → ℝ)) (B B' : ℕ)
    (hW0 : ∃ W0 : Finset X, W0.card ≤ B ∧ ∀ p, ∃ w ∈ W0, Agree fs w p)
    (hconv : ∀ p q, Agree fs p q → SignType.sign (g p) ≠ SignType.sign (g q) →
      ∃ z, g z = 0 ∧ Agree fs z p)
    (hZ : ∃ Wz : Finset X, Wz.card ≤ B' ∧ ∀ z, g z = 0 → ∃ w ∈ Wz, g w = 0 ∧ Agree fs w z) :
    ∃ W : Finset X, W.card ≤ B + B' * 3 ∧ ∀ p, ∃ w ∈ W, Agree (g :: fs) w p := by
  obtain ⟨W0, hc0, hW⟩ := hW0
  obtain ⟨Wz, hcz, hWz⟩ := hZ
  let pick : X → SignType → X := fun z s =>
    if h : ∃ q, Agree fs q z ∧ SignType.sign (g q) = s then h.choose else z
  have hpick : ∀ z s, (∃ q, Agree fs q z ∧ SignType.sign (g q) = s) →
      Agree fs (pick z s) z ∧ SignType.sign (g (pick z s)) = s := by
    intro z s h
    simp only [pick, dif_pos h]
    exact h.choose_spec
  refine ⟨W0 ∪ Wz.biUnion (fun z => {pick z 0, pick z 1, pick z (-1)}), ?_, ?_⟩
  · calc (W0 ∪ Wz.biUnion (fun z => {pick z 0, pick z 1, pick z (-1)})).card
        ≤ W0.card + (Wz.biUnion (fun z => {pick z 0, pick z 1, pick z (-1)})).card :=
          Finset.card_union_le _ _
      _ ≤ B + Wz.card * 3 := by
          gcongr
          exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_le_three)
      _ ≤ B + B' * 3 := by gcongr
  · intro p
    obtain ⟨w0, hw0, hag0⟩ := hW p
    by_cases hs : SignType.sign (g w0) = SignType.sign (g p)
    · exact ⟨w0, Finset.mem_union_left _ hw0, agree_cons hs hag0⟩
    · obtain ⟨z, hz0, hzag⟩ := hconv w0 p hag0 hs
      obtain ⟨w, hw, hgw, hwag⟩ := hWz z hz0
      have hwp : Agree fs w p := agree_trans hwag (agree_trans hzag hag0)
      have hex : ∃ q, Agree fs q w ∧ SignType.sign (g q) = SignType.sign (g p) :=
        ⟨p, agree_symm hwp, rfl⟩
      obtain ⟨h1, h2⟩ := hpick w _ hex
      refine ⟨pick w (SignType.sign (g p)), ?_, agree_cons h2 (agree_trans h1 hwp)⟩
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.2
      refine ⟨w, hw, ?_⟩
      rcases SignType.sign (g p) with _ | _ | _ <;> simp

lemma sgn_facts {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) ∧ (0 ≤ x ↔ 0 ≤ y) ∧ (x ≤ 0 ↔ y ≤ 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [sign_neg, sign_pos, hx, hy] at h <;>
    refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

lemma conv_core {x y t : ℝ} (h : SignType.sign x = SignType.sign y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SignType.sign ((1 - t) * x + t * y) = SignType.sign x := by
  obtain ⟨h1, h2, h3, -, -⟩ := sgn_facts h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy := h2.1 hx
    have : (1 - t) * x + t * y < 0 := by
      rcases le_total x y with hxy | hxy
      · nlinarith [mul_le_mul_of_nonneg_left hxy ht0, mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 ht1)]
      · nlinarith [mul_le_mul_of_nonneg_left hxy ht0, mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 ht1)]
    rw [sign_neg this, sign_neg hx]
  · have hy := h3.1 hx
    rw [hx, hy]; simp
  · have hy := h1.1 hx
    have : 0 < (1 - t) * x + t * y := by
      rcases le_total x y with hxy | hxy
      · nlinarith [mul_le_mul_of_nonneg_left hxy ht0, mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 ht1)]
      · nlinarith [mul_le_mul_of_nonneg_left hxy ht0, mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 ht1)]
    rw [sign_pos this, sign_pos hx]

lemma root_param {x y : ℝ} (h : SignType.sign x ≠ SignType.sign y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * x + t * y = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · exact absurd (by rw [sign_neg hx, sign_neg hy]) h
    · exact ⟨1, by norm_num, le_refl _, by rw [hy]; ring⟩
    · refine ⟨(-x) / (y - x), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      have : y - x ≠ 0 := by linarith
      field_simp; ring
  · exact ⟨0, le_refl _, by norm_num, by rw [hx]; ring⟩
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · refine ⟨x / (x - y), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      have : x - y ≠ 0 := by linarith
      field_simp; ring
    · exact ⟨1, by norm_num, le_refl _, by rw [hy]; ring⟩
    · exact absurd (by rw [sign_pos hx, sign_pos hy]) h

def Aff1 (h : ℝ → ℝ) : Prop := ∃ α β : ℝ, ∀ t, h t = α * t + β

def Aff2 (f : Plane → ℝ) : Prop := ∃ a b c : ℝ, ∀ p : Plane, f p = a * p.1 + b * p.2 + c

lemma conv1 (fs : List (ℝ → ℝ)) (hfs : ∀ f ∈ fs, Aff1 f) (g : ℝ → ℝ) (hg : Aff1 g) :
    ∀ p q, Agree fs p q → SignType.sign (g p) ≠ SignType.sign (g q) →
      ∃ z, g z = 0 ∧ Agree fs z p := by
  intro p q hpq hs
  obtain ⟨t, ht0, ht1, ht⟩ := root_param hs
  have key : ∀ f : ℝ → ℝ, Aff1 f → f (p + t * (q - p)) = (1 - t) * f p + t * f q := by
    rintro f ⟨α, β, hf⟩
    rw [hf, hf, hf]; ring
  refine ⟨p + t * (q - p), by rw [key g hg, ht], fun f hf => ?_⟩
  rw [key f (hfs f hf)]
  exact conv_core (hpq f hf) ht0 ht1

lemma conv2 (fs : List (Plane → ℝ)) (hfs : ∀ f ∈ fs, Aff2 f) (g : Plane → ℝ) (hg : Aff2 g) :
    ∀ p q, Agree fs p q → SignType.sign (g p) ≠ SignType.sign (g q) →
      ∃ z, g z = 0 ∧ Agree fs z p := by
  intro p q hpq hs
  obtain ⟨t, ht0, ht1, ht⟩ := root_param hs
  have key : ∀ f : Plane → ℝ, Aff2 f →
      f (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) = (1 - t) * f p + t * f q := by
    rintro f ⟨a, b, c, hf⟩
    rw [hf, hf, hf]; ring
  refine ⟨(p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)), by rw [key g hg, ht], fun f hf => ?_⟩
  rw [key f (hfs f hf)]
  exact conv_core (hpq f hf) ht0 ht1

lemma count1 : ∀ fs : List (ℝ → ℝ), (∀ f ∈ fs, Aff1 f) →
    ∃ W : Finset ℝ, W.card ≤ 3 * fs.length + 1 ∧ ∀ t, ∃ w ∈ W, Agree fs w t := by
  intro fs
  induction fs with
  | nil => intro _; exact ⟨{0}, by simp, fun t => ⟨0, by simp, fun f hf => by simp at hf⟩⟩
  | cons g rest ih =>
    intro hfs
    have hg : Aff1 g := hfs g (List.mem_cons_self ..)
    have hrest : ∀ f ∈ rest, Aff1 f := fun f hf => hfs f (List.mem_cons_of_mem _ hf)
    obtain ⟨α, β, hgf⟩ := hg
    by_cases hα : α = 0
    · obtain ⟨W, hW, hWp⟩ := step_const g rest _ (ih hrest)
        (fun p q => by rw [hgf, hgf, hα]; simp)
      exact ⟨W, by simp; omega, hWp⟩
    · obtain ⟨W, hW, hWp⟩ := step g rest _ 1 (ih hrest)
        (conv1 rest hrest g ⟨α, β, hgf⟩)
        ⟨{-β / α}, by simp, fun z hz => ⟨z, by
          rw [hgf] at hz
          simp only [Finset.mem_singleton]
          field_simp; linarith, by rw [hgf] at hz ⊢; exact hz, agree_refl _ _⟩⟩
      exact ⟨W, by simp; omega, hWp⟩

lemma count2 : ∀ fs : List (Plane → ℝ), (∀ f ∈ fs, Aff2 f) →
    ∃ W : Finset Plane, W.card ≤ 5 * fs.length ^ 2 + 1 ∧ ∀ p, ∃ w ∈ W, Agree fs w p := by
  intro fs
  induction fs with
  | nil => intro _; exact ⟨{0}, by simp, fun t => ⟨0, by simp, fun f hf => by simp at hf⟩⟩
  | cons g rest ih =>
    intro hfs
    have hg : Aff2 g := hfs g (List.mem_cons_self ..)
    have hrest : ∀ f ∈ rest, Aff2 f := fun f hf => hfs f (List.mem_cons_of_mem _ hf)
    obtain ⟨a, b, c, hgf⟩ := hg
    have hbound : 5 * rest.length ^ 2 + 1 + (3 * rest.length + 1) * 3 ≤
        5 * (rest.length + 1) ^ 2 + 1 := by nlinarith
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨W, hW, hWp⟩ := step_const g rest _ (ih hrest)
        (fun p q => by rw [hgf, hgf, hab.1, hab.2]; simp)
      exact ⟨W, by simp only [List.length_cons]; nlinarith, hWp⟩
    · -- parametrize the line g = 0
      have hpar : ∃ x0 u y0 v : ℝ, (∀ t : ℝ, g (x0 + t * u, y0 + t * v) = 0) ∧
          ∀ z : Plane, g z = 0 → ∃ t : ℝ, (x0 + t * u, y0 + t * v) = z := by
        by_cases hb : b = 0
        · have ha : a ≠ 0 := fun ha => hab ⟨ha, hb⟩
          refine ⟨-c / a, 0, 0, 1, fun t => ?_, fun z hz => ⟨z.2, ?_⟩⟩
          · rw [hgf, hb]; field_simp; ring
          · rw [hgf, hb] at hz
            ext
            · simp only; field_simp; linarith
            · simp
        · refine ⟨0, 1, -c / b, -a / b, fun t => ?_, fun z hz => ⟨z.1, ?_⟩⟩
          · rw [hgf]; field_simp; ring
          · rw [hgf] at hz
            ext
            · simp
            · simp only; field_simp; linarith
      obtain ⟨x0, u, y0, v, hon, hsurj⟩ := hpar
      let φ : ℝ → Plane := fun t => (x0 + t * u, y0 + t * v)
      have h1 : ∀ f ∈ rest.map (fun f => fun t => f (φ t)), Aff1 f := by
        intro f hf
        obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
        obtain ⟨a', b', c', hf''⟩ := hrest f' hf'
        exact ⟨a' * u + b' * v, a' * x0 + b' * y0 + c', fun t => by
          simp only [φ]; rw [hf'']; ring⟩
      obtain ⟨W1, hW1, hW1p⟩ := count1 _ h1
      obtain ⟨W, hW, hWp⟩ := step g rest _ (3 * rest.length + 1) (ih hrest)
        (conv2 rest hrest g ⟨a, b, c, hgf⟩)
        ⟨W1.image φ, by
          calc (W1.image φ).card ≤ W1.card := Finset.card_image_le
            _ ≤ _ := by simpa using hW1, fun z hz => by
          obtain ⟨t, ht⟩ := hsurj z hz
          obtain ⟨w, hw, hag⟩ := hW1p t
          refine ⟨φ w, Finset.mem_image_of_mem _ hw, hon w, fun f hf => ?_⟩
          rw [← ht]
          exact hag _ (List.mem_map.2 ⟨f, hf, rfl⟩)⟩
      exact ⟨W, by simp only [List.length_cons]; omega, hWp⟩

def edgeFns : List Edge → List (Plane → ℝ)
  | [] => []
  | e :: es => (fun p => det e p) :: (fun p => p.2 - e.1.2) :: (fun p => p.2 - e.2.2) ::
      (fun p => p.1 - e.1.1) :: (fun p => p.1 - e.2.1) :: edgeFns es

lemma edgeFns_length : ∀ es : List Edge, (edgeFns es).length = 5 * es.length
  | [] => rfl
  | e :: es => by simp only [edgeFns, List.length_cons, edgeFns_length es]; ring

lemma edgeFns_aff : ∀ es : List Edge, ∀ f ∈ edgeFns es, Aff2 f
  | [] => by intro f hf; simp [edgeFns] at hf
  | e :: es => by
    intro f hf
    simp only [edgeFns, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | hf
    · exact ⟨-(e.2.2 - e.1.2), e.2.1 - e.1.1,
        -(e.2.1 - e.1.1) * e.1.2 + (e.2.2 - e.1.2) * e.1.1, fun p => by unfold det; ring⟩
    · exact ⟨0, 1, -e.1.2, fun p => by ring⟩
    · exact ⟨0, 1, -e.2.2, fun p => by ring⟩
    · exact ⟨1, 0, -e.1.1, fun p => by ring⟩
    · exact ⟨1, 0, -e.2.1, fun p => by ring⟩
    · exact edgeFns_aff es f hf

lemma edgeFns_mem : ∀ es : List Edge, ∀ e ∈ es,
    (fun p => det e p) ∈ edgeFns es ∧ (fun p : Plane => p.2 - e.1.2) ∈ edgeFns es ∧
    (fun p : Plane => p.2 - e.2.2) ∈ edgeFns es ∧ (fun p : Plane => p.1 - e.1.1) ∈ edgeFns es ∧
    (fun p : Plane => p.1 - e.2.1) ∈ edgeFns es
  | [] => by intro e he; simp at he
  | e' :: es => by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · simp [edgeFns]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := edgeFns_mem es e he
      simp only [edgeFns, List.mem_cons]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))⟩

lemma cmp_iff {s t c : ℝ} (h : SignType.sign (s - c) = SignType.sign (t - c)) :
    (c ≤ s ↔ c ≤ t) ∧ (s ≤ c ↔ t ≤ c) ∧ (s < c ↔ t < c) := by
  obtain ⟨-, h2, -, h4, h5⟩ := sgn_facts h
  exact ⟨sub_nonneg.symm.trans (h4.trans sub_nonneg), sub_nonpos.symm.trans (h5.trans sub_nonpos),
    sub_neg.symm.trans (h2.trans sub_neg)⟩

lemma edge_iff (es : List Edge) (e : Edge) (he : e ∈ es) (p q : Plane) (h : Agree (edgeFns es) p q) :
    (onEdge e p ↔ onEdge e q) ∧ (crosses e p ↔ crosses e q) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := edgeFns_mem es e he
  obtain ⟨d1, d2, d3, -, -⟩ := sgn_facts (h _ m1)
  obtain ⟨a1, a2, a3⟩ := cmp_iff (h _ m2)
  obtain ⟨b1, b2, b3⟩ := cmp_iff (h _ m3)
  obtain ⟨c1, c2, c3⟩ := cmp_iff (h _ m4)
  obtain ⟨e1, e2, e3⟩ := cmp_iff (h _ m5)
  unfold onEdge crosses between
  rw [d1, d2, d3, a1, a2, a3, b1, b2, b3, c1, c2, e1, e2]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma flatten_len (m : ℕ) : ∀ polys : List (List Edge), (∀ es ∈ polys, es.length ≤ m) →
    polys.flatten.length ≤ polys.length * m
  | [] => by intro _; simp
  | es :: rest => by
    intro h
    have h1 := h es (List.mem_cons_self ..)
    have h2 := flatten_len m rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    nlinarith

end OMA.P_mo_168266

open scoped Classical in
open OMA.P_mo_168266 in
theorem OMA.solution : type_of% @OMA.S_mo_168266.main := by
  intro m polys hm
  obtain ⟨W, hW, hWp⟩ := count2 (edgeFns polys.flatten) (edgeFns_aff _)
  refine ⟨W, ?_, fun p => ?_⟩
  · have hL := flatten_len m polys hm
    rw [edgeFns_length] at hW
    have h2 : (5 * polys.flatten.length) ^ 2 ≤ (5 * (polys.length * m)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h3 : (5 * (polys.length * m)) ^ 2 = 25 * (polys.length * m) ^ 2 := by ring
    omega
  · obtain ⟨w, hw, hag⟩ := hWp p
    refine ⟨w, hw, ?_⟩
    unfold membership
    apply List.map_congr_left
    intro es hes
    have hE : ∀ e ∈ es, (onEdge e w ↔ onEdge e p) ∧ (crosses e w ↔ crosses e p) := fun e he =>
      edge_iff _ e (List.mem_flatten.2 ⟨es, hes, he⟩) w p hag
    unfold inside
    have hc : es.countP (fun e => decide (crosses e w)) = es.countP (fun e => decide (crosses e p)) :=
      List.countP_congr (fun e he => by simp only [decide_eq_true_eq]; exact (hE e he).2)
    rw [hc]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun e he => (hE e he).1.not.1 (h1 e he), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun e he => (hE e he).1.not.2 (h1 e he), h2⟩
