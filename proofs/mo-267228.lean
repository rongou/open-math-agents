import OMAStatements.S_mo_267228

/-
Crux (bar obstruction identities). For every commutative ring R, every uncurved
A-infinity category C over R, every object function f, every separately linear
curvature-free family F of degree 0, every separately linear family T of degree
-1, and every positive natural number n, assume the functor and transformation
equations hold on every word of length less than n, including length zero.
For every pair X Y of objects and every word w from X to Y of length n, put
Q = bF - Fb and P = bT + Tb on the full bar construction, using the partition
lift of F and the relative lift of T from the identity to F. Then Q(w) is its
length-one projection Q₁(w), and P(w) is its length-one projection P₁(w) minus
the length-two word with first letter T(nil X) and second letter Q₁(w).
Consequently, for the differential δ on n-letter Taylor cochains that uses the
unary differential on the output and on each input with the Koszul signs,
δQ₁(w) = 0 and δP₁(w) = b₂(T(nil X), Q₁(w)).
-/

namespace OMA.S_mo_267228

universe u

private theorem word_degree_append {O : Type u} {M : O → O → ℤ → Type u}
    {X Y Z : O} (p : Word M X Y) (q : Word M Y Z) :
    (p.append q).degree = p.degree + q.degree := by
  induction p with
  | nil => simp [Word.append, Word.degree]
  | cons x p ih => simp [Word.append, Word.degree, ih, add_assoc]

private theorem word_length_append {O : Type u} {M : O → O → ℤ → Type u}
    {X Y Z : O} (p : Word M X Y) (q : Word M Y Z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [Word.append, Word.length]
  | cons x p ih =>
    simp only [Word.append, Word.length, ih]
    omega

private theorem word_append_of_mem_splits {O : Type u} {M : O → O → ℤ → Type u}
    {X Y : O} (w : Word M X Y) (Z : O) (p : Word M X Z) (q : Word M Z Y)
    (h : (⟨Z, p, q⟩ : Σ Z, Word M X Z × Word M Z Y) ∈ w.splits) :
    p.append q = w := by
  induction w with
  | nil X =>
    simp only [Word.splits, List.mem_singleton] at h
    cases h
    rfl
  | @cons X V Y d x w ih =>
    simp only [Word.splits, List.mem_cons, List.mem_map] at h
    rcases h with h | ⟨⟨W, r, s⟩, hs, he⟩
    · cases h
      rfl
    · cases he
      exact congrArg (Word.cons x) (ih r s hs)

private theorem split_lengths {O : Type u} {M : O → O → ℤ → Type u}
    {X Y : O} (w : Word M X Y) (Z : O) (p : Word M X Z) (q : Word M Z Y)
    (h : (⟨Z, p, q⟩ : Σ Z, Word M X Z × Word M Z Y) ∈ w.splits) :
    p.length + q.length = w.length := by
  rw [← word_length_append, word_append_of_mem_splits w Z p q h]

variable {R : Type u} [CommRing R] {O : Type u}

private theorem inDegree_at {M : GradedHom R O} {X Y : O} {d : ℤ}
    (x : M X Y d) : inDegree (M := M) x d = x := by simp [inDegree]

private theorem inDegree_injective {M : GradedHom R O} {X Y : O} {d : ℤ} :
    Function.Injective (fun x : M X Y d => inDegree (M := M) x) := by
  intro x y h
  simpa only [inDegree_at] using congrFun h d

private theorem inDegree_zero {M : GradedHom R O} {X Y : O} (d : ℤ) :
    inDegree (M := M) (0 : M X Y d) = 0 := by
  funext j
  by_cases h : d = j
  · subst j
    simp [inDegree]
  · simp [inDegree, h]

private theorem inDegree_add {M : GradedHom R O} {X Y : O} {d : ℤ}
    (x y : M X Y d) :
    inDegree (M := M) (x + y) = inDegree (M := M) x + inDegree (M := M) y := by
  funext j
  by_cases h : d = j
  · subst j
    simp [inDegree]
  · simp [inDegree, h]

private theorem inDegree_smul {M : GradedHom R O} {X Y : O} {d : ℤ}
    (c : R) (x : M X Y d) :
    inDegree (M := M) (c • x) = c • inDegree (M := M) x := by
  funext j
  by_cases h : d = j
  · subst j
    simp [inDegree]
  · simp [inDegree, h]

private theorem inDegree_sub {M : GradedHom R O} {X Y : O} {d : ℤ}
    (x y : M X Y d) :
    inDegree (M := M) (x - y) = inDegree (M := M) x - inDegree (M := M) y := by
  funext j
  by_cases h : d = j
  · subst j
    simp [inDegree]
  · simp [inDegree, h]

private theorem inDegree_cast {M : GradedHom R O} {X Y : O} {d e : ℤ}
    (h : d = e) (x : M X Y d) :
    inDegree (M := M) (h ▸ x : M X Y e) = inDegree (M := M) x := by
  subst e
  rfl

private theorem inDegree_typeCast {M : GradedHom R O} {X Y : O} {d e : ℤ}
    (h : d = e) (h' : (↥(M X Y d)) = (↥(M X Y e))) (x : M X Y d) :
    inDegree (M := M) (cast h' x : M X Y e) = inDegree (M := M) x := by
  subst e
  cases Subsingleton.elim h' rfl
  rfl

private theorem inDegree_differential {C : AInfinityCategory R}
    {X Y : C.Obj} {d : ℤ} (x : C.hom X Y d) :
    inDegree (M := C.hom) (C.differential x) =
      inDegree (M := C.hom) (C.b (Word.single x)) := by
  unfold AInfinityCategory.differential
  rw [eq_mp_eq_cast]
  exact inDegree_typeCast (by simp [Word.single, Word.degree]) _ _

private theorem inDegree_compose {C : AInfinityCategory R}
    {X Y Z : C.Obj} {d e : ℤ} (x : C.hom X Y d) (y : C.hom Y Z e) :
    inDegree (M := C.hom) (C.compose x y) =
      inDegree (M := C.hom) (C.b (.cons x (Word.single y))) := by
  unfold AInfinityCategory.compose
  rw [eq_mp_eq_cast]
  exact inDegree_typeCast (by simp [Word.single, Word.degree]) _ _

private theorem components_zero_letter {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {T : Components M f g k} (hT : T.separatelyLinear)
    {A X Y B : O} {d : ℤ} (p : HomWord M A X) (q : HomWord M Y B) :
    inDegree (M := M) (T (p.append (.cons (0 : M X Y d) q))) = 0 := by
  have h := (hT p q (0 : M X Y d) 0 (0 : R)).2
  rw [zero_smul, zero_smul] at h
  exact h

private def Agreement {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (n : ℕ) (F G : Components M f g k) : Prop :=
  ∀ {X Y} (w : HomWord M X Y), w.length ≤ n → F w = G w

private theorem flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem functorTerms_congr {M : GradedHom R O} {f : O → O}
    {F G : Components M f f 0} {n : ℕ} (h : Agreement n F G)
    (fuel : ℕ) {X Y : O} (w : HomWord M X Y) (hw : w.length ≤ n) :
    functorTerms F fuel w = functorTerms G fuel w := by
  induction fuel generalizing X Y with
  | zero => cases w <;> rfl
  | succ fuel ih =>
    cases w with
    | nil => rfl
    | @cons X V Y d x xs =>
      simp only [functorTerms]
      apply flatMap_congr
      rintro ⟨Z, p, q⟩ hz
      have hl := split_lengths xs Z p q hz
      simp only [Word.length] at hw
      have hh : F (.cons x p) = G (.cons x p) :=
        h (.cons x p) (by simp only [Word.length]; omega)
      dsimp only
      rw [ih q (by omega), hh]

private theorem barApply_congr {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) {F G : Components M f g k} {n : ℕ}
    (h : Agreement n F G) {X Y : O} (w : HomWord M X Y) (hw : w.length ≤ n) :
    barApply b F w = barApply b G w := by
  unfold barApply
  congr 1
  apply List.map_congr_left
  rintro ⟨c, v⟩ hv
  simp only [barTerms, List.mem_flatMap, List.mem_filterMap] at hv
  rcases hv with ⟨⟨Z, p, rest⟩, hp, ⟨W, q, s⟩, hq, hv⟩
  by_cases h0 : q.length = 0
  · simp [h0] at hv
  · simp only [h0, if_false, Option.some.injEq] at hv
    cases hv
    have hp' := split_lengths w Z p rest hp
    have hq' := split_lengths rest W q s hq
    have hh : F (p.append (.cons (b q) s)) = G (p.append (.cons (b q) s)) :=
      h _ (by rw [word_length_append]; simp only [Word.length]; omega)
    dsimp only
    rw [hh]

private theorem transformationApply_congr {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (I : Components M f f 0)
    {F G : Components M g g 0} {T V : Components M f g k} {n : ℕ}
    (hFG : Agreement n F G) (hTV : Agreement n T V)
    {X Y : O} (w : HomWord M X Y) (hw : w.length ≤ n) :
    transformationApply b I F T w = transformationApply b I G V w := by
  unfold transformationApply
  congr 1
  apply flatMap_congr
  rintro ⟨Z, p, rest⟩ hp
  have hp' := split_lengths w Z p rest hp
  apply flatMap_congr
  rintro ⟨W, q, s⟩ hq
  have hq' := split_lengths rest W q s hq
  have hh : T q = V q := hTV q (by omega)
  dsimp only
  rw [functorTerms_congr hFG _ s (by omega), hh]

private theorem functorApply_congr {M : GradedHom R O} {f : O → O}
    (b : Components M id id 1) {F G : Components M f f 0} {n : ℕ}
    (h : Agreement n F G) {X Y : O} (w : HomWord M X Y) (hw : w.length ≤ n) :
    functorApply b F w = functorApply b G w := by
  unfold functorApply
  rw [functorTerms_congr h w.length w hw]

private def addComponents {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (F G : Components M f g k) : Components M f g k := fun w => F w + G w

private theorem addComponents_linear {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {F G : Components M f g k} (hF : F.separatelyLinear) (hG : G.separatelyLinear) :
    Components.separatelyLinear (addComponents F G) := by
  intro A X Y B d p q x y c
  obtain ⟨hFa, hFs⟩ := hF p q x y c
  obtain ⟨hGa, hGs⟩ := hG p q x y c
  simp only [addComponents, inDegree_add, hFa, hFs, hGa, hGs, smul_add]
  exact ⟨by abel, trivial⟩

private theorem barApply_add {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (F G : Components M f g k)
    {X Y : O} (w : HomWord M X Y) :
    barApply b (addComponents F G) w = barApply b F w + barApply b G w := by
  unfold barApply
  induction barTerms b w with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨c, v⟩
    simp only [List.map_cons, List.sum_cons, addComponents, inDegree_add, smul_add] at *
    rw [ih]
    abel

private theorem splits_last {O : Type u} {M : O → O → ℤ → Type u}
    {X Y : O} (w : Word M X Y) :
    ∃ l : List (Σ Z, Word M X Z × Word M Z Y),
      w.splits = l ++ [⟨Y, w, .nil Y⟩] ∧
      ∀ Z p q, (⟨Z, p, q⟩ : Σ Z, Word M X Z × Word M Z Y) ∈ l → 0 < q.length := by
  induction w with
  | nil X => exact ⟨[], rfl, by simp⟩
  | @cons X W Y d x xs ih =>
    obtain ⟨l, hl, hq⟩ := ih
    refine ⟨⟨X, .nil X, .cons x xs⟩ :: l.map (fun ⟨Z, p, q⟩ => ⟨Z, .cons x p, q⟩), ?_, ?_⟩
    · simp [Word.splits, hl]
    · intro Z p q hm
      simp only [List.mem_cons, List.mem_map] at hm
      rcases hm with h | ⟨⟨V, r, s⟩, hs, h⟩
      · cases h
        simp [Word.length]
      · cases h
        exact hq V r s hs

private theorem sum_map_flatMap {α β γ : Type*} [AddMonoid γ]
    (l : List α) (f : α → List β) (g : β → γ) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem split_degrees {O : Type u} {M : O → O → ℤ → Type u}
    {X Y : O} (w : Word M X Y) (Z : O) (p : Word M X Z) (q : Word M Z Y)
    (h : (⟨Z, p, q⟩ : Σ Z, Word M X Z × Word M Z Y) ∈ w.splits) :
    p.degree + q.degree = w.degree := by
  rw [← word_degree_append, word_append_of_mem_splits w Z p q h]

private theorem barTerms_degree {M : GradedHom R O}
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y) (c : R) (v : HomWord M X Y)
    (h : (c, v) ∈ barTerms b w) : v.degree = w.degree + 1 := by
  simp only [barTerms, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨⟨Z, p, rest⟩, hp, ⟨W, q, s⟩, hq, hv⟩
  by_cases h0 : q.length = 0
  · simp [h0] at hv
  · simp only [h0, if_false, Option.some.injEq] at hv
    cases hv
    have hd₁ := split_degrees w Z p rest hp
    have hd₂ := split_degrees rest W q s hq
    rw [word_degree_append, Word.degree]
    omega

private theorem functorTerms_degree {M : GradedHom R O} {f : O → O}
    (F : Components M f f 0) (fuel : ℕ) {X Y : O} (w : HomWord M X Y)
    (v : HomWord M (f X) (f Y)) (h : v ∈ functorTerms F fuel w) :
    v.degree = w.degree := by
  induction fuel generalizing X Y with
  | zero =>
    cases w with
    | nil X =>
      have hv : v = .nil (f X) := by simpa only [functorTerms, List.mem_singleton] using h
      rw [hv]
      rfl
    | cons => simp [functorTerms] at h
  | succ fuel ih =>
    cases w with
    | nil X =>
      have hv : v = .nil (f X) := by simpa only [functorTerms, List.mem_singleton] using h
      rw [hv]
      rfl
    | @cons X V Y d x xs =>
      simp only [functorTerms, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨⟨W, p, q⟩, hp, tail, ht, hv⟩
      cases hv
      have htail := ih q tail ht
      have hpq := split_degrees xs W p q hp
      simp only [Word.degree] at *
      omega

private theorem sum_apply_zero {ι : Type*} {B : ι → Type*} [∀ i, AddMonoid (B i)]
    (l : List (∀ i, B i)) (j : ι) (h : ∀ x ∈ l, x j = 0) : l.sum j = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a j + l.sum j = 0
    rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), add_zero]

private theorem barApply_off_degree {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (T : Components M f g k)
    {X Y : O} (w : HomWord M X Y) (j : ℤ) (hj : w.degree + (k + 1) ≠ j) :
    barApply b T w j = 0 := by
  unfold barApply
  apply sum_apply_zero
  intro v hv
  obtain ⟨⟨c, q⟩, hq, rfl⟩ := List.mem_map.mp hv
  have hdeg := barTerms_degree b w c q hq
  change c • inDegree (M := M) (T q) j = 0
  rw [show inDegree (M := M) (T q) j = 0 from dif_neg (by omega), smul_zero]

private theorem functorApply_off_degree {M : GradedHom R O} {f : O → O}
    (b : Components M id id 1) (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y) (j : ℤ) (hj : w.degree + 1 ≠ j) :
    functorApply b F w j = 0 := by
  unfold functorApply
  apply sum_apply_zero
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hdeg := functorTerms_degree F w.length w q hq
  exact dif_neg (by omega)

private theorem transformationApply_off_degree {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (F : Components M f f 0) (G : Components M g g 0)
    (T : Components M f g k) {X Y : O} (w : HomWord M X Y) (j : ℤ)
    (hj : w.degree + (k + 1) ≠ j) :
    transformationApply b F G T w j = 0 := by
  unfold transformationApply
  apply sum_apply_zero
  intro v hv
  simp only [List.mem_flatMap, List.mem_map] at hv
  obtain ⟨⟨Z, p, rest⟩, hp, ⟨W, q, s⟩, hq, p', hp', s', hs', rfl⟩ := hv
  have h₁ := split_degrees w Z p rest hp
  have h₂ := split_degrees rest W q s hq
  have h₃ := functorTerms_degree F p.length p p' hp'
  have h₄ := functorTerms_degree G s.length s s' hs'
  have h₅ : (p'.append (.cons (T q) s')).degree + 1 ≠ j := by
    rw [word_degree_append, Word.degree]
    omega
  dsimp only
  change koszul (R := R) (k * p.degree) •
    inDegree (M := M) (b (p'.append (.cons (T q) s'))) j = 0
  rw [show inDegree (M := M) (b (p'.append (.cons (T q) s'))) j = 0 from dif_neg h₅, smul_zero]

private theorem emb_project_supported {M : GradedHom R O} {X Y : O}
    (v : ∀ j, M X Y j) (d : ℤ) (h : ∀ j, d ≠ j → v j = 0) :
    inDegree (M := M) (v d) = v := by
  funext j
  by_cases hj : d = j
  · subst j
    exact inDegree_at (v d)
  · exact (dif_neg hj).trans (h j hj).symm

private theorem functorApply_add_on_arity {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F G : Components C.hom f f 0) (n : ℕ)
    (hG : ∀ {X Y} (w : HomWord C.hom X Y), w.length < n → G w = 0)
    {X Y : C.Obj} (w : HomWord C.hom X Y) (hn : n ≠ 0) (hw : w.length = n) :
    functorApply C.b (addComponents F G) w = functorApply C.b F w +
      inDegree (M := C.hom) (X := f X) (Y := f Y) (C.b (Word.single (G w))) := by
  have ha : Agreement (n - 1) (addComponents F G) F := by
    intro A B v hv
    exact add_eq_left.mpr (hG v (by omega))
  cases w with
  | nil => exact False.elim (hn hw.symm)
  | @cons X V Y d x xs =>
    obtain ⟨l, hl, hq⟩ := splits_last xs
    let term (P : Components C.hom f f 0)
        (z : Σ W, HomWord C.hom V W × HomWord C.hom W Y) :
        ∀ j, C.hom (f X) (f Y) j :=
      ((functorTerms P xs.length z.2.2).map fun v =>
        inDegree (M := C.hom) (C.b (.cons (P (.cons x z.2.1)) v))).sum
    have ht (P : Components C.hom f f 0) :
        functorApply C.b P (.cons x xs) = (l.map (term P)).sum +
          inDegree (M := C.hom) (X := f X) (Y := f Y)
            (C.b (Word.single (P (.cons x xs)))) := by
      simp only [functorApply, Word.length, functorTerms, sum_map_flatMap, hl, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [List.map_map, Function.comp_def, term, Word.single]
    have he : l.map (term (addComponents F G)) = l.map (term F) := by
      apply List.map_congr_left
      rintro ⟨W, p, q⟩ h
      have hpq := split_lengths xs W p q (by rw [hl]; exact List.mem_append_left _ h)
      have hq' := hq W p q h
      have hv : (addComponents F G) (.cons x p) = F (.cons x p) :=
        ha (.cons x p) (by simp only [Word.length] at hw ⊢; omega)
      have hq'' : q.length ≤ n - 1 := by simp only [Word.length] at hw; omega
      dsimp only [term]
      rw [functorTerms_congr ha _ q hq'', hv]
    rw [ht (addComponents F G), ht F, he]
    have hadd := (C.multilinear (.nil (f X)) (.nil (f Y)) (F (.cons x xs))
      (G (.cons x xs)) (0 : R)).1
    rw [show inDegree (M := C.hom) (X := f X) (Y := f Y)
      (C.b (Word.single ((addComponents F G) (.cons x xs)))) =
      inDegree (M := C.hom) (X := f X) (Y := f Y) (C.b (Word.single (F (.cons x xs)))) +
      inDegree (M := C.hom) (X := f X) (Y := f Y)
        (C.b (Word.single (G (.cons x xs)))) from hadd, add_assoc]

private theorem cone_correction
    {A₀ A₁ A₂ Bm₁ B₀ B₁ : Type*}
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup Bm₁] [AddCommGroup B₀] [AddCommGroup B₁]
    (dA₀ : A₀ →+ A₁) (dA₁ : A₁ →+ A₂) (dBm₁ : Bm₁ →+ B₀) (dB₀ : B₀ →+ B₁)
    (L₀ : A₀ →+ B₀) (L₁ : A₁ →+ B₁) (M₀ : B₀ →+ A₀) (M₁ : B₁ →+ A₁)
    (K₁ : A₁ →+ A₀) (K₂ : A₂ →+ A₁) (H₀ : B₀ →+ Bm₁) (H₁ : B₁ →+ B₀)
    (hL : ∀ x, dB₀ (L₀ x) = L₁ (dA₀ x))
    (hM : ∀ x, dA₀ (M₀ x) = M₁ (dB₀ x))
    (hK : ∀ x, M₁ (L₁ x) - x = dA₀ (K₁ x) + K₂ (dA₁ x))
    (hH : ∀ x, L₀ (M₀ x) - x = dBm₁ (H₀ x) + H₁ (dB₀ x))
    (Q : A₁) (P : B₀) (hQ : dA₁ Q = 0) (hP : dB₀ P = L₁ Q) :
    ∃ f : A₀, ∃ t : Bm₁, Q + dA₀ f = 0 ∧ P + L₀ f + dBm₁ t = 0 := by
  let f₀ := K₁ Q - M₀ P
  have df₀ : dA₀ f₀ = -Q := by
    have hk := hK Q
    rw [hQ, map_zero, add_zero] at hk
    dsimp [f₀]
    rw [map_sub, hM, hP, ← hk]
    abel
  let E := P + L₀ f₀
  have dE : dB₀ E = 0 := by
    dsimp [E]
    rw [map_add, hP, hL, df₀, map_neg, add_neg_cancel]
  refine ⟨f₀ - M₀ E, H₀ E, ?_, ?_⟩
  · rw [map_sub, df₀, hM, dE, map_zero, sub_zero, add_neg_cancel]
  · have hh := hH E
    rw [dE, map_zero, add_zero] at hh
    rw [map_sub, ← hh]
    dsimp [E]
    abel

private structure Stage {C : AInfinityCategory R} (f : C.Obj → C.Obj)
    (η : ∀ X, C.hom X (f X) (-1)) (n : ℕ) where
  F : Components C.hom f f 0
  T : Components C.hom id f (-1)
  linearF : F.separatelyLinear
  linearT : T.separatelyLinear
  Fnil : ∀ X, F (Word.nil X) = 0
  Tnil : ∀ X, T (Word.nil X) = η X
  functorEq : ∀ {X Y} (w : HomWord C.hom X Y), w.length ≤ n →
    functorApply C.b F w = barApply C.b F w
  transformationEq : ∀ {X Y} (w : HomWord C.hom X Y), w.length ≤ n →
    transformationApply C.b identityComponents F T w + barApply C.b T w = 0

private def initialTransformation {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (η : ∀ X, C.hom X (f X) (-1)) : Components C.hom id f (-1)
  | _, _, .nil X => η X
  | _, _, .cons _ _ => 0

private theorem initialTransformation_letter {C : AInfinityCategory R}
    {f : C.Obj → C.Obj} (η : ∀ X, C.hom X (f X) (-1))
    {A X Y B : C.Obj} {d : ℤ} (p : HomWord C.hom A X) (q : HomWord C.hom Y B)
    (x : C.hom X Y d) :
    initialTransformation η (p.append (.cons x q)) = 0 := by
  cases p <;> rfl

private def initialStage {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (η : ∀ X, C.hom X (f X) (-1)) (closedη : ∀ X, C.differential (η X) = 0) :
    Stage f η 0 where
  F := fun _ => 0
  T := initialTransformation η
  linearF := by
    intro A X Y B d p q x y c
    simp only [inDegree_zero, add_zero, smul_zero, and_self]
  linearT := by
    intro A X Y B d p q x y c
    simp only [initialTransformation_letter, inDegree_zero, add_zero, smul_zero, and_self]
  Fnil := fun _ => rfl
  Tnil := fun _ => rfl
  functorEq := by
    intro X Y w hw
    cases w with
    | cons x xs => simp [Word.length] at hw
    | nil X =>
      simp [functorApply, barApply, barTerms, Word.splits, Word.length, functorTerms,
        C.uncurved, inDegree_zero]
  transformationEq := by
    intro X Y w hw
    cases w with
    | cons x xs => simp [Word.length] at hw
    | nil X =>
      simp [transformationApply, barApply, barTerms, Word.splits, Word.length, Word.degree,
        Word.append, functorTerms, initialTransformation, koszul]
      change inDegree (M := C.hom) (C.b (Word.single (η X))) = 0
      rw [← inDegree_differential, closedη, inDegree_zero]

private def Stage.agree {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} {n m : ℕ} (S : Stage f η n) (T : Stage f η m) :
    Prop :=
  Agreement n S.F T.F ∧ Agreement n S.T T.T

private theorem stage_chain_agree {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} (S : ∀ n, Stage f η n)
    (hS : ∀ n, (S n).agree (S (n + 1))) {n m : ℕ} (h : n ≤ m) :
    (S n).agree (S m) := by
  induction h with
  | refl => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | @step m hnm ih =>
    exact ⟨fun w hw => (ih.1 w hw).trans ((hS m).1 w (hw.trans hnm)),
      fun w hw => (ih.2 w hw).trans ((hS m).2 w (hw.trans hnm))⟩

private theorem append_cons_length {O : Type u} {M : O → O → ℤ → Type u}
    {A X Y B : O} {d : ℤ} (p : Word M A X) (q : Word M Y B) (x : M X Y d) :
    (p.append (.cons x q)).length = p.length + (q.length + 1) := by
  rw [word_length_append, Word.length]

private theorem stage_limit {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} (S : ∀ n, Stage f η n)
    (hS : ∀ n, (S n).agree (S (n + 1))) :
    ∃ (F : AInfinityEndofunctor C) (hF : F.obj = f) (T : NaturalTransformation C F),
      ∀ X, (congrFun hF X ▸ T.map (Word.nil X) : C.hom X (f X) (-1)) = η X := by
  let F₀ : Components C.hom f f 0 := fun w => (S w.length).F w
  let T₀ : Components C.hom id f (-1) := fun w => (S w.length).T w
  have hF₀ (n : ℕ) : Agreement n F₀ (S n).F :=
    fun w hw => (stage_chain_agree S hS hw).1 w (Nat.le_refl _)
  have hT₀ (n : ℕ) : Agreement n T₀ (S n).T :=
    fun w hw => (stage_chain_agree S hS hw).2 w (Nat.le_refl _)
  let F : AInfinityEndofunctor C := {
    obj := f
    map := F₀
    multilinear := by
      intro A X Y B d p q x y c
      have hw (v : C.hom X Y d) :
          F₀ (p.append (.cons v q)) = (S (p.length + (q.length + 1))).F (p.append (.cons v q)) :=
        hF₀ _ _ (le_of_eq (append_cons_length p q v))
      simp only [hw]
      exact (S (p.length + (q.length + 1))).linearF p q x y c
    uncurved := fun X => (S 0).Fnil X
    commutes := by
      intro X Y w
      rw [functorApply_congr C.b (hF₀ w.length) w (Nat.le_refl _),
        barApply_congr C.b (hF₀ w.length) w (Nat.le_refl _)]
      exact (S w.length).functorEq w (Nat.le_refl _)
  }
  refine ⟨F, rfl, ⟨T₀, ?_, ?_⟩, ?_⟩
  · intro A X Y B d p q x y c
    have hw (v : C.hom X Y d) :
        T₀ (p.append (.cons v q)) = (S (p.length + (q.length + 1))).T (p.append (.cons v q)) :=
      hT₀ _ _ (le_of_eq (append_cons_length p q v))
    simp only [hw]
    exact (S (p.length + (q.length + 1))).linearT p q x y c
  · intro X Y w
    change transformationApply C.b identityComponents F₀ T₀ w + barApply C.b T₀ w = 0
    rw [transformationApply_congr C.b identityComponents (hF₀ w.length) (hT₀ w.length)
        w (Nat.le_refl _), barApply_congr C.b (hT₀ w.length) w (Nat.le_refl _)]
    exact (S w.length).transformationEq w (Nat.le_refl _)
  · intro X
    exact (S 0).Tnil X

private theorem from_stage_step {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} (closedη : ∀ X, C.differential (η X) = 0)
    (step : ∀ n (S : Stage f η n), ∃ T : Stage f η (n + 1), S.agree T) :
    ∃ (F : AInfinityEndofunctor C) (hF : F.obj = f) (T : NaturalTransformation C F),
      ∀ X, (congrFun hF X ▸ T.map (Word.nil X) : C.hom X (f X) (-1)) = η X := by
  classical
  let S : ∀ n, Stage f η n :=
    Nat.rec (initialStage η closedη) (fun n S => Classical.choose (step n S))
  exact stage_limit S (fun n => Classical.choose_spec (step n (S n)))

private theorem differential_raw {C : AInfinityCategory R} {X Y : C.Obj} {d : ℤ}
    (x : C.hom X Y d) :
    HEq (C.differential x) (C.b (Word.single x)) := by
  unfold AInfinityCategory.differential
  rw [eq_mp_eq_cast]
  exact cast_heq _ _

private theorem compose_raw {C : AInfinityCategory R} {X Y Z : C.Obj} {d e : ℤ}
    (x : C.hom X Y d) (y : C.hom Y Z e) :
    HEq (C.compose x y) (C.b (.cons x (Word.single y))) := by
  unfold AInfinityCategory.compose
  rw [eq_mp_eq_cast]
  exact cast_heq _ _

private theorem cocycle_zero_head {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {T : Components M f g k} (hT : T.separatelyLinear)
    {X Y Z : O} {d : ℤ} (q : HomWord M Y Z) :
    T (.cons (0 : M X Y d) q) = 0 := by
  apply inDegree_injective
  dsimp only
  rw [inDegree_zero]
  exact components_zero_letter hT (.nil X) q

private theorem cocycle_zero_second {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {T : Components M f g k} (hT : T.separatelyLinear)
    {X Y Z W : O} {d e : ℤ} (x : M X Y d) (q : HomWord M Z W) :
    T (.cons x (.cons (0 : M Y Z e) q)) = 0 := by
  apply inDegree_injective
  dsimp only
  rw [inDegree_zero]
  exact components_zero_letter hT (Word.single x) q

private theorem cocycle_zero_third {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {T : Components M f g k} (hT : T.separatelyLinear)
    {X Y Z W V : O} {d e i : ℤ} (x : M X Y d) (y : M Y Z e) (q : HomWord M W V) :
    T (.cons x (.cons y (.cons (0 : M Z W i) q))) = 0 := by
  apply inDegree_injective
  dsimp only
  rw [inDegree_zero]
  exact components_zero_letter hT (.cons x (Word.single y)) q

private theorem unit_iso {C : AInfinityCategory R} (U : Units C) (X : C.Obj) :
    IsCohomologyIso U (U.unit X) := by
  have hc := U.closed X
  obtain ⟨H, hH⟩ := U.precompose X X
  have h := hH (-1) (U.unit X)
  rw [hc, map_zero, inDegree_zero, add_zero, ← inDegree_sub] at h
  let v : C.hom X X (-1) := C.compose (U.unit X) (U.unit X)
  have hh :
      v - U.unit X =
        (C.differential (H (-1) (U.unit X)) : C.hom X X (-1)) :=
    inDegree_injective h
  exact ⟨hc, U.unit X, hc, ⟨H (-1) (U.unit X), hh⟩, ⟨H (-1) (U.unit X), hh⟩⟩

private theorem sigma_cast_snd {α : Type*} {β : α → Type*} {s t : Sigma β}
    (h : s = t) : (congrArg Sigma.fst h ▸ s.2 : β t.1) = t.2 := by
  cases h
  rfl

private theorem choose_object_map {C : AInfinityCategory R} (U : Units C) (a b : C.Obj)
    (m : C.hom a b (-1)) (hm : IsCohomologyIso U m) :
    ∃ (f : C.Obj → C.Obj) (η : ∀ X, C.hom X (f X) (-1)),
      (∀ X, IsCohomologyIso U (η X)) ∧
        ∃ h : f a = b, (h ▸ η a : C.hom a b (-1)) = m := by
  classical
  let s (X : C.Obj) : Σ Y, ↥(C.hom X Y (-1)) :=
    if h : X = a then ⟨b, h.symm ▸ m⟩ else ⟨X, U.unit X⟩
  have ha : s a = ⟨b, m⟩ := by simp [s]
  refine ⟨fun X => (s X).1, fun X => (s X).2, ?_,
    congrArg Sigma.fst ha, sigma_cast_snd ha⟩
  · intro X
    change (fun z : Σ Y, ↥(C.hom X Y (-1)) => IsCohomologyIso U z.2) (s X)
    by_cases h : X = a
    · subst X
      rw [ha]
      exact hm
    · have hx : s X = ⟨X, U.unit X⟩ := dif_neg h
      rw [hx]
      exact unit_iso U X

private theorem functor_single_cycle {C : AInfinityCategory R} (F : AInfinityEndofunctor C)
    {X Y : C.Obj} (x : C.hom X Y (-1)) (hx : C.differential x = 0) :
    C.differential (F.map (Word.single x)) = 0 := by
  have hx' : C.b (.cons x (.nil Y)) = 0 :=
    (eq_of_heq (differential_raw x)).symm.trans hx
  have h := F.commutes (Word.single x)
  simp [functorApply, barApply, barTerms, functorTerms, Word.splits, Word.length,
    Word.degree, Word.append, Word.single, koszul, hx'] at h
  have hv : F.map (.cons (0 : C.hom X Y 0) (.nil Y)) = 0 :=
    cocycle_zero_head F.multilinear (.nil Y)
  erw [hv] at h
  erw [inDegree_zero] at h
  apply inDegree_injective
  dsimp only
  rw [inDegree_differential, inDegree_zero]
  exact h

private theorem transformation_single_cycle {C : AInfinityCategory R}
    (F : AInfinityEndofunctor C) (N : NaturalTransformation C F)
    {X Y : C.Obj} (x : C.hom X Y (-1)) (hx : C.differential x = 0) :
    inDegree (M := C.hom) (X := X) (Y := F.obj Y)
        (C.compose (N.map (Word.nil X)) (F.map (Word.single x))) -
      inDegree (M := C.hom) (X := X) (Y := F.obj Y) (C.compose x (N.map (Word.nil Y))) =
      -inDegree (M := C.hom) (X := X) (Y := F.obj Y)
        (C.differential (N.map (Word.single x))) := by
  have hx' : C.b (Word.single x) = 0 :=
    (eq_of_heq (differential_raw x)).symm.trans hx
  have hI : (identityComponents (M := C.hom) (Word.single x) : C.hom X Y (-1)) = x := by
    unfold Word.single identityComponents
    change cast rfl x = x
    rfl
  have h := N.closed (Word.single x)
  simp [transformationApply, barApply, barTerms, Word.splits, Word.length,
    Word.degree, Word.append, functorTerms, Word.single, koszul,
    show C.b (.cons x (.nil Y)) = 0 from hx',
    show identityComponents (M := C.hom) (.cons x (.nil Y)) = x from hI,
    inDegree_zero] at h
  have hv : N.map (.cons (0 : C.hom X Y 0) (.nil Y)) = 0 :=
    cocycle_zero_head N.multilinear (.nil Y)
  erw [hv] at h
  erw [inDegree_zero] at h
  rw [add_zero] at h
  rw [inDegree_compose, inDegree_compose, inDegree_differential]
  simp only [Word.single] at *
  have solve {G : Type u} [AddCommGroup G] (a b c : G)
      (h : a + (b + -c) = 0) : a - c = -b := by
    calc
      a - c = (a + (b + -c)) + -b := by abel
      _ = -b := by rw [h, zero_add]
  exact solve (G := ∀ j, C.hom X (F.obj Y) j) _ _ _ h

private theorem inDegree_letter_congr {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (T : Components M f g k) {A X Y B : O} {d e : ℤ}
    (p : HomWord M A X) (q : HomWord M Y B) (x : M X Y d) (y : M X Y e)
    (h : d = e) (hxy : HEq x y) :
    inDegree (M := M) (T (p.append (.cons x q))) =
      inDegree (M := M) (T (p.append (.cons y q))) := by
  subst e
  rw [eq_of_heq hxy]

private theorem leibniz_suspended {C : AInfinityCategory R}
    {X Y Z : C.Obj} {d e : ℤ} (x : C.hom X Y d) (y : C.hom Y Z e) :
    inDegree (M := C.hom) (C.differential (C.compose x y)) +
      inDegree (M := C.hom) (C.compose (C.differential x) y) +
      koszul (R := R) d • inDegree (M := C.hom) (C.compose x (C.differential y)) = 0 := by
  have h := C.stasheff (.cons x (Word.single y))
  simp [barApply, barTerms, Word.splits, Word.length, Word.degree, Word.append,
    Word.single, show koszul (R := R) 0 = 1 by simp [koszul]] at h
  have hxy := inDegree_letter_congr C.b (.nil X) (.nil Z) _ _
    (by simp [Word.degree, Word.single]) (compose_raw x y)
  have hx := inDegree_letter_congr C.b (.nil X) (Word.single y) _ _
    (by simp [Word.degree, Word.single]) (differential_raw x)
  have hy := inDegree_letter_congr C.b (Word.single x) (.nil Z) _ _
    (by simp [Word.degree, Word.single]) (differential_raw y)
  simp only [Word.single, Word.append] at hxy hx hy
  simp only [inDegree_differential, inDegree_compose, Word.single]
  rw [hxy, hx, hy]
  rw [add_assoc, add_left_comm]
  exact h

private def differentialLinear (C : AInfinityCategory R) (X Y : C.Obj) (d : ℤ) :
    C.hom X Y d →ₗ[R] C.hom X Y (d + 1) where
  toFun := C.differential
  map_add' := by
    intro x y
    apply inDegree_injective
    simp only [inDegree_add, inDegree_differential, Word.single]
    exact (C.multilinear (.nil X) (.nil Y) x y (0 : R)).1
  map_smul' := by
    intro c x
    apply inDegree_injective
    simp only [RingHom.id_apply, inDegree_smul, inDegree_differential, Word.single]
    exact (C.multilinear (.nil X) (.nil Y) x x c).2

private def composeLeft (C : AInfinityCategory R) {X Y Z : C.Obj} {d e : ℤ}
    (x : C.hom X Y d) : C.hom Y Z e →ₗ[R] C.hom X Z (d + e + 1) where
  toFun := C.compose x
  map_add' := by
    intro y z
    apply inDegree_injective
    simp only [inDegree_add, inDegree_compose, Word.single]
    exact (C.multilinear (Word.single x) (.nil Z) y z (0 : R)).1
  map_smul' := by
    intro c y
    apply inDegree_injective
    simp only [RingHom.id_apply, inDegree_smul, inDegree_compose, Word.single]
    exact (C.multilinear (Word.single x) (.nil Z) y y c).2

private def composeRight (C : AInfinityCategory R) {X Y Z : C.Obj} {d e : ℤ}
    (y : C.hom Y Z e) : C.hom X Y d →ₗ[R] C.hom X Z (d + e + 1) where
  toFun := fun x => C.compose x y
  map_add' := by
    intro x z
    apply inDegree_injective
    simp only [inDegree_add, inDegree_compose]
    exact (C.multilinear (.nil X) (Word.single y) x z (0 : R)).1
  map_smul' := by
    intro c x
    apply inDegree_injective
    simp only [RingHom.id_apply, inDegree_smul, inDegree_compose]
    exact (C.multilinear (.nil X) (Word.single y) x x c).2

private theorem associator_closed_pair {C : AInfinityCategory R} {X Y Z W : C.Obj} {d : ℤ}
    (x : C.hom X Y (-1)) (y : C.hom Y Z (-1)) (z : C.hom Z W d)
    (hx : C.differential x = 0) (hy : C.differential y = 0) :
    inDegree (M := C.hom) (C.compose x (C.compose y z)) -
      inDegree (M := C.hom) (C.compose (C.compose x y) z) =
      inDegree (M := C.hom) (C.differential (C.b (.cons x (.cons y (Word.single z))))) +
        inDegree (M := C.hom) (C.b (.cons x (.cons y (Word.single (C.differential z))))) := by
  have hx' : C.b (.cons x (.nil Y)) = 0 :=
    (eq_of_heq (differential_raw x)).symm.trans hx
  have hy' : C.b (.cons y (.nil Z)) = 0 :=
    (eq_of_heq (differential_raw y)).symm.trans hy
  have h := C.stasheff (.cons x (.cons y (Word.single z)))
  simp [barApply, barTerms, Word.splits, Word.length, Word.degree, Word.append,
    Word.single, koszul, hx', hy'] at h
  have hzero₁ : C.b (.cons (0 : C.hom X Y 0) (.cons y (Word.single z))) = 0 :=
    cocycle_zero_head C.multilinear _
  have hzero₂ : C.b (.cons x (.cons (0 : C.hom Y Z 0) (Word.single z))) = 0 :=
    cocycle_zero_second C.multilinear _ _
  unfold Word.single at hzero₁ hzero₂
  erw [hzero₁, hzero₂] at h
  erw [inDegree_zero, inDegree_zero] at h
  simp only [zero_add, neg_zero, add_zero] at h
  have h₁ := inDegree_letter_congr C.b (Word.single x) (.nil W) _ _
    (by simp [Word.degree, Word.single]) (compose_raw y z)
  have h₂ := inDegree_letter_congr C.b (.nil X) (Word.single z) _ _
    (by simp [Word.degree, Word.single]) (compose_raw x y)
  have h₃ := inDegree_letter_congr C.b (.cons x (Word.single y)) (.nil W) _ _
    (by simp [Word.degree, Word.single]) (differential_raw z)
  simp only [Word.single, Word.append] at h₁ h₂ h₃
  simp only [inDegree_compose, inDegree_differential, Word.single]
  rw [h₁, h₂, h₃]
  have solve {G : Type u} [AddCommGroup G] (a b c e : G)
      (he : a + (c + (-b + e)) = 0) : b - a = c + e := by
    rw [sub_eq_iff_eq_add]
    calc
      b = (c + e) + a - (a + (c + (-b + e))) := by abel
      _ = (c + e) + a := by rw [he, sub_zero]
  exact solve (G := ∀ j, C.hom X W j) _ _ _ _ h

private theorem inDegree_project {M : GradedHom R O} {X Y : O} {d e : ℤ}
    (x : M X Y d) (h : d = e) :
    inDegree (M := M) (inDegree (M := M) x e) = inDegree (M := M) x := by
  subst e
  rw [inDegree_at]

private theorem inDegree_differential_project {C : AInfinityCategory R}
    {X Y : C.Obj} {d e : ℤ} (x : C.hom X Y d) (h : d = e) :
    inDegree (M := C.hom) (C.differential (inDegree (M := C.hom) x e)) =
      inDegree (M := C.hom) (C.differential x) := by
  subst e
  rw [inDegree_at]

private theorem inDegree_compose_project_right {C : AInfinityCategory R}
    {X Y Z : C.Obj} {d e i : ℤ} (x : C.hom X Y d) (y : C.hom Y Z e) (h : e = i) :
    inDegree (M := C.hom) (C.compose x (inDegree (M := C.hom) y i)) =
      inDegree (M := C.hom) (C.compose x y) := by
  subst i
  rw [inDegree_at]

private def leftAt (C : AInfinityCategory R) {X Y Z : C.Obj} (x : C.hom X Y (-1)) (d : ℤ) :
    C.hom Y Z d →ₗ[R] C.hom X Z d where
  toFun y := inDegree (M := C.hom) (C.compose x y) d
  map_add' := by
    intro y z
    change inDegree (M := C.hom) (C.compose x (y + z)) d =
      inDegree (M := C.hom) (C.compose x y) d + inDegree (M := C.hom) (C.compose x z) d
    have h : C.compose x (y + z) = (C.compose x y : C.hom X Z (-1 + d + 1)) + C.compose x z :=
      (composeLeft C x).map_add y z
    rw [h, inDegree_add]
    rfl
  map_smul' := by
    intro c y
    change inDegree (M := C.hom) (C.compose x (c • y)) d =
      c • inDegree (M := C.hom) (C.compose x y) d
    have h : C.compose x (c • y) = c • (C.compose x y : C.hom X Z (-1 + d + 1)) :=
      (composeLeft C x).map_smul c y
    rw [h, inDegree_smul]
    rfl

private theorem leftAt_inDegree {C : AInfinityCategory R} {X Y Z : C.Obj}
    (x : C.hom X Y (-1)) {d : ℤ} (y : C.hom Y Z d) :
    inDegree (M := C.hom) (leftAt C x d y) = inDegree (M := C.hom) (C.compose x y) :=
  inDegree_project (C.compose x y) (by omega)

private theorem leftAt_commutes {C : AInfinityCategory R} {X Y Z : C.Obj}
    (x : C.hom X Y (-1)) (hx : C.differential x = 0) {d : ℤ} (y : C.hom Y Z d) :
    C.differential (leftAt C x d y) = leftAt C x (d + 1) (C.differential y) := by
  apply inDegree_injective
  dsimp only
  rw [leftAt_inDegree]
  have hd : inDegree (M := C.hom) (C.differential (leftAt C x d y)) =
      inDegree (M := C.hom) (C.differential (C.compose x y)) :=
    inDegree_differential_project (C.compose x y) (by omega)
  rw [hd]
  have hl := leibniz_suspended x y
  have hzero : C.compose (C.differential x) y = 0 := by
    rw [hx]
    exact (composeRight C y).map_zero
  rw [hzero, inDegree_zero, add_zero, show koszul (R := R) (-1) = -1 by simp [koszul],
    neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hl
  exact hl

private def IsBoundary (C : AInfinityCategory R) {X Y : C.Obj}
    (q : ∀ j, C.hom X Y j) : Prop :=
  ∃ x : C.hom X Y (-2), q = inDegree (M := C.hom) (C.differential x)

private theorem boundary_add {C : AInfinityCategory R} {X Y : C.Obj}
    {p q : ∀ j, C.hom X Y j} (hp : IsBoundary C p) (hq : IsBoundary C q) :
    IsBoundary C (p + q) := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  refine ⟨x + y, ?_⟩
  have h := (differentialLinear C X Y (-2)).map_add x y
  change C.differential (x + y) = C.differential x + C.differential y at h
  rw [h, inDegree_add]

private theorem boundary_sub {C : AInfinityCategory R} {X Y : C.Obj}
    {p q : ∀ j, C.hom X Y j} (hp : IsBoundary C p) (hq : IsBoundary C q) :
    IsBoundary C (p - q) := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  refine ⟨x - y, ?_⟩
  have h := (differentialLinear C X Y (-2)).map_sub x y
  change C.differential (x - y) = C.differential x - C.differential y at h
  rw [h, inDegree_sub]

private theorem boundary_neg {C : AInfinityCategory R} {X Y : C.Obj}
    {p : ∀ j, C.hom X Y j} (hp : IsBoundary C p) : IsBoundary C (-p) := by
  have h0 : IsBoundary C (0 : ∀ j, C.hom X Y j) := by
    refine ⟨0, ?_⟩
    have h := (differentialLinear C X Y (-2)).map_zero
    change C.differential (0 : C.hom X Y (-2)) = 0 at h
    rw [h, inDegree_zero]
  simpa only [zero_sub] using boundary_sub h0 hp

private theorem boundary_preunit {C : AInfinityCategory R} (U : Units C) {X Y : C.Obj}
    (x : C.hom X Y (-1)) (hx : C.differential x = 0) :
    IsBoundary C (inDegree (M := C.hom) (C.compose (U.unit X) x) -
      inDegree (M := C.hom) x) := by
  obtain ⟨H, hH⟩ := U.precompose X Y
  have h := hH (-1) x
  rw [hx, map_zero, inDegree_zero, add_zero] at h
  exact ⟨H (-1) x, h⟩

private theorem boundary_postunit {C : AInfinityCategory R} (U : Units C) {X Y : C.Obj}
    (x : C.hom X Y (-1)) (hx : C.differential x = 0) :
    IsBoundary C (inDegree (M := C.hom) (C.compose x (U.unit Y)) -
      inDegree (M := C.hom) x) := by
  obtain ⟨H, hH⟩ := U.postcompose X Y
  have h := hH (-1) x
  dsimp only at h
  rw [hx, map_zero, inDegree_zero, add_zero,
    show -koszul (R := R) (-1) = 1 by simp [koszul], one_smul] at h
  exact ⟨H (-1) x, h⟩

private theorem boundary_associator {C : AInfinityCategory R} {X Y Z W : C.Obj}
    (x : C.hom X Y (-1)) (y : C.hom Y Z (-1)) (z : C.hom Z W (-1))
    (hx : C.differential x = 0) (hy : C.differential y = 0) (hz : C.differential z = 0) :
    IsBoundary C (inDegree (M := C.hom) (C.compose x (C.compose y z)) -
      inDegree (M := C.hom) (C.compose (C.compose x y) z)) := by
  have h := associator_closed_pair x y z hx hy
  have hz₀ : C.b (.cons x (.cons y (Word.single (0 : C.hom Z W 0)))) = 0 :=
    cocycle_zero_third C.multilinear x y (.nil W)
  rw [hz] at h
  erw [hz₀, inDegree_zero] at h
  rw [add_zero] at h
  let t : C.hom X W (-2) := C.b (.cons x (.cons y (Word.single z)))
  exact ⟨t, h⟩

private theorem boundary_compose_of_left_boundary {C : AInfinityCategory R}
    {X Y Z : C.Obj} (x y : C.hom X Y (-1)) (z : C.hom Y Z (-1))
    (hxy : C.Cohomologous x y) (hz : C.differential z = 0) :
    IsBoundary C (inDegree (M := C.hom) (C.compose x z) -
      inDegree (M := C.hom) (C.compose y z)) := by
  obtain ⟨t, ht⟩ := hxy
  have ht' : x - y = C.differential t := ht
  have h := (composeRight C z : C.hom X Y (-1) →ₗ[R] C.hom X Z (-1)).map_sub x y
  change C.compose (x - y) z = C.compose x z - C.compose y z at h
  rw [← inDegree_sub, ← h, ht']
  have hl := leibniz_suspended t z
  have h0 : C.compose t (C.differential z) = 0 := by
    rw [hz]
    exact (composeLeft C (Z := Z) (e := -1 + 1) t).map_zero
  rw [h0, inDegree_zero, smul_zero, add_zero, add_eq_zero_iff_eq_neg'] at hl
  let s : C.hom X Z (-2) := C.compose t z
  rw [hl]
  exact boundary_neg (show IsBoundary C (inDegree (M := C.hom) (C.differential s)) from ⟨s, rfl⟩)

private theorem boundary_reflected {C : AInfinityCategory R} (U : Units C)
    {X Y Z : C.Obj} (x : C.hom X Y (-1)) (z : C.hom Y Z (-1))
    (hx : IsCohomologyIso U x) (hz : C.differential z = 0)
    (h : IsBoundary C (inDegree (M := C.hom) (C.compose x z))) :
    IsBoundary C (inDegree (M := C.hom) z) := by
  obtain ⟨hx, y, hy, _, hyx⟩ := hx
  obtain ⟨t, ht⟩ := h
  have hL : leftAt C x (-1) z = C.differential t :=
    inDegree_injective ((leftAt_inDegree x z).trans ht)
  have hML := leftAt_commutes y hy t
  have hML' : IsBoundary C (inDegree (M := C.hom) (C.compose y (C.compose x z))) := by
    refine ⟨leftAt C y (-2) t, ?_⟩
    rw [hML, leftAt_inDegree, ← hL]
    symm
    exact inDegree_compose_project_right y (C.compose x z) (by decide)
  have hA := boundary_associator y x z hy hx hz
  have hB := boundary_compose_of_left_boundary _ _ z hyx hz
  have hU := boundary_preunit U z hz
  have hDiff := boundary_add (boundary_add hA hB) hU
  have heq : inDegree (M := C.hom) (C.compose y (C.compose x z)) -
      inDegree (M := C.hom) z =
      ((inDegree (M := C.hom) (C.compose y (C.compose x z)) -
          inDegree (M := C.hom) (C.compose (C.compose y x) z)) +
        (inDegree (M := C.hom) (C.compose (C.compose y x) z) -
          inDegree (M := C.hom) (C.compose (U.unit Y) z))) +
        (inDegree (M := C.hom) (C.compose (U.unit Y) z) -
          inDegree (M := C.hom) z) := by abel
  have hDiff' := boundary_sub hML' (show IsBoundary C _ from heq.symm ▸ hDiff)
  rwa [sub_sub_cancel] at hDiff'
private theorem preserves_of_iso_components {C : AInfinityCategory R} (U : Units C)
    (F : AInfinityEndofunctor C) (N : NaturalTransformation C F)
    (hN : ∀ X, IsCohomologyIso U (N.map (Word.nil X))) : F.PreservesUnits U := by
  intro X
  let x : C.hom (F.obj X) (F.obj X) (-1) := F.map (Word.single (U.unit X))
  let η : C.hom X (F.obj X) (-1) := N.map (Word.nil X)
  let z : C.hom (F.obj X) (F.obj X) (-1) := x - U.unit (F.obj X)
  have hx : C.differential x = 0 := functor_single_cycle F _ (U.closed X)
  have hη : C.differential η = 0 := (hN X).1
  have hz : C.differential z = 0 := by
    change differentialLinear C _ _ (-1) (x - U.unit (F.obj X)) = 0
    rw [map_sub]
    change C.differential x - C.differential (U.unit (F.obj X)) = 0
    rw [hx, U.closed, sub_zero]
  have hA : IsBoundary C (inDegree (M := C.hom) (C.compose η x) -
      inDegree (M := C.hom) (C.compose (U.unit X) η)) := by
    have h := transformation_single_cycle F N _ (U.closed X)
    erw [h]
    apply boundary_neg
    let t : C.hom X (F.obj X) (-2) := N.map (Word.single (U.unit X))
    exact ⟨t, rfl⟩
  have hB := boundary_preunit U η hη
  have hD := boundary_postunit U η hη
  have hL : IsBoundary C (inDegree (M := C.hom) (C.compose η z)) := by
    have h := (composeLeft C η : C.hom (F.obj X) (F.obj X) (-1) →ₗ[R]
      C.hom X (F.obj X) (-1)).map_sub x (U.unit (F.obj X))
    change C.compose η z = C.compose η x - C.compose η (U.unit (F.obj X)) at h
    rw [h, inDegree_sub]
    convert boundary_sub (boundary_add hA hB) hD using 1 <;> abel
  obtain ⟨s, hs⟩ := boundary_reflected U η z (hN X) hz hL
  exact ⟨s, inDegree_injective hs⟩

private theorem stage_of_arity_updates {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} {n : ℕ} (S : Stage f η n)
    (G : Components C.hom f f 0) (V : Components C.hom id f (-1))
    (linearG : G.separatelyLinear) (linearV : V.separatelyLinear)
    (zeroG : ∀ {X Y} (w : HomWord C.hom X Y), w.length ≤ n → G w = 0)
    (zeroV : ∀ {X Y} (w : HomWord C.hom X Y), w.length ≤ n → V w = 0)
    (hFunctor : ∀ {X Y} (w : HomWord C.hom X Y), w.length = n + 1 →
      functorApply C.b S.F w + inDegree (M := C.hom) (X := f X) (Y := f Y)
        (C.b (Word.single (G w))) = barApply C.b S.F w + barApply C.b G w)
    (hTransformation : ∀ {X Y} (w : HomWord C.hom X Y), w.length = n + 1 →
      transformationApply C.b identityComponents (addComponents S.F G) (addComponents S.T V) w +
        barApply C.b S.T w + barApply C.b V w = 0) :
    ∃ T : Stage f η (n + 1), S.agree T := by
  have hF : Agreement n (addComponents S.F G) S.F := by
    intro X Y w hw
    change S.F w + G w = S.F w
    exact add_eq_left.mpr (zeroG w hw)
  have hT : Agreement n (addComponents S.T V) S.T := by
    intro X Y w hw
    change S.T w + V w = S.T w
    exact add_eq_left.mpr (zeroV w hw)
  let T : Stage f η (n + 1) := {
    F := addComponents S.F G
    T := addComponents S.T V
    linearF := addComponents_linear S.linearF linearG
    linearT := addComponents_linear S.linearT linearV
    Fnil := fun X => (hF (Word.nil X) (Nat.zero_le n)).trans (S.Fnil X)
    Tnil := fun X => (hT (Word.nil X) (Nat.zero_le n)).trans (S.Tnil X)
    functorEq := by
      intro X Y w hw
      by_cases lower : w.length ≤ n
      · rw [functorApply_congr C.b hF w lower, barApply_congr C.b hF w lower]
        exact S.functorEq w lower
      · have h := functorApply_add_on_arity S.F G (n + 1)
          (fun v hv => zeroG v (by omega)) w (by omega) (by omega)
        rw [h, barApply_add]
        exact hFunctor w (by omega)
    transformationEq := by
      intro X Y w hw
      by_cases lower : w.length ≤ n
      · rw [transformationApply_congr C.b identityComponents hF hT w lower,
          barApply_congr C.b hT w lower]
        exact S.transformationEq w lower
      · rw [barApply_add, ← add_assoc]
        exact hTransformation w (by omega)
  }
  exact ⟨T, fun w hw => (hF w hw).symm, fun w hw => (hT w hw).symm⟩

private def transformationTerms {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (F : Components M f f 0) (G : Components M g g 0) (T : Components M f g k)
    {X Y : O} (w : HomWord M X Y) : List (R × HomWord M (f X) (g Y)) :=
  w.splits.flatMap fun ⟨_, p, rest⟩ =>
    rest.splits.flatMap fun ⟨_, q, s⟩ =>
      (functorTerms F p.length p).flatMap fun p' =>
        (functorTerms G s.length s).map fun s' =>
          (koszul (R := R) (k * p.degree), p'.append (.cons (T q) s'))

private theorem transformationApply_via_terms {M : GradedHom R O} {f g : O → O} {k : ℤ}
    (b : Components M id id 1) (F : Components M f f 0) (G : Components M g g 0)
    (T : Components M f g k) {X Y : O} (w : HomWord M X Y) :
    transformationApply b F G T w =
      ((transformationTerms F G T w).map fun (c, v) => c • inDegree (M := M) (b v)).sum := by
  unfold transformationApply transformationTerms
  congr 1
  rw [List.map_flatMap]
  apply flatMap_congr
  rintro ⟨Z, p, r⟩ hp
  dsimp only
  rw [List.map_flatMap]
  apply flatMap_congr
  rintro ⟨W, q, s⟩ hq
  dsimp only
  rw [List.map_flatMap]
  apply flatMap_congr
  intro p' hp'
  rw [List.map_map]
  rfl

private def functorDefect {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) : Components C.hom f f 1 :=
  fun w => (functorApply C.b F w - barApply C.b F w) (w.degree + 1)

private def transformationDefect {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T : Components C.hom id f (-1)) : Components C.hom id f 0 :=
  fun w => (transformationApply C.b identityComponents F T w + barApply C.b T w) (w.degree + 0)

private theorem functorDefect_emb {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) {X Y : C.Obj} (w : HomWord C.hom X Y) :
    inDegree (M := C.hom) (functorDefect F w) = functorApply C.b F w - barApply C.b F w := by
  apply emb_project_supported
  intro j hj
  change functorApply C.b F w j - barApply C.b F w j = 0
  rw [functorApply_off_degree C.b F w j hj, barApply_off_degree C.b F w j (by omega), sub_zero]

private theorem transformationDefect_emb {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T : Components C.hom id f (-1))
    {X Y : C.Obj} (w : HomWord C.hom X Y) :
    inDegree (M := C.hom) (transformationDefect F T w) =
      transformationApply C.b identityComponents F T w + barApply C.b T w := by
  apply emb_project_supported
  intro j hj
  change transformationApply C.b identityComponents F T w j + barApply C.b T w j = 0
  rw [transformationApply_off_degree C.b identityComponents F T w j (by omega),
    barApply_off_degree C.b T w j (by omega), add_zero]

private def cochainDifferential {C : AInfinityCategory R} {f g : C.Obj → C.Obj} {k : ℤ}
    (T : Components C.hom f g k) : Components C.hom f g (k + 1) :=
  fun {X Y} w =>
    (inDegree (M := C.hom) (X := f X) (Y := g Y) (C.b (Word.single (T w))) -
      koszul (R := R) k • barApply C.b T w) (w.degree + (k + 1))

private theorem cochainDifferential_emb {C : AInfinityCategory R} {f g : C.Obj → C.Obj} {k : ℤ}
    (T : Components C.hom f g k) {X Y : C.Obj} (w : HomWord C.hom X Y) :
    inDegree (M := C.hom) (cochainDifferential T w) =
      inDegree (M := C.hom) (X := f X) (Y := g Y) (C.b (Word.single (T w))) -
        koszul (R := R) k • barApply C.b T w := by
  apply emb_project_supported
  intro j hj
  change inDegree (M := C.hom) (X := f X) (Y := g Y) (C.b (Word.single (T w))) j -
      koszul (R := R) k • barApply C.b T w j = 0
  have he : (Word.single (M := fun A B d => ↥(C.hom A B d)) (T w)).degree + 1 ≠ j := by
    simp only [Word.single, Word.degree] at *
    omega
  rw [show inDegree (M := C.hom) (X := f X) (Y := g Y)
    (C.b (Word.single (T w))) j = 0 from dif_neg he,
    barApply_off_degree C.b T w j hj, smul_zero, sub_zero]


private def cutSum {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) : E :=
  (w.splits.map fun ⟨_, p, q⟩ => K p q).sum

private theorem cutSum_cons {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X V Y : O} {d : ℤ} (x : M X V d) (w : Word M V Y)
    (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum (.cons x w) K = K (.nil X) (.cons x w) + cutSum w (fun p q => K (.cons x p) q) := by
  simp only [cutSum, Word.splits, List.map_cons, List.sum_cons, List.map_map]
  rfl

private theorem cutSum_zero {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y) :
    cutSum (E := E) w (fun _ _ => 0) = 0 := by
  induction w with
  | nil => simp [cutSum, Word.splits]
  | cons x w ih => rw [cutSum_cons, ih, add_zero]

private theorem cutSum_add {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K L : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w (fun p q => K p q + L p q) = cutSum w K + cutSum w L := by
  induction w with
  | nil => simp [cutSum, Word.splits]
  | cons x w ih => simp only [cutSum_cons, ih]; ac_rfl

private theorem cutSum_assoc {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K : ∀ {Z V : O}, Word M X Z → Word M Z V → Word M V Y → E) :
    cutSum w (fun p r => cutSum r (fun q s => K p q s)) =
      cutSum w (fun t s => cutSum t (fun p q => K p q s)) := by
  induction w with
  | nil => rfl
  | @cons X V Y _ x w ih =>
    simp only [cutSum_cons]
    rw [ih, cutSum_add]
    simp [cutSum, Word.splits, add_assoc]

private theorem cutSum_congr {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K L : ∀ {Z : O}, Word M X Z → Word M Z Y → E)
    (h : ∀ {Z : O} (p : Word M X Z) (q : Word M Z Y),
      (⟨Z, p, q⟩ : Σ Z, Word M X Z × Word M Z Y) ∈ w.splits → K p q = L p q) :
    cutSum w K = cutSum w L := by
  unfold cutSum
  congr 1
  apply List.map_congr_left
  rintro ⟨Z, p, q⟩ hp
  exact h p q hp

private theorem word_append_nil {M : O → O → ℤ → Type u} {X Y : O} (w : Word M X Y) :
    w.append (.nil Y) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [Word.append, ih]

private theorem word_append_assoc {M : O → O → ℤ → Type u} {X Y Z W : O}
    (p : Word M X Y) (q : Word M Y Z) (s : Word M Z W) :
    (p.append q).append s = p.append (q.append s) := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [Word.append, ih]

private theorem cutSum_append {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y Z : O} (p : Word M X Y) (q : Word M Y Z)
    (K : ∀ {W : O}, Word M X W → Word M W Z → E) :
    cutSum (p.append q) K =
      cutSum p (fun r s => if s.length = 0 then 0 else K r (s.append q)) +
        cutSum q (fun r s => K (p.append r) s) := by
  induction p with
  | nil => simp [Word.append, cutSum, Word.splits, Word.length]
  | @cons X V Y _ x p ih =>
    simp only [Word.append, cutSum_cons, Word.length, Nat.add_one_ne_zero, if_false]
    rw [ih]
    simp only [Word.append, add_assoc]

private theorem cutSum_singleton_middle {M : O → O → ℤ → Type u}
    {E : Type*} [AddCommMonoid E]
    {X Y Z W : O} {d : ℤ} (p : Word M X Y) (x : M Y Z d) (q : Word M Z W)
    (K : ∀ {V : O}, Word M X V → Word M V W → E) :
    cutSum (p.append (.cons x q)) K =
      cutSum p (fun r s => K r (s.append (.cons x q))) +
        cutSum q (fun r s => K (p.append (.cons x r)) s) := by
  induction p with
  | nil =>
    rw [Word.append, cutSum_cons]
    simp [cutSum, Word.splits, Word.append]
  | cons y p ih =>
    simp only [Word.append, cutSum_cons, ih, add_assoc]

private def weightSum {α : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (l : List (R × α)) (K : α → E) : E :=
  (l.map fun (c, a) => c • K a).sum

private theorem weightSum_cons {α : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (c : R) (a : α) (l : List (R × α)) (K : α → E) :
    weightSum ((c, a) :: l) K = c • K a + weightSum l K := rfl

private theorem weightSum_add {α : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (l : List (R × α)) (K L : α → E) :
    weightSum l (fun x => K x + L x) = weightSum l K + weightSum l L := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih => rcases a with ⟨c, a⟩; simp only [weightSum_cons, smul_add, ih]; ac_rfl

private theorem weightSum_smul {α : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (l : List (R × α)) (c : R) (K : α → E) :
    weightSum l (fun x => c • K x) = c • weightSum l K := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih =>
    rcases a with ⟨a, x⟩
    simp only [weightSum_cons, ih, smul_add, smul_smul]
    rw [mul_comm a c]

private theorem cutSum_smul {M : O → O → ℤ → Type u} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} (w : Word M X Y)
    (c : R) (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w (fun p q => c • K p q) = c • cutSum w K := by
  induction w with
  | nil => simp [cutSum, Word.splits]
  | cons x w ih => simp only [cutSum_cons, ih, smul_add]

private theorem cutSum_weightSum {M : O → O → ℤ → Type u} {E : Type*}
    [AddCommMonoid E] [Module R E] {α : Type*} {X Y : O} (w : Word M X Y)
    (l : List (R × α)) (K : ∀ {Z : O}, Word M X Z → Word M Z Y → α → E) :
    cutSum w (fun p q => weightSum l (K p q)) = weightSum l (fun a => cutSum w (fun p q => K p q a)) := by
  induction l with
  | nil => exact cutSum_zero w
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, cutSum_add, cutSum_smul, ih]

private theorem weightSum_swap {α β : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (l : List (R × α)) (m : List (R × β)) (K : α → β → E) :
    weightSum l (fun x => weightSum m (K x)) =
      weightSum m (fun y => weightSum l (fun x => K x y)) := by
  induction l with
  | nil => symm; simp [weightSum]
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, weightSum_add, weightSum_smul, ih]

private theorem koszul_add (d e : ℤ) :
    koszul (R := R) (d + e) = koszul (R := R) d * koszul (R := R) e := by
  unfold koszul
  split <;> split <;> split <;> first | (exfalso; omega) | simp


private theorem cutSum_nil {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    (X : O) (K : ∀ {Z : O}, Word M X Z → Word M Z X → E) :
    cutSum (.nil X) K = K (.nil X) (.nil X) := by simp [cutSum, Word.splits]

private def functorEval {M : GradedHom R O} {f : O → O} {E : Type*} [AddCommMonoid E]
    (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M (f X) (f Y) → E) : E :=
  ((functorTerms F w.length w).map K).sum

private theorem functorTerms_saturated {M : GradedHom R O} {f : O → O}
    (F : Components M f f 0) (n m : ℕ) {X Y : O} (w : HomWord M X Y)
    (hn : w.length ≤ n) (hm : w.length ≤ m) :
    functorTerms F n w = functorTerms F m w := by
  induction n generalizing m X Y with
  | zero =>
    cases w with
    | nil => cases m <;> rfl
    | cons => simp [Word.length] at hn
  | succ n ih =>
    cases w with
    | nil => cases m <;> rfl
    | @cons X V Y d x xs =>
      cases m with
      | zero => simp [Word.length] at hm
      | succ m =>
        simp only [functorTerms]
        apply flatMap_congr
        rintro ⟨Z, p, q⟩ h
        have hl := split_lengths xs Z p q h
        simp only [Word.length] at hn hm
        rw [ih m q (by omega) (by omega)]

private theorem functorEval_nil {M : GradedHom R O} {f : O → O} {E : Type*} [AddCommMonoid E]
    (F : Components M f f 0) (X : O) (K : HomWord M (f X) (f X) → E) :
    functorEval F (.nil X) K = K (.nil (f X)) := by simp [functorEval, Word.length, functorTerms]

private theorem functorEval_cons {M : GradedHom R O} {f : O → O} {E : Type*} [AddCommMonoid E]
    (F : Components M f f 0) {X V Y : O} {d : ℤ} (x : M X V d) (w : HomWord M V Y)
    (K : HomWord M (f X) (f Y) → E) :
    functorEval F (.cons x w) K =
      cutSum w (fun p q => functorEval F q (fun v => K (.cons (F (.cons x p)) v))) := by
  simp only [functorEval, Word.length, functorTerms, sum_map_flatMap, List.map_map, cutSum]
  congr 1
  apply List.map_congr_left
  rintro ⟨Z, p, q⟩ h
  have hl := split_lengths w Z p q h
  dsimp only [Function.comp_apply]
  rw [functorTerms_saturated F w.length q.length q (by omega) (by omega)]
  rfl

private theorem functorEval_add {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K L : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => K v + L v) = functorEval F w K + functorEval F w L := by
  unfold functorEval
  induction functorTerms F w.length w with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

private theorem functorEval_base {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M (f X) Z → HomWord M Z (f Y) → E) :
    functorEval F w (fun v => cutSum v (fun p q => K p q)) =
      cutSum w (fun p q => functorEval F p (fun p' => functorEval F q (fun q' => K p' q'))) := by
  cases w with
  | nil => simp [functorEval_nil, cutSum_nil]
  | @cons X V Y d x w =>
    rw [functorEval_cons, cutSum_cons]
    simp only [cutSum_cons, functorEval_add, cutSum_add, functorEval_nil]
    refine congrArg₂ (· + ·) (functorEval_cons F x w _).symm ?_
    let J := fun {A B : O} (p : HomWord M V A) (q : HomWord M A B) (s : HomWord M B Y) =>
      functorEval F q fun r => functorEval F s fun t => K (.cons (F (.cons x p)) r) t
    calc
      _ = cutSum w (fun p q => cutSum q (fun r s => J p r s)) := by
        apply cutSum_congr
        intro Z p q hpq
        have len := split_lengths w Z p q hpq
        exact functorEval_base F q (fun r s => K (.cons (F (.cons x p)) r) s)
      _ = cutSum w (fun p q => cutSum p (fun r s => J r s q))  := cutSum_assoc w (fun p q s => J p q s)
      _ = _ := by
        apply cutSum_congr
        intro Z p q _
        exact (functorEval_cons (E := E) F x p (fun r => functorEval F q (fun s => K r s))).symm
termination_by w.length
decreasing_by
  simp_all [Word.length]
  omega

private theorem functorEval_smul {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (c : R) (K : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => c • K v) = c • functorEval F w K := by
  unfold functorEval
  induction functorTerms F w.length w with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]

private theorem weightSum_functorEval {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] {α : Type*} (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y) (l : List (R × α))
    (K : α → HomWord M (f X) (f Y) → E) :
    weightSum l (fun a => functorEval F w (K a)) =
      functorEval F w (fun v => weightSum l (fun a => K a v)) := by
  induction l with
  | nil => simp [weightSum, functorEval]
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, functorEval_add, functorEval_smul, ih]

private theorem barEval_cuts {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M X Y → E) :
    weightSum (barTerms b w) K =
      cutSum w (fun p r => cutSum r (fun q s =>
        if q.length = 0 then 0 else koszul (R := R) p.degree • K (p.append (.cons (b q) s)))) := by
  simp only [weightSum, barTerms, sum_map_flatMap, cutSum]
  congr 1
  apply List.map_congr_left
  rintro ⟨Z, p, r⟩ _
  induction r.splits with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨V, q, s⟩
    by_cases h : q.length = 0 <;> simp [List.filterMap_cons, h, ih]


private theorem cutSum_swap {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X₁ Y₁ X₂ Y₂ : O} (w : Word M X₁ Y₁) (v : Word M X₂ Y₂)
    (K : ∀ {Z₁ Z₂ : O}, Word M X₁ Z₁ → Word M Z₁ Y₁ → Word M X₂ Z₂ → Word M Z₂ Y₂ → E) :
    cutSum w (fun p q => cutSum v (fun r s => K p q r s)) =
      cutSum v (fun r s => cutSum w (fun p q => K p q r s)) := by
  induction w with
  | nil => simp only [cutSum_nil]
  | cons x w ih => simp only [cutSum_cons x, ih, cutSum_add]

private theorem barEval_cut {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → E) :
    weightSum (barTerms b w) (fun v => cutSum v K) =
      cutSum w (fun p q =>
        weightSum (barTerms b p) (fun v => K v q) +
        koszul (R := R) p.degree • weightSum (barTerms b q) (fun v => K p v)) := by
  let L := fun {A B D : O} (p : HomWord M X A) (q : HomWord M A B)
      (s : HomWord M B D) (t : HomWord M D Y) =>
    if q.length = 0 then 0 else koszul (R := R) p.degree • K (p.append (.cons (b q) s)) t
  let V := fun {A B D : O} (p : HomWord M X A) (q : HomWord M A B)
      (s : HomWord M B D) (t : HomWord M D Y) =>
    if s.length = 0 then 0 else koszul (R := R) (p.degree + q.degree) • K p (q.append (.cons (b s) t))
  have hl : (cutSum w fun p q => weightSum (barTerms b p) (fun v => K v q)) =
      cutSum w (fun p r => cutSum r (fun q s => cutSum s (fun t u => L p q t u))) := by
    simp only [barEval_cuts]
    rw [← cutSum_assoc]
    apply cutSum_congr
    intro A p r _
    exact (cutSum_assoc r (fun q t u => L p q t u)).symm
  have hv : (cutSum w fun p q => koszul (R := R) p.degree • weightSum (barTerms b q) (fun v => K p v)) =
      cutSum w (fun p r => cutSum r (fun q s => cutSum p (fun t u => V t u q s))) := by
    simp only [barEval_cuts, ← cutSum_smul]
    have h1 : (cutSum w fun p q => cutSum q (fun t u => cutSum u (fun a b' =>
        koszul (R := R) p.degree •
          (if a.length = 0 then 0 else koszul (R := R) t.degree • K p (t.append (.cons (b a) b')))))) =
        cutSum w (fun p q => cutSum q (fun t u => cutSum u (fun a b' => V p t a b'))) := by
      apply cutSum_congr
      intro A p q _
      apply cutSum_congr
      intro B t u _
      apply cutSum_congr
      intro D a b' _
      dsimp only [V]
      split
      · rw [smul_zero]
      · rw [koszul_add, smul_smul]
    rw [h1, cutSum_assoc]
    apply cutSum_congr
    intro A p r _
    exact cutSum_swap p r (fun t u q s => V t u q s)
  rw [cutSum_add, hl, hv, ← cutSum_add]
  simp only [barEval_cuts, cutSum_singleton_middle]
  apply cutSum_congr
  intro A p r _
  rw [← cutSum_add]
  apply cutSum_congr
  intro B q s _
  dsimp only [L, V]
  split
  · simp [*, cutSum_zero]
  · rw [smul_add, ← cutSum_smul, ← cutSum_smul, add_comm]
    congr 1
    apply cutSum_congr
    intro D t u htu
    rw [split_degrees p D t u htu]


private theorem cutSum_functorEval {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0)
    {X Y A B : O} (w : HomWord M X Y) (p : HomWord M A B)
    (K : ∀ {D : O}, HomWord M A D → HomWord M D B → HomWord M (f X) (f Y) → E) :
    cutSum p (fun t u => functorEval F w (K t u)) =
      functorEval F w (fun v => cutSum p (fun t u => K t u v)) := by
  induction p with
  | nil => simp only [cutSum_nil]
  | cons x p ih => simp only [cutSum_cons (M := fun X Y d => ↥(M X Y d)) x, ih, functorEval_add]


private theorem weightSum_sub {α : Type*} {E : Type*} [AddCommGroup E] [Module R E]
    (l : List (R × α)) (K L : α → E) :
    weightSum l (fun x => K x - L x) = weightSum l K - weightSum l L := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, smul_sub, ih]
    abel

private theorem functorEval_sub {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K L : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => K v - L v) = functorEval F w K - functorEval F w L := by
  unfold functorEval
  induction functorTerms F w.length w with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem cutSum_sub {M : O → O → ℤ → Type u} {E : Type*} [AddCommGroup E]
    {X Y : O} (w : Word M X Y)
    (K L : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w (fun p q => K p q - L p q) = cutSum w K - cutSum w L := by
  induction w with
  | nil => simp [cutSum, Word.splits]
  | cons x w ih => simp only [cutSum_cons, ih]; abel

private theorem functorEval_congr_test {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K L : HomWord M (f X) (f Y) → E)
    (h : ∀ v ∈ functorTerms F w.length w, K v = L v) :
    functorEval F w K = functorEval F w L := by
  unfold functorEval
  rw [List.map_congr_left h]

private theorem weightSum_congr {α : Type*} {E : Type*} [AddCommMonoid E] [Module R E]
    (l : List (R × α)) (K L : α → E) (h : ∀ c v, (c, v) ∈ l → K v = L v) :
    weightSum l K = weightSum l L := by
  unfold weightSum
  congr 1
  apply List.map_congr_left
  rintro ⟨c, v⟩ hv
  dsimp
  rw [h c v hv]

private def markedEval {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (K : HomWord M X (f Y) → E) : E :=
  cutSum w fun p r => cutSum r fun q s =>
    koszul (R := R) (k * p.degree) • functorEval F s fun v => K (p.append (.cons (T q) v))

private theorem markedEval_add {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (K L : HomWord M X (f Y) → E) :
    markedEval F T w (fun v => K v + L v) = markedEval F T w K + markedEval F T w L := by
  simp only [markedEval, functorEval_add, smul_add, cutSum_add]

private theorem markedEval_smul {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (c : R) (K : HomWord M X (f Y) → E) :
    markedEval F T w (fun v => c • K v) = c • markedEval F T w K := by
  unfold markedEval
  simp only [functorEval_smul, smul_comm _ c, cutSum_smul]

private theorem markedEval_cut {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z (f Y) → E) :
    markedEval F T w (fun v => cutSum v K) =
      cutSum w (fun p q =>
        markedEval F T p (fun v => functorEval F q (fun t => K v t)) +
        koszul (R := R) (k * p.degree) • markedEval F T q (fun v => K p v)) := by
  let L := fun {A B D : O} (p : HomWord M X A) (q : HomWord M A B)
      (s : HomWord M B D) (t : HomWord M D Y) =>
    koszul (R := R) (k * p.degree) • functorEval F s (fun r => functorEval F t (fun u =>
      K (p.append (.cons (T q) r)) u))
  let V := fun {A B D : O} (p : HomWord M X A) (q : HomWord M A B)
      (s : HomWord M B D) (t : HomWord M D Y) =>
    koszul (R := R) (k * (p.degree + q.degree)) • functorEval F t (fun v =>
      K p (q.append (.cons (T s) v)))
  have hl : (cutSum w fun p q => markedEval F T p (fun v => functorEval F q (fun t => K v t))) =
      cutSum w (fun p r => cutSum r (fun q s => cutSum s (fun t u => L p q t u))) := by
    simp only [markedEval]
    rw [← cutSum_assoc]
    apply cutSum_congr
    intro A p r _
    exact (cutSum_assoc r (fun q t u => L p q t u)).symm
  have hv : (cutSum w fun p q => koszul (R := R) (k * p.degree) • markedEval F T q (fun v => K p v)) =
      cutSum w (fun p r => cutSum r (fun q s => cutSum p (fun t u => V t u q s))) := by
    simp only [markedEval, ← cutSum_smul, smul_smul, ← koszul_add, ← mul_add]
    rw [cutSum_assoc]
    apply cutSum_congr
    intro A p r _
    exact cutSum_swap p r (fun t u q s => V t u q s)
  rw [cutSum_add, hl, hv, ← cutSum_add]
  simp only [markedEval, cutSum_singleton_middle, functorEval_add, smul_add]
  apply cutSum_congr
  intro A p r _
  rw [← cutSum_add]
  apply cutSum_congr
  intro B q s _
  rw [add_comm]
  congr 1
  · simp only [L, ← cutSum_smul, functorEval_base]
  · simp only [V, ← cutSum_smul]
    calc
      _ = koszul (R := R) (k * p.degree) •
          cutSum p (fun t u => functorEval F s (fun v => K t (u.append (.cons (T q) v)))) :=
        congrArg (koszul (R := R) (k * p.degree) • ·) (by
          exact (cutSum_functorEval F s p _).symm)
      _ = _ := by
        rw [← cutSum_smul]
        apply cutSum_congr
        intro D t u htu
        rw [split_degrees p D t u htu]


private theorem koszul_zero : koszul (R := R) 0 = 1 := by simp [koszul]

private theorem koszul_succ (d : ℤ) : koszul (R := R) (d + 1) = -koszul (R := R) d := by
  rw [koszul_add]
  simp [koszul]

private theorem koszul_sq (d : ℤ) : koszul (R := R) d * koszul (R := R) d = 1 := by
  unfold koszul
  split <;> simp

private theorem koszul_neg (d : ℤ) : koszul (R := R) (-d) = koszul (R := R) d := by
  unfold koszul
  split <;> split <;> first | rfl | (exfalso; omega)

private theorem functorEval_sign {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (k : ℤ) (K : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => koszul (R := R) (k * v.degree) • K v) =
      koszul (R := R) (k * w.degree) • functorEval F w K := by
  rw [← functorEval_smul]
  apply functorEval_congr_test
  intro v hv
  rw [functorTerms_degree F w.length w v hv]

private theorem barEval_sign {M : GradedHom R O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1)
    {X Y : O} (w : HomWord M X Y) (K : HomWord M X Y → E) :
    weightSum (barTerms b w) (fun v => koszul (R := R) v.degree • K v) =
      -(koszul (R := R) w.degree • weightSum (barTerms b w) K) := by
  rw [← neg_smul, ← weightSum_smul]
  apply weightSum_congr
  intro c v hv
  rw [barTerms_degree b w c v hv, koszul_succ]

private theorem markedEval_sign {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (F : Components M f f 0) (T : Components M id f (-1))
    {X Y : O} (w : HomWord M X Y) (K : HomWord M X (f Y) → E) :
    markedEval F T w (fun v => koszul (R := R) v.degree • K v) =
      -(koszul (R := R) w.degree • markedEval F T w K) := by
  rw [← neg_smul, ← markedEval_smul]
  unfold markedEval
  apply cutSum_congr
  intro A p r hpr
  apply cutSum_congr
  intro B q s hqs
  congr 1
  apply functorEval_congr_test
  intro v hv
  have hd := functorTerms_degree F s.length s v hv
  have h₁ := split_degrees w A p r hpr
  have h₂ := split_degrees r B q s hqs
  simp only [word_degree_append, Word.degree]
  rw [show p.degree + (q.degree + -1 + v.degree) = w.degree + -1 by omega, koszul_add]
  simp [koszul]

private theorem weightSum_markedEval {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] {α : Type*} (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (l : List (R × α))
    (K : α → HomWord M X (f Y) → E) :
    weightSum l (fun a => markedEval F T w (K a)) =
      markedEval F T w (fun v => weightSum l (fun a => K a v)) := by
  induction l with
  | nil => simp [weightSum, markedEval, functorEval, cutSum_zero]
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, markedEval_add, markedEval_smul, ih]

private def squareEval {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M X Y → E) : E :=
  weightSum (barTerms b w) (fun v => weightSum (barTerms b v) K)

private theorem squareEval_cut {M : GradedHom R O} {E : Type*} [AddCommGroup E] [Module R E]
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → E) :
    squareEval b w (fun v => cutSum v K) =
      cutSum w (fun p q => squareEval b p (fun v => K v q) + squareEval b q (fun v => K p v)) := by
  unfold squareEval
  simp only [barEval_cut]
  apply cutSum_congr
  intro A p q _
  simp only [weightSum_add, weightSum_smul, barEval_sign, smul_add, smul_smul, koszul_sq, one_smul]
  rw [weightSum_swap (barTerms b p) (barTerms b q)]
  abel

private def functorErrorEval {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y) (K : HomWord M (f X) (f Y) → E) : E :=
  functorEval F w (fun v => weightSum (barTerms b v) K) -
    weightSum (barTerms b w) (fun v => functorEval F v K)

private theorem functorErrorEval_cut {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M (f X) Z → HomWord M Z (f Y) → E) :
    functorErrorEval b F w (fun v => cutSum v K) =
      cutSum w (fun p q =>
        functorErrorEval b F p (fun v => functorEval F q (fun t => K v t)) +
        koszul (R := R) p.degree • functorEval F p (fun v =>
          functorErrorEval b F q (fun t => K v t))) := by
  unfold functorErrorEval
  simp only [barEval_cut, functorEval_base]
  rw [← cutSum_sub]
  apply cutSum_congr
  intro A p q _
  simp only [functorEval_add, functorEval_smul, functorEval_sub, weightSum_functorEval, smul_sub]
  rw [show (functorEval F p fun v => koszul (R := R) v.degree •
        functorEval F q (fun t => weightSum (barTerms b t) (fun s => K v s))) =
      koszul (R := R) p.degree • functorEval F p (fun v =>
        functorEval F q (fun t => weightSum (barTerms b t) (fun s => K v s))) from
    by simpa only [one_mul] using functorEval_sign F p 1 _]
  abel

private def markedErrorEval {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    (T : Components M id f (-1)) {X Y : O} (w : HomWord M X Y) (K : HomWord M X (f Y) → E) : E :=
  markedEval F T w (fun v => weightSum (barTerms b v) K) +
    weightSum (barTerms b w) (fun v => markedEval F T v K)

private theorem markedErrorEval_cut {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    (T : Components M id f (-1)) {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z (f Y) → E) :
    markedErrorEval b F T w (fun v => cutSum v K) =
      cutSum w (fun p q =>
        markedErrorEval b F T p (fun v => functorEval F q (fun t => K v t)) +
        markedErrorEval b F T q (fun t => K p t) -
        koszul (R := R) p.degree • markedEval F T p (fun v =>
          functorErrorEval b F q (fun t => K v t))) := by
  unfold markedErrorEval functorErrorEval
  simp only [barEval_cut, markedEval_cut, neg_one_mul, koszul_neg]
  rw [← cutSum_add]
  apply cutSum_congr
  intro A p q _
  simp only [markedEval_add, markedEval_smul, weightSum_add, weightSum_smul, functorEval_smul,
    weightSum_functorEval, weightSum_markedEval, barEval_sign, markedEval_sign,
    smul_smul, koszul_sq, one_smul]
  have hsub (J L : HomWord M X (f A) → E) :
      markedEval F T p (fun v => J v - L v) = markedEval F T p J - markedEval F T p L := by
    simp only [markedEval, functorEval_sub, smul_sub, cutSum_sub]
  simp only [hsub, smul_sub]
  simp only [functorEval_add, functorEval_smul, markedEval_add, markedEval_sign, smul_add,
    smul_smul, koszul_sq, one_smul, weightSum_functorEval]
  abel


private def WordLinear {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    {X Y : O} (K : HomWord M X Y → E) : Prop :=
  ∀ {A B : O} {d : ℤ} (p : HomWord M X A) (q : HomWord M B Y)
      (x y : M A B d) (c : R),
    K (p.append (.cons (x + y) q)) = K (p.append (.cons x q)) + K (p.append (.cons y q)) ∧
    K (p.append (.cons (c • x) q)) = c • K (p.append (.cons x q))

private theorem WordLinear.context {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X A B Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (p : HomWord M X A) (q : HomWord M B Y) :
    WordLinear (M := M) (fun v => K ((p.append v).append q)) := by
  intro U V d r s x y c
  simpa only [word_append_assoc, Word.append] using hK (p.append r) (s.append q) x y c

private theorem WordLinear.lengthMask {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (P : ℕ → Prop) [DecidablePred P] :
    WordLinear (M := M) (fun v => if P v.length then K v else 0) := by
  intro A B d p q x y c
  simp only [word_length_append, Word.length]
  split
  · simpa only [if_pos ‹P _›] using hK p q x y c
  · simp [‹¬ P _›]

private theorem WordLinear.zero {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X A B Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (p : HomWord M X A) (q : HomWord M B Y) (d : ℤ) :
    K (p.append (.cons (0 : M A B d) q)) = 0 := by
  have h := (hK (d := d) p q 0 0 (0 : R)).2
  simpa using h

private def WordLinear.singleMap {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (d : ℤ) : M X Y d →ₗ[R] E where
  toFun x := K (Word.single x)
  map_add' x y := (hK (.nil X) (.nil Y) x y 0).1
  map_smul' c x := (hK (.nil X) (.nil Y) x x c).2

private theorem cutSum_linear_left {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O}
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → E)
    (hl : ∀ {Z : O} (q : HomWord M Z Y), WordLinear (M := M) (fun p => K p q))
    (hr : ∀ {Z : O} (p : HomWord M X Z), WordLinear (M := M) (fun q => K p q)) :
    WordLinear (M := M) (fun w => cutSum w K) := by
  intro A B d p q x y c
  simp only [cutSum_singleton_middle]
  have hp {Z : O} (r : HomWord M X Z) (s : HomWord M Z A) := hr r s q x y c
  have hq {Z : O} (r : HomWord M B Z) (s : HomWord M Z Y) := hl s p r x y c
  constructor
  · simp only [(hp _ _).1, (hq _ _).1, cutSum_add]
    ac_rfl
  · simp only [(hp _ _).2, (hq _ _).2, cutSum_smul, smul_add]

private theorem word_len_zero {M : O → O → ℤ → Type u} {X Y : O} (w : Word M X Y)
    (h : w.length = 0) : ∃ e : X = Y, HEq w (Word.nil X : Word M X X) := by
  cases w with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons => simp [Word.length] at h

private theorem cutSum_first {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w (fun p q => if p.length = 0 then K p q else 0) = K (.nil X) w := by
  cases w with
  | nil => simp [cutSum_nil, Word.length]
  | cons x w => simp [cutSum_cons, Word.length, cutSum_zero]

private theorem cutSum_last {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y)
    (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w (fun p q => if q.length = 0 then K p q else 0) = K w (.nil Y) := by
  induction w with
  | nil => simp [cutSum_nil, Word.length]
  | cons x w ih => simp [cutSum_cons, Word.length, ih]

private theorem cutSum_boundary {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (w : Word M X Y) (hw : 0 < w.length)
    (K : ∀ {Z : O}, Word M X Z → Word M Z Y → E) :
    cutSum w K = K (.nil X) w + K w (.nil Y) +
      cutSum w (fun p q => if 0 < p.length ∧ 0 < q.length then K p q else 0) := by
  have he : cutSum w K = cutSum w (fun p q =>
      (if p.length = 0 then K p q else 0) + (if q.length = 0 then K p q else 0) +
        (if 0 < p.length ∧ 0 < q.length then K p q else 0)) := by
    apply cutSum_congr
    intro Z p q h
    have hl := split_lengths w Z p q h
    by_cases hp : p.length = 0 <;> by_cases hq : q.length = 0
    · omega
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq, Nat.pos_of_ne_zero hp, Nat.pos_of_ne_zero hq]
  rw [he, cutSum_add, cutSum_add, cutSum_first, cutSum_last]

private def firstCutTest {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Z Y : O} (K : Word M X Y → E) (p : Word M X Z) (q : Word M Z Y) : E :=
  if p.length = 1 ∧ 0 < q.length then K (p.append q) else 0

private theorem firstCutTest_sum {M : O → O → ℤ → Type u} {E : Type*} [AddCommMonoid E]
    {X Y : O} (K : Word M X Y → E) (v : Word M X Y) :
    cutSum v (firstCutTest K) = if 1 < v.length then K v else 0 := by
  cases v with
  | nil => simp [cutSum_nil, firstCutTest, Word.length]
  | @cons X A Y d x v =>
    rw [cutSum_cons]
    simp only [firstCutTest, Word.length, Nat.zero_ne_one, false_and, if_false, zero_add,
      Nat.add_one_inj]
    have hc : (cutSum v fun p q => if p.length = 0 ∧ 0 < q.length then K ((Word.cons x p).append q) else 0) =
        cutSum v (fun p q => if p.length = 0 then
          (if 0 < q.length then K ((Word.cons x p).append q) else 0) else 0) := by
      apply cutSum_congr
      intro Z p q _
      by_cases h : p.length = 0 <;> simp [h]
    rw [hc, cutSum_first]
    simp only [Word.append]
    by_cases h : 0 < v.length <;> simp [h, show 1 < v.length + 1 ↔ 0 < v.length by omega]

private def projectLetter {M : GradedHom R O} {X Y : O} (v : HomWord M X Y) : ∀ j, M X Y j :=
  match v with
  | .cons x (.nil _) => inDegree (M := M) x
  | _ => 0

private theorem onlyLetter_factor {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    {X Y : O} {K : HomWord M X Y → E} (hK : WordLinear (M := M) K)
    (v : HomWord M X Y) (d : ℤ) (hd : v.degree = d) :
    (if v.length = 1 then K v else 0) = hK.singleMap d (projectLetter v d) := by
  cases v with
  | nil => simp [projectLetter, Word.length]
  | cons x v =>
    cases v with
    | nil =>
      simp only [Word.degree, add_zero] at hd
      subst d
      simp [projectLetter, Word.length, WordLinear.singleMap, Word.single, inDegree_at]
    | cons => simp [projectLetter, Word.length]

private theorem weightSum_map_linear {E G : Type*} [AddCommMonoid E] [AddCommMonoid G]
    [Module R E] [Module R G] {α : Type*} (L : E →ₗ[R] G) (l : List (R × α)) (K : α → E) :
    weightSum l (fun a => L (K a)) = L (weightSum l K) := by
  unfold weightSum
  rw [map_list_sum, List.map_map]
  simp only [Function.comp_def, map_smul]

private theorem functorEval_map_linear {M : GradedHom R O} {f : O → O}
    {E G : Type*} [AddCommMonoid E] [AddCommMonoid G] [Module R E] [Module R G]
    (L : E →ₗ[R] G) (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => L (K v)) = L (functorEval F w K) := by
  simp only [functorEval, map_list_sum, List.map_map, Function.comp_def]


private theorem functorTerms_length_zero {M : GradedHom R O} {f : O → O}
    (F : Components M f f 0) (fuel : ℕ) {X Y : O} (w : HomWord M X Y)
    (v : HomWord M (f X) (f Y)) (h : v ∈ functorTerms F fuel w) :
    v.length = 0 ↔ w.length = 0 := by
  cases w with
  | nil =>
    have : v = .nil (f X) := by cases fuel <;> simpa [functorTerms] using h
    simp [this, Word.length]
  | @cons X W Y d x w =>
    cases fuel with
    | zero => simp [functorTerms] at h
    | succ n =>
      simp only [functorTerms, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨⟨Z, p, q⟩, _, s, _, rfl⟩
      simp [Word.length]

private theorem functorEval_empty {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => if v.length = 0 then K v else 0) =
      if w.length = 0 then functorEval F w K else 0 := by
  split
  · apply functorEval_congr_test
    intro v hv
    rw [if_pos ((functorTerms_length_zero F _ w v hv).2 ‹_›)]
  · trans functorEval F w (fun _ => 0)
    · apply functorEval_congr_test
      intro v hv
      rw [if_neg (mt (functorTerms_length_zero F _ w v hv).1 ‹_›)]
    · simp [functorEval]

private theorem barEval_one {M : GradedHom R O} {E : Type*} [AddCommMonoid E] [Module R E]
    (b : Components M id id 1) {X Y : O} (w : HomWord M X Y) (K : HomWord M X Y → E) :
    weightSum (barTerms b w) (fun v => if v.length = 1 then K v else 0) =
      if w.length = 0 then 0 else K (Word.single (b w)) := by
  rw [barEval_cuts]
  trans cutSum w (fun p r => if p.length = 0 then cutSum r (fun q s =>
    if s.length = 0 then (if q.length = 0 then 0 else
      koszul (R := R) p.degree • K (p.append (.cons (b q) s))) else 0) else 0)
  · apply cutSum_congr
    intro Z p r _
    by_cases hp : p.length = 0
    · simp only [hp, if_true]
      apply cutSum_congr
      intro V q s _
      by_cases hs : s.length = 0 <;> by_cases hq : q.length = 0 <;>
        simp [word_length_append, Word.length, hp, hs, hq]
    · simp only [hp, if_false]
      trans cutSum r (fun _ _ => 0)
      · apply cutSum_congr
        intro V q s _
        have h : p.length + (s.length + 1) ≠ 1 := by omega
        simp [word_length_append, Word.length, h]
      · exact cutSum_zero r
  · rw [cutSum_first, cutSum_last]
    simp [koszul_zero, Word.degree, Word.append, Word.single]

private theorem functorEval_one {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] (F : Components M f f 0) {X Y : O} (w : HomWord M X Y)
    (K : HomWord M (f X) (f Y) → E) :
    functorEval F w (fun v => if v.length = 1 then K v else 0) =
      if w.length = 0 then 0 else K (Word.single (F w)) := by
  cases w with
  | nil => simp [functorEval_nil, Word.length]
  | @cons X A Y d x w =>
    rw [functorEval_cons]
    simp only [Word.length, Nat.add_one_inj, Nat.add_one_ne_zero, if_false]
    trans cutSum w (fun p q => if q.length = 0 then
      functorEval F q (fun v => K (.cons (F (.cons x p)) v)) else 0)
    · apply cutSum_congr
      intro Z p q _
      exact functorEval_empty F q _
    · rw [cutSum_last, functorEval_nil]
      rfl

private theorem markedEval_one {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (K : HomWord M X (f Y) → E) :
    markedEval F T w (fun v => if v.length = 1 then K v else 0) = K (Word.single (T w)) := by
  unfold markedEval
  trans cutSum w (fun p r => if p.length = 0 then cutSum r (fun q s =>
    if s.length = 0 then koszul (R := R) (k * p.degree) •
      functorEval F s (fun v => K (p.append (.cons (T q) v))) else 0) else 0)
  · apply cutSum_congr
    intro Z p r _
    by_cases hp : p.length = 0
    · simp only [hp, if_true]
      apply cutSum_congr
      intro V q s _
      simp only [word_length_append, Word.length, hp, zero_add, Nat.add_one_inj, functorEval_empty]
      split <;> simp
    · simp only [hp, if_false]
      trans cutSum r (fun _ _ => 0)
      · apply cutSum_congr
        intro V q s _
        have h (v : HomWord M (f V) (f Y)) : p.length + (v.length + 1) ≠ 1 := by omega
        simp [word_length_append, Word.length, h, functorEval]
      · exact cutSum_zero r
  · rw [cutSum_first, cutSum_last]
    simp [koszul_zero, Word.degree, Word.append, Word.single, functorEval_nil]

private theorem barTerms_pos {M : GradedHom R O} (b : Components M id id 1)
    {X Y : O} (w : HomWord M X Y) (c : R) (v : HomWord M X Y)
    (h : (c, v) ∈ barTerms b w) : 0 < v.length := by
  simp only [barTerms, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨⟨Z, p, rest⟩, hp, ⟨W, q, s⟩, hq, hv⟩
  split at hv
  · contradiction
  · cases hv
    simp [word_length_append, Word.length]

private theorem barTerms_nil {M : GradedHom R O} (b : Components M id id 1) (X : O) :
    barTerms b (Word.nil X) = [] := by simp [barTerms, Word.splits, Word.length]

private theorem barTerms_length_le {M : GradedHom R O} (b : Components M id id 1)
    {X Y : O} (w : HomWord M X Y) (c : R) (v : HomWord M X Y)
    (h : (c, v) ∈ barTerms b w) : v.length ≤ w.length := by
  simp only [barTerms, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨⟨Z, p, rest⟩, hp, ⟨W, q, s⟩, hq, hv⟩
  change (if q.length = 0 then none else some (_, p.append (.cons (b q) s))) = some (c, v) at hv
  split at hv
  · contradiction
  · cases hv
    have h₁ := split_lengths w Z p rest hp
    have h₂ := split_lengths rest W q s hq
    simp only [word_length_append, Word.length]
    omega


private theorem firstCutTest_linear_left {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Z Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (q : HomWord M Z Y) :
    WordLinear (M := M) (fun p => firstCutTest K p q) := by
  exact WordLinear.lengthMask (M := M) (K := fun p : HomWord M X Z => K (p.append q))
    (hK.context (.nil X) q) (fun n => n = 1 ∧ 0 < q.length)

private theorem firstCutTest_linear_right {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Z Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (p : HomWord M X Z) :
    WordLinear (M := M) (fun q => firstCutTest K p q) := by
  have hc : WordLinear (M := M) (fun q : HomWord M Z Y => K (p.append q)) := by
    intro A B d r s x y c
    simpa only [word_append_assoc] using hK (p.append r) s x y c
  intro A B d r s x y c
  exact WordLinear.lengthMask (M := M) (K := fun q : HomWord M Z Y => K (p.append q))
    hc (fun n => p.length = 1 ∧ 0 < n) r s x y c

private theorem weightSum_at {α : Type*} {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)] (l : List (R × α))
    (K : α → ∀ i, E i) (j : ι) :
    weightSum l (fun a => K a j) = weightSum l K j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨c, a⟩
    simp only [weightSum_cons, ih, Pi.add_apply, Pi.smul_apply]

private theorem squareEval_onlyLetter_zero {C : AInfinityCategory R}
    {E : Type*} [AddCommGroup E] [Module R E] {X Y : C.Obj}
    (w : HomWord C.hom X Y) {K : HomWord C.hom X Y → E} (hK : WordLinear (M := C.hom) K) :
    squareEval C.b w (fun v => if v.length = 1 then K v else 0) = 0 := by
  unfold squareEval
  let L := hK.singleMap (w.degree + 2)
  calc
    _ = weightSum (barTerms C.b w) (fun v => L (inDegree (M := C.hom) (C.b v) (w.degree + 2))) := by
      apply weightSum_congr
      intro c v hv
      rw [barEval_one, if_neg (ne_of_gt (barTerms_pos C.b w c v hv))]
      have hd := barTerms_degree C.b w c v hv
      have h := onlyLetter_factor hK (Word.single (C.b v)) (w.degree + 2) (by
        simp only [Word.single, Word.degree]
        omega)
      simpa only [Word.single, Word.length, zero_add, projectLetter, if_true] using h
    _ = 0 := by
      rw [weightSum_map_linear, weightSum_at]
      change L (barApply C.b C.b w (w.degree + 2)) = 0
      rw [C.stasheff, Pi.zero_apply, map_zero]

private theorem squareEval_zero {C : AInfinityCategory R} {E : Type*} [AddCommGroup E]
    [Module R E] {X Y : C.Obj} (w : HomWord C.hom X Y)
    (K : HomWord C.hom X Y → E) (hK : WordLinear (M := C.hom) K) :
    squareEval C.b w K = 0 := by
  suffices aux : ∀ n {A B : C.Obj} (v : HomWord C.hom A B) (J : HomWord C.hom A B → E),
      v.length < n → WordLinear (M := C.hom) J → squareEval C.b v J = 0 from
    aux (w.length + 1) w K (Nat.lt_succ_self _) hK
  intro n
  induction n with
  | zero => exact fun {A B} v _ hn _ => False.elim (Nat.not_lt_zero v.length hn)
  | succ n ih =>
    intro X Y w K hbound hK
    by_cases hw : w.length = 0
    · cases w with
      | nil => simp [squareEval, barTerms_nil, weightSum]
      | cons => simp [Word.length] at hw
    · have he : squareEval C.b w K =
          squareEval C.b w (fun v => if v.length = 1 then K v else 0) +
            squareEval C.b w (fun v => cutSum v (firstCutTest K)) := by
        unfold squareEval
        rw [← weightSum_add]
        apply weightSum_congr
        intro c v _
        rw [← weightSum_add]
        apply weightSum_congr
        intro e t ht
        rw [firstCutTest_sum]
        have ht' := barTerms_pos C.b v e t ht
        by_cases h : t.length = 1
        · simp [h]
        · simp [h, show 1 < t.length by omega]
      rw [he, squareEval_onlyLetter_zero w hK, zero_add, squareEval_cut,
        cutSum_boundary w (Nat.pos_of_ne_zero hw)]
      have hnilLeft : ∀ v : HomWord C.hom X Y, firstCutTest K (.nil X) v = 0 := by
        simp [firstCutTest, Word.length]
      have hnilRight : ∀ v : HomWord C.hom X Y, firstCutTest K v (.nil Y) = 0 := by
        simp [firstCutTest, Word.length]
      simp only [hnilLeft, hnilRight]
      have hz {A B : C.Obj} (p : HomWord C.hom A B) :
          squareEval C.b p (E := E) (fun _ => 0) = 0 := by
        simp [squareEval, weightSum]
      have hn (A : C.Obj) (J : HomWord C.hom A A → E) : squareEval C.b (.nil A) J = 0 := by
        simp [squareEval, barTerms_nil, weightSum]
      simp only [hz, hn, zero_add, add_zero]
      refine (cutSum_congr w _ (fun _ _ => 0) ?_).trans (cutSum_zero w)
      intro Z p q hpq
      split
      · rename_i h
        have hl := split_lengths w Z p q hpq
        have hp : p.length < w.length := by omega
        have hq : q.length < w.length := by omega
        change squareEval C.b p (fun v => firstCutTest K v q) +
          squareEval C.b q (fun v => firstCutTest K p v) = 0
        rw [ih p _ (lt_of_lt_of_le hp (Nat.le_of_lt_succ hbound)) (firstCutTest_linear_left hK q),
          ih q _ (lt_of_lt_of_le hq (Nat.le_of_lt_succ hbound)) (firstCutTest_linear_right hK p), add_zero]
      · rfl

private theorem functorEval_linear_param {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) {X Y A B : O}
    (w : HomWord M X Y) (K : HomWord M A B → HomWord M (f X) (f Y) → E)
    (hK : ∀ v, WordLinear (M := M) (fun p => K p v)) :
    WordLinear (M := M) (fun p => functorEval F w (K p)) := by
  intro A' B' d p q x y c
  have ha : K (p.append (.cons (x + y) q)) = fun v =>
      K (p.append (.cons x q)) v + K (p.append (.cons y q)) v := funext fun v => (hK v p q x y c).1
  have hs : K (p.append (.cons (c • x) q)) = fun v => c • K (p.append (.cons x q)) v :=
    funext fun v => (hK v p q x y c).2
  dsimp only
  exact ⟨by rw [ha, functorEval_add], by rw [hs, functorEval_smul]⟩

private theorem functorErrorEval_nil {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    (X : O) (K : HomWord M (f X) (f X) → E) :
    functorErrorEval b F (.nil X) K = 0 := by
  simp [functorErrorEval, functorEval_nil, barTerms_nil, weightSum]

private theorem functorEval_test_zero {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommMonoid E] (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y) :
    functorEval (E := E) F w (fun _ => 0) = 0 := by simp [functorEval]

private theorem functorErrorEval_test_zero {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommGroup E] [Module R E] (b : Components M id id 1) (F : Components M f f 0)
    {X Y : O} (w : HomWord M X Y) :
    functorErrorEval (E := E) b F w (fun _ => 0) = 0 := by simp [functorErrorEval, functorEval, weightSum]

private theorem functorErrorEval_one {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {E : Type*} [AddCommGroup E] [Module R E] (F : Components C.hom f f 0) {X Y : C.Obj}
    (w : HomWord C.hom X Y) (hw : 0 < w.length)
    {K : HomWord C.hom (f X) (f Y) → E} (hK : WordLinear (M := C.hom) K) :
    functorErrorEval C.b F w (fun v => if v.length = 1 then K v else 0) =
      K (Word.single (functorDefect F w)) := by
  let d := w.degree + 1
  let L := hK.singleMap d
  unfold functorErrorEval
  have h₁ :
      (functorEval F w fun v => weightSum (barTerms C.b v) (fun t => if t.length = 1 then K t else 0)) =
        L (functorApply C.b F w d) := by
    trans functorEval F w (fun v => L (inDegree (M := C.hom) (C.b v) d))
    · apply functorEval_congr_test
      intro v hv
      rw [barEval_one, if_neg (mt (functorTerms_length_zero F _ w v hv).1 (ne_of_gt hw))]
      have hvd := functorTerms_degree F _ w v hv
      have h := onlyLetter_factor hK (Word.single (C.b v)) d (by simp [Word.single, Word.degree, d, hvd])
      simpa only [Word.single, Word.length, zero_add, projectLetter, if_true] using h
    · rw [functorEval_map_linear]
      congr 1
      simp only [functorApply, functorEval]
      induction functorTerms F w.length w with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  have h₂ :
      (weightSum (barTerms C.b w) fun v => functorEval F v (fun t => if t.length = 1 then K t else 0)) =
        L (barApply C.b F w d) := by
    trans weightSum (barTerms C.b w) (fun v => L (inDegree (M := C.hom) (F v) d))
    · apply weightSum_congr
      intro c v hv
      rw [functorEval_one, if_neg (ne_of_gt (barTerms_pos C.b w c v hv))]
      have hvd := barTerms_degree C.b w c v hv
      have h := onlyLetter_factor hK (Word.single (F v)) d (by simp [Word.single, Word.degree, d, hvd])
      simpa only [Word.single, Word.length, zero_add, projectLetter, if_true] using h
    · rw [weightSum_map_linear, weightSum_at]
      rfl
  rw [h₁, h₂, ← map_sub]
  rfl

private theorem functorErrorEval_congr_pos {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommGroup E] [Module R E] (b : Components M id id 1)
    (F : Components M f f 0) {X Y : O}
    (w : HomWord M X Y) (K L : HomWord M (f X) (f Y) → E)
    (h : ∀ v, 0 < v.length → K v = L v) :
    functorErrorEval b F w K = functorErrorEval b F w L := by
  unfold functorErrorEval
  congr 1
  · apply functorEval_congr_test
    intro v _
    apply weightSum_congr
    intro c t ht
    exact h t (barTerms_pos b v c t ht)
  · apply weightSum_congr
    intro c v hv
    apply functorEval_congr_test
    intro t ht
    exact h t (Nat.pos_of_ne_zero (mt (functorTerms_length_zero F _ v t ht).1
      (ne_of_gt (barTerms_pos b w c v hv))))

private theorem functorErrorEval_add {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommGroup E] [Module R E] (b : Components M id id 1)
    (F : Components M f f 0) {X Y : O}
    (w : HomWord M X Y) (K L : HomWord M (f X) (f Y) → E) :
    functorErrorEval b F w (fun v => K v + L v) =
      functorErrorEval b F w K + functorErrorEval b F w L := by
  simp only [functorErrorEval, weightSum_add, functorEval_add]
  abel

private theorem functorErrorEval_single {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {E : Type*} [AddCommGroup E] [Module R E] (F : Components C.hom f f 0)
    {X Y : C.Obj} (w : HomWord C.hom X Y)
    (hF : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length < w.length → functorDefect F v = 0)
    (K : HomWord C.hom (f X) (f Y) → E) (hK : WordLinear (M := C.hom) K) :
    functorErrorEval C.b F w K = K (Word.single (functorDefect F w)) := by
  suffices aux : ∀ n {A B : C.Obj} (v : HomWord C.hom A B), v.length < n →
      (∀ {P Q : C.Obj} (z : HomWord C.hom P Q), z.length < v.length → functorDefect F z = 0) →
      ∀ (J : HomWord C.hom (f A) (f B) → E), WordLinear (M := C.hom) J →
      functorErrorEval C.b F v J = J (Word.single (functorDefect F v)) from
    aux (w.length + 1) w (Nat.lt_succ_self _) hF K hK
  intro n
  induction n with
  | zero =>
    intro A B v hv
    exact False.elim (Nat.not_lt_zero _ hv)
  | succ n ih =>
    intro X Y w hbound hF K hK
    by_cases hw : w.length = 0
    · cases w with
      | nil X =>
        rw [functorErrorEval_nil]
        have h : functorDefect F (Word.nil X) = 0 := by
          simp [functorDefect, functorApply, functorTerms, Word.length, C.uncurved, inDegree_zero,
            barApply, barTerms_nil]
        rw [h]
        exact (WordLinear.zero hK (.nil (f X)) (.nil (f X)) _).symm
      | cons => simp [Word.length] at hw
    · have h := functorErrorEval_congr_pos C.b F w K
          (fun v => (if v.length = 1 then K v else 0) + cutSum v (firstCutTest K)) (by
            intro v hv
            rw [firstCutTest_sum]
            by_cases h : v.length = 1
            · simp [h]
            · simp [h, show 1 < v.length by omega])
      rw [h, functorErrorEval_add, functorErrorEval_one F w (Nat.pos_of_ne_zero hw) hK]
      suffices hz : functorErrorEval C.b F w (fun v => cutSum v (firstCutTest K)) = 0 by rw [hz, add_zero]
      rw [functorErrorEval_cut, cutSum_boundary w (Nat.pos_of_ne_zero hw)]
      simp only [functorErrorEval_nil, functorEval_nil, firstCutTest, Word.length, Nat.zero_ne_one,
        Nat.lt_irrefl, false_and, and_false, if_false, functorErrorEval_test_zero,
        functorEval_test_zero, smul_zero, zero_add, add_zero]
      refine (cutSum_congr w _ (fun _ _ => 0) ?_).trans (cutSum_zero w)
      intro A p q hpq
      split
      · rename_i hpq'
        have hl := split_lengths w A p q hpq
        have hp : p.length < w.length := by omega
        have hq : q.length < w.length := by omega
        have he₁ := ih p (lt_of_lt_of_le hp (Nat.le_of_lt_succ hbound))
          (fun v hv => hF v (lt_trans hv hp)) (fun v => functorEval F q (fun t => firstCutTest K v t))
          (functorEval_linear_param F q (firstCutTest K) (firstCutTest_linear_left hK))
        have he₂ (v : HomWord C.hom (f X) (f A)) := ih q (lt_of_lt_of_le hq (Nat.le_of_lt_succ hbound))
          (fun t ht => hF t (lt_trans ht hq)) (firstCutTest K v) (firstCutTest_linear_right hK v)
        have h₁ : functorErrorEval C.b F p (fun v => functorEval F q (fun t => firstCutTest K v t)) = 0 := by
          rw [he₁, hF p hp]
          exact WordLinear.zero (M := C.hom) (K := fun v => functorEval F q (firstCutTest K v))
            (functorEval_linear_param F q (firstCutTest K)
            (firstCutTest_linear_left hK)) (.nil (f X)) (.nil (f A)) (p.degree + 1)
        have h₂ (v : HomWord C.hom (f X) (f A)) : functorErrorEval C.b F q (firstCutTest K v) = 0 := by
          rw [he₂, hF q hq]
          exact WordLinear.zero (M := C.hom) (K := firstCutTest K v) (firstCutTest_linear_right hK v) (.nil (f A)) (.nil (f Y)) (q.degree + 1)
        change functorErrorEval C.b F p (fun v => functorEval F q (fun t => firstCutTest K v t)) +
          _ • functorEval F p (fun v => functorErrorEval C.b F q (firstCutTest K v)) = 0
        rw [h₁, show (fun v => functorErrorEval C.b F q (firstCutTest K v)) = (fun _ => 0) from funext h₂,
          functorEval_test_zero, smul_zero, add_zero]
      · rfl



private theorem identityComponents_cons {M : GradedHom R O} {X A Y : O} {d : ℤ}
    (x : M X A d) (v : HomWord M A Y) :
    Word.cons (identityComponents (M := M) (Word.single x)) v = Word.cons x v := by
  have h : HEq (identityComponents (M := M) (Word.single x)) x := by
    simp only [identityComponents, Word.single]
    first | exact cast_heq _ _ | exact eq_mpr_heq _ _
  congr
  simp [Word.single, Word.degree]

private theorem functorEval_identity {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} (w : HomWord M X Y)
    (K : HomWord M X Y → E) (hK : WordLinear (M := M) K) :
    functorEval identityComponents w K = K w := by
  induction w with
  | nil => exact functorEval_nil identityComponents _ _
  | @cons X A Y d x w ih =>
    rw [functorEval_cons]
    trans cutSum w (fun p q => if p.length = 0 then
      functorEval identityComponents q (fun v => K (.cons (identityComponents (.cons x p)) v)) else 0)
    · apply cutSum_congr
      intro Z p q _
      cases p with
      | nil => simp [Word.length]
      | @cons _ B _ e y p =>
        simp only [Word.length, Nat.add_one_ne_zero, if_false, identityComponents]
        trans functorEval identityComponents q (fun _ => 0)
        · apply functorEval_congr_test
          intro v _
          exact WordLinear.zero (M := M) (K := K) hK (.nil X) v _
        · exact functorEval_test_zero identityComponents q
    · rw [cutSum_first]
      change functorEval identityComponents w (fun v => K (Word.cons
        (identityComponents (M := M) (Word.single x)) v)) = _
      simp only [identityComponents_cons]
      apply ih
      intro B D e p q y z c
      exact hK ((Word.single x).append p) q y z c

private theorem markedEval_nil {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    (X : O) (K : HomWord M X (f X) → E) :
    markedEval F T (Word.nil X) K = K (Word.single (T (Word.nil X))) := by
  simp [markedEval, cutSum_nil, functorEval_nil, Word.append, Word.degree, Word.single, koszul_zero]

private theorem markedEval_congr_support {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (K L : HomWord M X (f Y) → E)
    (h : ∀ v, 0 < v.length → v.degree = w.degree + k → K v = L v) :
    markedEval F T w K = markedEval F T w L := by
  unfold markedEval
  apply cutSum_congr
  intro A p r hpr
  apply cutSum_congr
  intro B q s hqs
  congr 1
  apply functorEval_congr_test
  intro v hv
  have hd := functorTerms_degree F s.length s v hv
  have h₁ := split_degrees w A p r hpr
  have h₂ := split_degrees r B q s hqs
  apply h
  · simp [word_length_append, Word.length]
  · simp only [word_degree_append, Word.degree]
    omega

private theorem cutSum_map_linear {M : GradedHom R O} {E G : Type*}
    [AddCommMonoid E] [AddCommMonoid G] [Module R E] [Module R G]
    (L : E →ₗ[R] G) {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → E) :
    cutSum w (fun p q => L (K p q)) = L (cutSum w K) := by
  induction w with
  | nil => simp only [cutSum_nil]
  | cons x w ih => simp only [cutSum_cons, ih, map_add]

private theorem markedEval_map_linear {M : GradedHom R O} {f : O → O} {k : ℤ} {E G : Type*}
    [AddCommMonoid E] [AddCommMonoid G] [Module R E] [Module R G]
    (L : E →ₗ[R] G) (F : Components M f f 0) (T : Components M id f k)
    {X Y : O} (w : HomWord M X Y) (K : HomWord M X (f Y) → E) :
    markedEval F T w (fun v => L (K v)) = L (markedEval F T w K) := by
  simp only [markedEval, functorEval_map_linear, ← map_smul, cutSum_map_linear]

private theorem functorEval_at {M : GradedHom R O} {f : O → O} {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] (F : Components M f f 0) {X Y : O}
    (w : HomWord M X Y) (K : HomWord M (f X) (f Y) → ∀ i, E i) (j : ι) :
    functorEval F w (fun v => K v j) = functorEval F w K j := by
  unfold functorEval
  induction functorTerms F w.length w with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

private theorem cutSum_at {M : GradedHom R O} {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] {X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → ∀ i, E i) (j : ι) :
    cutSum w (fun p q => K p q j) = cutSum w K j := by
  induction w with
  | nil => simp only [cutSum_nil]
  | cons x w ih => simp only [cutSum_cons, ih, Pi.add_apply]

private theorem markedEval_at {M : GradedHom R O} {f : O → O} {k : ℤ}
    {ι : Type*} {E : ι → Type*} [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]
    (F : Components M f f 0) (T : Components M id f k) {X Y : O}
    (w : HomWord M X Y) (K : HomWord M X (f Y) → ∀ i, E i) (j : ι) :
    markedEval F T w (fun v => K v j) = markedEval F T w K j := by
  unfold markedEval
  rw [← cutSum_at]
  apply cutSum_congr
  intro A p r _
  rw [← cutSum_at]
  apply cutSum_congr
  intro B q s _
  rw [functorEval_at, Pi.smul_apply]


private theorem transformationApply_marked {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T : Components C.hom id f (-1))
    {X Y : C.Obj} (w : HomWord C.hom X Y) :
    transformationApply C.b identityComponents F T w =
      markedEval F T w (fun v => inDegree (M := C.hom) (C.b v)) := by
  rw [transformationApply_via_terms]
  unfold transformationTerms
  simp only [sum_map_flatMap, List.map_map, Function.comp_def]
  let test (v : HomWord C.hom X (f Y)) := inDegree (M := C.hom) (C.b v)
  change (cutSum w fun p r => cutSum r fun q s =>
      functorEval identityComponents p (fun p' => functorEval F s (fun s' =>
        koszul (R := R) (-1 * p.degree) • test (p'.append (.cons (T q) s'))))) = _
  unfold markedEval
  apply cutSum_congr
  intro A p r _
  apply cutSum_congr
  intro B q s _
  simp only [functorEval_smul]
  rw [functorEval_identity]
  apply functorEval_linear_param
  intro s'
  intro D E d left right x y c
  simpa only [test, word_append_assoc, Word.append] using
    C.multilinear left (right.append (.cons (T q) s')) x y c

private theorem markedErrorEval_onlyLetter {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {E : Type*} [AddCommGroup E] [Module R E] (F : Components C.hom f f 0)
    (T : Components C.hom id f (-1)) {X Y : C.Obj} (w : HomWord C.hom X Y)
    {K : HomWord C.hom X (f Y) → E} (hK : WordLinear (M := C.hom) K) :
    markedErrorEval C.b F T w (fun v => if v.length = 1 then K v else 0) =
      K (Word.single (transformationDefect F T w)) := by
  let d := w.degree + 0
  let L := hK.singleMap d
  unfold markedErrorEval
  have h₁ :
      (markedEval F T w fun v => weightSum (barTerms C.b v) (fun t => if t.length = 1 then K t else 0)) =
        L (transformationApply C.b identityComponents F T w d) := by
    trans markedEval F T w (fun v => L (inDegree (M := C.hom) (C.b v) d))
    · apply markedEval_congr_support
      intro v hv hd
      rw [barEval_one, if_neg (ne_of_gt hv)]
      have h := onlyLetter_factor hK (Word.single (C.b v)) d (by
        simp only [Word.single, Word.degree, d]
        omega)
      simpa only [Word.single, Word.length, zero_add, projectLetter, if_true] using h
    · rw [markedEval_map_linear, markedEval_at, transformationApply_marked]
  have h₂ :
      (weightSum (barTerms C.b w) fun v => markedEval F T v (fun t => if t.length = 1 then K t else 0)) =
        L (barApply C.b T w d) := by
    trans weightSum (barTerms C.b w) (fun v => L (inDegree (M := C.hom) (T v) d))
    · apply weightSum_congr
      intro c v hv
      rw [markedEval_one]
      have hd := barTerms_degree C.b w c v hv
      have h := onlyLetter_factor hK (Word.single (T v)) d (by
        simp only [Word.single, Word.degree, d]
        omega)
      simpa only [Word.single, Word.length, zero_add, projectLetter, if_true] using h
    · rw [weightSum_map_linear, weightSum_at]
      rfl
  rw [h₁, h₂, ← map_add]
  rfl

private theorem markedErrorEval_nil_of_closed {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {E : Type*} [AddCommGroup E] [Module R E] (F : Components C.hom f f 0)
    (T : Components C.hom id f (-1)) (X : C.Obj) (h : transformationDefect F T (Word.nil X) = 0)
    (K : HomWord C.hom X (f X) → E) (hK : WordLinear (M := C.hom) K) :
    markedErrorEval C.b F T (Word.nil X) K = 0 := by
  have he : markedErrorEval C.b F T (Word.nil X) K =
      markedErrorEval C.b F T (Word.nil X) (fun v => if v.length = 1 then K v else 0) := by
    simp only [markedErrorEval, markedEval_nil, barTerms_nil, weightSum, List.map_nil, List.sum_nil, add_zero]
    apply weightSum_congr
    intro c v hv
    have hpos := barTerms_pos C.b (Word.single (T (Word.nil X))) c v hv
    have hlen := barTerms_length_le C.b (Word.single (T (Word.nil X))) c v hv
    simp only [Word.single, Word.length, zero_add] at hlen
    simp [show v.length = 1 by omega]
  rw [he, markedErrorEval_onlyLetter F T (Word.nil X) hK, h]
  exact WordLinear.zero (M := C.hom) (K := K) hK (.nil X) (.nil (f X)) _


private theorem markedErrorEval_congr_pos {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommGroup E] [Module R E] (b : Components M id id 1)
    (F : Components M f f 0) (T : Components M id f (-1)) {X Y : O}
    (w : HomWord M X Y) (K L : HomWord M X (f Y) → E)
    (h : ∀ v, 0 < v.length → K v = L v) :
    markedErrorEval b F T w K = markedErrorEval b F T w L := by
  unfold markedErrorEval
  congr 1
  · apply markedEval_congr_support
    intro v _ _
    apply weightSum_congr
    intro c t ht
    exact h t (barTerms_pos b v c t ht)
  · apply weightSum_congr
    intro c v _
    apply markedEval_congr_support
    intro t ht _
    exact h t ht

private theorem markedErrorEval_add {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommGroup E] [Module R E] (b : Components M id id 1)
    (F : Components M f f 0) (T : Components M id f (-1)) {X Y : O}
    (w : HomWord M X Y) (K L : HomWord M X (f Y) → E) :
    markedErrorEval b F T w (fun v => K v + L v) =
      markedErrorEval b F T w K + markedErrorEval b F T w L := by
  simp only [markedErrorEval, weightSum_add, markedEval_add]
  ac_rfl

private theorem markedEval_test_zero {M : GradedHom R O} {f : O → O} {k : ℤ}
    {E : Type*} [AddCommMonoid E] [Module R E] (F : Components M f f 0)
    (T : Components M id f k) {X Y : O} (w : HomWord M X Y) :
    markedEval (E := E) F T w (fun _ => 0) = 0 := by
  simp [markedEval, functorEval_test_zero, cutSum_zero]

private theorem markedErrorEval_test_zero {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommGroup E] [Module R E] (b : Components M id id 1)
    (F : Components M f f 0) (T : Components M id f (-1)) {X Y : O}
    (w : HomWord M X Y) :
    markedErrorEval (E := E) b F T w (fun _ => 0) = 0 := by
  simp [markedErrorEval, weightSum, markedEval_test_zero]

private theorem markedErrorEval_single {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    {E : Type*} [AddCommGroup E] [Module R E] (F : Components C.hom f f 0)
    (T : Components C.hom id f (-1)) {X Y : C.Obj} (w : HomWord C.hom X Y)
    (hw : 0 < w.length)
    (hF : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length < w.length → functorDefect F v = 0)
    (hT : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length < w.length → transformationDefect F T v = 0)
    (K : HomWord C.hom X (f Y) → E) (hK : WordLinear (M := C.hom) K) :
    markedErrorEval C.b F T w K =
      K (Word.single (transformationDefect F T w)) -
        K (.cons (T (Word.nil X)) (Word.single (functorDefect F w))) := by
  suffices aux : ∀ n {A B : C.Obj} (v : HomWord C.hom A B), v.length < n → 0 < v.length →
      (∀ {P Q : C.Obj} (z : HomWord C.hom P Q), z.length < v.length → functorDefect F z = 0) →
      (∀ {P Q : C.Obj} (z : HomWord C.hom P Q), z.length < v.length → transformationDefect F T z = 0) →
      ∀ (J : HomWord C.hom A (f B) → E), WordLinear (M := C.hom) J →
        markedErrorEval C.b F T v J = J (Word.single (transformationDefect F T v)) -
          J (.cons (T (Word.nil A)) (Word.single (functorDefect F v))) from
    aux (w.length + 1) w (Nat.lt_succ_self _) hw hF hT K hK
  intro n
  induction n with
  | zero =>
    intro A B v hv
    exact False.elim (Nat.not_lt_zero _ hv)
  | succ n ih =>
    intro X Y w hbound hw hF hT K hK
    have he := markedErrorEval_congr_pos C.b F T w K
      (fun v => (if v.length = 1 then K v else 0) + cutSum v (firstCutTest K)) (by
        intro v hv
        rw [firstCutTest_sum]
        by_cases h : v.length = 1
        · simp [h]
        · simp [h, show 1 < v.length by omega])
    rw [he, markedErrorEval_add, markedErrorEval_onlyLetter F T w hK, sub_eq_add_neg]
    congr 1
    rw [markedErrorEval_cut, cutSum_boundary w hw]
    have hclosed (A : C.Obj) : transformationDefect F T (Word.nil A) = 0 := hT _ hw
    have hleft := markedErrorEval_nil_of_closed F T X (hclosed X)
      (fun v => functorEval F w (firstCutTest K v))
      (functorEval_linear_param F w (firstCutTest K) (firstCutTest_linear_left hK))
    have hright (p : HomWord C.hom X Y) := markedErrorEval_nil_of_closed F T Y (hclosed Y)
      (firstCutTest K p) (firstCutTest_linear_right hK p)
    have hnilLeft : ∀ v : HomWord C.hom X (f Y), firstCutTest K (.nil X) v = 0 := by
      simp [firstCutTest, Word.length]
    have hnilRight : ∀ v : HomWord C.hom X (f Y), firstCutTest K v (.nil (f Y)) = 0 := by
      simp [firstCutTest, Word.length]
    simp only [hleft, hright, hnilLeft, hnilRight, markedEval_nil, functorEval_nil,
      functorErrorEval_nil, smul_zero, sub_zero, Word.degree, koszul_zero, one_smul,
      markedErrorEval_test_zero, markedEval_test_zero, zero_add, zero_sub, add_zero]
    change -(functorErrorEval C.b F w (firstCutTest K (Word.single (T (Word.nil X))))) + _ = _
    rw [functorErrorEval_single F w hF _ (firstCutTest_linear_right hK (Word.single (T (Word.nil X))))]
    have hs : firstCutTest K (Word.single (T (Word.nil X))) (Word.single (functorDefect F w)) =
        K (.cons (T (Word.nil X)) (Word.single (functorDefect F w))) := by
      simp [firstCutTest, Word.single, Word.length, Word.append]
    rw [hs]
    suffices hz : (cutSum w fun p q => if 0 < p.length ∧ 0 < q.length then
        markedErrorEval C.b F T p (fun v => functorEval F q (fun t => firstCutTest K v t)) +
        markedErrorEval C.b F T q (fun t => firstCutTest K p t) -
        koszul (R := R) p.degree • markedEval F T p (fun v =>
          functorErrorEval C.b F q (fun t => firstCutTest K v t)) else 0) = 0 by rw [hz, add_zero] <;> rfl
    refine (cutSum_congr w _ (fun _ _ => 0) ?_).trans (cutSum_zero w)
    intro A p q hpq
    split
    · rename_i hpos
      have hl := split_lengths w A p q hpq
      have hp : p.length < w.length := by omega
      have hq : q.length < w.length := by omega
      have hzero {A B : C.Obj} (v : HomWord C.hom A B) (hv : v.length < w.length)
          (hvpos : 0 < v.length) (J : HomWord C.hom A (f B) → E)
          (hJ : WordLinear (M := C.hom) J) : markedErrorEval C.b F T v J = 0 := by
        rw [ih v (lt_of_lt_of_le hv (Nat.le_of_lt_succ hbound)) hvpos
          (fun z hz => hF z (lt_trans hz hv)) (fun z hz => hT z (lt_trans hz hv)) J hJ,
          hT v hv, hF v hv]
        change J ((Word.nil A).append (.cons (0 : C.hom A (f B) (v.degree + 0)) (.nil (f B)))) -
          J ((Word.single (T (Word.nil A))).append (.cons (0 : C.hom (f A) (f B) (v.degree + 1)) (.nil (f B)))) = 0
        rw [WordLinear.zero hJ, WordLinear.zero hJ, sub_zero]
      have hqzero (v : HomWord C.hom X (f A)) :
          functorErrorEval C.b F q (firstCutTest K v) = 0 := by
        rw [functorErrorEval_single F q (fun z hz => hF z (lt_trans hz hq)) _
          (firstCutTest_linear_right hK v), hF q hq]
        exact WordLinear.zero (M := C.hom) (K := firstCutTest K v)
          (firstCutTest_linear_right hK v) (.nil (f A)) (.nil (f Y)) _
      rw [hzero p hp hpos.1 _ (functorEval_linear_param F q (firstCutTest K) (firstCutTest_linear_left hK)),
        hzero q hq hpos.2 _ (firstCutTest_linear_right hK p),
        show (fun v => functorErrorEval C.b F q (firstCutTest K v)) = (fun _ => 0) from funext hqzero,
        markedEval_test_zero, smul_zero, sub_zero, add_zero]
    · rfl


private theorem append_cons_degree {M : GradedHom R O} {X A B Y : O} {d : ℤ}
    (p : HomWord M X A) (q : HomWord M B Y) (x : M A B d) :
    (p.append (.cons x q)).degree = p.degree + (d + q.degree) := by
  rw [word_degree_append, Word.degree]

private theorem components_wordLinear {M : GradedHom R O} {f g : O → O} {k : ℤ}
    {P : Components M f g k} (hP : P.separatelyLinear) {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O}
    (L : ∀ d, M (f X) (g Y) d →ₗ[R] E) :
    WordLinear (M := M) (fun w : HomWord M X Y => L _ (P w)) := by
  intro A B d p q x y c
  let i := p.degree + (d + q.degree) + k
  have h := hP p q x y c
  have he (w : HomWord M X Y) (hw : w.degree + k = i) :
      L _ (P w) = L i (inDegree (M := M) (P w) i) := by
    exact (show ∀ {a b : ℤ} (x : M (f X) (g Y) a), a = b →
      L a x = L b (inDegree (M := M) x b) from by
        intro a b x h
        subst b
        rw [inDegree_at]) (P w) hw
  have ha := congrFun h.1 i
  have hs := congrFun h.2 i
  dsimp only [Pi.add_apply, Pi.smul_apply] at ha hs
  dsimp only
  rw [he (p.append (.cons (x + y) q)) (by simp [i, append_cons_degree]),
    he (p.append (.cons (c • x) q)) (by simp [i, append_cons_degree]),
    he (p.append (.cons x q)) (by simp [i, append_cons_degree]),
    he (p.append (.cons y q)) (by simp [i, append_cons_degree]), ha, hs, map_add, map_smul]
  exact ⟨rfl, rfl⟩

private theorem WordLinear.degree_smul {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (s : ℤ → R) :
    WordLinear (M := M) (fun w => s w.degree • K w) := by
  intro A B d p q x y c
  obtain ⟨ha, hs⟩ := hK p q x y c
  dsimp only
  simp only [append_cons_degree, ha, hs, smul_add]
  exact ⟨trivial, smul_comm _ _ _⟩

private theorem WordLinear.smul {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (c : R) :
    WordLinear (M := M) (fun w => c • K w) := hK.degree_smul (fun _ => c)

private def wordLinear_insert {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {X A B Y : O} {K : HomWord M X Y → E}
    (hK : WordLinear (M := M) K) (p : HomWord M X A) (q : HomWord M B Y)
    (d : ℤ) : M A B d →ₗ[R] E where
  toFun x := K (p.append (.cons x q))
  map_add' x y := (hK p q x y 0).1
  map_smul' c x := (hK p q x x c).2

private theorem cutSum_wordLinear_param {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] {A B X Y : O} (w : HomWord M X Y)
    (K : ∀ {Z : O}, HomWord M X Z → HomWord M Z Y → HomWord M A B → E)
    (hK : ∀ {Z} p q, WordLinear (M := M) (K (Z := Z) p q)) :
    WordLinear (M := M) (fun v => cutSum w (fun p q => K p q v)) := by
  intro D V d p q x y c
  constructor
  · rw [← cutSum_add]
    exact cutSum_congr w _ _ (fun r s _ => (hK r s p q x y c).1)
  · rw [← cutSum_smul]
    exact cutSum_congr w _ _ (fun r s _ => (hK r s p q x y c).2)

private theorem barEval_wordLinear {M : GradedHom R O} {E : Type*}
    [AddCommMonoid E] [Module R E] (b : Components M id id 1)
    (hb : b.separatelyLinear) {X Y : O} (K : HomWord M X Y → E)
    (hK : WordLinear (M := M) K) :
    WordLinear (M := M) (fun w => weightSum (barTerms b w) K) := by
  simp only [barEval_cuts]
  apply cutSum_linear_left
  · intro A r
    apply cutSum_wordLinear_param
    intro B q s D V d l t x y c
    by_cases hq : q.length = 0
    · simp [hq]
    · simp only [if_neg hq]
      have h : WordLinear (M := M) (fun p : HomWord M X A => K (p.append (.cons (b q) s))) :=
        hK.context (.nil X) (.cons (b q) s)
      exact (WordLinear.degree_smul (M := M)
        (K := fun p : HomWord M X A => K (p.append (.cons (b q) s))) h (koszul (R := R))) l t x y c
  · intro A p
    apply cutSum_linear_left
    · intro B s
      let J (q : HomWord M A B) := koszul (R := R) p.degree • K (p.append (.cons (b q) s))
      have hJ : WordLinear (M := M) J :=
        WordLinear.smul (M := M) (K := fun q : HomWord M A B => K (p.append (.cons (b q) s)))
          (components_wordLinear hb (wordLinear_insert hK p s)) (koszul p.degree)
      have hh : WordLinear (M := M) (fun q : HomWord M A B => if q.length ≠ 0 then J q else 0) :=
        WordLinear.lengthMask hJ (fun n => n ≠ 0)
      intro D V d l r x y c
      simpa only [J, ite_not] using hh l r x y c
    · intro B q D V d l r x y c
      by_cases hq : q.length = 0
      · simp [hq]
      · simp only [if_neg hq]
        have h : WordLinear (M := M) (fun s : HomWord M B Y => K (p.append (.cons (b q) s))) := by
          intro D V d l r x y c
          simpa only [word_append_assoc, Word.append, word_append_nil, Word.single] using
            hK ((p.append (Word.single (b q))).append l) r x y c
        exact (WordLinear.smul (M := M)
          (K := fun s : HomWord M B Y => K (p.append (.cons (b q) s))) h (koszul p.degree)) l r x y c

private theorem functorEval_middle {M : GradedHom R O} {f : O → O}
    {E : Type*} [AddCommMonoid E] (F : Components M f f 0)
    {X A B Y : O} {d : ℤ} (p : HomWord M X A) (q : HomWord M B Y) (x : M A B d)
    (K : HomWord M (f X) (f Y) → E) :
    functorEval F (p.append (.cons x q)) K =
      cutSum p (fun r s => cutSum q (fun t u =>
        functorEval F r (fun v => functorEval F u (fun w =>
          K (v.append (.cons (F (s.append (.cons x t))) w)))))) := by
  cases p with
  | nil => simp [cutSum_nil, Word.append, functorEval_nil, functorEval_cons]
  | @cons X V A e y p =>
    simp only [Word.append, functorEval_cons, cutSum_singleton_middle, cutSum_cons, functorEval_nil]
    rw [add_comm]
    congr 1
    symm
    let J := fun {P Q : O} (a : HomWord M V P) (b : HomWord M P Q) (s : HomWord M Q A) =>
      cutSum q (fun t u => functorEval F b (fun v => functorEval F u (fun w =>
        K (.cons (F (.cons y a)) (v.append (.cons (F (s.append (.cons x t))) w))))))
    calc
      _ = cutSum p (fun r s => cutSum r (fun a b => J a b s)) := by
        apply cutSum_congr
        intro P r s _
        rw [cutSum_swap]
      _ = cutSum p (fun a b => cutSum b (fun r s => J a r s)) := (cutSum_assoc p _).symm
      _ = _ := by
        apply cutSum_congr
        intro P a b hab
        have hl := split_lengths p P a b hab
        exact (functorEval_middle F b q x (fun v => K (.cons (F (.cons y a)) v))).symm
termination_by p.length
decreasing_by simp_all [Word.length]; omega

private theorem functorEval_wordLinear {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (hF : F.separatelyLinear)
    {X Y : O} (K : HomWord M (f X) (f Y) → E) (hK : WordLinear (M := M) K) :
    WordLinear (M := M) (fun w => functorEval F w K) := by
  intro A B d p q x y c
  simp only [functorEval_middle]
  constructor
  · rw [← cutSum_add]
    apply cutSum_congr
    intro P r s _
    rw [← cutSum_add]
    apply cutSum_congr
    intro Q t u _
    rw [← functorEval_add]
    apply functorEval_congr_test
    intro v _
    rw [← functorEval_add]
    apply functorEval_congr_test
    intro w _
    exact (components_wordLinear hF (wordLinear_insert hK v w) s t x y c).1
  · rw [← cutSum_smul]
    apply cutSum_congr
    intro P r s _
    rw [← cutSum_smul]
    apply cutSum_congr
    intro Q t u _
    rw [← functorEval_smul]
    apply functorEval_congr_test
    intro v _
    rw [← functorEval_smul]
    apply functorEval_congr_test
    intro w _
    exact (components_wordLinear hF (wordLinear_insert hK v w) s t x y c).2

private theorem markedEval_wordLinear {M : GradedHom R O} {f : O → O} {k : ℤ} {E : Type*}
    [AddCommMonoid E] [Module R E] (F : Components M f f 0) (T : Components M id f k)
    (hF : F.separatelyLinear) (hT : T.separatelyLinear)
    {X Y : O} (K : HomWord M X (f Y) → E) (hK : WordLinear (M := M) K) :
    WordLinear (M := M) (fun w => markedEval F T w K) := by
  unfold markedEval
  apply cutSum_linear_left
  · intro A r
    apply cutSum_wordLinear_param
    intro B q s
    refine WordLinear.degree_smul (M := M) (K := fun p : HomWord M X A =>
      functorEval F s (fun v => K (p.append (.cons (T q) v)))) ?_
      (fun d => koszul (R := R) (k * d))
    apply functorEval_linear_param
    intro v
    exact hK.context (.nil X) (.cons (T q) v)
  · intro A p
    apply cutSum_linear_left
    · intro B s
      apply WordLinear.smul
      apply functorEval_linear_param
      intro v
      exact components_wordLinear hT (wordLinear_insert hK p v)
    · intro B q
      apply WordLinear.smul
      apply functorEval_wordLinear F hF
      intro D V d r s x y c
      simpa only [word_append_assoc, Word.append, word_append_nil, Word.single] using
        hK ((p.append (Word.single (T q))).append r) s x y c

private theorem functorDefect_closed {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (hlin : F.separatelyLinear) {X Y : C.Obj} (w : HomWord C.hom X Y)
    (hF : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length < w.length → functorDefect F v = 0) :
    cochainDifferential (functorDefect F) w = 0 := by
  let K (v : HomWord C.hom (f X) (f Y)) : ∀ j, C.hom (f X) (f Y) j := inDegree (M := C.hom) (C.b v)
  let J := fun v : HomWord C.hom X Y => inDegree (M := C.hom) (F v)
  have he : functorErrorEval C.b F w K + barApply C.b (functorDefect F) w = 0 := by
    change _ + weightSum (E := ∀ j, C.hom (f X) (f Y) j) (barTerms C.b w) (fun v => inDegree (M := C.hom) (functorDefect F v)) = 0
    simp only [functorDefect_emb, functorErrorEval, weightSum_sub]
    change functorEval (E := ∀ j, C.hom (f X) (f Y) j) F w (fun v => (barApply C.b C.b v : ∀ j, C.hom (f X) (f Y) j)) -
      weightSum (E := ∀ j, C.hom (f X) (f Y) j) (barTerms C.b w) (fun v => functorEval F v K) +
        (weightSum (E := ∀ j, C.hom (f X) (f Y) j) (barTerms C.b w) (fun v => functorEval F v K) - squareEval C.b w J) = 0
    rw [squareEval_zero w J (by exact hlin)]
    simp only [C.stasheff, functorEval_test_zero, sub_zero, zero_sub, neg_add_cancel]
  have h := functorErrorEval_single F w hF K (by exact C.multilinear)
  apply inDegree_injective
  change inDegree (M := C.hom) (cochainDifferential (functorDefect F) w) = inDegree (M := C.hom) (0 : C.hom (f X) (f Y) _)
  rw [inDegree_zero, cochainDifferential_emb, ← show functorErrorEval C.b F w K =
    inDegree (M := C.hom) (C.b (Word.single (functorDefect F w))) from h]
  simpa [koszul] using he

private theorem transformationDefect_differential {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T : Components C.hom id f (-1)) (hlin : T.separatelyLinear)
    {X Y : C.Obj}
    (w : HomWord C.hom X Y) (hw : 0 < w.length)
    (hF : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length < w.length → functorDefect F v = 0)
    (hT : ∀ {A B : C.Obj} (v : HomWord C.hom A B),
      v.length < w.length → transformationDefect F T v = 0) :
    inDegree (M := C.hom) (cochainDifferential (transformationDefect F T) w) =
      inDegree (M := C.hom) (C.compose (T (Word.nil X)) (functorDefect F w)) := by
  let K (v : HomWord C.hom X (f Y)) : ∀ j, C.hom X (f Y) j := inDegree (M := C.hom) (C.b v)
  let J (v : HomWord C.hom X Y) : ∀ j, C.hom X (f Y) j := inDegree (M := C.hom) (T v)
  have he : @Sub.sub (∀ j, C.hom X (f Y) j) _ (markedErrorEval C.b F T w K)
      (barApply C.b (transformationDefect F T) w) = 0 := by
    change _ - weightSum (E := ∀ j, C.hom X (f Y) j) (barTerms C.b w) (fun v => inDegree (M := C.hom) (transformationDefect F T v)) = 0
    simp only [transformationDefect_emb, markedErrorEval, weightSum_add, transformationApply_marked]
    change markedEval (E := ∀ j, C.hom X (f Y) j) F T w (fun v => (barApply C.b C.b v : ∀ j, C.hom X (f Y) j)) +
      weightSum (E := ∀ j, C.hom X (f Y) j) (barTerms C.b w) (fun v => markedEval F T v K) -
        (weightSum (E := ∀ j, C.hom X (f Y) j) (barTerms C.b w) (fun v => markedEval F T v K) + squareEval C.b w J) = 0
    simp only [C.stasheff, markedEval_test_zero, squareEval_zero w J (by exact hlin),
      zero_add, add_zero, sub_self]
  rw [markedErrorEval_single F T w hw hF hT K (by exact C.multilinear)] at he
  rw [cochainDifferential_emb, koszul_zero, one_smul, inDegree_compose]
  dsimp only [K] at he
  have heq := sub_eq_zero.mp he
  have heq₂ := sub_eq_iff_eq_add.mp heq
  exact (sub_eq_iff_eq_add.mpr (heq₂.trans (add_comm _ _)))

private def projectDegree {M : GradedHom R O} {X Y : O} (d e : ℤ) :
    M X Y d →ₗ[R] M X Y e where
  toFun x := inDegree (M := M) x e
  map_add' x y := congrFun (inDegree_add x y) e
  map_smul' c x := congrFun (inDegree_smul c x) e

private theorem leftAt_pair_homotopy {C : AInfinityCategory R} (U : Units C)
    {X Y Z : C.Obj} (x : C.hom X Y (-1)) (y : C.hom Y X (-1))
    (hx : C.differential x = 0) (hy : C.differential y = 0)
    (hxy : C.Cohomologous (C.compose x y) (U.unit X)) :
    HomotopicToId C X Z (fun d z => inDegree (M := C.hom) (leftAt C x d (leftAt C y d z))) := by
  obtain ⟨t, ht⟩ := hxy
  obtain ⟨H, hH⟩ := U.precompose X Z
  let A' (d : ℤ) : C.hom X Z d →ₗ[R] C.hom X Z (d - 1) :=
    (wordLinear_insert (M := C.hom)
      (K := fun v : HomWord C.hom X Z => inDegree (M := C.hom) (C.b v) (d - 1))
      (by
        intro A B e p q a b c
        exact ⟨congrFun (C.multilinear p q a b c).1 _, congrFun (C.multilinear p q a b c).2 _⟩)
      (Word.cons x (Word.single y)) (Word.nil Z) d)
  let B (d : ℤ) : C.hom X Z d →ₗ[R] C.hom X Z (d - 1) :=
    (projectDegree _ _).comp (composeLeft C (e := d) t)
  refine ⟨fun d => A' d - B d + H d, ?_⟩
  intro d z
  have ha (e : ℤ) (w : C.hom X Z e) :
      A' e w = inDegree (M := C.hom) (C.b (.cons x (.cons y (Word.single w)))) (e - 1) := rfl
  have hb (e : ℤ) (w : C.hom X Z e) :
      B e w = inDegree (M := C.hom) (C.compose t w) (e - 1) := rfl
  have hdegA (e : ℤ) (w : C.hom X Z e) :
      (Word.cons (M := fun A B e => ↥(C.hom A B e)) x (.cons y (Word.single w))).degree + 1 = e - 1 := by
    simp only [Word.single, Word.degree]
    omega
  have hdegB (e : ℤ) : (-2 : ℤ) + e + 1 = e - 1 := by omega
  have hd (e : ℤ) (u v w : C.hom X Z e) :
      C.differential (u - v + w) = C.differential u - C.differential v + C.differential w := by
    exact ((differentialLinear C X Z e).map_add (u - v) w).trans
      (congrArg (· + C.differential w) ((differentialLinear C X Z e).map_sub u v))
  simp only [LinearMap.add_apply, LinearMap.sub_apply, hd, inDegree_add, inDegree_sub, ha, hb,
    inDegree_differential_project _ (hdegA _ _), inDegree_project _ (hdegA _ _),
    inDegree_differential_project _ (hdegB _), inDegree_project _ (hdegB _)]
  rw [leftAt_inDegree]
  change inDegree (M := C.hom) (C.compose x (inDegree (M := C.hom) (C.compose y z) d)) - _ = _
  rw [inDegree_compose_project_right x (C.compose y z) (by omega)]
  have hA := associator_closed_pair x y z hx hy
  have hB := leibniz_suspended t z
  rw [show koszul (R := R) (-2) = 1 by simp [koszul], one_smul] at hB
  let xy : C.hom X X (-1) := C.compose x y
  have hdiff : C.compose (C.differential t) z =
      C.compose xy z - C.compose (U.unit X) z := by
    have ht' : xy - U.unit X = C.differential t := ht
    rw [← ht']
    exact (composeRight C z).map_sub _ _
  rw [hdiff, inDegree_sub] at hB
  have hU := hH d z
  dsimp only at hU
  dsimp only [xy] at hB
  have algebra {E : Type u} [AddCommGroup E] (xyz xyz' az ad db bz uz zz dh hd : E)
      (ha : xyz - xyz' = az + ad) (hb : db + (xyz' - uz) + bz = 0)
      (hu : uz - zz = dh + hd) : xyz - zz = (az - db + dh) + (ad - bz + hd) := by
    apply sub_eq_zero.mp
    calc
      _ = (xyz - xyz' - (az + ad)) + (db + (xyz' - uz) + bz) + (uz - zz - (dh + hd)) := by abel
      _ = 0 := by simp only [ha, hb, hu, sub_self, zero_add]
  exact algebra (E := ∀ j, C.hom X Z j) _ _ _ _ _ _ _ _ _ _ hA hB hU

private theorem functorEval_agree {M : GradedHom R O} {f : O → O} {E : Type*}
    [AddCommMonoid E] {F G : Components M f f 0} {n : ℕ}
    (h : Agreement n F G) {X Y : O} (w : HomWord M X Y) (hw : w.length ≤ n)
    (K : HomWord M (f X) (f Y) → E) : functorEval F w K = functorEval G w K := by
  unfold functorEval
  rw [functorTerms_congr h _ w hw]

private theorem functorEval_update {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F G : Components C.hom f f 0) {n : ℕ}
    (hG : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length ≤ n → G v = 0)
    {E : Type*} [AddCommGroup E] [Module R E]
    {X Y : C.Obj} (w : HomWord C.hom X Y) (hw : w.length = n + 1)
    (K : HomWord C.hom (f X) (f Y) → E) (hK : WordLinear (M := C.hom) K) :
    functorEval (addComponents F G) w K - functorEval F w K = K (Word.single (G w)) := by
  have h : Agreement n (addComponents F G) F := fun v hv => add_eq_left.mpr (hG v hv)
  cases w with
  | nil => simp [Word.length] at hw
  | @cons X V Y d x w =>
    rw [functorEval_cons, functorEval_cons, ← cutSum_sub]
    trans cutSum w (fun p q => if q.length = 0 then
      functorEval (addComponents F G) q (fun v => K (.cons ((addComponents F G) (.cons x p)) v)) -
        functorEval F q (fun v => K (.cons (F (.cons x p)) v)) else 0)
    · apply cutSum_congr
      intro A p q hpq
      by_cases hq : q.length = 0
      · rw [if_pos hq]
      · have hl := split_lengths w A p q hpq
        simp only [Word.length] at hw
        have he : addComponents F G (.cons x p) = F (.cons x p) :=
          h (.cons x p) (by simp [Word.length]; omega)
        rw [if_neg hq, functorEval_agree h q (by omega), he, sub_self]
    · rw [cutSum_last, functorEval_nil, functorEval_nil]
      change hK.singleMap _ (F (.cons x w) + G (.cons x w)) - hK.singleMap _ (F (.cons x w)) =
        hK.singleMap _ (G (.cons x w))
      rw [map_add, add_sub_cancel_left]

private theorem markedEval_update_functor {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F G : Components C.hom f f 0) (T : Components C.hom id f (-1)) {n : ℕ}
    (hG : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length ≤ n → G v = 0)
    {E : Type*} [AddCommGroup E] [Module R E] {X Y : C.Obj} (w : HomWord C.hom X Y)
    (hw : w.length = n + 1)
    (K : HomWord C.hom X (f Y) → E) (hK : WordLinear (M := C.hom) K) :
    markedEval (addComponents F G) T w K - markedEval F T w K =
      K (.cons (T (Word.nil X)) (Word.single (G w))) := by
  have h : Agreement n (addComponents F G) F := fun v hv => add_eq_left.mpr (hG v hv)
  let J {A B : C.Obj} (p : HomWord C.hom X A) (q : HomWord C.hom A B)
      (s : HomWord C.hom B Y) : E :=
    koszul (R := R) (-1 * p.degree) •
      (functorEval (addComponents F G) s (fun v => K (p.append (.cons (T q) v))) -
        functorEval F s (fun v => K (p.append (.cons (T q) v))))
  unfold markedEval
  simp only [← cutSum_sub, ← smul_sub]
  change (cutSum w fun p r => cutSum r (fun q s => J p q s)) = _
  trans cutSum w (fun p r => if p.length = 0 then
    cutSum r (fun q s => if q.length = 0 then J p q s else 0) else 0)
  · apply cutSum_congr
    intro A p r hp
    have hpr := split_lengths w A p r hp
    by_cases h0 : p.length = 0
    · rw [if_pos h0]
      apply cutSum_congr
      intro B q s hq
      have hqs := split_lengths r B q s hq
      by_cases hq0 : q.length = 0
      · rw [if_pos hq0]
      · rw [if_neg hq0]
        simp [J, functorEval_agree h s (by omega)]
    · rw [if_neg h0]
      refine (cutSum_congr r _ (fun _ _ => 0) ?_).trans (cutSum_zero r)
      intro B q s hq
      have hqs := split_lengths r B q s hq
      simp [J, functorEval_agree h s (by omega)]
  · rw [cutSum_first, cutSum_first]
    simp only [J, Word.degree, mul_zero, koszul_zero, one_smul, Word.append]
    exact functorEval_update F G hG w hw _ (by
      intro A B d p q x y c
      exact hK (.cons (T (Word.nil X)) p) q x y c)

private theorem markedEval_update_transformation {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T V : Components C.hom id f (-1)) {n : ℕ}
    (hV : ∀ {A B : C.Obj} (v : HomWord C.hom A B), v.length ≤ n → V v = 0)
    {E : Type*} [AddCommGroup E] [Module R E] {X Y : C.Obj} (w : HomWord C.hom X Y)
    (hw : w.length = n + 1)
    (K : HomWord C.hom X (f Y) → E) (hK : WordLinear (M := C.hom) K) :
    markedEval F (addComponents T V) w K - markedEval F T w K = K (Word.single (V w)) := by
  let J {A B : C.Obj} (p : HomWord C.hom X A) (q : HomWord C.hom A B)
      (s : HomWord C.hom B Y) : E :=
    koszul (R := R) (-1 * p.degree) •
      (functorEval F s (fun v => K (p.append (.cons ((addComponents T V) q) v))) -
        functorEval F s (fun v => K (p.append (.cons (T q) v))))
  have hz {A B : C.Obj} (p : HomWord C.hom X A) (q : HomWord C.hom A B)
      (s : HomWord C.hom B Y) (hq : q.length ≤ n) : J p q s = 0 := by
    have he : (addComponents T V) q = T q := add_eq_left.mpr (hV q hq)
    simp [J, he]
  unfold markedEval
  simp only [← cutSum_sub, ← smul_sub]
  change (cutSum w fun p r => cutSum r (fun q s => J p q s)) = _
  trans cutSum w (fun p r => if p.length = 0 then
    cutSum r (fun q s => if s.length = 0 then J p q s else 0) else 0)
  · apply cutSum_congr
    intro A p r hp
    have hpr := split_lengths w A p r hp
    by_cases h0 : p.length = 0
    · rw [if_pos h0]
      apply cutSum_congr
      intro B q s hq
      have hqs := split_lengths r B q s hq
      by_cases hs : s.length = 0
      · rw [if_pos hs]
      · rw [if_neg hs, hz p q s (by omega)]
    · rw [if_neg h0]
      refine (cutSum_congr r _ (fun _ _ => 0) ?_).trans (cutSum_zero r)
      intro B q s hq
      have hqs := split_lengths r B q s hq
      exact hz p q s (by omega)
  · rw [cutSum_first, cutSum_last]
    simp only [J, Word.degree, mul_zero, koszul_zero, one_smul, Word.append, functorEval_nil]
    change hK.singleMap _ (T w + V w) - hK.singleMap _ (T w) = hK.singleMap _ (V w)
    rw [map_add, add_sub_cancel_left]

private def gradedAction {M : GradedHom R O} {X Y A B : O} {e : ℤ → ℤ}
    (k : ℤ) (L : ∀ d, M X Y d →ₗ[R] M A B (e d)) :
    (∀ j, M X Y j) →ₗ[R] (∀ j, M A B j) where
  toFun z j := projectDegree (e (j - k)) j (L (j - k) (z (j - k)))
  map_add' x y := by ext j; simp only [Pi.add_apply, map_add]
  map_smul' c z := by ext j; simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

private theorem gradedAction_apply {M : GradedHom R O} {X Y A B : O} {e : ℤ → ℤ}
    (k : ℤ) (L : ∀ d, M X Y d →ₗ[R] M A B (e d)) (z : ∀ j, M X Y j) (j : ℤ) :
    gradedAction k L z j = projectDegree (e (j - k)) j (L (j - k) (z (j - k))) := rfl

private theorem gradedAction_emb {M : GradedHom R O} {X Y A B : O} {e : ℤ → ℤ}
    (k : ℤ) (L : ∀ d, M X Y d →ₗ[R] M A B (e d)) {d : ℤ} (z : M X Y d)
    (he : e d = d + k) :
    gradedAction k L (inDegree (M := M) z) = inDegree (M := M) (L d z) := by
  funext j
  by_cases hj : j = d + k
  · have h : j - k = d := by omega
    rw [gradedAction_apply, h, inDegree_at]
    rfl
  · have h : d ≠ j - k := by omega
    rw [gradedAction_apply, show inDegree (M := M) z (j - k) = 0 from dif_neg h,
      map_zero, map_zero]
    symm
    exact dif_neg (show e d ≠ j by omega)

private theorem gradedAction_comp_at {M : GradedHom R O} {X Y A B P Q : O}
    {e e' : ℤ → ℤ} (k l : ℤ)
    (K : ∀ d, M X Y d →ₗ[R] M A B (e d)) (L : ∀ d, M A B d →ₗ[R] M P Q (e' d))
    (z : ∀ j, M X Y j) (j d : ℤ) (h : j - l - k = d) :
    gradedAction l L (gradedAction k K z) j =
      gradedAction l L (gradedAction k K (inDegree (M := M) (z d))) j := by
  have hh : inDegree (M := M) (z d) (j - l - k) = z (j - l - k) := by
    subst d
    exact inDegree_at _
  simp only [gradedAction_apply, hh]

private abbrev gradedDifferential (C : AInfinityCategory R) (X Y : C.Obj) :=
  gradedAction 1 (differentialLinear C X Y)

private abbrev gradedLeft (C : AInfinityCategory R) {X Y Z : C.Obj} (x : C.hom X Y (-1)) :=
  gradedAction 0 (fun d => leftAt C (Z := Z) x d)

private theorem gradedDifferential_emb {C : AInfinityCategory R} {X Y : C.Obj}
    {d : ℤ} (z : C.hom X Y d) :
    gradedDifferential C X Y (inDegree (M := C.hom) z) =
      inDegree (M := C.hom) (C.differential z) :=
  gradedAction_emb 1 (differentialLinear C X Y) z rfl

private theorem gradedLeft_emb {C : AInfinityCategory R} {X Y Z : C.Obj}
    (x : C.hom X Y (-1)) {d : ℤ} (z : C.hom Y Z d) :
    gradedLeft C x (inDegree (M := C.hom) z) =
      inDegree (M := C.hom) (leftAt C x d z) :=
  gradedAction_emb 0 (fun e => leftAt C x e) z (by omega)

private theorem gradedHomotopy_emb {C : AInfinityCategory R} {X Y : C.Obj}
    (H : ∀ d, C.hom X Y d →ₗ[R] C.hom X Y (d - 1))
    {d : ℤ} (z : C.hom X Y d) :
    gradedAction (-1) H (inDegree (M := C.hom) z) = inDegree (M := C.hom) (H d z) :=
  gradedAction_emb (-1) H z (by omega)

private theorem gradedLeft_chain {C : AInfinityCategory R} {X Y Z : C.Obj}
    (x : C.hom X Y (-1)) (hx : C.differential x = 0) (z : ∀ j, C.hom Y Z j) :
    gradedDifferential C X Z (gradedLeft C x z) = gradedLeft C x (gradedDifferential C Y Z z) := by
  funext j
  rw [gradedAction_comp_at 0 1 _ _ z j (j - 1) (by omega),
    gradedAction_comp_at 1 0 _ _ z j (j - 1) (by omega)]
  simp only [gradedLeft_emb, gradedDifferential_emb, leftAt_commutes x hx]

private theorem gradedLeft_homotopy {C : AInfinityCategory R} {X Y Z : C.Obj}
    (x : C.hom X Y (-1)) (y : C.hom Y X (-1))
    (H : ∀ d, C.hom X Z d →ₗ[R] C.hom X Z (d - 1))
    (hH : ∀ d (z : C.hom X Z d),
      inDegree (M := C.hom) (leftAt C x d (leftAt C y d z)) - inDegree (M := C.hom) z =
        inDegree (M := C.hom) (C.differential (H d z)) +
          inDegree (M := C.hom) (H (d + 1) (C.differential z)))
    (z : ∀ j, C.hom X Z j) :
    gradedLeft C x (gradedLeft C y z) - z =
      gradedDifferential C X Z (gradedAction (-1) H z) +
        gradedAction (-1) H (gradedDifferential C X Z z) := by
  funext j
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [gradedAction_comp_at 0 0 _ _ z j j (by omega),
    gradedAction_comp_at (-1) 1 _ _ z j j (by omega),
    gradedAction_comp_at 1 (-1) _ _ z j j (by omega)]
  simpa only [gradedLeft_emb, gradedDifferential_emb, gradedHomotopy_emb,
    Pi.add_apply, Pi.sub_apply, inDegree_at] using congrFun (hH j (z j)) j

private def embeddedDifferential {C : AInfinityCategory R} {A B X Y : C.Obj}
    (k : ℤ) (w : HomWord C.hom X Y) (P : HomWord C.hom X Y → ∀ j, C.hom A B j) :
    ∀ j, C.hom A B j :=
  gradedDifferential C A B (P w) - koszul (R := R) k • weightSum (barTerms C.b w) P

private theorem embeddedDifferential_eq {C : AInfinityCategory R} {f g : C.Obj → C.Obj}
    {k : ℤ} (P : Components C.hom f g k) {X Y : C.Obj} (w : HomWord C.hom X Y) :
    embeddedDifferential k w (fun v => inDegree (M := C.hom) (P v)) =
      inDegree (M := C.hom) (cochainDifferential P w) := by
  rw [embeddedDifferential, gradedDifferential_emb, cochainDifferential_emb, inDegree_differential]
  rfl

private def embeddedDifferential_addHom {C : AInfinityCategory R} {A B X Y : C.Obj}
    (k : ℤ) (w : HomWord C.hom X Y) :
    (HomWord C.hom X Y → ∀ j, C.hom A B j) →+ (∀ j, C.hom A B j) where
  toFun := embeddedDifferential k w
  map_zero' := by simp [embeddedDifferential, weightSum]
  map_add' P Q := by
    rw [show P + Q = (fun v => P v + Q v) from rfl]
    simp only [embeddedDifferential, Pi.add_apply, map_add, weightSum_add, smul_add]
    abel

private theorem embeddedDifferential_left {C : AInfinityCategory R} {X Y A B D : C.Obj}
    (x : C.hom A B (-1)) (hx : C.differential x = 0) (k : ℤ)
    (w : HomWord C.hom X Y) (P : HomWord C.hom X Y → ∀ j, C.hom B D j) :
    embeddedDifferential k w (fun v => gradedLeft C x (P v)) =
      gradedLeft C x (embeddedDifferential k w P) := by
  simp only [embeddedDifferential, gradedLeft_chain x hx, weightSum_map_linear, map_sub, map_smul]

private theorem embeddedDifferential_homotopy {C : AInfinityCategory R} {X Y A B D : C.Obj}
    (x : C.hom A B (-1)) (y : C.hom B A (-1))
    (H : ∀ d, C.hom A D d →ₗ[R] C.hom A D (d - 1))
    (hH : ∀ d (z : C.hom A D d),
      inDegree (M := C.hom) (leftAt C x d (leftAt C y d z)) - inDegree (M := C.hom) z =
        inDegree (M := C.hom) (C.differential (H d z)) +
          inDegree (M := C.hom) (H (d + 1) (C.differential z)))
    (k : ℤ) (w : HomWord C.hom X Y) (P : HomWord C.hom X Y → ∀ j, C.hom A D j) :
    gradedLeft C x (gradedLeft C y (P w)) - P w =
      embeddedDifferential (k - 1) w (fun v => gradedAction (-1) H (P v)) +
        gradedAction (-1) H (embeddedDifferential k w P) := by
  rw [gradedLeft_homotopy x y H hH]
  have hk := koszul_succ (R := R) (k - 1)
  rw [show k - 1 + 1 = k by omega] at hk
  have hk' : koszul (R := R) (k - 1) = -koszul (R := R) k := by rw [hk, neg_neg]
  simp only [embeddedDifferential, weightSum_map_linear, map_sub, map_smul, hk', neg_smul]
  abel

private theorem WordLinear.post {M : GradedHom R O} {E G : Type*}
    [AddCommMonoid E] [Module R E] [AddCommMonoid G] [Module R G]
    {X Y : O} {P : HomWord M X Y → E} (hP : WordLinear (M := M) P) (L : E →ₗ[R] G) :
    WordLinear (M := M) (fun w => L (P w)) := by
  intro A B d p q x y c
  dsimp only
  exact ⟨by rw [(hP p q x y c).1, map_add], by rw [(hP p q x y c).2, map_smul]⟩

private theorem WordLinear.add {M : GradedHom R O} {E : Type*}
    [AddCommGroup E] [Module R E] {X Y : O} {P Q : HomWord M X Y → E}
    (hP : WordLinear (M := M) P) (hQ : WordLinear (M := M) Q) :
    WordLinear (M := M) (fun w => P w + Q w) := by
  intro A B d p q x y c
  dsimp only
  exact ⟨by rw [(hP p q x y c).1, (hQ p q x y c).1]; ac_rfl,
    by rw [(hP p q x y c).2, (hQ p q x y c).2, smul_add]⟩

private theorem WordLinear.sub {M : GradedHom R O} {E : Type*}
    [AddCommGroup E] [Module R E] {X Y : O} {P Q : HomWord M X Y → E}
    (hP : WordLinear (M := M) P) (hQ : WordLinear (M := M) Q) :
    WordLinear (M := M) (fun w => P w - Q w) := by
  intro A B d p q x y c
  dsimp only
  exact ⟨by rw [(hP p q x y c).1, (hQ p q x y c).1]; abel,
    by rw [(hP p q x y c).2, (hQ p q x y c).2, smul_sub]⟩

private theorem functorDefect_wordLinear {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (hF : F.separatelyLinear) (X Y : C.Obj) :
    WordLinear (M := C.hom) (fun w : HomWord C.hom X Y => inDegree (M := C.hom) (functorDefect F w)) := by
  simp only [functorDefect_emb]
  exact WordLinear.sub
    (functorEval_wordLinear F hF (E := ∀ j, C.hom (f X) (f Y) j)
      (fun v => inDegree (M := C.hom) (C.b v)) (by exact C.multilinear))
    (barEval_wordLinear C.b C.multilinear
      (fun v : HomWord C.hom X Y => inDegree (M := C.hom) (F v)) (by exact hF))

private theorem transformationDefect_wordLinear {C : AInfinityCategory R} {f : C.Obj → C.Obj}
    (F : Components C.hom f f 0) (T : Components C.hom id f (-1))
    (hF : F.separatelyLinear) (hT : T.separatelyLinear) (X Y : C.Obj) :
    WordLinear (M := C.hom) (fun w : HomWord C.hom X Y =>
      inDegree (M := C.hom) (transformationDefect F T w)) := by
  simp only [transformationDefect_emb, transformationApply_marked]
  apply WordLinear.add (M := C.hom)
  · exact markedEval_wordLinear F T hF hT (E := ∀ j, C.hom X (f Y) j)
      (fun v => inDegree (M := C.hom) (C.b v)) (by exact C.multilinear)
  · exact barEval_wordLinear C.b C.multilinear
      (fun v : HomWord C.hom X Y => inDegree (M := C.hom) (T v)) (by exact hT)

private theorem gradedAction_off {M : GradedHom R O} {X Y A B : O} {e : ℤ → ℤ}
    (k : ℤ) (L : ∀ d, M X Y d →ₗ[R] M A B (e d)) {z : ∀ j, M X Y j} {d j : ℤ}
    (hz : ∀ i, i ≠ d → z i = 0) (hj : j ≠ d + k) :
    gradedAction k L z j = 0 := by
  rw [gradedAction_apply, hz _ (by omega), map_zero, map_zero]

private theorem inDegree_off {M : GradedHom R O} {X Y : O} {d : ℤ} (z : M X Y d)
    (j : ℤ) (h : j ≠ d) : inDegree (M := M) z j = 0 := dif_neg (Ne.symm h)

set_option maxHeartbeats 1500000 in
private theorem correction_equations {C : AInfinityCategory R} {X Y A B D : C.Obj}
    (x : C.hom A B (-1)) (y : C.hom B A (-1))
    (hx : C.differential x = 0) (hy : C.differential y = 0)
    (H : ∀ d, C.hom A D d →ₗ[R] C.hom A D (d - 1))
    (K : ∀ d, C.hom B D d →ₗ[R] C.hom B D (d - 1))
    (hH : ∀ d (z : C.hom A D d),
      inDegree (M := C.hom) (leftAt C x d (leftAt C y d z)) - inDegree (M := C.hom) z =
        inDegree (M := C.hom) (C.differential (H d z)) +
          inDegree (M := C.hom) (H (d + 1) (C.differential z)))
    (hK : ∀ d (z : C.hom B D d),
      inDegree (M := C.hom) (leftAt C y d (leftAt C x d z)) - inDegree (M := C.hom) z =
        inDegree (M := C.hom) (C.differential (K d z)) +
          inDegree (M := C.hom) (K (d + 1) (C.differential z)))
    (Q : HomWord C.hom X Y → ∀ j, C.hom B D j)
    (P : HomWord C.hom X Y → ∀ j, C.hom A D j)
    (w : HomWord C.hom X Y)
    (hQ : embeddedDifferential 1 w Q = 0)
    (hP : embeddedDifferential 0 w P = gradedLeft C x (Q w)) :
    let f₀ := fun v => gradedAction (-1) K (Q v) - gradedLeft C y (P v)
    let E := fun v => P v + gradedLeft C x (f₀ v)
    let G := fun v => f₀ v - gradedLeft C y (E v)
    let V := fun v => gradedAction (-1) H (E v)
    Q w + embeddedDifferential 0 w G = 0 ∧
      P w + gradedLeft C x (G w) + embeddedDifferential (-1) w V = 0 := by
  intro f₀ E G V
  let dA := embeddedDifferential_addHom (C := C) (A := B) (B := D) 0 w
  let dB := embeddedDifferential_addHom (C := C) (A := A) (B := D) 0 w
  have h₀ : embeddedDifferential 0 w f₀ = -Q w := by
    have h := embeddedDifferential_homotopy y x K hK 1 w Q
    rw [hQ, map_zero, add_zero] at h
    change dA ((fun v => gradedAction (-1) K (Q v)) - (fun v => gradedLeft C y (P v))) = _
    rw [map_sub]
    change embeddedDifferential 0 w (fun v => gradedAction (-1) K (Q v)) - embeddedDifferential 0 w (fun v => gradedLeft C y (P v)) = -Q w
    rw [embeddedDifferential_left y hy 0 w P, hP]
    have h' : gradedLeft C y (gradedLeft C x (Q w)) - Q w =
        embeddedDifferential 0 w (fun v => gradedAction (-1) K (Q v)) := h
    rw [← h']
    abel
  have hE : embeddedDifferential 0 w E = 0 := by
    change dB (P + (fun v => gradedLeft C x (f₀ v))) = 0
    rw [map_add]
    change embeddedDifferential 0 w P + embeddedDifferential 0 w (fun v => gradedLeft C x (f₀ v)) = 0
    rw [hP, embeddedDifferential_left x hx, h₀, map_neg, add_neg_cancel]
  have hG : embeddedDifferential 0 w G = -Q w := by
    change dA (f₀ - (fun v => gradedLeft C y (E v))) = _
    rw [map_sub]
    change embeddedDifferential 0 w f₀ - embeddedDifferential 0 w (fun v => gradedLeft C y (E v)) = -Q w
    rw [h₀, embeddedDifferential_left y hy, hE, map_zero, sub_zero]
  have hV := embeddedDifferential_homotopy x y H hH 0 w E
  rw [hE, map_zero, add_zero] at hV
  refine ⟨by rw [hG, add_neg_cancel], ?_⟩
  change P w + gradedLeft C x (f₀ w - gradedLeft C y (E w)) +
    embeddedDifferential (-1) w (fun v => gradedAction (-1) H (E v)) = 0
  have hV' : gradedLeft C x (gradedLeft C y (E w)) - E w =
      embeddedDifferential (-1) w (fun v => gradedAction (-1) H (E v)) := hV
  rw [map_sub, ← hV']
  change P w + (gradedLeft C x (f₀ w) - gradedLeft C x (gradedLeft C y (E w))) +
    (gradedLeft C x (gradedLeft C y (E w)) - (P w + gradedLeft C x (f₀ w))) = 0
  abel

set_option maxHeartbeats 2000000 in
private theorem arity_step {C : AInfinityCategory R} (U : Units C) {f : C.Obj → C.Obj}
    {η : ∀ X, C.hom X (f X) (-1)} (hη : ∀ X, IsCohomologyIso U (η X))
    (n : ℕ) (S : Stage f η n) : ∃ T : Stage f η (n + 1), S.agree T := by
  classical
  have hclosed (X : C.Obj) := (hη X).1
  choose inv hi hxy hyx using fun X => (hη X).2
  choose H hH using fun (X Y : C.Obj) =>
    leftAt_pair_homotopy U (Z := f Y) (η X) (inv X) (hclosed X) (hi X) (hxy X)
  choose K hK using fun (X Y : C.Obj) =>
    leftAt_pair_homotopy U (Z := f Y) (inv X) (η X) (hi X) (hclosed X) (hyx X)
  let Q {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom (f X) (f Y) j :=
    inDegree (M := C.hom) (functorDefect S.F w)
  let P {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom X (f Y) j :=
    inDegree (M := C.hom) (transformationDefect S.F S.T w)
  let f₀ {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom (f X) (f Y) j :=
    gradedAction (-1) (K X Y) (Q w) - gradedLeft C (inv X) (P w)
  let E {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom X (f Y) j :=
    P w + gradedLeft C (η X) (f₀ w)
  let Gbar {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom (f X) (f Y) j :=
    f₀ w - gradedLeft C (inv X) (E w)
  let Vbar {X Y : C.Obj} (w : HomWord C.hom X Y) : ∀ j, C.hom X (f Y) j :=
    gradedAction (-1) (H X Y) (E w)
  let G : Components C.hom f f 0 := fun w => Gbar w (w.degree + 0)
  let V : Components C.hom id f (-1) := fun w => Vbar w (w.degree + (-1))
  have hQoff {X Y} (w : HomWord C.hom X Y) : ∀ j, j ≠ w.degree + 1 → Q w j = 0 :=
    inDegree_off _
  have hPoff {X Y} (w : HomWord C.hom X Y) : ∀ j, j ≠ w.degree + 0 → P w j = 0 :=
    inDegree_off _
  have hfoff {X Y} (w : HomWord C.hom X Y) (j : ℤ) (hj : j ≠ w.degree + 0) : f₀ w j = 0 := by
    change (gradedAction (-1) (K X Y) (Q w)) j - (gradedLeft C (inv X) (P w)) j = 0
    rw [gradedAction_off _ _ (hQoff w) (by omega), gradedAction_off _ _ (hPoff w) (by omega), sub_zero]
  have hEoff {X Y} (w : HomWord C.hom X Y) (j : ℤ) (hj : j ≠ w.degree + 0) : E w j = 0 := by
    change P w j + (gradedLeft C (η X) (f₀ w)) j = 0
    rw [hPoff w j hj, gradedAction_off _ _ (hfoff w) (by omega), add_zero]
  have hGemb {X Y} (w : HomWord C.hom X Y) : inDegree (M := C.hom) (G w) = Gbar w := by
    refine emb_project_supported (M := C.hom) (Gbar w) (w.degree + 0) ?_
    intro j hj
    change f₀ w j - (gradedLeft C (inv X) (E w)) j = 0
    rw [hfoff w j (Ne.symm hj), gradedAction_off _ _ (hEoff w) (by omega), sub_zero]
  have hVemb {X Y} (w : HomWord C.hom X Y) : inDegree (M := C.hom) (V w) = Vbar w := by
    refine emb_project_supported (M := C.hom) (Vbar w) (w.degree + (-1)) ?_
    intro j hj
    exact gradedAction_off _ _ (hEoff w) (by omega)
  have hlQ (X Y : C.Obj) : WordLinear (M := C.hom) (Q (X := X) (Y := Y)) :=
    functorDefect_wordLinear S.F S.linearF X Y
  have hlP (X Y : C.Obj) : WordLinear (M := C.hom) (P (X := X) (Y := Y)) :=
    transformationDefect_wordLinear S.F S.T S.linearF S.linearT X Y
  have hlf (X Y : C.Obj) : WordLinear (M := C.hom) (f₀ (X := X) (Y := Y)) := by
    dsimp only [f₀]
    apply WordLinear.sub (M := C.hom)
    · apply WordLinear.post (M := C.hom)
      exact hlQ X Y
    · apply WordLinear.post (M := C.hom)
      exact hlP X Y
  have hlE (X Y : C.Obj) : WordLinear (M := C.hom) (E (X := X) (Y := Y)) := by
    dsimp only [E]
    apply WordLinear.add (M := C.hom)
    · exact hlP X Y
    · apply WordLinear.post (M := C.hom)
      exact hlf X Y
  have hlGb (X Y : C.Obj) : WordLinear (M := C.hom) (Gbar (X := X) (Y := Y)) := by
    dsimp only [Gbar]
    apply WordLinear.sub (M := C.hom)
    · exact hlf X Y
    · apply WordLinear.post (M := C.hom)
      exact hlE X Y
  have hlVb (X Y : C.Obj) : WordLinear (M := C.hom) (Vbar (X := X) (Y := Y)) := by
    dsimp only [Vbar]
    apply WordLinear.post (M := C.hom)
    exact hlE X Y
  have hlG : G.separatelyLinear := by
    intro A X Y B d p q x y c
    simpa only [hGemb] using hlGb A B p q x y c
  have hlV : V.separatelyLinear := by
    intro A X Y B d p q x y c
    simpa only [hVemb] using hlVb A B p q x y c
  have hQzero {X Y} (w : HomWord C.hom X Y) (hw : w.length ≤ n) : functorDefect S.F w = 0 := by
    apply inDegree_injective
    change Q w = inDegree (M := C.hom) (0 : C.hom (f X) (f Y) (w.degree + 1))
    simp [Q, functorDefect_emb, S.functorEq w hw, inDegree_zero]
  have hPzero {X Y} (w : HomWord C.hom X Y) (hw : w.length ≤ n) : transformationDefect S.F S.T w = 0 := by
    apply inDegree_injective
    change P w = inDegree (M := C.hom) (0 : C.hom X (f Y) (w.degree + 0))
    simp [P, transformationDefect_emb, S.transformationEq w hw, inDegree_zero]
  have hGzero {X Y} (w : HomWord C.hom X Y) (hw : w.length ≤ n) : G w = 0 := by
    simp [G, Gbar, E, f₀, P, Q, hPzero w hw, hQzero w hw, inDegree_zero]
  have hVzero {X Y} (w : HomWord C.hom X Y) (hw : w.length ≤ n) : V w = 0 := by
    simp [V, Vbar, E, f₀, P, Q, hPzero w hw, hQzero w hw, inDegree_zero]
  have hc {X Y} (w : HomWord C.hom X Y) (hw : w.length = n + 1) :
      Q w + inDegree (M := C.hom) (cochainDifferential G w) = 0 ∧
      P w + gradedLeft C (η X) (Gbar w) + inDegree (M := C.hom) (X := X) (Y := f Y) (cochainDifferential V w) = 0 := by
    have hq : embeddedDifferential 1 w (fun v => Q v) = 0 := by
      rw [show embeddedDifferential 1 w (fun v => Q v) =
          inDegree (M := C.hom) (cochainDifferential (functorDefect S.F) w) from
        embeddedDifferential_eq _ w, functorDefect_closed S.F S.linearF w (fun v hv => hQzero v (by omega)),
        inDegree_zero]
    have hp : embeddedDifferential 0 w (fun v => P v) = gradedLeft C (η X) (Q w) := by
      have hdef := transformationDefect_differential S.F S.T S.linearT w (by omega)
        (fun v hv => hQzero v (by omega)) (fun v hv => hPzero v (by omega))
      rw [S.Tnil] at hdef
      calc
        _ = inDegree (M := C.hom) (X := X) (Y := f Y)
            (cochainDifferential (transformationDefect S.F S.T) w) := embeddedDifferential_eq _ w
        _ = inDegree (M := C.hom) (C.compose (η X) (functorDefect S.F w)) := hdef
        _ = _ := by
          change _ = gradedLeft C (η X) (inDegree (M := C.hom) (functorDefect S.F w))
          rw [gradedLeft_emb, leftAt_inDegree]
    have he := correction_equations (η X) (inv X) (hclosed X) (hi X)
      (H X Y) (K X Y) (hH X Y) (hK X Y) (fun v => Q v) (fun v => P v) w hq hp
    change Q w + embeddedDifferential 0 w (fun v => Gbar v) = 0 ∧
      P w + gradedLeft C (η X) (Gbar w) + embeddedDifferential (-1) w (fun v => Vbar v) = 0 at he
    simpa only [← hGemb, ← hVemb, embeddedDifferential_eq] using he
  apply stage_of_arity_updates S G V hlG hlV hGzero hVzero
  · intro X Y w hw
    have h := (hc w hw).1
    simp only [Q, functorDefect_emb, cochainDifferential_emb, koszul_zero, one_smul] at h
    rw [← sub_eq_zero]
    linear_combination (norm := abel) h
  · intro X Y w hw
    let test (v : HomWord C.hom X (f Y)) : ∀ j, C.hom X (f Y) j :=
      inDegree (M := C.hom) (C.b v)
    have htest : WordLinear (M := C.hom) test := by exact C.multilinear
    have h1 := markedEval_update_functor S.F G S.T hGzero w hw test htest
    have h2 := markedEval_update_transformation (addComponents S.F G) S.T V hVzero w hw test htest
    have h := (hc w hw).2
    rw [← hGemb, gradedLeft_emb, leftAt_inDegree] at h
    simp only [P, transformationDefect_emb, cochainDifferential_emb, transformationApply_marked,
      show koszul (R := R) (-1) = -1 by simp [koszul], neg_one_smul, sub_neg_eq_add] at h
    rw [transformationApply_marked]
    change @Add.add (∀ j, C.hom X (f Y) j) _
      (@Add.add (∀ j, C.hom X (f Y) j) _
        (markedEval (addComponents S.F G) (addComponents S.T V) w test) (barApply C.b S.T w))
      (barApply C.b V w) = 0
    have h1' : _ = _ := h1
    change _ - _ = inDegree (M := C.hom) (C.b (.cons (S.T (Word.nil X)) (Word.single (G w)))) at h1'
    rw [S.Tnil] at h1'
    have h1'' := h1'.trans (inDegree_compose (η X) (G w)).symm
    change _ - _ = inDegree (M := C.hom) (C.b (Word.single (V w))) at h2
    have algebra {D : Type u} [AddCommGroup D] (new mid old bT bV left unary : D)
        (hc : old + bT + left + (unary + bV) = 0)
        (hf : mid - old = left) (ht : new - mid = unary) : new + bT + bV = 0 := by
      calc
        _ = (old + bT + left + (unary + bV)) + (mid - old - left) + (new - mid - unary) := by abel
        _ = 0 := by simp only [hc, hf, ht, sub_self, zero_add]
    exact algebra (D := ∀ j, C.hom X (f Y) j) _ _ _ _ _ _ _ h h1'' h2

end OMA.S_mo_267228

open OMA.S_mo_267228 in
theorem OMA.solution : type_of% @OMA.S_mo_267228.main := by
  intro R _ C U a b m hm
  obtain ⟨f, η, hη, hab, hm'⟩ := choose_object_map U a b m hm
  obtain ⟨F, hF, N, hN⟩ :=
    from_stage_step (fun X => (hη X).1) (arity_step U hη)
  subst f
  have hN' (X : C.Obj) : N.map (Word.nil X) = η X := hN X
  refine ⟨F, N, preserves_of_iso_components U F N (fun X => (hN' X).symm ▸ hη X), hab, ?_⟩
  rw [hN' a]
  exact hm'
