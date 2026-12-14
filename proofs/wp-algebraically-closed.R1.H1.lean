import OMAReductions.R_wp_algebraically_closed_R1

-- Credit: @longvvy
/-!
# Symmetric minimal fields

Following Krupiński, Tanović and Wagner, *Around Podewski's conjecture*,
Theorem 1 (arXiv:1201.5709), compare a generic element of a finite extension
with the coefficients of its minimal polynomial. We work entirely with
iterated cofinite quantifiers in the given field. The dimension argument
below uses finite fibres and coordinate deletion.
-/

namespace SymmetricField

open FirstOrder FirstOrder.Language Filter Function
open OMA.S_wp_algebraically_closed OMA.R_wp_algebraically_closed_R1

variable {K : Type} [Field K] [Ring.CompatibleRing K] {ι : Type}

abbrev V (K : Type) (n : ℕ) := Fin n → K
abbrev D (P : (ι → K) → Prop) := (Set.univ : Set K).Definable ring {v | P v}
abbrev F (f : (ι → K) → K) := (Set.univ : Set K).DefinableFun ring f
abbrev M {α : Type} (x : (ι → K) → α → K) := ∀ i, F (fun v => x v i)

def SymmQ (K : Type) [Field K] [Ring.CompatibleRing K] :=
  ∀ r : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} →
    ((∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔
    (∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y))

lemma konst (a : K) : F (fun _ : ι → K => a) :=
  definableFun_const ring ι (Set.mem_univ a)

lemma binary {f g : (ι → K) → K} (hf : F f) (hg : F g) :
    M (fun v => ![f v, g v]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma plus {f g : (ι → K) → K} (hf : F f) (hg : F g) :
    F (fun v => f v + g v) := by
  have h : F (fun v : Fin 2 → K => v 0 + v 1) := by
    convert ((Term.var 0 + Term.var 1 : ring.Term (Fin 2)).definableFun_realize (M := K)).of_empty using 1
    funext v
    simp only [Ring.realize_add, Term.realize_var]
  exact h.comp (g := fun v => ![f v, g v]) (binary hf hg)

lemma times {f g : (ι → K) → K} (hf : F f) (hg : F g) :
    F (fun v => f v * g v) := by
  have h : F (fun v : Fin 2 → K => v 0 * v 1) := by
    convert ((Term.var 0 * Term.var 1 : ring.Term (Fin 2)).definableFun_realize (M := K)).of_empty using 1
    funext v
    simp only [Ring.realize_mul, Term.realize_var]
  exact h.comp (g := fun v => ![f v, g v]) (binary hf hg)

variable [Finite ι]

lemma liftM {α : Type} {x : (ι → K) → α → K} (hx : M x) (β : Type) :
    M (fun v : ι ⊕ β → K => x (v ∘ Sum.inl)) := by
  intro i
  exact (hx i).comp (g := fun v => v ∘ Sum.inl) (fun j => def_proj (Sum.inl (β := β) j))

lemma liftF {x : (ι → K) → K} (hx : F x) (β : Type) :
    F (fun v : ι ⊕ β → K => x (v ∘ Sum.inl)) := by
  exact hx.comp (g := fun v => v ∘ Sum.inl) (fun j => def_proj (Sum.inl (β := β) j))

lemma exD {β : Type} [Finite β] {P : (ι → K) → (β → K) → Prop}
    (h : D (fun v : ι ⊕ β → K => P (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    D (fun v => ∃ t, P v t) := by
  convert h.exists_of_finite using 1
  ext v
  simp

lemma oneD {P : (ι → K) → K → Prop}
    (h : D (fun v : ι ⊕ Unit → K => P (v ∘ Sum.inl) (v (.inr ())))) :
    D (fun v => ∃ t, P v t) := def_ex_scalar h

variable [Infinite K] {n m : ℕ}

lemma cofD (hm : IsMinimalField K) {P : (ι → K) → K → Prop}
    (h : ∀ {τ : Type} [Finite τ] (a : (τ → K) → ι → K) (b : (τ → K) → K),
      M a → F b → D (fun v => P (a v) (b v))) :
    D (fun v => ∀ᶠ t in cofinite, P v t) := by
  have eq : (fun v => ∀ᶠ t in cofinite, P v t) =
      (fun v => ∃ a : K, ∀ t : K, P v t ∨ P v (t-a)) := by
    funext v
    apply propext
    have hs : (Set.univ : Set K).Definable₁ ring {t | P v t} :=
      h (fun _ => v) (fun u : Fin 1 → K => u 0) (fun i => konst _) (def_proj 0)
    exact eventually_cofinite.trans (cofinite_iff_two_translates hm hs)
  rw [eq]
  apply oneD
  apply def_all_scalar (P := fun (v : ι ⊕ Unit → K) t =>
    P (v ∘ Sum.inl) t ∨ P (v ∘ Sum.inl) (t - v (.inr ())))
  let a (v : (ι ⊕ Unit) ⊕ Unit → K) (i : ι) := v (.inl (.inl i))
  have ha : M a := fun i => def_proj (Sum.inl (β := Unit) (Sum.inl (β := Unit) i))
  exact (h a _ ha (def_proj (Sum.inr (α := (ι ⊕ Unit)) ()))).union
    (h a _ ha (def_coord_sub (Sum.inr (α := (ι ⊕ Unit)) ()) (Sum.inl (Sum.inr ()))))

lemma updM {x : (ι → K) → V K n} {b : (ι → K) → K}
    (hx : M x) (i : Fin n) (hb : F b) :
    M (fun v => update (x v) i (b v)) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [update_self] using hb
  · simpa only [update_of_ne h] using hx j

lemma consM {x : (ι → K) → V K n} {b : (ι → K) → K}
    (hb : F b) (hx : M x) : M (fun v => (Fin.cons (b v) (x v) : V K (n+1))) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hb
  | succ j => simpa only [Fin.cons_succ] using hx j

lemma insM {x : (ι → K) → V K n} {b : (ι → K) → K}
    (i : Fin (n+1)) (hb : F b) (hx : M x) :
    M (fun v => (i.insertNth (b v) (x v) : V K (n+1))) := by
  intro j
  cases j using Fin.succAboveCases i with
  | p j => simpa only [Fin.insertNth_apply_succAbove] using hx j
  | x => simpa only [Fin.insertNth_apply_same] using hb

/-- Quantify over the listed coordinates, leaving the others fixed. -/
def gen : List (Fin n) → (V K n → Prop) → V K n → Prop
  | [], P, y => P y
  | i :: l, P, y => ∀ᶠ t in cofinite, gen l P (update y i t)

def Big (P : V K n → Prop) := gen (List.finRange n) P 0

lemma gen_cons (P : V K (n+1) → Prop) (l : List (Fin n)) (t : K) (v : V K n) :
    gen (l.map Fin.succ) P (Fin.cons t v) =
    gen l (fun x => P (Fin.cons t x)) v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, gen]
    apply congrArg (fun p : K → Prop => ∀ᶠ a in cofinite, p a)
    funext a
    have eq : update (Fin.cons t v : V K (n+1)) i.succ a =
        Fin.cons t (update v i a) := by
      funext j
      cases j using Fin.cases with
      | zero => rw [update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      | succ j => by_cases h : j = i <;> simp [h]
    rw [eq, ih]

lemma gen_full (P : V K (n+1) → Prop) (v : V K (n+1)) :
    gen (List.finRange (n+1)) P v =
      (∀ᶠ t in cofinite, gen (List.finRange n) (fun x => P (Fin.cons t x)) (Fin.tail v)) := by
  rw [List.finRange_succ, gen]
  apply congrArg (fun p : K → Prop => ∀ᶠ a in cofinite, p a)
  funext a
  have eq : update v 0 a = Fin.cons a (Fin.tail v) := by
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]
  rw [eq, gen_cons]

lemma big_succ (P : V K (n+1) → Prop) :
    Big P ↔ ∀ᶠ t in cofinite, Big (fun x : V K n => P (Fin.cons t x)) :=
  iff_of_eq (gen_full P 0)

lemma gen_any (P : V K n → Prop) (y : V K n) (h : Big P) :
    gen (List.finRange n) P y := by
  induction n with
  | zero => rwa [Subsingleton.elim y 0]
  | succ n ih =>
    rw [gen_full]
    exact (big_succ P |>.mp h).mono fun t ht => ih _ _ ht

lemma big_all {P : V K n → Prop} (h : ∀ x, P x) : Big P := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact (big_succ _).2 (Eventually.of_forall fun _ => ih fun _ => h _)

lemma big_mp {P Q : V K n → Prop} (h : Big P) (g : Big (fun x => P x → Q x)) :
    Big Q := by
  induction n with
  | zero => exact (show P 0 → Q 0 from g) h
  | succ n ih =>
    apply (big_succ _).2
    filter_upwards [(big_succ _).1 h, (big_succ _).1 g] with a ha ga
    exact ih ha ga

lemma big_ex {P : V K n → Prop} (h : Big P) : ∃ x, P x := by
  induction n with
  | zero => exact ⟨0, h⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ((big_succ _).1 h).exists
    obtain ⟨x,hx⟩ := ih ht
    exact ⟨Fin.cons t x, hx⟩

lemma genD (hm : IsMinimalField K) (l : List (Fin n))
    {P : V K n → Prop} (h : D P) : D (gen l P) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    simp only [gen]
    apply cofD hm
    intro τ _ a b ha hb
    exact ih.preimage_map (F := fun v => update (a v) i (b v)) (updM ha i hb)

lemma bigD (hm : IsMinimalField K) {P : (ι → K) → V K n → Prop}
    (h : ∀ {τ : Type} [Finite τ] (a : (τ → K) → ι → K) (b : (τ → K) → V K n),
      M a → M b → D (fun v => P (a v) (b v))) :
    D (fun v => Big (P v)) := by
  induction n generalizing ι with
  | zero => exact h id (fun _ => 0) (fun i => def_proj i) (fun _ => konst _)
  | succ n ih =>
    simp_rw [big_succ]
    apply cofD hm
    intro τ _ a b ha hb
    apply ih
    intro σ _ f g hf hg
    exact h (fun v => a (f v)) (fun v => Fin.cons (b (f v)) (g v))
      (fun i => (ha i).comp (g := f) hf) (consM (hb.comp (g := f) hf) hg)

lemma commute (hm : IsMinimalField K) (hs : SymmQ K)
    {P : K → V K n → Prop}
    (h : ∀ {τ : Type} [Finite τ] (a : (τ → K) → K) (b : (τ → K) → V K n),
      F a → M b → D (fun v => P (a v) (b v)))
    (hp : Big (fun x => ∀ᶠ t in cofinite, P t x)) :
    ∀ᶠ t in cofinite, Big (P t) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    let r (t s : K) := Big (fun y : V K n => P t (Fin.cons s y))
    have hd : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} := by
      change D (fun v : Fin 2 → K => r (v 0) (v 1))
      apply bigD hm
      intro τ _ a b ha hb
      exact h (fun v => a v 0) (fun v => Fin.cons (a v 1) (b v)) (ha 0) (consM (ha 1) hb)
    simp_rw [big_succ]
    apply (hs r hd).2
    filter_upwards [(big_succ _).1 hp] with s hss
    exact ih (P := fun t y => P t (Fin.cons s y))
      (fun a b ha hb => h a (fun v => Fin.cons s (b v)) ha (consM (konst _) hb)) hss

def DR (R : V K n → V K m → Prop) :=
  ∀ {τ : Type} [Finite τ] (x : (τ → K) → V K n) (y : (τ → K) → V K m),
    M x → M y → D (fun v => R (x v) (y v))

def Avoid (K : Type) [Field K] [Ring.CompatibleRing K] (n : ℕ) :=
  ∀ R : V K (n+1) → V K n → Prop, DR R → (∀ y, {x | R x y}.Finite) →
    Big (fun x => ∀ y, ¬ R x y)

/-- If forgetting one parameter leaves only finitely many choices, the
resulting exceptional set cannot reach a generic tuple. -/
lemma peel (hm : IsMinimalField K) (av : Avoid K n) {R : V K (n+1) → V K (n+1) → Prop}
    (hr : DR R) (hf : ∀ y, {x | R x y}.Finite)
    (i : Fin (n+1)) {P : V K (n+1) → Prop} (hd : D P) :
    Big (fun x => ∀ y, R x y → (∀ᶠ t in cofinite, P (update y i t)) → P y) := by
  let B (y : V K (n+1)) := (∀ᶠ t in cofinite, P (update y i t)) ∧ ¬ P y
  let S (x : V K (n+1)) (z : V K n) :=
    ∃ t : K, B (i.insertNth t z) ∧ R x (i.insertNth t z)
  have bd (hm : IsMinimalField K) : D B := by
    have h : D (fun y => ∀ᶠ t in cofinite, P (update y i t)) := by
      apply cofD hm
      intro τ _ a b ha hb
      exact hd.preimage_map (F := fun v => update (a v) i (b v)) (updM ha i hb)
    exact h.inter hd.compl
  have sd : DR S := by
    intro τ _ x z hx hz
    apply oneD
    let y (v : τ ⊕ Unit → K) : V K (n+1) := i.insertNth (v (.inr ())) (z (v ∘ Sum.inl))
    have hy : M y := insM i (def_proj (Sum.inr (α := τ) ())) (liftM hz Unit)
    exact ((bd hm).preimage_map (F := y) hy).inter
      (hr (fun v => x (v ∘ Sum.inl)) y (liftM hx Unit) hy)
  have sf (z : V K n) : {x | S x z}.Finite := by
    have e (s t : K) : update (i.insertNth s z : V K (n+1)) i t = i.insertNth t z := by
      rw [← Fin.insertNth_removeNth, Fin.removeNth_insertNth]
    by_cases h : ∀ᶠ t in cofinite, P (i.insertNth t z)
    · apply ((eventually_cofinite.mp h).biUnion
        (fun t _ => hf (i.insertNth t z))).subset
      rintro x ⟨t, ht, hx⟩
      exact Set.mem_iUnion₂.mpr ⟨t, ht.2, hx⟩
    · apply Set.finite_empty.subset
      rintro x ⟨t, ht, _⟩
      exact (h (by simpa only [e] using ht.1)).elim
  apply big_mp (av S sd sf)
  apply big_all
  intro x hx y hxy hgood
  by_contra hbad
  apply hx (i.removeNth y)
  refine ⟨y i, ?_⟩
  rw [Fin.insertNth_removeNth, update_eq_self]
  exact ⟨⟨hgood, hbad⟩, hxy⟩

lemma transfer (hm : IsMinimalField K) (av : Avoid K n)
    {R : V K (n+1) → V K (n+1) → Prop} (hr : DR R)
    (hf : ∀ y, {x | R x y}.Finite) {P : V K (n+1) → Prop}
    (hd : D P) (hp : Big P) : Big (fun x => ∀ y, R x y → P y) := by
  suffices aux : ∀ l : List (Fin (n+1)), Big (fun x => ∀ y, R x y → gen l P y) →
      Big (fun x => ∀ y, R x y → P y) from
    aux (List.finRange (n+1)) (big_all fun _ y _ => gen_any P y hp)
  intro l
  induction l with
  | nil => exact fun h => h
  | cons i l ih =>
    intro h
    apply ih
    apply big_mp h
    apply big_mp (peel hm av hr hf i (genD hm l hd))
    exact big_all fun _ step prev y hy => step y hy (prev y hy)

/-- No definable family of finite sets indexed by n scalars covers a
generic (n+1)-tuple. Symmetry commutes the extra scalar past the parameters. -/
lemma avoid (hm : IsMinimalField K) (hs : SymmQ K) (n : ℕ) : Avoid K n := by
  induction n with
  | zero =>
    intro R _ hf
    apply (big_succ _).2
    filter_upwards [((hf 0).image (fun x => x 0)).eventually_cofinite_notMem] with a ha
    apply big_all
    intro x y h
    rw [Subsingleton.elim y 0] at h
    exact ha ⟨Fin.cons a x, h, Fin.cons_zero _ _⟩
  | succ n ih =>
    intro R hr hf
    let P (t : K) (y : V K (n+1)) := ¬ ∃ x : V K (n+1), R (Fin.cons t x) y
    have pd : ∀ {τ : Type} [Finite τ] (a : (τ → K) → K) (b : (τ → K) → V K (n+1)),
        F a → M b → D (fun v => P (a v) (b v)) := by
      intro τ _ a b ha hb
      have h : D (fun v => ∃ x : V K (n+1), R (Fin.cons (a v) x) (b v)) := by
        apply exD
        exact hr (fun v => Fin.cons (a (v ∘ Sum.inl)) (v ∘ Sum.inr))
          (fun v => b (v ∘ Sum.inl))
          (consM (liftF ha _) (fun i => def_proj (Sum.inr (α := τ) i))) (liftM hb _)
      exact h.compl
    have hp : Big (fun y => ∀ᶠ t in cofinite, P t y) := by
      apply big_all
      intro y
      filter_upwards [((hf y).image (fun x => x 0)).eventually_cofinite_notMem] with a ha
      rintro ⟨x,hx⟩
      exact ha ⟨Fin.cons a x, hx, Fin.cons_zero _ _⟩
    apply (big_succ _).2
    filter_upwards [commute hm hs pd hp] with a ha
    let T (x y : V K (n+1)) := R (Fin.cons a x) y
    have td : DR T := fun x y hx hy =>
      hr (fun v => Fin.cons a (x v)) y (consM (konst _) hx) hy
    have tf (y : V K (n+1)) : {x | T x y}.Finite := by
      apply ((hf y).image (fun x => Fin.tail x)).subset
      intro x hx
      exact ⟨Fin.cons a x, hx, by funext i; simp [Fin.tail]⟩
    have pa : D (P a) := pd (fun _ => a) id (konst _) (fun i => def_proj i)
    apply big_mp (transfer hm ih td tf pa ha)
    exact big_all fun x hx y h => hx y h ⟨x,h⟩

open Polynomial

noncomputable def poly (y : V K m) : K[X] :=
  X ^ m + ∑ i : Fin m, C (y i) * X ^ i.val

lemma poly_info (y : V K m) : (poly y).Monic ∧ (poly y).natDegree = m := by
  have h : (∑ i : Fin m, C (y i) * X ^ i.val).degree < (m : WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_sum_le _ _)
    apply (Finset.sup_lt_iff (by simp)).2
    intro i _
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.isLt)
  refine ⟨monic_X_pow_add h, natDegree_eq_of_degree_eq_some ?_⟩
  unfold poly
  rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

lemma pack {p : K[X]} (hp : p.Monic) (hd : p.natDegree = m) :
    ∃ y : V K m, poly y = p := by
  subst m
  refine ⟨fun i => p.coeff i.val, ?_⟩
  unfold poly
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i)]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow, Finset.sum_range_succ, hp.coeff_natDegree]
  simp [add_comm]

lemma Dall {α : Type} [Fintype α] {P : α → (ι → K) → Prop}
    (h : ∀ i, D (P i)) : D (fun v => ∀ i, P i v) := by
  classical
  suffices aux : ∀ s : Finset α, D (fun v => ∀ i ∈ s, P i v) by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun v : ι → K => ∀ i ∈ (∅ : Finset α), P i v) = (fun _ => True) from by
      funext v
      simp]
    exact Set.definable_univ (M := K) (A := Set.univ) (L := ring) (α := ι)
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert]
    exact (h a).inter ih

section Extension

variable {E : Type} [Field E] [Algebra K E] (b : Module.Basis (Fin n) K E)

def Coord (f : (ι → K) → E) := M (fun v => b.equivFun (f v))

lemma fixed (a : E) : Coord b (fun _ : ι → K => a) :=
  fun _ => konst _

lemma cadd {f g : (ι → K) → E} (hf : Coord b f) (hg : Coord b g) :
    Coord b (fun v => f v + g v) := by
  intro i
  simp only [map_add, Pi.add_apply]
  exact plus (hf i) (hg i)

lemma cscale {f : (ι → K) → K} {g : (ι → K) → E} (hf : F f) (hg : Coord b g) :
    Coord b (fun v => f v • g v) := by
  intro i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  exact times hf (hg i)

lemma csum {α : Type} (s : Finset α) {f : (ι → K) → α → E}
    (hf : ∀ i, Coord b (fun v => f v i)) : Coord b (fun v => ∑ i ∈ s, f v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (fixed (ι := ι) b 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cadd b (hf a) ih

lemma cmul {f g : (ι → K) → E} (hf : Coord b f) (hg : Coord b g) :
    Coord b (fun v => f v * g v) := by
  have expand (a c : E) : a * c =
      ∑ i, b.equivFun a i • ∑ j, b.equivFun c j • (b i * b j) := by
    have eq (x : E) : ∑ i, b.equivFun x i • b i = x := by
      rw [← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [← eq a, ← eq c]
    simp only [Finset.sum_mul, smul_mul_assoc]
    simp only [Finset.mul_sum, mul_smul_comm]
  simp_rw [expand (f _) (g _)]
  exact csum b _ fun i => cscale b (hf i) (csum b _ fun j =>
    cscale b (hg j) (fixed b (b i * b j)))

lemma cpow {f : (ι → K) → E} (hf : Coord b f) (k : ℕ) :
    Coord b (fun v => f v ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (fixed (ι := ι) b 1)
  | succ k ih => simp only [pow_succ]; exact cmul b ih hf

lemma ceval {x : (ι → K) → E} {y : (ι → K) → V K m} (hx : Coord b x) (hy : M y) :
    D (fun v => aeval (x v) (poly (y v)) = 0) := by
  have he : Coord b (fun v => aeval (x v) (poly (y v))) := by
    simp only [poly, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    exact cadd b (cpow b hx _) (csum b _ fun i => cscale b (hy i) (cpow b hx _))
  have h (z : E) : z = 0 ↔ ∀ i, b.equivFun z i = 0 := by
    rw [← b.equivFun.injective.eq_iff, map_zero, funext_iff]
    rfl
  simp_rw [h (aeval _ _)]
  exact Dall fun i => (he i).ofPred_eq (konst 0)

def Roots (x : V K n) (y : V K m) := aeval (b.equivFun.symm x) (poly y) = 0

lemma rootsD : DR (Roots (m := m) b) := by
  intro τ _ x y hx hy
  refine ceval b (x := fun v => b.equivFun.symm (x v)) ?_ hy
  intro i
  simpa only [LinearEquiv.apply_symm_apply] using hx i

lemma rootsFinite (y : V K m) : {x | Roots b x y}.Finite := by
  have h := finite_setOf_isRoot (((poly_info y).1.map (algebraMap K E)).ne_zero)
  apply (h.preimage b.equivFun.symm.injective.injOn).subset
  intro x hx
  change eval _ ((poly y).map (algebraMap K E)) = 0
  rw [eval_map_algebraMap]
  exact hx

lemma padded [Module.Finite K E] (z : E) (hd : (minpoly K z).natDegree ≤ m) :
    ∃ y : V K m, aeval z (poly y) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) z)
  let k := m - (minpoly K z).natDegree
  have h := hm.mul (monic_X_pow k)
  have e : (minpoly K z * X ^ k).natDegree = m := by
    rw [natDegree_mul hm.ne_zero (monic_X_pow k).ne_zero, natDegree_X_pow]
    exact Nat.add_sub_of_le hd
  obtain ⟨y, hy⟩ := pack h e
  exact ⟨y, by rw [hy, map_mul, minpoly.aeval, zero_mul]⟩

end Extension

def Solvable (y : V K n) := ∃ a : K, eval a (poly y) = 0

lemma solvableD {y : (ι → K) → V K n} (hy : M y) :
    D (fun v => Solvable (y v)) := by
  apply oneD
  let b := Module.finBasis K K
  let f (v : ι ⊕ Unit → K) := v (.inr ())
  have hf : Coord b f := by
    have h := cscale b (def_proj (K := K) (Sum.inr (α := ι) ())) (fixed b 1)
    simpa only [smul_eq_mul, mul_one] using h
  exact ceval b hf (y := fun v => y (v ∘ Sum.inl)) (liftM hy Unit)

/-- Holding all other coefficients fixed, varying the root realizes
infinitely many constant terms, hence cofinitely many by minimality. -/
lemma solvableBig (hm : IsMinimalField K) (hs : SymmQ K) (n : ℕ) :
    Big (Solvable (K := K) (n := n+1)) := by
  apply (big_succ _).2
  apply commute hm hs (P := fun a y => Solvable (Fin.cons a y))
  · intro τ _ a b ha hb
    exact solvableD (y := fun v => Fin.cons (a v) (b v)) (consM ha hb)
  apply big_all
  intro y
  let p (a : K) := poly (Fin.cons a y : V K (n+1))
  have hd : (Set.univ : Set K).Definable₁ ring {a | Solvable (Fin.cons a y)} :=
    solvableD (y := fun v : Fin 1 → K => Fin.cons (v 0) y)
      (consM (def_proj 0) (fun _ => konst _))
  apply eventually_cofinite.mpr
  apply (hm _ hd).resolve_left
  intro he
  have hf (a : K) : {z | (p a).IsRoot z}.Finite :=
    finite_setOf_isRoot (poly_info _).1.ne_zero
  apply Set.infinite_univ (α := K)
  apply (he.biUnion (fun a _ => hf a)).subset
  intro z _
  let a := -(z ^ (n+1) + ∑ i : Fin n, y i * z ^ i.succ.val)
  have h : eval z (p a) = 0 := by
    simp only [p, poly, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ]
    dsimp only [a]
    ring
  exact Set.mem_iUnion₂.mpr ⟨a, ⟨z, h⟩, h⟩

/-- A proper finite extension would have a generic element of full degree
whose monic polynomial of that degree nevertheless has a root in the ground field. -/
lemma noExtension (hm : IsMinimalField K) (hs : SymmQ K)
    (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    (hd : Module.finrank K E = n+1) (hn : 1 ≤ n) : False := by
  let b : Module.Basis (Fin (n+1)) K E := hd ▸ Module.finBasis K E
  have av := avoid hm hs n
  have low := av (Roots b) (rootsD b) (rootsFinite b)
  have high := transfer hm av (rootsD b) (rootsFinite b)
    (solvableD (y := id) (fun i => def_proj i)) (solvableBig hm hs n)
  obtain ⟨x, hx, hy⟩ := big_ex (P := fun x =>
      (∀ y : V K n, ¬ Roots b x y) ∧ (∀ y : V K (n+1), Roots b x y → Solvable y))
    (big_mp low (big_mp high (big_all fun _ q p => ⟨p,q⟩)))
  let z := b.equivFun.symm x
  obtain ⟨y, hzy⟩ := padded (K := K) (m := n+1) z (hd ▸ minpoly.natDegree_le z)
  obtain ⟨a, ha⟩ := hy y hzy
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show (poly y).IsRoot a from ha)
  have mon := (poly_info y).1
  rw [hq] at mon
  have hqm := (monic_X_sub_C a).of_mul_monic_left mon
  have deg := (poly_info y).2
  rw [hq, natDegree_mul (monic_X_sub_C a).ne_zero hqm.ne_zero, natDegree_X_sub_C] at deg
  rw [hq, map_mul, map_sub, aeval_X, aeval_C] at hzy
  rcases mul_eq_zero.mp hzy with hz | hz
  · have hsmall : (minpoly K z).natDegree ≤ n := by
      rw [sub_eq_zero.mp hz, minpoly.eq_X_sub_C, natDegree_X_sub_C]
      exact hn
    obtain ⟨u, hu⟩ := padded z hsmall
    exact hx u hu
  · obtain ⟨u, hu⟩ := pack (m := n) hqm (by omega)
    exact hx u (by unfold Roots; rw [hu]; exact hz)


end SymmetricField

open SymmetricField in
theorem OMA.solution : OMA.R_wp_algebraically_closed_R1.H1 := by
  intro K _ _ _ _ hm hs
  apply IsAlgClosed.of_exists_root
  intro p hp hir
  have hpos := hir.natDegree_pos
  by_cases h : p.natDegree = 1
  · exact Polynomial.exists_root_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hp.ne_zero, h]; simp)
  letI : Fact (Irreducible p) := ⟨hir⟩
  letI : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
  have he : Module.finrank K (AdjoinRoot p) = p.natDegree :=
    (AdjoinRoot.powerBasis hp.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hp.ne_zero)
  exact (noExtension (n := p.natDegree - 1) hm hs (AdjoinRoot p) (by omega) (by omega)).elim
