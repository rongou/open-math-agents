import OMAStatements.S_mo_103813

-- Crux: ∀ (n : ℕ) (C : Cartan n),
--   serreSubmodule C ≤ LinearMap.ker (normalForm C (wordPair C)) ∧
--     ∀ (v : NormalSpace n), serreSubmodule C ≤ LinearMap.ker (normalForm C (wordPair C) v).
-- Here serreSubmodule spans the images of all positive and negative
-- Serre expressions acting in all left contexts on the normal word space.
-- The rank-one calculation shows that the form has a pole on (−K⁻¹E, F).

open OMA.S_mo_103813

namespace RossoConstruction

noncomputable section

variable {n : ℕ}

abbrev Letter (n : ℕ) := Fin n ⊕ Lattice n

def sumOver (xs : List α) (f : α → Scalars) : Scalars := (xs.map f).sum

theorem sumOver_flatMap (xs : List α) (ys : α → List β) (f : β → Scalars) :
    sumOver (xs.flatMap ys) f = sumOver xs (fun x => sumOver (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, List.sum_append, show
      ((xs.flatMap ys).map f).sum = (xs.map (fun x => ((ys x).map f).sum)).sum from ih]

theorem sumOver_map (xs : List α) (g : α → β) (f : β → Scalars) :
    sumOver (xs.map g) f = sumOver xs (fun x => f (g x)) := by
  simp [sumOver, Function.comp_def]

theorem sumOver_add (xs : List α) (f g : α → Scalars) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change (f x + g x) + sumOver xs (fun x => f x + g x) =
      (f x + sumOver xs f) + (g x + sumOver xs g)
    rw [ih]
    abel

theorem sumOver_mul_left (xs : List α) (c : Scalars) (f : α → Scalars) :
    sumOver xs (fun x => c * f x) = c * sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change c * f x + sumOver xs (fun x => c * f x) = c * (f x + sumOver xs f)
    rw [ih, mul_add]

theorem sumOver_mul_right (xs : List α) (c : Scalars) (f : α → Scalars) :
    sumOver xs (fun x => f x * c) = sumOver xs f * c := by
  simpa only [mul_comm _ c] using sumOver_mul_left xs c f

theorem sumOver_comm (xs : List α) (ys : List β) (f : α → β → Scalars) :
    sumOver xs (fun x => sumOver ys (f x)) = sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change sumOver ys (f x) + sumOver xs (fun x => sumOver ys (f x)) =
      sumOver ys (fun y => f x y + sumOver xs (fun x => f x y))
    rw [ih, sumOver_add]

def letterCoproduct (b : Bool) (g : Letter n) : List (BorelWord n × BorelWord n) :=
  match g with
  | .inr a => [([.inr a], [.inr a])]
  | .inl i => if b then [([.inl i], [.inr (simpleRoot i)]), ([], [.inl i])]
      else [([.inl i], []), ([.inr (-simpleRoot i)], [.inl i])]

def cp (b : Bool) (w : BorelWord n) (f : BorelWord n → BorelWord n → Scalars) : Scalars :=
  sumOver (coproductWords b w) (fun p => f p.1 p.2)

theorem cp_nil (b : Bool) (f : BorelWord n → BorelWord n → Scalars) :
    cp b [] f = f [] [] := by simp [cp, coproductWords, sumOver]

theorem cp_cons (b : Bool) (g : Letter n) (w : BorelWord n)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp b (g :: w) f = sumOver (letterCoproduct b g)
      (fun p => cp b w (fun l r => f (p.1 ++ l) (p.2 ++ r))) := by
  unfold cp
  change sumOver ((letterCoproduct b g).flatMap (fun p =>
    (coproductWords b w).map (fun q => (p.1 ++ q.1, p.2 ++ q.2)))) _ = _
  rw [sumOver_flatMap]
  simp only [sumOver_map]

theorem cp_append (b : Bool) (x y : BorelWord n)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp b (x ++ y) f = cp b x (fun l r => cp b y (fun u v => f (l ++ u) (r ++ v))) := by
  induction x generalizing f with
  | nil => simp [cp_nil]
  | cons g x ih =>
    simp only [List.cons_append, cp_cons, ih, List.append_assoc]

theorem cp_one (b : Bool) (g : Letter n)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp b [g] f = sumOver (letterCoproduct b g) (fun p => f p.1 p.2) := by
  simp [cp_cons, cp_nil]

theorem cp_mul_left (b : Bool) (w : BorelWord n) (c : Scalars)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp b w (fun l r => c * f l r) = c * cp b w f := by
  exact sumOver_mul_left _ _ _

theorem cp_mul_right (b : Bool) (w : BorelWord n) (c : Scalars)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp b w (fun l r => f l r * c) = cp b w f * c := by
  exact sumOver_mul_right _ _ _

theorem cp_add (b : Bool) (w : BorelWord n)
    (f g : BorelWord n → BorelWord n → Scalars) :
    cp b w (fun l r => f l r + g l r) = cp b w f + cp b w g := by
  exact sumOver_add _ _ _

theorem sumOver_cp_comm (xs : List α) (b : Bool) (w : BorelWord n)
    (f : α → BorelWord n → BorelWord n → Scalars) :
    (sumOver xs fun x => cp b w (f x)) = cp b w (fun l r => sumOver xs (fun x => f x l r)) := by
  exact sumOver_comm _ _ _

theorem cp_comm (b c : Bool) (x y : BorelWord n)
    (f : BorelWord n → BorelWord n → BorelWord n → BorelWord n → Scalars) :
    cp b x (fun l r => cp c y (fun u v => f l r u v)) =
      cp c y (fun u v => cp b x (fun l r => f l r u v)) := by
  exact sumOver_cp_comm _ _ _ _

theorem cp_coassoc_one (b : Bool) (g : Letter n)
    (f : BorelWord n → BorelWord n → BorelWord n → Scalars) :
    cp b [g] (fun l r => cp b l (fun x y => f x y r)) =
      cp b [g] (fun l r => cp b r (fun y z => f l y z)) := by
  cases b <;> cases g <;> simp [cp_one, cp_nil, letterCoproduct, sumOver, add_assoc]

theorem cp_coassoc (b : Bool) (w : BorelWord n)
    (f : BorelWord n → BorelWord n → BorelWord n → Scalars) :
    cp b w (fun l r => cp b l (fun x y => f x y r)) =
      cp b w (fun l r => cp b r (fun y z => f l y z)) := by
  induction w generalizing f with
  | nil => simp [cp_nil]
  | cons g w ih =>
    rw [← List.singleton_append]
    simp only [cp_append]
    calc
      _ = cp b [g] (fun a c => cp b a (fun x y =>
          cp b w (fun l r => cp b l (fun u v => f (x ++ u) (y ++ v) (c ++ r))))) := by
        congr 1
        funext a c
        exact cp_comm _ _ _ _ _
      _ = cp b [g] (fun a c => cp b a (fun x y =>
          cp b w (fun l r => cp b r (fun v t => f (x ++ l) (y ++ v) (c ++ t))))) := by
        simp only [ih]
      _ = cp b [g] (fun a c => cp b c (fun y z =>
          cp b w (fun l r => cp b r (fun v t => f (a ++ l) (y ++ v) (z ++ t))))) :=
        cp_coassoc_one _ _ _
      _ = _ := by
        congr 1
        funext a c
        symm
        exact cp_comm _ _ _ _ _

theorem sumOver_zero (xs : List α) : sumOver xs (fun _ => 0) = 0 := by
  simpa using sumOver_mul_left xs 0 (fun _ => 0)

def torusCharacter (f : Lattice n → Scalars) : BorelWord n → Scalars
  | [] => 1
  | .inl _ :: _ => 0
  | .inr a :: w => f a * torusCharacter f w

theorem torusCharacter_append (f : Lattice n → Scalars) (y z : BorelWord n) :
    torusCharacter f (y ++ z) = torusCharacter f y * torusCharacter f z := by
  induction y with
  | nil => simp [torusCharacter]
  | cons g y ih => cases g <;> simp [torusCharacter, ih, mul_assoc]

def eps (w : BorelWord n) : Scalars := torusCharacter (fun _ => 1) w

theorem eps_counit (w : BorelWord n) : eps w = counitWord w := by
  induction w with
  | nil => simp [eps, torusCharacter, counitWord]
  | cons g w ih =>
    cases g with
    | inl _ => simp [eps, torusCharacter, counitWord]
    | inr a =>
      change eps (.inr a :: w) = counitWord w
      simpa [eps, torusCharacter] using ih

theorem cp_counit_right (w : BorelWord n) (f : BorelWord n → Scalars) :
    cp false w (fun l r => f l * eps r) = f w := by
  induction w generalizing f with
  | nil => simp [cp_nil, eps, torusCharacter]
  | cons g w ih =>
    cases g with
    | inl i =>
      simp only [cp_cons, letterCoproduct, Bool.false_eq_true, if_false, sumOver,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
        List.singleton_append, eps, torusCharacter, mul_zero, add_zero]
      simpa [cp, eps, sumOver_zero] using ih (fun l => f (.inl i :: l))
    | inr a =>
      simp only [cp_cons, letterCoproduct, sumOver, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.singleton_append, eps, torusCharacter, one_mul,
        add_zero]
      exact ih (fun l => f (.inr a :: l))

def chi (C : Cartan n) (a : Lattice n) (w : BorelWord n) : Scalars :=
  torusCharacter (fun b => parameter ^ (-gram C a b)) w

def elementaryPair (C : Cartan n) (i j : Fin n) : Scalars :=
  if i = j then -(rootParameter C i - (rootParameter C i)⁻¹)⁻¹ else 0

def skewCharacter (C : Cartan n) (i : Fin n) : BorelWord n → Scalars
  | [] => 0
  | .inl j :: w => elementaryPair C i j * eps w
  | .inr a :: w => parameter ^ (-gram C (simpleRoot i) a) * skewCharacter C i w

theorem skewCharacter_append (C : Cartan n) (i : Fin n) (y z : BorelWord n) :
    skewCharacter C i (y ++ z) =
      skewCharacter C i y * eps z + chi C (simpleRoot i) y * skewCharacter C i z := by
  induction y with
  | nil => simp [skewCharacter, chi, torusCharacter]
  | cons g y ih =>
    cases g with
    | inl j => simp [skewCharacter, chi, eps, torusCharacter, torusCharacter_append, mul_assoc]
    | inr a => simp [skewCharacter, chi, eps, torusCharacter, ih, mul_add, mul_assoc]

def atomPair (C : Cartan n) : Letter n → BorelWord n → Scalars
  | .inl i => skewCharacter C i
  | .inr a => chi C a

def wordPair (C : Cartan n) : BorelWord n → BorelWord n → Scalars
  | [], y => eps y
  | g :: x, y => cp false y (fun l r => atomPair C g l * wordPair C x r)

theorem wordPair_nil_left (C : Cartan n) (w : BorelWord n) :
    wordPair C [] w = eps w := rfl

theorem wordPair_nil_right (C : Cartan n) (w : BorelWord n) :
    wordPair C w [] = eps w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wordPair, cp_nil, ih]
    cases g <;> simp [atomPair, chi, skewCharacter, eps, torusCharacter]

theorem wordPair_singleton (C : Cartan n) (g : Letter n) (w : BorelWord n) :
    wordPair C [g] w = atomPair C g w := by
  exact cp_counit_right w (atomPair C g)

theorem cp_counit_left (w : BorelWord n) (f : BorelWord n → Scalars) :
    cp false w (fun l r => eps l * f r) = f w := by
  induction w generalizing f with
  | nil => simp [cp_nil, eps, torusCharacter]
  | cons g w ih =>
    cases g with
    | inl i =>
      simp only [cp_cons, letterCoproduct, Bool.false_eq_true, if_false, sumOver,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
        List.singleton_append, eps, torusCharacter, zero_mul, one_mul, add_zero]
      simpa [cp, eps, sumOver_zero] using ih (fun r => f (.inl i :: r))
    | inr a =>
      simp only [cp_cons, letterCoproduct, sumOver, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.singleton_append, eps, torusCharacter, one_mul,
        add_zero]
      exact ih (fun r => f (.inr a :: r))

theorem wordPair_append_left (C : Cartan n) (x y z : BorelWord n) :
    wordPair C (x ++ y) z =
      cp false z (fun l r => wordPair C x l * wordPair C y r) := by
  induction x generalizing z with
  | nil => exact (cp_counit_left z (wordPair C y)).symm
  | cons g x ih =>
    simp only [List.cons_append, wordPair, ih]
    simp only [← cp_mul_left, ← cp_mul_right, mul_assoc]
    symm
    exact cp_coassoc false z _

theorem wordPair_singleton_append (C : Cartan n) (g : Letter n) (y z : BorelWord n) :
    wordPair C [g] (y ++ z) =
      cp true [g] (fun l r => wordPair C l z * wordPair C r y) := by
  cases g with
  | inl i =>
    simpa [cp_one, letterCoproduct, sumOver, wordPair_singleton, wordPair_nil_left, atomPair,
      mul_comm, add_comm]
      using skewCharacter_append C i y z
  | inr a =>
    simpa [cp_one, letterCoproduct, sumOver, wordPair_singleton, atomPair, chi, mul_comm]
      using torusCharacter_append (n := n) (fun b => parameter ^ (-gram C a b)) y z

theorem sumOver_rotate (xs : List α) (ys : List β) (zs : List γ)
    (f : α → β → γ → Scalars) :
    sumOver xs (fun x => sumOver ys (fun y => sumOver zs (f x y))) =
      sumOver zs (fun z => sumOver xs (fun x => sumOver ys (fun y => f x y z))) := by
  simp_rw [sumOver_comm ys zs]
  exact sumOver_comm _ _ _

theorem sumOver_interchange (as : List α) (bs : List β) (ys : List γ) (zs : List δ)
    (f : α → δ → Scalars) (g : α → γ → Scalars)
    (h : β → δ → Scalars) (k : β → γ → Scalars) :
    sumOver ys (fun y => sumOver zs (fun z =>
      sumOver as (fun a => f a z * g a y) * sumOver bs (fun b => h b z * k b y))) =
    sumOver as (fun a => sumOver bs (fun b =>
      sumOver zs (fun z => f a z * h b z) * sumOver ys (fun y => g a y * k b y))) := by
  simp only [← sumOver_mul_right, ← sumOver_mul_left]
  simp_rw [sumOver_comm bs as]
  rw [sumOver_rotate ys zs as]
  congr 1
  funext a
  rw [sumOver_rotate ys zs bs]
  congr 1
  funext b
  congr 1
  funext y
  congr 1
  funext z
  exact mul_mul_mul_comm _ _ _ _

theorem wordPair_append_right (C : Cartan n) (x y z : BorelWord n) :
    wordPair C x (y ++ z) =
      cp true x (fun l r => wordPair C l z * wordPair C r y) := by
  induction x generalizing y z with
  | nil => simpa [cp_nil, wordPair_nil_left, eps, mul_comm] using
      torusCharacter_append (fun _ : Lattice n => 1) y z
  | cons g x ih =>
    change wordPair C ([g] ++ x) (y ++ z) = cp true ([g] ++ x) _
    rw [wordPair_append_left, cp_append, cp_append]
    simp only [wordPair_singleton_append, ih, wordPair_append_left]
    exact sumOver_interchange _ _ _ _ _ _ _ _

theorem wordPair_isDrinfeldPairing (C : Cartan n) : IsDrinfeldPairing C (wordPair C) := by
  refine ⟨?_, ?_, ?_, ?_, wordPair_append_left C, wordPair_append_right C⟩
  · intro a b
    simp [wordPair_singleton, atomPair, chi, torusCharacter]
  · intro i a
    simp [wordPair_singleton, atomPair, chi, torusCharacter, skewCharacter]
  · intro i j
    simp [wordPair_singleton, atomPair, skewCharacter, elementaryPair, eps, torusCharacter]
  · intro w
    rw [wordPair_nil_left, wordPair_nil_right, eps_counit]
    exact ⟨rfl, rfl⟩

end

end RossoConstruction

namespace RossoConstruction

noncomputable section

variable {n : ℕ}

def weight (w : List (Fin n)) : Lattice n := (w.map simpleRoot).sum

theorem gram_add_left (C : Cartan n) (a b c : Lattice n) :
    gram C (a + b) c = gram C a c + gram C b c := by
  simp [gram, add_mul, Finset.sum_add_distrib]

theorem gram_add_right (C : Cartan n) (a b c : Lattice n) :
    gram C a (b + c) = gram C a b + gram C a c := by
  simp [gram, mul_add, Finset.sum_add_distrib]

theorem gram_zero_left (C : Cartan n) (b : Lattice n) : gram C 0 b = 0 := by
  simp [gram]

theorem gram_zero_right (C : Cartan n) (a : Lattice n) : gram C a 0 = 0 := by
  simp [gram]

theorem gram_symm (C : Cartan n) (a b : Lattice n) : gram C a b = gram C b a := by
  unfold gram
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [C.symmetric i j]
  ring

theorem gram_simpleRoot (C : Cartan n) (i j : Fin n) :
    gram C (simpleRoot i) (simpleRoot j) = (C.symmetrizer i : ℤ) * C.entries i j := by
  simp [gram, simpleRoot, ite_mul, mul_ite]

theorem parameter_nonzero : parameter ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero

abbrev NormalWord (n : ℕ) := List (Fin n) × Lattice n × List (Fin n)
abbrev NormalSpace (n : ℕ) := NormalWord n →₀ Scalars

def normalBasis (u : NormalWord n) : NormalSpace n := Finsupp.single u 1

def normalLinear (f : NormalWord n → NormalSpace n) :
    Module.End Scalars (NormalSpace n) := Finsupp.linearCombination Scalars f

theorem normalLinear_basis (f : NormalWord n → NormalSpace n) (u : NormalWord n) :
    normalLinear f (normalBasis u) = f u := by
  simp [normalLinear, normalBasis]

theorem normal_end_ext {f g : Module.End Scalars (NormalSpace n)}
    (h : ∀ (u : NormalWord n), f (normalBasis u) = g (normalBasis u)) : f = g := by
  apply Finsupp.lhom_ext
  intro u c
  have hc : Finsupp.single u c = c • normalBasis u := by
    simp [normalBasis, Finsupp.smul_single]
  rw [hc, map_smul, map_smul, h u]

def normalF (i : Fin n) : Module.End Scalars (NormalSpace n) :=
  normalLinear fun (w, a, p) => normalBasis (i :: w, a, p)

def normalK (C : Cartan n) (b : Lattice n) : Module.End Scalars (NormalSpace n) :=
  normalLinear fun (w, a, p) =>
    parameter ^ (-gram C b (weight w)) • normalBasis (w, b + a, p)

def normalCorrection (C : Cartan n) (i j : Fin n) : Module.End Scalars (NormalSpace n) :=
  if i = j then (rootParameter C i - (rootParameter C i)⁻¹)⁻¹ •
      (normalK C (simpleRoot i) - normalK C (-simpleRoot i)) else 0

def raising (C : Cartan n) (i : Fin n) (a : Lattice n) (p : List (Fin n)) :
    List (Fin n) → NormalSpace n
  | [] => parameter ^ (-gram C a (simpleRoot i)) • normalBasis ([], a, i :: p)
  | j :: w =>
    normalF j (raising C i a p w) +
      normalCorrection C i j (normalBasis (w, a, p))

def normalE (C : Cartan n) (i : Fin n) : Module.End Scalars (NormalSpace n) :=
  normalLinear fun (w, a, p) => raising C i a p w

theorem normalF_basis (i : Fin n) (w : List (Fin n)) (a : Lattice n) (p : List (Fin n)) :
    normalF i (normalBasis (w, a, p)) = normalBasis (i :: w, a, p) :=
  normalLinear_basis _ _

theorem normalK_basis (C : Cartan n) (b : Lattice n) (w : List (Fin n)) (a : Lattice n)
    (p : List (Fin n)) :
    normalK C b (normalBasis (w, a, p)) =
      parameter ^ (-gram C b (weight w)) • normalBasis (w, b + a, p) :=
  normalLinear_basis _ _

theorem normalE_basis (C : Cartan n) (i : Fin n) (w : List (Fin n)) (a : Lattice n)
    (p : List (Fin n)) :
    normalE C i (normalBasis (w, a, p)) = raising C i a p w :=
  normalLinear_basis _ _

theorem normalK_zero (C : Cartan n) : normalK C 0 = 1 := by
  apply normal_end_ext
  rintro ⟨w, a, p⟩
  simp [normalK_basis, gram_zero_left, Module.End.one_apply]

theorem normalK_mul (C : Cartan n) (a b : Lattice n) :
    normalK C a * normalK C b = normalK C (a + b) := by
  apply normal_end_ext
  rintro ⟨w, c, p⟩
  simp only [Module.End.mul_apply, normalK_basis, map_smul, smul_smul, gram_add_left]
  rw [neg_add, zpow_add₀ parameter_nonzero, add_assoc, mul_comm]

theorem normalK_F (C : Cartan n) (a : Lattice n) (i : Fin n) :
    normalK C a * normalF i =
      parameter ^ (-gram C a (simpleRoot i)) • (normalF i * normalK C a) := by
  apply normal_end_ext
  rintro ⟨w, b, p⟩
  simp [Module.End.mul_apply, normalK_basis, normalF_basis, weight, gram_add_right,
    neg_add, zpow_add₀ parameter_nonzero, smul_smul, mul_comm]

theorem normalE_F (C : Cartan n) (i j : Fin n) :
    normalE C i * normalF j - normalF j * normalE C i =
      normalCorrection C i j := by
  apply normal_end_ext
  rintro ⟨w, a, p⟩
  simp [Module.End.mul_apply, normalF_basis, normalE_basis, raising]

theorem normalK_comm (C : Cartan n) (a b : Lattice n) :
    normalK C a * normalK C b = normalK C b * normalK C a := by
  rw [normalK_mul, normalK_mul, add_comm]

theorem normalK_correction (C : Cartan n) (a : Lattice n) (i j : Fin n) :
    normalK C a * normalCorrection C i j = normalCorrection C i j * normalK C a := by
  by_cases h : i = j
  · apply normal_end_ext
    intro u
    have hk (b : Lattice n) : normalK C a (normalK C b (normalBasis u)) =
        normalK C b (normalK C a (normalBasis u)) :=
      DFunLike.congr_fun (normalK_comm C a b) (normalBasis u)
    simp only [normalCorrection, h, if_true, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, hk]
  · simp [normalCorrection, h]

theorem normalK_E_on_basis (C : Cartan n) (b a : Lattice n) (i : Fin n)
    (w p : List (Fin n)) :
    normalK C b (raising C i a p w) =
      parameter ^ gram C b (simpleRoot i) •
        normalE C i (normalK C b (normalBasis (w, a, p))) := by
  induction w with
  | nil =>
    simp only [raising, map_smul, normalK_basis, weight, List.map_nil, List.sum_nil,
      gram_zero_right, neg_zero, zpow_zero, one_smul, normalE_basis, smul_smul]
    rw [gram_add_left, neg_add, zpow_add₀ parameter_nonzero, ← mul_assoc,
      ← zpow_add₀ parameter_nonzero, add_neg_cancel, zpow_zero, one_mul]
  | cons j w ih =>
    have hkf (x : NormalSpace n) : normalK C b (normalF j x) =
        parameter ^ (-gram C b (simpleRoot j)) • normalF j (normalK C b x) :=
      DFunLike.congr_fun (normalK_F C b j) x
    have hkc : normalK C b (normalCorrection C i j (normalBasis (w, a, p))) =
        normalCorrection C i j (normalK C b (normalBasis (w, a, p))) :=
      DFunLike.congr_fun (normalK_correction C b i j) (normalBasis (w, a, p))
    rw [raising, map_add, hkf, ih, hkc]
    simp only [normalK_basis, map_smul, normalE_basis, raising, smul_add, smul_smul,
      show weight (j :: w) = simpleRoot j + weight w by rfl, gram_add_right,
      neg_add, zpow_add₀ parameter_nonzero]
    congr 1
    · congr 1
      exact mul_left_comm _ _ _
    · by_cases h : i = j
      · subst j
        simp only [← mul_assoc, ← zpow_add₀ parameter_nonzero, add_neg_cancel,
          zpow_zero, one_mul]
        rw [← add_assoc, add_neg_cancel, zero_add]
      · simp [normalCorrection, h]

theorem normalK_E (C : Cartan n) (a : Lattice n) (i : Fin n) :
    normalK C a * normalE C i =
      parameter ^ gram C a (simpleRoot i) • (normalE C i * normalK C a) := by
  apply normal_end_ext
  rintro ⟨w, b, p⟩
  simpa only [Module.End.mul_apply, normalE_basis, LinearMap.smul_apply] using
    normalK_E_on_basis C a b i w p

def normalAction (C : Cartan n) : Free n →ₐ[Scalars] Module.End Scalars (NormalSpace n) :=
  FreeAlgebra.lift Scalars fun
    | .e i => normalE C i
    | .f i => normalF i
    | .k a => normalK C a

theorem normalAction_generator (C : Cartan n) (g : Generator n) :
    normalAction C (generator g) =
      match g with
      | .e i => normalE C i
      | .f i => normalF i
      | .k a => normalK C a := FreeAlgebra.lift_ι_apply _ _

theorem normalAction_torusOne (C : Cartan n) :
    normalAction C (generator (.k 0)) = normalAction C 1 := by
  simpa [normalAction_generator] using normalK_zero C

theorem normalAction_torusMul (C : Cartan n) (a b : Lattice n) :
    normalAction C (generator (.k a) * generator (.k b)) =
      normalAction C (generator (.k (a + b))) := by
  simpa [normalAction_generator] using normalK_mul C a b

theorem normalAction_torusE (C : Cartan n) (a : Lattice n) (i : Fin n) :
    normalAction C (generator (.k a) * generator (.e i)) =
      normalAction C (parameter ^ gram C a (simpleRoot i) •
        (generator (.e i) * generator (.k a))) := by
  simpa [normalAction_generator] using normalK_E C a i

theorem normalAction_torusF (C : Cartan n) (a : Lattice n) (i : Fin n) :
    normalAction C (generator (.k a) * generator (.f i)) =
      normalAction C (parameter ^ (-gram C a (simpleRoot i)) •
        (generator (.f i) * generator (.k a))) := by
  simpa [normalAction_generator] using normalK_F C a i

theorem normalAction_commutator (C : Cartan n) (i j : Fin n) :
    normalAction C (generator (.e i) * generator (.f j) -
        generator (.f j) * generator (.e i)) =
      normalAction C (if i = j then (rootParameter C i - (rootParameter C i)⁻¹)⁻¹ •
        (generator (.k (simpleRoot i)) - generator (.k (-simpleRoot i))) else 0) := by
  by_cases h : i = j <;> simpa [h, normalAction_generator, normalCorrection] using normalE_F C i j

theorem normalF_prod (w v : List (Fin n)) (a : Lattice n) (p : List (Fin n)) :
    (w.map normalF).prod (normalBasis (v, a, p)) =
      normalBasis (w ++ v, a, p) := by
  induction w with
  | nil => simp [Module.End.one_apply]
  | cons i w ih => simp [Module.End.mul_apply, ih, normalF_basis]

theorem weight_reverse (w : List (Fin n)) : weight w.reverse = weight w := by
  simp [weight, List.map_reverse, List.sum_reverse]

def antiOperator (C : Cartan n) (inverse : Bool) (i : Fin n) :
    Module.End Scalars (NormalSpace n) :=
  if inverse then -(normalK C (-simpleRoot i) * normalE C i)
    else -(normalE C i * normalK C (-simpleRoot i))

def antiCoefficient (C : Cartan n) (inverse : Bool) :
    List (Fin n) → Lattice n → Scalars
  | [], _ => 1
  | i :: w, a =>
    (-parameter ^ (-gram C (if inverse then a else -simpleRoot i + a) (simpleRoot i))) *
      antiCoefficient C inverse w (-simpleRoot i + a)

theorem antiCoefficient_ne_zero (C : Cartan n) (inverse : Bool) (w : List (Fin n))
    (a : Lattice n) : antiCoefficient C inverse w a ≠ 0 := by
  induction w generalizing a with
  | nil => exact one_ne_zero
  | cons i w ih =>
    exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ parameter_nonzero)) (ih _)

theorem antiOperator_basis (C : Cartan n) (inverse : Bool) (i : Fin n)
    (a : Lattice n) (p : List (Fin n)) :
    antiOperator C inverse i (normalBasis ([], a, p)) =
      (-parameter ^ (-gram C (if inverse then a else -simpleRoot i + a) (simpleRoot i))) •
        normalBasis ([], -simpleRoot i + a, i :: p) := by
  cases inverse <;> simp [antiOperator, Module.End.mul_apply, normalK_basis,
    normalE_basis, raising, gram_zero_right, weight, neg_smul]

theorem antiOperator_prod_basis (C : Cartan n) (inverse : Bool) (w : List (Fin n))
    (a : Lattice n) (p : List (Fin n)) :
    (w.reverse.map (antiOperator C inverse)).prod (normalBasis ([], a, p)) =
      antiCoefficient C inverse w a • normalBasis ([], -weight w + a, w.reverse ++ p) := by
  induction w generalizing a p with
  | nil => simp [weight, antiCoefficient, Module.End.one_apply]
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply,
      antiOperator_basis, map_smul, ih, smul_smul, antiCoefficient]
    simp only [List.append_assoc, List.singleton_append, weight, List.map_cons, List.sum_cons,
      neg_add]
    congr 2
    abel

def normalCoordinates (C : Cartan n) : Free n →ₗ[Scalars] NormalSpace n where
  toFun x := normalAction C x (normalBasis ([], 0, []))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def freeNegative (w : List (Fin n)) : Free n :=
  (w.map fun i => generator (.f i)).prod

def freeAntipode (inverse : Bool) (w : List (Fin n)) : Free n :=
  (w.reverse.map fun i =>
    let e := generator (.e i)
    let k := generator (.k (-simpleRoot i))
    if inverse then -(k * e) else -(e * k)).prod

theorem normalAction_negative (C : Cartan n) (w : List (Fin n)) :
    normalAction C (freeNegative w) = (w.map normalF).prod := by
  simp [freeNegative, map_list_prod, List.map_map, Function.comp_def, normalAction_generator]

theorem normalAction_antipode (C : Cartan n) (inverse : Bool) (w : List (Fin n)) :
    normalAction C (freeAntipode inverse w) = (w.reverse.map (antiOperator C inverse)).prod := by
  cases inverse <;> simp [freeAntipode, map_list_prod, List.map_map, Function.comp_def,
    normalAction_generator] <;> rfl

theorem normalCoordinates_word (C : Cartan n) (inverse : Bool) (w p : List (Fin n))
    (a : Lattice n) :
    normalCoordinates C (freeNegative w * generator (.k a) * freeAntipode inverse p) =
      antiCoefficient C inverse p 0 • normalBasis (w, a - weight p, p.reverse) := by
  change (normalAction C (freeNegative w * generator (.k a) * freeAntipode inverse p))
      (normalBasis ([], 0, [])) = _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    normalAction_negative, normalAction_generator, normalAction_antipode, antiOperator_prod_basis]
  simp [map_smul, normalK_basis, weight, gram_zero_right, normalF_prod, sub_eq_add_neg]

theorem quot_freeNegative (C : Cartan n) (w : List (Fin n)) :
    RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C) (freeNegative w) =
      negativeWord C w := by
  simp [negativeWord, freeNegative, map_list_prod, List.map_map, Function.comp_def, image]

theorem quot_freeAntipode (C : Cartan n) (inverse : Bool) (w : List (Fin n)) :
    RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C) (freeAntipode inverse w) =
      antipodeWord C inverse w := by
  cases inverse <;> simp [freeAntipode, antipodeWord, map_list_prod, List.map_map,
    Function.comp_def, image]

def basisForm (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars)
    (u v : NormalWord n) : Scalars :=
  (antiCoefficient C true u.2.2.reverse 0 * antiCoefficient C false v.2.2.reverse 0)⁻¹ *
    ((RatFunc.X : Scalars) ^
        gram C (u.2.1 + weight u.2.2) (v.2.1 + weight v.2.2) *
      τ (u.2.2.reverse.map Sum.inl) (v.1.map Sum.inl) *
      τ (v.2.2.reverse.map Sum.inl) (u.1.map Sum.inl))

def normalForm (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars) :
    Bilinear Scalars (NormalSpace n) :=
  Finsupp.linearCombination Scalars fun u =>
    Finsupp.linearCombination Scalars (basisForm C τ u)

theorem normalForm_basis (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars)
    (u v : NormalWord n) :
    normalForm C τ (normalBasis u) (normalBasis v) = basisForm C τ u v := by
  simp [normalForm, normalBasis]

theorem normalForm_word (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars)
    (xNeg yNeg xPos yPos : List (Fin n)) (a b : Lattice n) :
    normalForm C τ
      (normalCoordinates C (freeNegative xNeg * generator (.k a) * freeAntipode true xPos))
      (normalCoordinates C (freeNegative yNeg * generator (.k b) * freeAntipode false yPos)) =
      (RatFunc.X : Scalars) ^ gram C a b *
        τ (xPos.map Sum.inl) (yNeg.map Sum.inl) * τ (yPos.map Sum.inl) (xNeg.map Sum.inl) := by
  simp only [normalCoordinates_word, map_smul, LinearMap.smul_apply, normalForm_basis,
    basisForm, List.reverse_reverse, weight_reverse, sub_add_cancel, smul_eq_mul]
  rw [← mul_assoc (antiCoefficient C false yPos 0) (antiCoefficient C true xPos 0),
    mul_comm (antiCoefficient C false yPos 0) (antiCoefficient C true xPos 0),
    ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero
    (antiCoefficient_ne_zero C true xPos 0) (antiCoefficient_ne_zero C false yPos 0)), one_mul]

end

end RossoConstruction

open OMA.S_mo_103813


namespace RossoConstruction

noncomputable section

variable {V : Type} [AddCommGroup V] [Module Scalars V]

def linearDescend (P : Submodule Scalars V) (f : Module.End Scalars V)
    (hf : ∀ v ∈ P, f v ∈ P) : Module.End Scalars (V ⧸ P) :=
  P.liftQ (P.mkQ.comp f) (by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hf v hv)

theorem linearDescend_eval (P : Submodule Scalars V) (f : Module.End Scalars V)
    (hf : ∀ v ∈ P, f v ∈ P) (v : V) :
    linearDescend P f hf (P.mkQ v) = P.mkQ (f v) := rfl

def bilinearDescend (P : Submodule Scalars V) (f : Bilinear Scalars V)
    (hL : P ≤ LinearMap.ker f) (hR : ∀ v, P ≤ LinearMap.ker (f v)) :
    Bilinear Scalars (V ⧸ P) := by
  let left := P.liftQ f hL
  have hr (x : V ⧸ P) : P ≤ LinearMap.ker (left x) := by
    obtain ⟨v, rfl⟩ := P.mkQ_surjective x
    exact hR v
  exact
    { toFun := fun x => P.liftQ (left x) (hr x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        obtain ⟨v, rfl⟩ := P.mkQ_surjective z
        change left (x + y) v = left x v + left y v
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        obtain ⟨v, rfl⟩ := P.mkQ_surjective z
        change left (c • x) v = c • left x v
        rw [map_smul]
        rfl }

theorem bilinearDescend_eval (P : Submodule Scalars V) (f : Bilinear Scalars V)
    (hL : P ≤ LinearMap.ker f) (hR : ∀ v, P ≤ LinearMap.ker (f v)) (v w : V) :
    bilinearDescend P f hL hR (P.mkQ v) (P.mkQ w) = f v w := rfl

def algebraDescend {A : Type} [Ring A] [Algebra Scalars A] (P : Submodule Scalars V)
    (f : A →ₐ[Scalars] Module.End Scalars V) (hf : ∀ a v, v ∈ P → f a v ∈ P) :
    A →ₐ[Scalars] Module.End Scalars (V ⧸ P) where
  toFun a := linearDescend P (f a) (hf a)
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := P.mkQ_surjective z
    rw [linearDescend_eval, map_one]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := P.mkQ_surjective z
    simp only [linearDescend_eval, map_mul, Module.End.mul_apply]
  map_zero' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := P.mkQ_surjective z
    rw [linearDescend_eval, map_zero]
    exact P.mkQ.map_zero
  map_add' a b := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := P.mkQ_surjective z
    simp only [linearDescend_eval, map_add, LinearMap.add_apply]
  commutes' c := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := P.mkQ_surjective z
    rw [linearDescend_eval, f.commutes]
    exact P.mkQ.map_smul c v

theorem algebraDescend_eval {A : Type} [Ring A] [Algebra Scalars A]
    (P : Submodule Scalars V) (f : A →ₐ[Scalars] Module.End Scalars V)
    (hf : ∀ a v, v ∈ P → f a v ∈ P) (a : A) (v : V) :
    algebraDescend P f hf a (P.mkQ v) = P.mkQ (f a v) := rfl

end

end RossoConstruction

open OMA.S_mo_103813

namespace RossoConstruction

noncomputable section

variable {n : ℕ}

def serreGenerators (positive : Bool) : Fin n → Generator n :=
  if positive then Generator.e else Generator.f

def serreSubmodule (C : Cartan n) : Submodule Scalars (NormalSpace n) :=
  Submodule.span Scalars {v | ∃ (a : Free n) (positive : Bool) (i j : Fin n),
    i ≠ j ∧ ∃ w, v = normalAction C
      (a * serre C (generator ∘ serreGenerators positive) i j) w}

theorem serre_mem (C : Cartan n) (a : Free n) (positive : Bool) (i j : Fin n) (h : i ≠ j)
    (w : NormalSpace n) :
    normalAction C (a * serre C (generator ∘ serreGenerators positive) i j) w ∈
      serreSubmodule C :=
  Submodule.subset_span ⟨a, positive, i, j, h, w, rfl⟩

theorem serreSubmodule_preserved (C : Cartan n) (x : Free n) (v : NormalSpace n)
    (hv : v ∈ serreSubmodule C) : normalAction C x v ∈ serreSubmodule C := by
  have h : serreSubmodule C ≤ (serreSubmodule C).comap (normalAction C x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, positive, i, j, hij, w, rfl⟩
    change normalAction C x
      (normalAction C (a * serre C (generator ∘ serreGenerators positive) i j) w) ∈ serreSubmodule C
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc]
    exact serre_mem C (x * a) positive i j hij w
  exact h hv

def serreAction (C : Cartan n) : Free n →ₐ[Scalars] Module.End Scalars
    (NormalSpace n ⧸ serreSubmodule C) :=
  algebraDescend (serreSubmodule C) (normalAction C) (serreSubmodule_preserved C)

theorem serreAction_eq (C : Cartan n) {x y : Free n} (h : normalAction C x = normalAction C y) :
    serreAction C x = serreAction C y := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (serreSubmodule C).mkQ_surjective z
  change (serreSubmodule C).mkQ (normalAction C x v) =
    (serreSubmodule C).mkQ (normalAction C y v)
  rw [h]

theorem serreAction_zero (C : Cartan n) (positive : Bool) (i j : Fin n) (hij : i ≠ j) :
    serreAction C (serre C (generator ∘ serreGenerators positive) i j) = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (serreSubmodule C).mkQ_surjective z
  change (serreSubmodule C).mkQ
    (normalAction C (serre C (generator ∘ serreGenerators positive) i j) v) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simpa only [one_mul] using serre_mem C 1 positive i j hij v

theorem serreAction_respects (C : Cartan n) {x y : Free n} (h : QuantumRelations C x y) :
    serreAction C x = serreAction C y := by
  cases h with
  | torusOne => exact serreAction_eq C (normalAction_torusOne C)
  | torusMul a b => exact serreAction_eq C (normalAction_torusMul C a b)
  | torusE a i => exact serreAction_eq C (normalAction_torusE C a i)
  | torusF a i => exact serreAction_eq C (normalAction_torusF C a i)
  | commutator i j => exact serreAction_eq C (normalAction_commutator C i j)
  | serreE i j hij =>
    simpa only [map_zero, serreGenerators, if_true] using serreAction_zero C true i j hij
  | serreF i j hij =>
    simpa only [map_zero, serreGenerators, Bool.false_eq_true, if_false] using
      serreAction_zero C false i j hij

def quantumAction (C : Cartan n) : Quantum C →ₐ[Scalars] Module.End Scalars
    (NormalSpace n ⧸ serreSubmodule C) :=
  RingQuot.liftAlgHom Scalars ⟨serreAction C, fun {_ _} h => serreAction_respects C h⟩

def quantumCoordinates (C : Cartan n) : Quantum C →ₗ[Scalars]
    (NormalSpace n ⧸ serreSubmodule C) where
  toFun x := quantumAction C x ((serreSubmodule C).mkQ (normalBasis ([], 0, [])))
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem quantumCoordinates_eval (C : Cartan n) (x : Free n) :
    quantumCoordinates C (RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C) x) =
      (serreSubmodule C).mkQ (normalCoordinates C x) := by
  change quantumAction C (RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C) x)
    ((serreSubmodule C).mkQ (normalBasis ([], 0, []))) = _
  rw [quantumAction, RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

theorem rosso_of_serre_kernels (C : Cartan n) (τ : BorelWord n → BorelWord n → Scalars)
    (hτ : IsDrinfeldPairing C τ)
    (hL : serreSubmodule C ≤ LinearMap.ker (normalForm C τ))
    (hR : ∀ v, serreSubmodule C ≤ LinearMap.ker (normalForm C τ v)) :
    ∃ B : Bilinear Scalars (Quantum C), IsRossoForm C B := by
  let Q := quantumCoordinates C
  let form := bilinearDescend (serreSubmodule C) (normalForm C τ) hL hR
  let B : Bilinear Scalars (Quantum C) :=
    { toFun := fun x => (form (Q x)).comp Q
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change form (Q (x + y)) (Q z) = form (Q x) (Q z) + form (Q y) (Q z)
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro z
        change form (Q (c • x)) (Q z) = c • form (Q x) (Q z)
        rw [map_smul, map_smul]
        rfl }
  refine ⟨B, τ, hτ, ?_⟩
  intro xNeg yNeg xPos yPos a b
  let π := RingQuot.mkAlgHom (S := Scalars) (QuantumRelations C)
  have hp (w p : List (Fin n)) (t : Lattice n) (inverse : Bool) :
      π (freeNegative w * generator (.k t) * freeAntipode inverse p) =
      negativeWord C w * image C (.k t) * antipodeWord C inverse p := by
    simpa only [π, map_mul, quot_freeNegative, quot_freeAntipode, image]
  change form (Q _) (Q _) = _
  rw [← hp xNeg xPos a true, ← hp yNeg yPos b false]
  simp only [Q, π, quantumCoordinates_eval, form, bilinearDescend_eval]
  exact normalForm_word C τ xNeg yNeg xPos yPos a b

end

end RossoConstruction

namespace RossoConstruction

noncomputable section

def quantumInteger (v : Scalars) (r : ℕ) : Scalars :=
  (v ^ r - v⁻¹ ^ r) / (v - v⁻¹)

theorem quantumInteger_add (v : Scalars) (a b : ℕ) :
    quantumInteger v (a + b) = v ^ b * quantumInteger v a + v⁻¹ ^ a * quantumInteger v b := by
  unfold quantumInteger
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, pow_add v, pow_add v⁻¹]
  congr 1
  ring

theorem quantumInteger_one {v : Scalars} (hv : v - v⁻¹ ≠ 0) :
    quantumInteger v 1 = 1 := by
  simp [quantumInteger, hv]

theorem quantumFactorial_succ (v : Scalars) (r : ℕ) :
    quantumFactorial v (r + 1) = quantumFactorial v r * quantumInteger v (r + 1) := by
  simp only [quantumFactorial, quantumInteger, Finset.prod_range_succ]

theorem rootParameter_eq_X_pow {n : ℕ} (C : Cartan n) (i : Fin n) :
    rootParameter C i = (RatFunc.X : Scalars) ^ (2 * C.symmetrizer i) := by
  rw [rootParameter, parameter, pow_mul]

theorem rootParameter_pow_ne_one {n : ℕ} (C : Cartan n) (i : Fin n) {r : ℕ}
    (hr : 0 < r) : rootParameter C i ^ r ≠ 1 := by
  rw [rootParameter_eq_X_pow, ← pow_mul]
  intro h
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ (2 * C.symmetrizer i * r) = 1 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa using h)
  have heval := congrArg (Polynomial.eval 0) hpoly
  have hdegree : 2 * C.symmetrizer i * r ≠ 0 := by
    exact (mul_pos (mul_pos (by decide) (C.positive i)) hr).ne'
  simp [hdegree] at heval

theorem rootParameter_ne_zero {n : ℕ} (C : Cartan n) (i : Fin n) :
    rootParameter C i ≠ 0 := by
  rw [rootParameter_eq_X_pow]
  exact pow_ne_zero _ RatFunc.X_ne_zero

theorem rootParameter_pow_sub_inv_pow_ne_zero {n : ℕ} (C : Cartan n) (i : Fin n) {r : ℕ}
    (hr : 0 < r) : rootParameter C i ^ r - (rootParameter C i)⁻¹ ^ r ≠ 0 := by
  intro h
  let v := rootParameter C i
  have hpow : v ^ r ≠ 0 := pow_ne_zero _ (rootParameter_ne_zero C i)
  apply rootParameter_pow_ne_one C i (r := r + r) (by omega)
  change v ^ (r + r) = 1
  change v ^ r - v⁻¹ ^ r = 0 at h
  rw [pow_add]
  nth_rw 1 [sub_eq_zero.mp h]
  rw [inv_pow, inv_mul_cancel₀ hpow]

theorem quantumInteger_ne_zero {n : ℕ} (C : Cartan n) (i : Fin n) {r : ℕ} (hr : 0 < r) :
    quantumInteger (rootParameter C i) r ≠ 0 := by
  apply div_ne_zero (rootParameter_pow_sub_inv_pow_ne_zero C i hr)
  simpa using rootParameter_pow_sub_inv_pow_ne_zero C i (r := 1) Nat.one_pos

theorem quantumFactorial_ne_zero {n : ℕ} (C : Cartan n) (i : Fin n) (r : ℕ) :
    quantumFactorial (rootParameter C i) r ≠ 0 := by
  induction r with
  | zero => simp [quantumFactorial]
  | succ r ih =>
    rw [quantumFactorial_succ]
    exact mul_ne_zero ih (quantumInteger_ne_zero C i (Nat.succ_pos _))

def symmetricBinomial (v : Scalars) (a b : ℕ) : Scalars :=
  quantumFactorial v (a + b) / (quantumFactorial v a * quantumFactorial v b)

theorem quantumInteger_geometric (v : Scalars) (hv : v ≠ 0) (hd : v - v⁻¹ ≠ 0) (r : ℕ) :
    (∑ t ∈ Finset.range (r + 1), (v ^ 2) ^ t) = v ^ r * quantumInteger v (r + 1) := by
  induction r with
  | zero => simp [quantumInteger_one hd]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hq : quantumInteger v (r + 1 + 1) =
        v ^ (r + 1) + v⁻¹ * quantumInteger v (r + 1) := by
      rw [show r + 1 + 1 = 1 + (r + 1) by omega, quantumInteger_add v 1 (r + 1),
        quantumInteger_one hd, pow_one, mul_one]
    rw [hq, mul_add, ← pow_add, ← pow_mul]
    rw [show r + 1 + (r + 1) = 2 * (r + 1) by omega]
    rw [← mul_assoc, pow_succ v r, mul_assoc (v ^ r), mul_inv_cancel₀ hv, mul_one]
    exact add_comm _ _

theorem sum_adjacent_cancel {M : Type*} [AddCommGroup M] (a b : ℕ → M) (m : ℕ)
    (ha : a m = 0) (hb : b 0 = 0)
    (hc : ∀ r < m, a r + b (r + 1) = 0) :
    (∑ r ∈ Finset.range (m + 1), (a r + b r)) = 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ a, Finset.sum_range_succ' b, ha, hb,
    add_zero, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r hr
  exact hc r (Finset.mem_range.mp hr)

end
end RossoConstruction

namespace RossoConstruction

noncomputable section

variable {n : ℕ}

theorem gram_neg_right (C : Cartan n) (a b : Lattice n) :
    gram C a (-b) = -gram C a b := by
  have h := gram_add_right C a (-b) b
  rw [neg_add_cancel, gram_zero_right] at h
  omega

def weightedDeletion (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → Scalars) :
    List (Fin n) → Scalars
  | [] => 0
  | j :: w => (if i = j then f w else 0) +
      k j * weightedDeletion k i (fun v => f (j :: v)) w

theorem cp_negative_cons (j : Fin n) (w : BorelWord n)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp false (.inl j :: w) f =
      cp false w (fun l r => f (.inl j :: l) r) +
        cp false w (fun l r => f (.inr (-simpleRoot j) :: l) (.inl j :: r)) := by
  rw [cp_cons]
  simp only [letterCoproduct, Bool.false_eq_true, if_false, sumOver, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.singleton_append, List.nil_append, add_zero]

theorem skewCharacter_cp (C : Cartan n) (i : Fin n) (w : List (Fin n))
    (f : BorelWord n → Scalars) :
    cp false (w.map Sum.inl) (fun l r => skewCharacter C i l * f r) =
      elementaryPair C i i *
        weightedDeletion (fun j => parameter ^ gram C (simpleRoot i) (simpleRoot j)) i
          (fun u => f (u.map Sum.inl)) w := by
  induction w generalizing f with
  | nil => simp [cp_nil, weightedDeletion, skewCharacter]
  | cons j w ih =>
    simp only [List.map_cons, cp_negative_cons, skewCharacter, mul_assoc, cp_mul_left,
      cp_counit_left, ih, gram_neg_right, neg_neg, weightedDeletion]
    by_cases h : i = j
    · subst j
      simp only [if_true]
      ring
    · simp only [elementaryPair, h, if_false, zero_mul, add_zero, zero_add]
      ring

def purePair (C : Cartan n) (v w : List (Fin n)) : Scalars :=
  wordPair C (v.map Sum.inl) (w.map Sum.inl)

theorem purePair_nil_left (C : Cartan n) (w : List (Fin n)) :
    purePair C [] w = if w = [] then 1 else 0 := by
  cases w <;> simp [purePair, wordPair_nil_left, eps, torusCharacter]

theorem purePair_cons (C : Cartan n) (i : Fin n) (v w : List (Fin n)) :
    purePair C (i :: v) w = elementaryPair C i i *
      weightedDeletion (fun j => parameter ^ gram C (simpleRoot i) (simpleRoot j)) i
        (purePair C v) w := by
  unfold purePair
  simp only [List.map_cons, wordPair, atomPair, skewCharacter_cp]

def rightSkewCharacter (C : Cartan n) (i : Fin n) : BorelWord n → Scalars
  | [] => 0
  | .inl j :: w => elementaryPair C i j * eps w
  | .inr a :: w => parameter ^ gram C a (simpleRoot i) * rightSkewCharacter C i w

theorem gram_neg_left (C : Cartan n) (a b : Lattice n) :
    gram C (-a) b = -gram C a b := by
  rw [gram_symm C (-a), gram_neg_right, gram_symm C b]

theorem wordPair_singleton_right (C : Cartan n) (i : Fin n) (w : BorelWord n) :
    wordPair C w [.inl i] = rightSkewCharacter C i w := by
  induction w with
  | nil => simp [wordPair_nil_left, eps, torusCharacter, rightSkewCharacter]
  | cons g w ih =>
    cases g with
    | inl j =>
      simp [wordPair, cp_one, letterCoproduct, sumOver, atomPair, skewCharacter,
        wordPair_nil_right, eps, torusCharacter, rightSkewCharacter]
      by_cases h : i = j
      · subst j
        exact Or.inl rfl
      · simp [elementaryPair, h, Ne.symm h]
    | inr a =>
      simp [wordPair, cp_one, letterCoproduct, sumOver, atomPair, chi, torusCharacter,
        rightSkewCharacter, gram_neg_right, ih]

theorem cp_positive_cons (j : Fin n) (w : BorelWord n)
    (f : BorelWord n → BorelWord n → Scalars) :
    cp true (.inl j :: w) f =
      cp true w (fun l r => f (.inl j :: l) (.inr (simpleRoot j) :: r)) +
        cp true w (fun l r => f l (.inl j :: r)) := by
  rw [cp_cons]
  simp only [letterCoproduct, if_true, sumOver, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.singleton_append, List.nil_append, add_zero]

theorem cp_positive_counit_right (w : BorelWord n) (f : BorelWord n → Scalars) :
    cp true w (fun l r => f l * eps r) = f w := by
  induction w generalizing f with
  | nil => simp [cp_nil, eps, torusCharacter]
  | cons g w ih =>
    cases g with
    | inl j =>
      simp only [cp_positive_cons, eps, torusCharacter, one_mul, mul_zero]
      simpa [cp, eps, sumOver_zero] using ih (fun l => f (.inl j :: l))
    | inr a =>
      simp only [cp_cons, letterCoproduct, sumOver, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.singleton_append, eps, torusCharacter, one_mul,
        add_zero]
      exact ih (fun l => f (.inr a :: l))

theorem rightSkewCharacter_cp (C : Cartan n) (i : Fin n) (w : List (Fin n))
    (f : BorelWord n → Scalars) :
    cp true (w.map Sum.inl) (fun l r => f l * rightSkewCharacter C i r) =
      elementaryPair C i i *
        weightedDeletion (fun j => parameter ^ gram C (simpleRoot i) (simpleRoot j)) i
          (fun u => f (u.map Sum.inl)) w := by
  induction w generalizing f with
  | nil => simp [cp_nil, weightedDeletion, rightSkewCharacter]
  | cons j w ih =>
    simp only [List.map_cons, cp_positive_cons, rightSkewCharacter]
    rw [show (fun l r : BorelWord n => f (.inl j :: l) *
          (parameter ^ gram C (simpleRoot j) (simpleRoot i) * rightSkewCharacter C i r)) =
        (fun l r : BorelWord n => parameter ^ gram C (simpleRoot j) (simpleRoot i) *
          (f (.inl j :: l) * rightSkewCharacter C i r)) by
      funext l r; exact mul_left_comm _ _ _]
    rw [show (fun l r : BorelWord n => f l * (elementaryPair C i j * eps r)) =
        (fun l r : BorelWord n => elementaryPair C i j * (f l * eps r)) by
      funext l r; exact mul_left_comm _ _ _]
    rw [cp_mul_left, cp_mul_left, cp_positive_counit_right, ih,
      gram_symm C (simpleRoot j), weightedDeletion]
    by_cases h : i = j
    · subst j
      simp only [if_true, List.map_cons]
      ring
    · simp only [elementaryPair, h, if_false, zero_mul, add_zero, zero_add, List.map_cons]
      ring

theorem purePair_cons_right (C : Cartan n) (i : Fin n) (v w : List (Fin n)) :
    purePair C v (i :: w) = elementaryPair C i i *
      weightedDeletion (fun j => parameter ^ gram C (simpleRoot i) (simpleRoot j)) i
        (fun u => purePair C u w) v := by
  unfold purePair
  rw [List.map_cons, ← List.singleton_append, wordPair_append_right]
  simp only [wordPair_singleton_right, rightSkewCharacter_cp]

theorem purePair_symm (C : Cartan n) (v w : List (Fin n)) :
    purePair C v w = purePair C w v := by
  induction v generalizing w with
  | nil => simp [purePair, wordPair_nil_left, wordPair_nil_right]
  | cons i v ih =>
    rw [purePair_cons, purePair_cons_right]
    rw [show purePair C v = fun u => purePair C u v from funext ih]

theorem gram_root_zpow (C : Cartan n) (i j : Fin n) :
    parameter ^ gram C (simpleRoot i) (simpleRoot j) =
      rootParameter C i ^ C.entries i j := by
  rw [gram_simpleRoot, zpow_mul, zpow_natCast, rootParameter]

theorem antiCoefficient_swap (C : Cartan n) (inverse : Bool) (i j : Fin n)
    (w : List (Fin n)) (a : Lattice n) :
    antiCoefficient C inverse (i :: j :: w) a = antiCoefficient C inverse (j :: i :: w) a := by
  have ha : -simpleRoot j + (-simpleRoot i + a) = -simpleRoot i + (-simpleRoot j + a) := by abel
  cases inverse <;>
    simp only [antiCoefficient, Bool.false_eq_true, if_false, if_true, ← mul_assoc,
      neg_mul_neg, ← zpow_add₀ parameter_nonzero, ha] <;>
    congr 2 <;>
    simp only [gram_add_left, gram_neg_left] <;>
    rw [gram_symm C (simpleRoot i) (simpleRoot j)] <;>
    omega

theorem antiCoefficient_perm (C : Cartan n) (inverse : Bool)
    {v w : List (Fin n)} (h : v.Perm w) (a : Lattice n) :
    antiCoefficient C inverse v a = antiCoefficient C inverse w a := by
  induction h generalizing a with
  | nil => rfl
  | cons i _ ih =>
    simp only [antiCoefficient, ih]
  | swap i j w => exact antiCoefficient_swap C inverse j i w a
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)

def serreCoeff (v : Scalars) (a b : ℕ) : Scalars :=
  (-1 : Scalars) ^ b * (quantumFactorial v a * quantumFactorial v b)⁻¹

theorem serreCoeff_left (v : Scalars) (hf : ∀ r, quantumFactorial v r ≠ 0)
    (a b : ℕ) :
    serreCoeff v (a + 1) b * quantumInteger v (a + 1) = serreCoeff v a b := by
  have hq : quantumInteger v (a + 1) ≠ 0 := by
    intro h
    exact hf (a + 1) (by rw [quantumFactorial_succ, h, mul_zero])
  unfold serreCoeff
  rw [quantumFactorial_succ v a]
  field_simp

theorem serreCoeff_right (v : Scalars) (hf : ∀ r, quantumFactorial v r ≠ 0)
    (a b : ℕ) :
    serreCoeff v a (b + 1) * quantumInteger v (b + 1) = -serreCoeff v a b := by
  have hq : quantumInteger v (b + 1) ≠ 0 := by
    intro h
    exact hf (b + 1) (by rw [quantumFactorial_succ, h, mul_zero])
  unfold serreCoeff
  rw [quantumFactorial_succ v b, pow_succ]
  field_simp
  <;> ring

theorem quantumInteger_zero (v : Scalars) : quantumInteger v 0 = 0 := by
  simp [quantumInteger]

theorem serreCoeff_binomial_root (v : Scalars) (hv : v ≠ 0)
    (hf : ∀ r, quantumFactorial v r ≠ 0) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1 + 1),
      serreCoeff v (m + 1 - r) r * (v⁻¹ ^ m) ^ (m + 1 - r) = 0 := by
  let z := v⁻¹ ^ m
  let q := quantumInteger v
  let A := fun r : ℕ => serreCoeff v (m + 1 - r) r * z ^ (m + 1 - r) *
    (v ^ r * q (m + 1 - r))
  let B := fun r : ℕ => serreCoeff v (m + 1 - r) r * z ^ (m + 1 - r) *
    (v⁻¹ ^ (m + 1 - r) * q r)
  have hq : q (m + 1) ≠ 0 := by
    intro h
    exact hf (m + 1) (by rw [quantumFactorial_succ, show quantumInteger v (m + 1) = 0 from h, mul_zero])
  suffices h : (∑ r ∈ Finset.range (m + 1 + 1),
      serreCoeff v (m + 1 - r) r * z ^ (m + 1 - r)) * q (m + 1) = 0 by
    exact (mul_eq_zero.mp h).resolve_right hq
  rw [Finset.sum_mul]
  calc
    _ = ∑ r ∈ Finset.range (m + 1 + 1), (A r + B r) := by
      apply Finset.sum_congr rfl
      intro r hr
      have he : m + 1 - r + r = m + 1 := Nat.sub_add_cancel
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      have hqa := quantumInteger_add v (m + 1 - r) r
      rw [he] at hqa
      change _ * quantumInteger v (m + 1) = _
      rw [hqa]
      simp only [A, B, q, mul_add]
    _ = 0 := by
      apply sum_adjacent_cancel
        (fun r => serreCoeff v (m + 1 - r) r * z ^ (m + 1 - r) * (v ^ r * q (m + 1 - r)))
        (fun r => serreCoeff v (m + 1 - r) r * z ^ (m + 1 - r) * (v⁻¹ ^ (m + 1 - r) * q r))
      · simp [q, quantumInteger_zero]
      · simp [q, quantumInteger_zero]
      · intro r hr
        let a := m - r
        have hma : a + r = m := Nat.sub_add_cancel (by omega)
        have he₁ : m + 1 - r = a + 1 := by dsimp [a]; omega
        have he₂ : m + 1 - (r + 1) = a := by dsimp [a]; omega
        have hz : z * v ^ r = v⁻¹ ^ a := by
          dsimp only [z]
          rw [← hma, pow_add, mul_assoc, inv_pow v r,
            inv_mul_cancel₀ (pow_ne_zero r hv), mul_one]
        simp only [he₁, he₂, q]
        rw [show serreCoeff v (a + 1) r * z ^ (a + 1) *
              (v ^ r * quantumInteger v (a + 1)) =
            (serreCoeff v (a + 1) r * quantumInteger v (a + 1)) *
              (z ^ a * (z * v ^ r)) by rw [pow_succ]; ring,
          show serreCoeff v a (r + 1) * z ^ a * (v⁻¹ ^ a * quantumInteger v (r + 1)) =
            (serreCoeff v a (r + 1) * quantumInteger v (r + 1)) *
              (z ^ a * v⁻¹ ^ a) by ring,
          serreCoeff_left v hf, serreCoeff_right v hf, hz, neg_mul, add_neg_cancel]

theorem quantumInteger_inv (v : Scalars) (hv : v ≠ 0) (r : ℕ) :
    quantumInteger v⁻¹ r = quantumInteger v r := by
  simp only [quantumInteger, inv_inv]
  rw [← neg_sub (v ^ r), ← neg_sub v, neg_div_neg_eq]

theorem quantumFactorial_inv (v : Scalars) (hv : v ≠ 0) (r : ℕ) :
    quantumFactorial v⁻¹ r = quantumFactorial v r := by
  induction r with
  | zero => simp [quantumFactorial]
  | succ r ih => rw [quantumFactorial_succ, quantumFactorial_succ, ih, quantumInteger_inv v hv]

def serreWord (i j : Fin n) (a b : ℕ) : List (Fin n) :=
  List.replicate a i ++ j :: List.replicate b i

def deletion {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → M) :
    List (Fin n) → M
  | [] => 0
  | j :: w => (if i = j then f w else 0) +
      k j • deletion k i (fun v => f (j :: v)) w

theorem deletion_scalar (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → Scalars)
    (w : List (Fin n)) : deletion k i f w = weightedDeletion k i f w := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih => simp only [deletion, weightedDeletion, smul_eq_mul, ih]

theorem deletion_append {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → M) (x y : List (Fin n)) :
    deletion k i f (x ++ y) =
      deletion k i (fun v => f (v ++ y)) x +
        (x.map k).prod • deletion k i (fun v => f (x ++ v)) y := by
  induction x generalizing f with
  | nil => simp [deletion]
  | cons j x ih =>
    simp only [List.cons_append, deletion, ih, List.map_cons, List.prod_cons,
      smul_add, mul_smul, add_assoc]

theorem deletion_replicate_of_ne {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) {i j : Fin n} (h : i ≠ j) (f : List (Fin n) → M) (r : ℕ) :
    deletion k i f (List.replicate r j) = 0 := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, deletion, h, ih]

theorem deletion_replicate_succ {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → M) (r : ℕ) :
    deletion k i f (List.replicate (r + 1) i) =
      (∑ t ∈ Finset.range (r + 1), k i ^ t) • f (List.replicate r i) := by
  induction r generalizing f with
  | zero => simp [deletion]
  | succ r ih =>
    have hs :
        (∑ t ∈ Finset.range (r + 1 + 1), k i ^ t) =
          1 + k i * ∑ t ∈ Finset.range (r + 1), k i ^ t := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum, add_comm]
    rw [hs, List.replicate_succ, deletion, if_pos rfl, ih, add_smul, one_smul, mul_smul]
    rw [← List.replicate_succ]

theorem deletion_middle_i {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) {i j : Fin n} (h : i ≠ j) (f : List (Fin n) → M) (a b : ℕ) :
    deletion k i f (serreWord i j a b) =
      (if a = 0 then 0 else (∑ t ∈ Finset.range a, k i ^ t) • f (serreWord i j (a - 1) b)) +
      (if b = 0 then 0 else (k i ^ a * k j * ∑ t ∈ Finset.range b, k i ^ t) •
        f (serreWord i j a (b - 1))) := by
  simp only [serreWord, deletion_append, List.map_replicate, List.prod_replicate,
    deletion, if_neg h, zero_add]
  cases a <;> cases b <;>
    simp only [deletion_replicate_succ, List.replicate_zero, deletion, List.nil_append,
      Finset.range_zero, Finset.sum_empty, zero_smul, smul_zero, zero_add, add_zero,
      pow_zero, one_mul, Nat.reduceSub, Nat.succ_sub_one, Nat.succ_ne_zero, if_false,
      if_true, mul_smul, one_smul]

theorem deletion_middle_j {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) {i j : Fin n} (h : j ≠ i) (f : List (Fin n) → M) (a b : ℕ) :
    deletion k j f (serreWord i j a b) = k i ^ a • f (List.replicate (a + b) i) := by
  rw [serreWord, deletion_append, deletion_replicate_of_ne k h]
  simp only [zero_add, List.map_replicate, List.prod_replicate, deletion,
    if_true, deletion_replicate_of_ne k h, smul_zero, add_zero, List.replicate_add]

theorem deletion_middle_other {M : Type*} [AddCommGroup M] [Module Scalars M]
    (k : Fin n → Scalars) {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j)
    (f : List (Fin n) → M) (a b : ℕ) :
    deletion k l f (serreWord i j a b) = 0 := by
  rw [serreWord, deletion_append, deletion_replicate_of_ne k hi]
  simp only [deletion, if_neg hj, deletion_replicate_of_ne k hi, smul_zero, add_zero]

theorem deletion_serre {M : Type*} [AddCommGroup M] [Module Scalars M]
    (v : Scalars) (hv : v ≠ 0) (hd : v - v⁻¹ ≠ 0)
    (hf : ∀ r, quantumFactorial v r ≠ 0)
    (k : Fin n → Scalars) (i j l : Fin n) (hij : i ≠ j) (m : ℕ)
    (hi : l = i → k i = v ^ 2 ∧ k j = v⁻¹ ^ m)
    (hj : l = j → k i = v⁻¹ ^ m)
    (f : List (Fin n) → M) :
    ∑ r ∈ Finset.range (m + 1 + 1), serreCoeff v (m + 1 - r) r •
      deletion k l f (serreWord i j (m + 1 - r) r) = 0 := by
  by_cases il : l = i
  · subst l
    obtain ⟨hki, hkj⟩ := hi rfl
    simp only [deletion_middle_i k hij, smul_add]
    let A := fun r : ℕ =>
      serreCoeff v (m + 1 - r) r •
        (if m + 1 - r = 0 then 0 else
          (∑ t ∈ Finset.range (m + 1 - r), k i ^ t) • f (serreWord i j (m + 1 - r - 1) r))
    let B := fun r : ℕ =>
      serreCoeff v (m + 1 - r) r •
        (if r = 0 then 0 else
          (k i ^ (m + 1 - r) * k j * ∑ t ∈ Finset.range r, k i ^ t) •
            f (serreWord i j (m + 1 - r) (r - 1)))
    change (∑ r ∈ Finset.range (m + 1 + 1), (A r + B r)) = 0
    apply sum_adjacent_cancel A B
    · simp [A]
    · simp [B]
    · intro r hr
      let a := m - r
      have ha : a + r = m := Nat.sub_add_cancel (by omega)
      have he₁ : m + 1 - r = a + 1 := by dsimp [a]; omega
      have he₂ : m + 1 - (r + 1) = a := by dsimp [a]; omega
      have hepow : (v ^ 2) ^ a * v⁻¹ ^ m * v ^ r = v ^ a := by
        rw [← ha, pow_add, mul_assoc ((v ^ 2) ^ a), mul_assoc ((v⁻¹) ^ a),
          inv_pow v r, inv_mul_cancel₀ (pow_ne_zero r hv), mul_one]
        rw [pow_right_comm v 2 a, pow_two (v ^ a), inv_pow v a, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero a hv), mul_one]
      simp only [A, B, he₁, he₂, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
        hki, hkj, smul_smul, quantumInteger_geometric v hv hd]
      rw [← mul_assoc ((v ^ 2) ^ a * v⁻¹ ^ m), hepow]
      rw [mul_left_comm (serreCoeff v (a + 1) r), mul_left_comm (serreCoeff v a (r + 1)),
        serreCoeff_left v hf, serreCoeff_right v hf, mul_neg, neg_smul, add_neg_cancel]
  · by_cases jl : l = j
    · subst l
      have hk := hj rfl
      simp only [deletion_middle_j k hij.symm, hk, smul_smul]
      have he (r : ℕ) (hr : r ∈ Finset.range (m + 1 + 1)) :
          m + 1 - r + r = m + 1 := Nat.sub_add_cancel
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      rw [Finset.sum_congr rfl (fun r hr => by rw [he r hr])]
      rw [← Finset.sum_smul, serreCoeff_binomial_root v hv hf, zero_smul]
    · simp [deletion_middle_other k il jl]

def serreLength (C : Cartan n) (i j : Fin n) : ℕ := (1 - C.entries i j).toNat

def deletionWeight (C : Cartan n) (a : Lattice n) (j : Fin n) : Scalars :=
  parameter ^ gram C a (simpleRoot j)

theorem serreLength_eq (C : Cartan n) {i j : Fin n} (hij : i ≠ j) :
    serreLength C i j = (-C.entries i j).toNat + 1 := by
  have h := C.offDiagonal i j hij
  unfold serreLength
  omega

theorem deletion_cartan {M : Type*} [AddCommGroup M] [Module Scalars M]
    (C : Cartan n) (i j l : Fin n) (hij : i ≠ j) (positive : Bool)
    (f : List (Fin n) → M) :
    ∑ r ∈ Finset.range (serreLength C i j + 1),
      serreCoeff (rootParameter C i) (serreLength C i j - r) r •
        deletion (deletionWeight C (if positive then simpleRoot l else -simpleRoot l))
          l f (serreWord i j (serreLength C i j - r) r) = 0 := by
  let m := (-C.entries i j).toNat
  let q := rootParameter C i
  let v := if positive then q else q⁻¹
  have hq : q ≠ 0 := rootParameter_ne_zero C i
  have hqd : q - q⁻¹ ≠ 0 := by
    simpa only [pow_one] using rootParameter_pow_sub_inv_pow_ne_zero C i Nat.one_pos
  have hv : v ≠ 0 := by cases positive <;> simp [v, hq]
  have hd : v - v⁻¹ ≠ 0 := by
    cases positive
    · simpa only [v, Bool.false_eq_true, if_false, inv_inv, sub_ne_zero] using (sub_ne_zero.mp hqd).symm
    · simpa [v] using hqd
  have hfq : ∀ r, quantumFactorial v r = quantumFactorial q r := by
    intro r
    cases positive <;> simp [v, quantumFactorial_inv q hq]
  have hf (r : ℕ) : quantumFactorial v r ≠ 0 :=
    (hfq r).trans_ne (quantumFactorial_ne_zero C i r)
  have he : C.entries i j = -(m : ℤ) := by
    have h := C.offDiagonal i j hij
    dsimp [m]
    omega
  have hdiag : deletionWeight C (if positive then simpleRoot i else -simpleRoot i) i =
      v ^ 2 := by
    cases positive <;>
      simp [deletionWeight, gram_neg_left, gram_root_zpow, zpow_neg, C.diagonal,
        v, q, inv_pow]
  have hoff : deletionWeight C (if positive then simpleRoot i else -simpleRoot i) j =
      v⁻¹ ^ m := by
    cases positive <;>
      simp [deletionWeight, gram_neg_left, gram_root_zpow, he, zpow_neg, v, q, inv_pow]
  have hoff' : deletionWeight C (if positive then simpleRoot j else -simpleRoot j) i =
      v⁻¹ ^ m := by
    have hh : gram C (simpleRoot j) (simpleRoot i) =
        gram C (simpleRoot i) (simpleRoot j) := gram_symm C _ _
    cases positive <;> simp_all only [deletionWeight, Bool.false_eq_true, if_false,
      if_true, gram_neg_left, hh]
  rw [serreLength_eq C hij]
  have hc (a b : ℕ) : serreCoeff q a b = serreCoeff v a b := by simp [serreCoeff, hfq]
  change ∑ r ∈ Finset.range (m + 1 + 1), serreCoeff q (m + 1 - r) r • _ = 0
  simp only [hc]
  exact deletion_serre v hv hd hf _ i j l hij m
    (fun h => by subst l; exact ⟨hdiag, hoff⟩)
    (fun h => by subst l; exact hoff') f

theorem deletion_map {M N : Type*} [AddCommGroup M] [Module Scalars M]
    [AddCommGroup N] [Module Scalars N] (e : M →ₗ[Scalars] N)
    (k : Fin n → Scalars) (i : Fin n) (f : List (Fin n) → M) (w : List (Fin n)) :
    e (deletion k i f w) = deletion k i (fun u => e (f u)) w := by
  induction w generalizing f with
  | nil => simp [deletion]
  | cons j w ih =>
    simp only [deletion, map_add, map_smul, ih]
    congr 1
    split <;> simp_all

def wordOperator {A : Type*} [Monoid A] (g : Fin n → A) (w : List (Fin n)) : A :=
  (w.map g).prod

theorem wordOperator_append {A : Type*} [Monoid A] (g : Fin n → A) (u w : List (Fin n)) :
    wordOperator g (u ++ w) = wordOperator g u * wordOperator g w := by
  simp [wordOperator]

theorem wordOperator_serreWord {A : Type*} [Monoid A] (g : Fin n → A)
    (i j : Fin n) (a b : ℕ) :
    wordOperator g (serreWord i j a b) = g i ^ a * g j * g i ^ b := by
  simp only [serreWord, wordOperator, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, List.map_cons, List.prod_cons, mul_assoc]

def serreOperator {A : Type*} [AddCommGroup A] [Monoid A] [Module Scalars A]
    (C : Cartan n) (g : Fin n → A) (i j : Fin n) : A :=
  ∑ r ∈ Finset.range (serreLength C i j + 1),
    serreCoeff (rootParameter C i) (serreLength C i j - r) r •
      wordOperator g (serreWord i j (serreLength C i j - r) r)

theorem normalAction_serre (C : Cartan n) (positive : Bool) (i j : Fin n) :
    normalAction C (serre C (generator ∘ serreGenerators positive) i j) =
      serreOperator C (if positive then normalE C else normalF) i j := by
  cases positive <;>
    simp [serre, serreOperator, serreLength, serreGenerators, serreCoeff,
      wordOperator_serreWord, normalAction_generator]

section Operators

variable {A : Type*} [Ring A] [Algebra Scalars A]

theorem commutator_word (g : Fin n → A) (x kp km : A) (l : Fin n)
    (k k' : Fin n → Scalars) (d : Scalars)
    (h : ∀ j, x * g j - g j * x = if l = j then d • (kp - km) else 0)
    (hp : ∀ j, g j * kp = k j • (kp * g j))
    (hm : ∀ j, g j * km = k' j • (km * g j))
    (w : List (Fin n)) :
    x * wordOperator g w - wordOperator g w * x =
      d • (kp * deletion k l (wordOperator g) w -
        km * deletion k' l (wordOperator g) w) := by
  induction w with
  | nil => simp [wordOperator, deletion]
  | cons j w ih =>
    have hprod : wordOperator g (j :: w) = g j * wordOperator g w := rfl
    have hsplit :
        x * (g j * wordOperator g w) - (g j * wordOperator g w) * x =
          (x * g j - g j * x) * wordOperator g w +
            g j * (x * wordOperator g w - wordOperator g w * x) := by noncomm_ring
    have hmap (s : Fin n → Scalars) :
        deletion s l (fun u => wordOperator g (j :: u)) w =
          g j * deletion s l (wordOperator g) w := by
      exact (deletion_map (Algebra.lmul Scalars A (g j)) s l (wordOperator g) w).symm
    have hc (K D : A) (c : Scalars) (hK : g j * K = c • (K * g j)) :
        g j * (K * D) = K * (c • (g j * D)) := by
      rw [← mul_assoc, hK, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [hprod, hsplit, h, ih]
    simp only [deletion, hmap]
    rw [mul_smul_comm, mul_sub, hc _ _ _ (hp j), hc _ _ _ (hm j)]
    by_cases hlj : l = j <;>
      simp only [hlj, if_true, if_false, mul_zero, zero_mul, zero_add, smul_mul_assoc,
        sub_mul, mul_add, smul_add, smul_sub] <;> abel

theorem serreOperator_commute (C : Cartan n) (g : Fin n → A) (x kp km : A) (i j l : Fin n)
    (hij : i ≠ j) (positive : Bool) (d : Scalars)
    (h : ∀ t, x * g t - g t * x = if l = t then d • (kp - km) else 0)
    (hp : ∀ t, g t * kp = deletionWeight C (if positive then simpleRoot l else -simpleRoot l) t •
      (kp * g t))
    (hm : ∀ t, g t * km = deletionWeight C (if !positive then simpleRoot l else -simpleRoot l) t •
      (km * g t)) :
    x * serreOperator C g i j = serreOperator C g i j * x := by
  apply sub_eq_zero.mp
  unfold serreOperator
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub,
    commutator_word g x kp km l _ _ d h hp hm]
  simp only [smul_comm _ d, ← Finset.smul_sum, smul_sub, ← mul_smul_comm,
    Finset.sum_sub_distrib, ← Finset.mul_sum, deletion_cartan C i j l hij,
    mul_zero, sub_self, smul_zero]

end Operators

section ContextPairing

variable {M : Type*} [AddCommGroup M] [Module Scalars M]

def deletionFunctional (k : Fin n → Scalars) (i : Fin n) (w : List (Fin n)) :
    (List (Fin n) → M) →ₗ[Scalars] M where
  toFun f := deletion k i f w
  map_add' f g := by
    induction w generalizing f g with
    | nil => simp [deletion]
    | cons j w ih =>
      have h := ih (fun v => f (j :: v)) (fun v => g (j :: v))
      change deletion k i (fun v => f (j :: v) + g (j :: v)) w = _ at h
      simp only [deletion, Pi.add_apply, h, smul_add]
      split <;> abel
  map_smul' c f := by
    induction w generalizing f with
    | nil => simp [deletion]
    | cons j w ih =>
      have h := ih (fun v => f (j :: v))
      change deletion k i (fun v => c • f (j :: v)) w = c • _ at h
      simp only [deletion, h, RingHom.id_apply, Pi.smul_apply, smul_add]
      rw [smul_comm (k j) c]
      split <;> simp

theorem deletion_sum (k : Fin n → Scalars) (i : Fin n) (w : List (Fin n))
    (s : Finset ℕ) (c : ℕ → Scalars) (f : ℕ → List (Fin n) → M) :
    ∑ r ∈ s, c r • deletion k i (f r) w =
      deletion k i (fun u => ∑ r ∈ s, c r • f r u) w := by
  have h : (∑ r ∈ s, c r • f r) = fun u => ∑ r ∈ s, c r • f r u := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply]
  change ∑ r ∈ s, c r • deletionFunctional k i w (f r) =
    deletionFunctional k i w _
  rw [← h, map_sum]
  simp only [map_smul]

theorem deletion_serre_context (C : Cartan n) (i j l : Fin n) (hij : i ≠ j)
    (u v : List (Fin n)) (f : List (Fin n) → M) :
    let m := serreLength C i j
    let k := deletionWeight C (simpleRoot l)
    (∑ r ∈ Finset.range (m + 1), serreCoeff (rootParameter C i) (m-r) r •
      deletion k l f (u ++ (serreWord i j (m-r) r ++ v))) =
      deletion k l (fun u' => ∑ r ∈ Finset.range (m + 1),
        serreCoeff (rootParameter C i) (m-r) r • f (u' ++ (serreWord i j (m-r) r ++ v))) u +
      ((u.map k).prod * (k i ^ m * k j)) •
        deletion k l (fun v' => ∑ r ∈ Finset.range (m + 1),
          serreCoeff (rootParameter C i) (m-r) r • f (u ++ (serreWord i j (m-r) r ++ v'))) v := by
  dsimp only
  let m := serreLength C i j
  let k := deletionWeight C (simpleRoot l)
  let s := Finset.range (m + 1)
  let c := fun r => serreCoeff (rootParameter C i) (m-r) r
  let w := fun r => serreWord i j (m-r) r
  change (∑ r ∈ s, c r • deletion k l f (u ++ (w r ++ v))) = _
  have hw (r : ℕ) (hr : r ∈ s) : (List.map k (w r)).prod = k i ^ m * k j := by
    have he : m-r+r = m := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    simp only [w, serreWord, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons]
    rw [mul_left_comm (k i ^ (m-r)), ← pow_add, he, mul_comm]
  have hx (r : ℕ) (hr : r ∈ s) :
      c r • deletion k l f (u ++ (w r ++ v)) =
        c r • deletion k l (fun u' => f (u' ++ (w r ++ v))) u +
        (u.map k).prod • (c r • deletion k l (fun w' => f (u ++ (w' ++ v))) (w r)) +
        ((u.map k).prod * (k i ^ m * k j)) •
          (c r • deletion k l (fun v' => f (u ++ (w r ++ v'))) v) := by
    rw [deletion_append, deletion_append, hw r hr]
    simp only [smul_add, mul_smul, ← add_assoc]
    congr 1
    · congr 1
      exact smul_comm _ _ _
    · simp only [← mul_smul]
      congr 1
      ring
  rw [Finset.sum_congr rfl hx]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [deletion_sum, ← Finset.smul_sum, ← Finset.smul_sum, deletion_sum]
  have hz : ∑ r ∈ s, c r • deletion k l (fun w' => f (u ++ (w' ++ v))) (w r) = 0 :=
    deletion_cartan C i j l hij true _
  rw [hz, smul_zero, add_zero]

end ContextPairing

theorem purePair_serre_context (C : Cartan n) (i j : Fin n) (hij : i ≠ j)
    (z u v : List (Fin n)) :
    let m := serreLength C i j
    ∑ r ∈ Finset.range (m + 1), serreCoeff (rootParameter C i) (m-r) r *
      purePair C z (u ++ (serreWord i j (m-r) r ++ v)) = 0 := by
  induction z generalizing u v with
  | nil =>
    have hn (a b : ℕ) : u ++ (serreWord i j a b ++ v) ≠ [] := by
      simp [serreWord]
    simp only [purePair_nil_left, hn, if_false, mul_zero, Finset.sum_const_zero]
  | cons l z ih =>
    simp only [purePair_cons, ← deletion_scalar, mul_left_comm _ (elementaryPair C l l),
      ← Finset.mul_sum]
    have h := deletion_serre_context C i j l hij u v (purePair C z)
    dsimp only at h
    rw [show (fun t => parameter ^ gram C (simpleRoot l) (simpleRoot t)) =
      deletionWeight C (simpleRoot l) by rfl]
    simp only [smul_eq_mul] at h
    rw [h]
    have hz₁ (t : List (Fin n)) :
        ∑ r ∈ Finset.range (serreLength C i j + 1),
          serreCoeff (rootParameter C i) (serreLength C i j-r) r *
            purePair C z (t ++ (serreWord i j (serreLength C i j-r) r ++ v)) = 0 :=
      ih t v
    have hz₂ (t : List (Fin n)) :
        ∑ r ∈ Finset.range (serreLength C i j + 1),
          serreCoeff (rootParameter C i) (serreLength C i j-r) r *
            purePair C z (u ++ (serreWord i j (serreLength C i j-r) r ++ t)) = 0 :=
      ih u t
    simp only [hz₁, hz₂]
    have hd (w : List (Fin n)) :
        deletion (deletionWeight C (simpleRoot l)) l (fun _ => (0 : Scalars)) w = 0 := by
      induction w with
      | nil => rfl
      | cons j w ih => simp [deletion, ih]
    simp [hd]

theorem serreWord_reverse (i j : Fin n) (a b : ℕ) :
    (serreWord i j a b).reverse = serreWord i j b a := by
  simp [serreWord, List.reverse_append, List.reverse_cons, List.append_assoc]

theorem serreCoeff_flip (v : Scalars) (a b : ℕ) :
    serreCoeff v b a = (-1 : Scalars) ^ (a + b) * serreCoeff v a b := by
  rw [serreCoeff, serreCoeff, pow_add, mul_assoc, ← mul_assoc ((-1 : Scalars) ^ b),
    ← pow_add, ← two_mul, pow_mul]
  rw [show (-1 : Scalars) ^ 2 = 1 by norm_num, one_pow, one_mul,
    mul_comm (quantumFactorial v a) (quantumFactorial v b)]

theorem purePair_serre_context_reverse (C : Cartan n) (i j : Fin n) (hij : i ≠ j)
    (z u v : List (Fin n)) :
    let m := serreLength C i j
    ∑ r ∈ Finset.range (m + 1), serreCoeff (rootParameter C i) (m-r) r *
      purePair C z (u ++ (serreWord i j (m-r) r ++ v)).reverse = 0 := by
  dsimp only
  let m := serreLength C i j
  let q := rootParameter C i
  change (∑ r ∈ Finset.range (m + 1), serreCoeff q (m-r) r *
    purePair C z (u ++ (serreWord i j (m-r) r ++ v)).reverse) = 0
  rw [← Finset.sum_range_reflect]
  calc
    _ = ∑ r ∈ Finset.range (m + 1), (-1 : Scalars) ^ m *
        (serreCoeff q (m-r) r * purePair C z
          (v.reverse ++ (serreWord i j (m-r) r ++ u.reverse))) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have he : m + 1 - 1 - r = m-r := by omega
      have he' : m-(m-r) = r := by omega
      have hm : m-r+r = m := by omega
      simp only [he, he', List.reverse_append, serreWord_reverse, List.append_assoc]
      rw [serreCoeff_flip q (m-r) r, hm, mul_assoc]
    _ = 0 := by
      rw [← Finset.mul_sum, purePair_serre_context C i j hij, mul_zero]

theorem normalF_K (C : Cartan n) (a : Lattice n) (j : Fin n) :
    normalF j * normalK C a = deletionWeight C a j • (normalK C a * normalF j) := by
  rw [normalK_F, deletionWeight, smul_smul, ← zpow_add₀ parameter_nonzero,
    add_neg_cancel, zpow_zero, one_smul]

theorem normalE_K (C : Cartan n) (a : Lattice n) (j : Fin n) :
    normalE C j * normalK C a = deletionWeight C (-a) j • (normalK C a * normalE C j) := by
  rw [normalK_E, deletionWeight, gram_neg_left, smul_smul, ← zpow_add₀ parameter_nonzero,
    neg_add_cancel, zpow_zero, one_smul]

theorem normalE_serreF (C : Cartan n) (i j l : Fin n) (hij : i ≠ j) :
    normalE C l * serreOperator C normalF i j = serreOperator C normalF i j * normalE C l := by
  apply serreOperator_commute C normalF (normalE C l) (normalK C (simpleRoot l))
    (normalK C (-simpleRoot l)) i j l hij true (rootParameter C l - (rootParameter C l)⁻¹)⁻¹
  · intro t
    rw [normalE_F, normalCorrection]
  · exact fun t => normalF_K C (simpleRoot l) t
  · exact fun t => normalF_K C (-simpleRoot l) t

theorem normalF_serreE (C : Cartan n) (i j l : Fin n) (hij : i ≠ j) :
    normalF l * serreOperator C (normalE C) i j = serreOperator C (normalE C) i j * normalF l := by
  apply serreOperator_commute C (normalE C) (normalF l) (normalK C (simpleRoot l))
    (normalK C (-simpleRoot l)) i j l hij false (-(rootParameter C l - (rootParameter C l)⁻¹)⁻¹)
  · intro t
    rw [show normalF l * normalE C t - normalE C t * normalF l =
      -(normalE C t * normalF l - normalF l * normalE C t) by abel, normalE_F]
    by_cases h : l = t
    · subst t
      simp only [normalCorrection, if_true]
      apply LinearMap.ext
      intro v
      ext u
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, Finsupp.neg_apply,
        Finsupp.smul_apply, smul_eq_mul, neg_mul]
    · simp only [normalCorrection, if_neg h, if_neg (Ne.symm h)]
      apply LinearMap.ext
      intro v
      ext u
      simp only [LinearMap.neg_apply, LinearMap.zero_apply, Finsupp.neg_apply,
        Finsupp.zero_apply, neg_zero]
  · exact fun t => normalE_K C (simpleRoot l) t
  · intro t
    simpa only [Bool.not_false, if_true, neg_neg] using normalE_K C (-simpleRoot l) t

theorem normalE_word_empty (C : Cartan n) (p t : List (Fin n)) (a : Lattice n) :
    wordOperator (normalE C) p (normalBasis ([], a, t)) =
      parameter ^ (-gram C a (weight p)) • normalBasis ([], a, p ++ t) := by
  induction p with
  | nil => simp [wordOperator, weight, gram_zero_right, Module.End.one_apply]
  | cons j p ih =>
    change normalE C j (wordOperator (normalE C) p (normalBasis ([], a, t))) = _
    rw [ih, map_smul, normalE_basis, raising, smul_smul]
    rw [show weight (j :: p) = simpleRoot j + weight p by rfl, gram_add_right, neg_add,
      zpow_add₀ parameter_nonzero, mul_comm]
    rfl

theorem serreWord_perm (i j : Fin n) (a b : ℕ) :
    (serreWord i j a b).Perm (j :: List.replicate (a+b) i) := by
  simpa only [serreWord, List.cons_append, ← List.replicate_add, Nat.add_comm b a] using
    (List.perm_append_comm (l₁ := List.replicate a i) (l₂ := j :: List.replicate b i))

theorem serreContext_perm (i j : Fin n) (u v : List (Fin n)) {m r : ℕ} (hr : r ≤ m) :
    (u ++ (serreWord i j (m-r) r ++ v)).Perm (u ++ (serreWord i j m 0 ++ v)) := by
  have h₁ := serreWord_perm i j (m-r) r
  rw [Nat.sub_add_cancel hr] at h₁
  have h₂ := serreWord_perm i j m 0
  exact (List.Perm.refl u).append ((h₁.trans h₂.symm).append (List.Perm.refl v))

def insertedWord (positive : Bool) (u v w : List (Fin n)) (a : Lattice n)
    (t : List (Fin n)) : NormalWord n :=
  if positive then (w, a, u ++ (t ++ v)) else (u ++ (t ++ v), a, w)

def contextSerre (C : Cartan n) (positive : Bool) (i j : Fin n)
    (u v w : List (Fin n)) (a : Lattice n) : NormalSpace n :=
  let m := serreLength C i j
  ∑ r ∈ Finset.range (m + 1), serreCoeff (rootParameter C i) (m-r) r •
    normalBasis (insertedWord positive u v w a (serreWord i j (m-r) r))

def serreContextSpace (C : Cartan n) : Submodule Scalars (NormalSpace n) :=
  Submodule.span Scalars {x | ∃ (positive : Bool) (i j : Fin n),
    i ≠ j ∧ ∃ (u v w : List (Fin n)) (a : Lattice n), x = contextSerre C positive i j u v w a}

theorem contextSerre_mem (C : Cartan n) (positive : Bool) (i j : Fin n) (hij : i ≠ j)
    (u v w : List (Fin n)) (a : Lattice n) :
    contextSerre C positive i j u v w a ∈ serreContextSpace C :=
  Submodule.subset_span ⟨positive, i, j, hij, u, v, w, a, rfl⟩

theorem contextSerre_map_mem (C : Cartan n) (L : Module.End Scalars (NormalSpace n))
    (h : ∀ (positive : Bool) (i j : Fin n), i ≠ j →
      ∀ (u v w : List (Fin n)) (a : Lattice n),
        L (contextSerre C positive i j u v w a) ∈ serreContextSpace C)
    (x : NormalSpace n) (hx : x ∈ serreContextSpace C) : L x ∈ serreContextSpace C := by
  have hle : serreContextSpace C ≤ (serreContextSpace C).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨positive, i, j, hij, u, v, w, a, rfl⟩
    exact h positive i j hij u v w a
  exact hle hx

theorem normalF_context (C : Cartan n) (l : Fin n) (positive : Bool) (i j : Fin n)
    (u v w : List (Fin n)) (a : Lattice n) :
    normalF l (contextSerre C positive i j u v w a) =
      if positive then contextSerre C true i j u v (l :: w) a
      else contextSerre C false i j (l :: u) v w a := by
  cases positive <;> simp [contextSerre, insertedWord, normalF_basis, map_sum, List.cons_append]

theorem normalF_context_mem (C : Cartan n) (l : Fin n) (x : NormalSpace n)
    (hx : x ∈ serreContextSpace C) : normalF l x ∈ serreContextSpace C := by
  apply contextSerre_map_mem C (normalF l) _ x hx
  intro positive i j hij u v w a
  rw [normalF_context]
  cases positive
  · exact contextSerre_mem C false i j hij (l :: u) v w a
  · exact contextSerre_mem C true i j hij u v (l :: w) a

theorem normalK_context (C : Cartan n) (b : Lattice n) (positive : Bool) (i j : Fin n)
    (u v w : List (Fin n)) (a : Lattice n) :
    normalK C b (contextSerre C positive i j u v w a) =
      parameter ^ (-gram C b (weight
        (insertedWord positive u v w a (serreWord i j (serreLength C i j) 0)).1)) •
        contextSerre C positive i j u v w (b + a) := by
  let m := serreLength C i j
  have hweight (r : ℕ) (hr : r ≤ m) :
      weight (insertedWord positive u v w a (serreWord i j (m-r) r)).1 =
        weight (insertedWord positive u v w a (serreWord i j m 0)).1 := by
    cases positive
    · exact ((serreContext_perm i j u v hr).map simpleRoot).sum_eq
    · rfl
  unfold contextSerre
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [map_smul]
  have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hweight' := hweight r hr'
  cases positive <;> simp only [insertedWord, Bool.false_eq_true, if_false, if_true, m] at hweight' ⊢ <;>
    simp only [normalK_basis, hweight', smul_comm (serreCoeff _ _ _)]

theorem normalK_context_mem (C : Cartan n) (b : Lattice n) (x : NormalSpace n)
    (hx : x ∈ serreContextSpace C) : normalK C b x ∈ serreContextSpace C := by
  apply contextSerre_map_mem C (normalK C b) _ x hx
  intro positive i j hij u v w a
  rw [normalK_context]
  exact Submodule.smul_mem _ _ (contextSerre_mem C positive i j hij u v w (b + a))

theorem normalCorrection_context_mem (C : Cartan n) (l t : Fin n) (x : NormalSpace n)
    (hx : x ∈ serreContextSpace C) : normalCorrection C l t x ∈ serreContextSpace C := by
  by_cases h : l = t
  · simp only [normalCorrection, h, if_true, LinearMap.smul_apply, LinearMap.sub_apply]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (normalK_context_mem C _ x hx)
      (normalK_context_mem C _ x hx))
  · simp [normalCorrection, h]

theorem normal_mem_of_basis (P : Submodule Scalars (NormalSpace n))
    (f : Module.End Scalars (NormalSpace n)) (h : ∀ u, f (normalBasis u) ∈ P)
    (x : NormalSpace n) : f x ∈ P := by
  have hz : P.mkQ.comp f = 0 := by
    apply Finsupp.lhom_ext
    intro u c
    have hc : Finsupp.single u c = c • normalBasis u := by
      simp [normalBasis, Finsupp.smul_single]
    have hu : P.mkQ (f (normalBasis u)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h u
    simp only [hc, LinearMap.comp_apply, map_smul, hu, smul_zero, LinearMap.zero_apply]
  have hx := DFunLike.congr_fun hz x
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] using hx

theorem normalSerreF_basis (C : Cartan n) (i j : Fin n)
    (u v : List (Fin n)) (a : Lattice n) :
    serreOperator C normalF i j (normalBasis (u, a, v)) =
      contextSerre C false i j [] u v a := by
  simp [serreOperator, contextSerre, insertedWord, LinearMap.sum_apply, LinearMap.smul_apply,
    wordOperator, normalF_prod]

theorem normalSerreF_mem (C : Cartan n) (i j : Fin n) (hij : i ≠ j) (x : NormalSpace n) :
    serreOperator C normalF i j x ∈ serreContextSpace C := by
  apply normal_mem_of_basis _ _ _ x
  rintro ⟨u, a, v⟩
  rw [normalSerreF_basis]
  exact contextSerre_mem C false i j hij [] u v a

theorem normalE_context_neg (C : Cartan n) (l i j : Fin n) (hij : i ≠ j)
    (u v w : List (Fin n)) (a : Lattice n) :
    normalE C l (contextSerre C false i j u v w a) ∈ serreContextSpace C := by
  induction u with
  | nil =>
    rw [← normalSerreF_basis]
    change (normalE C l * serreOperator C normalF i j) (normalBasis (v,a,w)) ∈ _
    rw [normalE_serreF C i j l hij]
    exact normalSerreF_mem C i j hij _
  | cons t u ih =>
    have h := normalF_context C t false i j u v w a
    simp only [Bool.false_eq_true, if_false] at h
    rw [← h]
    have he : normalE C l * normalF t = normalF t * normalE C l + normalCorrection C l t := by
      rw [← normalE_F C l t]
      abel
    have hc := DFunLike.congr_fun he (contextSerre C false i j u v w a)
    simp only [Module.End.mul_apply, LinearMap.add_apply] at hc
    rw [hc]
    exact Submodule.add_mem _ (normalF_context_mem C t _ ih)
      (normalCorrection_context_mem C l t _ (contextSerre_mem C false i j hij u v w a))

theorem normalE_context_pos (C : Cartan n) (l i j : Fin n) (hij : i ≠ j)
    (u v w : List (Fin n)) (a : Lattice n) :
    normalE C l (contextSerre C true i j u v w a) ∈ serreContextSpace C := by
  induction w with
  | nil =>
    have he : normalE C l (contextSerre C true i j u v [] a) =
        parameter ^ (-gram C a (simpleRoot l)) • contextSerre C true i j (l :: u) v [] a := by
      simp only [contextSerre, insertedWord, if_true, map_sum, map_smul, normalE_basis, raising,
        Finset.smul_sum, List.cons_append, smul_comm (serreCoeff _ _ _)]
    rw [he]
    exact Submodule.smul_mem _ _ (contextSerre_mem C true i j hij (l :: u) v [] a)
  | cons t w ih =>
    have h := normalF_context C t true i j u v w a
    simp only [if_true] at h
    rw [← h]
    have he : normalE C l * normalF t = normalF t * normalE C l + normalCorrection C l t := by
      rw [← normalE_F C l t]
      abel
    have hc := DFunLike.congr_fun he (contextSerre C true i j u v w a)
    simp only [Module.End.mul_apply, LinearMap.add_apply] at hc
    rw [hc]
    exact Submodule.add_mem _ (normalF_context_mem C t _ ih)
      (normalCorrection_context_mem C l t _ (contextSerre_mem C true i j hij u v w a))

theorem normalE_context_mem (C : Cartan n) (l : Fin n) (x : NormalSpace n)
    (hx : x ∈ serreContextSpace C) : normalE C l x ∈ serreContextSpace C := by
  apply contextSerre_map_mem C (normalE C l) _ x hx
  intro positive i j hij u v w a
  cases positive
  · exact normalE_context_neg C l i j hij u v w a
  · exact normalE_context_pos C l i j hij u v w a


theorem normalSerreE_empty (C : Cartan n) (i j : Fin n)
    (v : List (Fin n)) (a : Lattice n) :
    serreOperator C (normalE C) i j (normalBasis ([], a, v)) =
      parameter ^ (-gram C a (weight (serreWord i j (serreLength C i j) 0))) •
        contextSerre C true i j [] v [] a := by
  let m := serreLength C i j
  unfold serreOperator contextSerre
  rw [LinearMap.sum_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hp : (serreWord i j (m-r) r).Perm (serreWord i j m 0) := by
    simpa only [List.nil_append, List.append_nil] using serreContext_perm i j [] [] hr'
  have hw : weight (serreWord i j (m-r) r) = weight (serreWord i j m 0) :=
    (hp.map simpleRoot).sum_eq
  simp only [LinearMap.smul_apply, normalE_word_empty, insertedWord, if_true, List.nil_append]
  change _ • parameter ^ (-gram C a (weight (serreWord i j (m-r) r))) • _ = _
  rw [hw, smul_comm (serreCoeff _ _ _)]

theorem normalSerreE_mem (C : Cartan n) (i j : Fin n) (hij : i ≠ j) (x : NormalSpace n) :
    serreOperator C (normalE C) i j x ∈ serreContextSpace C := by
  apply normal_mem_of_basis _ _ _ x
  rintro ⟨u, a, v⟩
  induction u with
  | nil =>
    rw [normalSerreE_empty]
    exact Submodule.smul_mem _ _ (contextSerre_mem C true i j hij [] v [] a)
  | cons t u ih =>
    rw [← normalF_basis]
    change (serreOperator C (normalE C) i j * normalF t) (normalBasis (u,a,v)) ∈ _
    rw [← normalF_serreE C i j t hij]
    exact normalF_context_mem C t _ ih

theorem normalAction_context_mem (C : Cartan n) (a : Free n) :
    ∀ x, x ∈ serreContextSpace C → normalAction C a x ∈ serreContextSpace C := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro x hx
    rw [(normalAction C).commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ hx
  | grade1 g =>
    intro x hx
    change normalAction C (generator g) x ∈ _
    rw [normalAction_generator]
    cases g with
    | e l => exact normalE_context_mem C l x hx
    | f l => exact normalF_context_mem C l x hx
    | k b => exact normalK_context_mem C b x hx
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha x hx) (hb x hx)

theorem serreSubmodule_le_context (C : Cartan n) : serreSubmodule C ≤ serreContextSpace C := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, positive, i, j, hij, w, rfl⟩
  rw [map_mul, Module.End.mul_apply, normalAction_serre]
  apply normalAction_context_mem C a
  cases positive
  · exact normalSerreF_mem C i j hij w
  · exact normalSerreE_mem C i j hij w

def orientedBasisForm (C : Cartan n) (inverse : Bool) (u v : NormalWord n) : Scalars :=
  (antiCoefficient C inverse u.2.2.reverse 0 * antiCoefficient C (!inverse) v.2.2.reverse 0)⁻¹ *
    ((RatFunc.X : Scalars) ^ gram C (u.2.1 + weight u.2.2) (v.2.1 + weight v.2.2) *
      purePair C u.2.2.reverse v.1 * purePair C v.2.2.reverse u.1)

theorem basisForm_oriented (C : Cartan n) (u v : NormalWord n) :
    basisForm C (wordPair C) u v = orientedBasisForm C true u v := rfl

theorem orientedBasisForm_swap (C : Cartan n) (inverse : Bool) (u v : NormalWord n) :
    orientedBasisForm C inverse u v = orientedBasisForm C (!inverse) v u := by
  simp only [orientedBasisForm, Bool.not_not, gram_symm C (u.2.1 + weight u.2.2)]
  rw [mul_comm (antiCoefficient C inverse u.2.2.reverse 0)]
  ring

theorem orientedBasisForm_context (C : Cartan n) (inverse positive : Bool) (i j : Fin n)
    (hij : i ≠ j) (u v w : List (Fin n)) (a : Lattice n) (z : NormalWord n) :
    let m := serreLength C i j
    ∑ r ∈ Finset.range (m + 1), serreCoeff (rootParameter C i) (m-r) r *
      orientedBasisForm C inverse (insertedWord positive u v w a (serreWord i j (m-r) r)) z = 0 := by
  let m := serreLength C i j
  let s := Finset.range (m + 1)
  let c := fun r => serreCoeff (rootParameter C i) (m-r) r
  let p := fun r => u ++ (serreWord i j (m-r) r ++ v)
  let p₀ := u ++ (serreWord i j m 0 ++ v)
  cases positive
  · let k := (antiCoefficient C inverse w.reverse 0 *
        antiCoefficient C (!inverse) z.2.2.reverse 0)⁻¹ *
      ((RatFunc.X : Scalars) ^ gram C (a + weight w) (z.2.1 + weight z.2.2) *
        purePair C w.reverse z.1)
    calc
      _ = ∑ r ∈ s, k * (c r * purePair C z.2.2.reverse (p r)) := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [insertedWord, Bool.false_eq_true, if_false, orientedBasisForm, p, c, k]
        ring
      _ = 0 := by rw [← Finset.mul_sum, purePair_serre_context C i j hij, mul_zero]
  · let k := (antiCoefficient C inverse p₀.reverse 0 *
        antiCoefficient C (!inverse) z.2.2.reverse 0)⁻¹ *
      ((RatFunc.X : Scalars) ^ gram C (a + weight p₀) (z.2.1 + weight z.2.2) *
        purePair C z.2.2.reverse w)
    calc
      _ = ∑ r ∈ s, k * (c r * purePair C z.1 (p r).reverse) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hp : (p r).Perm p₀ := serreContext_perm i j u v hr'
        have hp' : (p r).reverse.Perm p₀.reverse :=
          (List.reverse_perm _).trans (hp.trans (List.reverse_perm _).symm)
        have ha := antiCoefficient_perm C inverse hp' 0
        have hw : weight (p r) = weight p₀ := (hp.map simpleRoot).sum_eq
        change c r * orientedBasisForm C inverse (w,a,p r) z = _
        simp only [orientedBasisForm, hw, ha, purePair_symm C (p r).reverse z.1, k]
        ring
      _ = 0 := by rw [← Finset.mul_sum, purePair_serre_context_reverse C i j hij, mul_zero]

theorem normal_basis_zero {M : Type*} [AddCommGroup M] [Module Scalars M]
    (f : NormalSpace n →ₗ[Scalars] M) (h : ∀ u, f (normalBasis u) = 0) : f = 0 := by
  apply Finsupp.lhom_ext
  intro u c
  have hc : Finsupp.single u c = c • normalBasis u := by
    simp [normalBasis, Finsupp.smul_single]
  simp only [hc, map_smul, h, smul_zero, LinearMap.zero_apply]

theorem contextKernels (C : Cartan n) :
    serreContextSpace C ≤ LinearMap.ker (normalForm C (wordPair C)) ∧
    ∀ v, serreContextSpace C ≤ LinearMap.ker (normalForm C (wordPair C) v) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨positive, i, j, hij, u, v, w, a, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply normal_basis_zero
    intro z
    simp only [contextSerre, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      normalForm_basis, smul_eq_mul, basisForm_oriented]
    exact orientedBasisForm_context C true positive i j hij u v w a z
  · intro x
    apply Submodule.span_le.mpr
    rintro _ ⟨positive, i, j, hij, u, v, w, a, rfl⟩
    let t := contextSerre C positive i j u v w a
    have hz : (normalForm C (wordPair C)).flip t = 0 := by
      apply normal_basis_zero
      intro z
      change normalForm C (wordPair C) (normalBasis z) t = _
      simp only [t, contextSerre, map_sum, map_smul, normalForm_basis, smul_eq_mul,
        basisForm_oriented, orientedBasisForm_swap C true z]
      exact orientedBasisForm_context C false positive i j hij u v w a z
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hz x)

theorem serre_kernels (C : Cartan n) :
    serreSubmodule C ≤ LinearMap.ker (normalForm C (wordPair C)) ∧
      ∀ v, serreSubmodule C ≤ LinearMap.ker (normalForm C (wordPair C) v) :=
  ⟨(serreSubmodule_le_context C).trans (contextKernels C).1,
    fun v => (serreSubmodule_le_context C).trans ((contextKernels C).2 v)⟩

end
end RossoConstruction

private def rankOne : Cartan 1 where
  entries _ _ := 2
  symmetrizer _ := 1
  diagonal _ := rfl
  offDiagonal i j hij := (hij (Subsingleton.elim i j)).elim
  positive _ := by decide
  symmetric _ _ := rfl
  finiteType x hx := by
    have hx0 : x 0 ≠ 0 := by
      intro h
      apply hx
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact h
    simp only [Fin.sum_univ_one, Int.cast_ofNat, Nat.cast_one, one_mul]
    calc
      0 < x 0 * x 0 * 2 := mul_pos (mul_self_pos.mpr hx0) (by norm_num)
      _ = x 0 * 2 * x 0 := by ring
  normalized i := ⟨i, rfl, Relation.ReflTransGen.refl⟩

private theorem rankOne_rootParameter (i : Fin 1) :
    rootParameter rankOne i = parameter := by
  simp [rootParameter, rankOne]

private theorem parameter_sq_sub_one_ne_zero : parameter ^ 2 - 1 ≠ 0 := by
  let p : Polynomial ℚ := Polynomial.X
  have hMap : algebraMap (Polynomial ℚ) Scalars ((p ^ 2) ^ 2 - 1) =
      parameter ^ 2 - 1 := by simp [p, parameter]
  intro h
  have hz : (p ^ 2) ^ 2 - 1 = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by rw [hMap, h, map_zero])
  have he := congrArg (Polynomial.eval 0) hz
  norm_num [p] at he

private theorem parameter_ne_zero : parameter ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero

private theorem parameter_sub_inv_ne_zero : parameter - parameter⁻¹ ≠ 0 := by
  intro h
  have hm := congrArg (fun x : Scalars => x * parameter) h
  apply parameter_sq_sub_one_ne_zero
  simpa [sub_mul, ← pow_two, inv_mul_cancel₀ parameter_ne_zero] using hm

private theorem parameter_pole : (-(parameter - parameter⁻¹)⁻¹).denom.eval 1 = 0 := by
  let p : Polynomial ℚ := Polynomial.X ^ 2
  let q : Polynomial ℚ := p ^ 2 - 1
  have hq : q ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    norm_num [q, p] at he
  have hpMap : algebraMap (Polynomial ℚ) Scalars p = parameter := by
    simp [p, parameter]
  have hqMap : algebraMap (Polynomial ℚ) Scalars q = parameter ^ 2 - 1 := by
    simp [q, hpMap]
  have hf : -(parameter - parameter⁻¹)⁻¹ =
      algebraMap (Polynomial ℚ) Scalars (-p) / algebraMap (Polynomial ℚ) Scalars q := by
    rw [map_neg, hpMap, hqMap]
    apply (eq_div_iff parameter_sq_sub_one_ne_zero).2
    rw [show parameter ^ 2 - 1 = (parameter - parameter⁻¹) * parameter by
      rw [sub_mul, inv_mul_cancel₀ parameter_ne_zero, pow_two]]
    rw [← mul_assoc, neg_mul, inv_mul_cancel₀ parameter_sub_inv_ne_zero, neg_one_mul]
  have he := (RatFunc.num_mul_eq_mul_denom_iff hq).2 hf
  have heval := congrArg (Polynomial.eval 1) he
  simpa [q, p] using heval

private theorem dividedPower_one (g : Fin 1 → Generator 1) (i : Fin 1) :
    dividedPower rankOne g i 1 = image rankOne (g i) := by
  rw [dividedPower, rankOne_rootParameter]
  simp [quantumFactorial, Finset.prod_range_succ, parameter_sub_inv_ne_zero]

private theorem rankOne_torus_zero : image rankOne (.k 0) = 1 := by
  unfold image
  simpa only [map_one] using
    RingQuot.mkAlgHom_rel Scalars (QuantumRelations.torusOne (C := rankOne))

private theorem rankOne_pole (B : Bilinear Scalars (Quantum rankOne))
    (hB : IsRossoForm rankOne B) :
    ∃ x y : integralForm rankOne, (B x.1 y.1).denom.eval 1 = 0 := by
  let i : Fin 1 := 0
  let x := -(integralTorus rankOne (-simpleRoot i) * integralE rankOne i)
  let y := integralF rankOne i
  refine ⟨x, y, ?_⟩
  obtain ⟨τ, hτ, hwords⟩ := hB
  have hτii : τ [.inl i] [.inl i] = -(parameter - parameter⁻¹)⁻¹ := by
    simpa [rankOne_rootParameter] using hτ.2.2.1 i i
  have hτnil : τ [] [] = 1 := by
    simpa [counitWord] using (hτ.2.2.2.1 []).1
  have hpair : B x.1 y.1 = -(parameter - parameter⁻¹)⁻¹ := by
    change B (-(image rankOne (.k (-simpleRoot i)) *
      dividedPower rankOne .e i 1)) (dividedPower rankOne .f i 1) = _
    rw [dividedPower_one, dividedPower_one]
    simpa [negativeWord, antipodeWord, rankOne_torus_zero, gram, hτii, hτnil] using
      hwords [] [i] [i] [] 0 0
  rw [hpair]
  exact parameter_pole

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103813.main) := by
  intro h
  suffices hExists : RossoExists by
    obtain ⟨B, hB⟩ := hExists 1 rankOne
    obtain ⟨B₁, _, hspec⟩ := h hExists 1 rankOne B hB
    obtain ⟨x, y, hpole⟩ := rankOne_pole B hB
    exact (hspec x y).1 hpole
  intro n C
  let τ := RossoConstruction.wordPair C
  have hτ : IsDrinfeldPairing C τ := RossoConstruction.wordPair_isDrinfeldPairing C
  obtain ⟨hL, hR⟩ := RossoConstruction.serre_kernels C
  exact RossoConstruction.rosso_of_serre_kernels C τ hτ hL hR
