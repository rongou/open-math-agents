import OMAStatements.S_mo_90731

namespace OMA.P_mo_90731

open OMA.S_mo_90731

/-!
## Section 1: Rational arithmetic and finite sum helpers
-/

private theorem rat_neg_add (a : Rat) : (-a) + a = 0 := by
  rw [Rat.add_comm]; exact Rat.add_neg_cancel a

private theorem rat_neg_zero : -(0 : Rat) = 0 := by decide
private theorem rat_natCast_one : ((1 : Nat) : Rat) = 1 := rfl
private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide)
  rw [Rat.one_mul] at h
  exact h
private theorem rat_one_div_one : (1 : Rat) / ((1 : Nat) : Rat) = 1 := by
  rw [rat_natCast_one, Rat.div_def, Rat.one_mul]; exact rat_inv_one
private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => a⁻¹ * x) h
  rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact hb h1

private theorem rat_add_left_comm (a b c : Rat) : a + (b + c) = b + (a + c) := by
  rw [← Rat.add_assoc, Rat.add_comm a b, Rat.add_assoc]

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_natCast_ne_zero {n : Nat} (hn : n ≠ 0) : ((n : Nat) : Rat) ≠ 0 := by
  intro h
  have h1 : (n : Int) = (0 : Int) := by
    have := congrArg Rat.num h
    simpa using this
  exact hn (Int.ofNat.inj h1)

private theorem natFact_ne_zero (n : Nat) : natFact n ≠ 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold natFact
    exact Nat.mul_ne_zero (Nat.succ_ne_zero k) ih

private theorem rat_natFact_ne_zero (n : Nat) : ((natFact n : Nat) : Rat) ≠ 0 :=
  rat_natCast_ne_zero (natFact_ne_zero n)

private theorem rat_mul_inv_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : a * (a⁻¹ * b) = b := by
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem rat_inv_mul_cancel_left {a : Rat} (ha : a ≠ 0) (b : Rat) : a⁻¹ * (a * b) = b := by
  rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul]

private theorem ratSum_append (l1 l2 : List Rat) :
    ratSum (l1 ++ l2) = ratSum l1 + ratSum l2 := by
  induction l1 with
  | nil => simp [ratSum, Rat.zero_add]
  | cons a t ih =>
    simp only [List.cons_append, ratSum, ih, Rat.add_assoc]

private theorem ratSum_map_zero {α : Type} (l : List α) :
    ratSum (l.map (fun _ => (0 : Rat))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [ratSum, ih, Rat.add_zero]

private theorem ratSum_congr {α : Type} {l : List α} {f g : α → Rat}
    (h : ∀ x ∈ l, f x = g x) :
    ratSum (l.map f) = ratSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, ratSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem ratSum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    ratSum (l.map (fun x => f x + g x)) = ratSum (l.map f) + ratSum (l.map g) := by
  induction l with
  | nil => simp [ratSum, Rat.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, ratSum, ih]
    rw [Rat.add_assoc, rat_add_left_comm (g a), ← Rat.add_assoc]

private theorem ratSum_map_neg {α : Type} (l : List α) (f : α → Rat) :
    ratSum (l.map (fun x => -(f x))) = -(ratSum (l.map f)) := by
  induction l with
  | nil => exact rat_neg_zero.symm
  | cons a t ih =>
    simp only [List.map_cons, ratSum, ih, Rat.neg_add]

private theorem ratSum_map_sub {α : Type} (l : List α) (f g : α → Rat) :
    ratSum (l.map (fun x => f x - g x)) = ratSum (l.map f) - ratSum (l.map g) := by
  have h1 : (fun x => f x - g x) = (fun x => f x + -(g x)) := by
    funext x; exact Rat.sub_eq_add_neg _ _
  rw [h1, ratSum_map_add, ratSum_map_neg, ← Rat.sub_eq_add_neg]

private theorem ratSum_map_mul_left {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    ratSum (l.map (fun x => c * f x)) = c * ratSum (l.map f) := by
  induction l with
  | nil => simp [ratSum, Rat.mul_zero]
  | cons a t ih =>
    simp only [List.map_cons, ratSum, ih, Rat.mul_add]

private theorem ratSum_map_mul_right {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    ratSum (l.map (fun x => f x * c)) = ratSum (l.map f) * c := by
  induction l with
  | nil => simp [ratSum, Rat.zero_mul]
  | cons a t ih =>
    simp only [List.map_cons, ratSum, ih, Rat.add_mul]

private theorem ratSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Rat) :
    ratSum ((l.flatMap g).map f) = ratSum (l.map (fun a => ratSum ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, ratSum_append, List.map_cons, ratSum, ih]

private theorem ratSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Rat) :
    ratSum (la.map (fun a => ratSum (lb.map (fun b => f a b)))) =
    ratSum (lb.map (fun b => ratSum (la.map (fun a => f a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, ratSum]
    symm
    exact ratSum_map_zero lb
  | cons a t ih =>
    simp only [List.map_cons, ratSum, ih]
    rw [← ratSum_map_add]

private theorem ratSum_map_comp {α β : Type} (l : List α) (g : α → β) (f : β → Rat) :
    ratSum ((l.map g).map f) = ratSum (l.map (fun x => f (g x))) := by
  rw [List.map_map]; rfl

private theorem ratSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Rat}
    (h : ∀ x ∈ l, f x = 0) : ratSum (l.map f) = 0 := by
  rw [ratSum_congr h, ratSum_map_zero]

/-!
## Section 2: FPS ring axioms, finite sums, and order filtration
-/

private theorem fps_ext {f g : FPS} (h : ∀ w, f w = g w) : f = g := funext h

private theorem fpsAdd_comm (f g : FPS) : fpsAdd f g = fpsAdd g f :=
  fps_ext (fun w => Rat.add_comm (f w) (g w))

private theorem fpsAdd_assoc (f g h : FPS) : fpsAdd (fpsAdd f g) h = fpsAdd f (fpsAdd g h) :=
  fps_ext (fun w => Rat.add_assoc (f w) (g w) (h w))

private theorem fpsAdd_zero (f : FPS) : fpsAdd f fpsZero = f :=
  fps_ext (fun w => Rat.add_zero (f w))

private theorem fpsZero_add (f : FPS) : fpsAdd fpsZero f = f :=
  fps_ext (fun w => Rat.zero_add (f w))

private theorem fpsAdd_neg (f : FPS) : fpsAdd f (fpsNeg f) = fpsZero :=
  fps_ext (fun w => Rat.add_neg_cancel (f w))

private theorem fpsNeg_add (f : FPS) : fpsAdd (fpsNeg f) f = fpsZero :=
  fps_ext (fun w => rat_neg_add (f w))

private theorem fpsSub_eq_add_neg (f g : FPS) : fpsSub f g = fpsAdd f (fpsNeg g) :=
  fps_ext (fun w => Rat.sub_eq_add_neg (f w) (g w))

private theorem fpsSub_self (f : FPS) : fpsSub f f = fpsZero :=
  fps_ext (fun w => rat_sub_self (f w))

private theorem fpsNeg_zero : fpsNeg fpsZero = fpsZero :=
  fps_ext (fun _ => rat_neg_zero)

private theorem fpsNeg_neg (f : FPS) : fpsNeg (fpsNeg f) = f :=
  fps_ext (fun w => Rat.neg_neg (f w))

private theorem fpsNeg_add_dist (f g : FPS) : fpsNeg (fpsAdd f g) = fpsAdd (fpsNeg f) (fpsNeg g) :=
  fps_ext (fun w => Rat.neg_add (a := f w) (b := g w))

private theorem fpsSmul_zero (c : Rat) : fpsSmul c fpsZero = fpsZero :=
  fps_ext (fun _ => Rat.mul_zero c)

private theorem fpsZero_smul (f : FPS) : fpsSmul 0 f = fpsZero :=
  fps_ext (fun w => Rat.zero_mul (f w))

private theorem fpsOne_smul (f : FPS) : fpsSmul 1 f = f :=
  fps_ext (fun w => Rat.one_mul (f w))

private theorem fpsSmul_smul (c d : Rat) (f : FPS) :
    fpsSmul c (fpsSmul d f) = fpsSmul (c * d) f :=
  fps_ext (fun w => (Rat.mul_assoc c d (f w)).symm)

private theorem fpsSmul_add (c : Rat) (f g : FPS) :
    fpsSmul c (fpsAdd f g) = fpsAdd (fpsSmul c f) (fpsSmul c g) :=
  fps_ext (fun w => Rat.mul_add c (f w) (g w))

private theorem fpsAdd_smul (c d : Rat) (f : FPS) :
    fpsSmul (c + d) f = fpsAdd (fpsSmul c f) (fpsSmul d f) :=
  fps_ext (fun w => Rat.add_mul c d (f w))

private theorem fpsSmul_neg (c : Rat) (f : FPS) :
    fpsSmul c (fpsNeg f) = fpsNeg (fpsSmul c f) :=
  fps_ext (fun w => Rat.mul_neg c (f w))

private theorem fpsNeg_smul (c : Rat) (f : FPS) :
    fpsSmul (-c) f = fpsNeg (fpsSmul c f) :=
  fps_ext (fun w => Rat.neg_mul c (f w))

private theorem wordSplits_len {w u v : Word} (h : (u, v) ∈ wordSplits w) :
    u.length + v.length = w.length := by
  induction w generalizing u v with
  | nil =>
    simp only [wordSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons a t ih =>
    simp only [wordSplits, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨u', v'⟩, hm, hp⟩
    · simp
    · rcases hp with ⟨rfl, rfl⟩
      have := ih hm
      simp only [List.length_cons]
      omega

private theorem wordSplits_append {w u v : Word} (h : (u, v) ∈ wordSplits w) :
    u ++ v = w := by
  induction w generalizing u v with
  | nil =>
    simp only [wordSplits, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons a t ih =>
    simp only [wordSplits, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨u', v'⟩, hm, hp⟩
    · rfl
    · rcases hp with ⟨rfl, rfl⟩
      simp [ih hm]

private theorem ratSum_wordSplits_assoc (w : Word) (F : Word → Word → Word → Rat) :
    ratSum ((wordSplits w).map (fun p => ratSum ((wordSplits p.1).map (fun q => F q.1 q.2 p.2)))) =
    ratSum ((wordSplits w).map (fun p => ratSum ((wordSplits p.2).map (fun q => F p.1 q.1 q.2)))) := by
  induction w generalizing F with
  | nil => rfl
  | cons a t ih =>
    simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero]
    rw [ratSum_map_comp, ratSum_map_comp, ratSum_map_comp]
    have hL :
        ratSum ((wordSplits t).map (fun x =>
          ratSum ((wordSplits (a :: x.1)).map (fun q => F q.1 q.2 x.2)))) =
        ratSum ((wordSplits t).map (fun x => F [] (a :: x.1) x.2)) +
        ratSum ((wordSplits t).map (fun x =>
          ratSum ((wordSplits x.1).map (fun q => F (a :: q.1) q.2 x.2)))) := by
      rw [← ratSum_map_add]
      apply ratSum_congr
      intro x _
      simp only [wordSplits, List.map_cons, ratSum, ratSum_map_comp]
    rw [hL, ← Rat.add_assoc]
    congr 1
    exact ih (fun x y z => F (a :: x) y z)

private theorem fpsMul_assoc (f g h : FPS) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  apply fps_ext
  intro w
  simp only [fpsMul]
  have h1 :
      ratSum ((wordSplits w).map (fun p =>
        ratSum ((wordSplits p.1).map (fun q => f q.1 * g q.2)) * h p.2)) =
      ratSum ((wordSplits w).map (fun p =>
        ratSum ((wordSplits p.1).map (fun q => f q.1 * g q.2 * h p.2)))) := by
    apply ratSum_congr
    intro p _
    rw [← ratSum_map_mul_right]
  have h2 :
      ratSum ((wordSplits w).map (fun p =>
        f p.1 * ratSum ((wordSplits p.2).map (fun q => g q.1 * h q.2)))) =
      ratSum ((wordSplits w).map (fun p =>
        ratSum ((wordSplits p.2).map (fun q => f p.1 * (g q.1 * h q.2))))) := by
    apply ratSum_congr
    intro p _
    rw [← ratSum_map_mul_left]
  rw [h1, h2]
  rw [ratSum_wordSplits_assoc w (fun x y z => f x * g y * h z)]
  apply ratSum_congr
  intro p _
  apply ratSum_congr
  intro q _
  exact Rat.mul_assoc _ _ _

private theorem fpsOne_mul (f : FPS) : fpsMul fpsOne f = f := by
  apply fps_ext
  intro w
  cases w with
  | nil => simp [fpsMul, wordSplits, fpsOne, ratSum, Rat.one_mul, Rat.add_zero]
  | cons a t =>
    simp only [fpsMul, wordSplits, List.map_cons, ratSum, fpsOne, Rat.one_mul]
    rw [ratSum_map_comp]
    have hz : ratSum ((wordSplits t).map (fun x => (0 : Rat) * f x.2)) = 0 :=
      ratSum_eq_zero_of_forall (fun _ _ => Rat.zero_mul _)
    rw [hz, Rat.add_zero]

private theorem fpsMul_one_aux (w : Word) (f : FPS) : fpsMul f fpsOne w = f w := by
  induction w generalizing f with
  | nil => simp [fpsMul, wordSplits, fpsOne, ratSum, Rat.mul_one, Rat.add_zero]
  | cons a t ih =>
    simp only [fpsMul, wordSplits, List.map_cons, ratSum, fpsOne, Rat.mul_zero, Rat.zero_add]
    rw [ratSum_map_comp]
    exact ih (fun u => f (a :: u))

private theorem fpsMul_one (f : FPS) : fpsMul f fpsOne = f :=
  fps_ext (fun w => fpsMul_one_aux w f)

private theorem fpsZero_mul (f : FPS) : fpsMul fpsZero f = fpsZero := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsZero]
  exact ratSum_eq_zero_of_forall (fun _ _ => Rat.zero_mul _)

private theorem fpsMul_zero (f : FPS) : fpsMul f fpsZero = fpsZero := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsZero]
  exact ratSum_eq_zero_of_forall (fun _ _ => Rat.mul_zero _)

private theorem fpsMul_add (f g h : FPS) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsAdd]
  rw [← ratSum_map_add]
  apply ratSum_congr
  intro p _
  exact Rat.mul_add _ _ _

private theorem fpsAdd_mul (f g h : FPS) :
    fpsMul (fpsAdd f g) h = fpsAdd (fpsMul f h) (fpsMul g h) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsAdd]
  rw [← ratSum_map_add]
  apply ratSum_congr
  intro p _
  exact Rat.add_mul _ _ _

private theorem fpsSmul_mul (c : Rat) (f g : FPS) :
    fpsMul (fpsSmul c f) g = fpsSmul c (fpsMul f g) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsSmul]
  rw [← ratSum_map_mul_left]
  apply ratSum_congr
  intro p _
  exact Rat.mul_assoc _ _ _

private theorem fpsMul_smul (c : Rat) (f g : FPS) :
    fpsMul f (fpsSmul c g) = fpsSmul c (fpsMul f g) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsSmul]
  rw [← ratSum_map_mul_left]
  apply ratSum_congr
  intro p _
  rw [← Rat.mul_assoc, Rat.mul_comm (f p.1) c, Rat.mul_assoc]

private theorem fpsNeg_mul (f g : FPS) :
    fpsMul (fpsNeg f) g = fpsNeg (fpsMul f g) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsNeg]
  rw [← ratSum_map_neg]
  apply ratSum_congr
  intro p _
  exact Rat.neg_mul _ _

private theorem fpsMul_neg (f g : FPS) :
    fpsMul f (fpsNeg g) = fpsNeg (fpsMul f g) := by
  apply fps_ext
  intro w
  simp only [fpsMul, fpsNeg]
  rw [← ratSum_map_neg]
  apply ratSum_congr
  intro p _
  exact Rat.mul_neg _ _

private theorem fpsMul_sub (f g h : FPS) :
    fpsMul f (fpsSub g h) = fpsSub (fpsMul f g) (fpsMul f h) := by
  rw [fpsSub_eq_add_neg, fpsMul_add, fpsMul_neg, ← fpsSub_eq_add_neg]

private theorem fpsSub_mul (f g h : FPS) :
    fpsMul (fpsSub f g) h = fpsSub (fpsMul f h) (fpsMul g h) := by
  rw [fpsSub_eq_add_neg, fpsAdd_mul, fpsNeg_mul, ← fpsSub_eq_add_neg]

private theorem fpsPow_succ_left (f : FPS) (n : Nat) :
    fpsPow f (n + 1) = fpsMul f (fpsPow f n) := by
  induction n with
  | zero => simp [fpsPow, fpsOne_mul, fpsMul_one]
  | succ k ih =>
    calc fpsPow f (k + 2) = fpsMul (fpsPow f (k + 1)) f := rfl
      _ = fpsMul (fpsMul f (fpsPow f k)) f := by rw [ih]
      _ = fpsMul f (fpsMul (fpsPow f k) f) := fpsMul_assoc f (fpsPow f k) f
      _ = fpsMul f (fpsPow f (k + 1)) := rfl

private theorem fpsPow_add (f : FPS) (m n : Nat) :
    fpsPow f (m + n) = fpsMul (fpsPow f m) (fpsPow f n) := by
  induction n with
  | zero => simp [fpsPow, fpsMul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [fpsPow]
    rw [ih, fpsMul_assoc]

private theorem fpsMul_comm_pow_right {A B : FPS} (h : fpsMul A B = fpsMul B A) (n : Nat) :
    fpsMul A (fpsPow B n) = fpsMul (fpsPow B n) A := by
  induction n with
  | zero => simp [fpsPow, fpsMul_one, fpsOne_mul]
  | succ k ih =>
    simp only [fpsPow]
    rw [← fpsMul_assoc, ih, fpsMul_assoc, h, ← fpsMul_assoc]

private theorem fpsPow_comm {A B : FPS} (h : fpsMul A B = fpsMul B A) (m n : Nat) :
    fpsMul (fpsPow A m) (fpsPow B n) = fpsMul (fpsPow B n) (fpsPow A m) := by
  induction m with
  | zero => simp [fpsPow, fpsMul_one, fpsOne_mul]
  | succ k ih =>
    simp only [fpsPow]
    rw [fpsMul_assoc, fpsMul_comm_pow_right h n, ← fpsMul_assoc, ih, fpsMul_assoc]

private theorem fpsFinSum_zero_fn (n : Nat) :
    fpsFinSum (fun _ => fpsZero) n = fpsZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fpsFinSum, ih, fpsAdd_zero]

private theorem fpsFinSum_congr {s1 s2 : Nat → FPS} {n : Nat}
    (h : ∀ k, k < n → s1 k = s2 k) :
    fpsFinSum s1 n = fpsFinSum s2 n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fpsFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem fpsFinSum_congr_at {s1 s2 : Nat → FPS} {n : Nat} {w : Word}
    (h : ∀ k, k < n → s1 k w = s2 k w) :
    fpsFinSum s1 n w = fpsFinSum s2 n w := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fpsFinSum, fpsAdd]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem fpsFinSum_add (s1 s2 : Nat → FPS) (n : Nat) :
    fpsFinSum (fun k => fpsAdd (s1 k) (s2 k)) n = fpsAdd (fpsFinSum s1 n) (fpsFinSum s2 n) := by
  induction n with
  | zero => simp [fpsFinSum, fpsAdd_zero]
  | succ m ih =>
    simp only [fpsFinSum, ih]
    apply fps_ext
    intro w
    simp only [fpsAdd]
    rw [Rat.add_assoc, rat_add_left_comm (fpsFinSum s2 m w), ← Rat.add_assoc]

private theorem fpsFinSum_smul (c : Rat) (s : Nat → FPS) (n : Nat) :
    fpsFinSum (fun k => fpsSmul c (s k)) n = fpsSmul c (fpsFinSum s n) := by
  induction n with
  | zero => simp [fpsFinSum, fpsSmul_zero]
  | succ m ih => simp only [fpsFinSum, ih, fpsSmul_add]

private theorem fpsFinSum_mul_left (f : FPS) (s : Nat → FPS) (n : Nat) :
    fpsMul f (fpsFinSum s n) = fpsFinSum (fun k => fpsMul f (s k)) n := by
  induction n with
  | zero => simp [fpsFinSum, fpsMul_zero]
  | succ m ih => simp only [fpsFinSum, fpsMul_add, ih]

private theorem fpsFinSum_mul_right (s : Nat → FPS) (g : FPS) (n : Nat) :
    fpsMul (fpsFinSum s n) g = fpsFinSum (fun k => fpsMul (s k) g) n := by
  induction n with
  | zero => simp [fpsFinSum, fpsZero_mul]
  | succ m ih => simp only [fpsFinSum, fpsAdd_mul, ih]

private theorem fpsFinSum_eq_of_zero_above {s : Nat → FPS} {w : Word} {m n : Nat}
    (hmn : m ≤ n) (hz : ∀ k, m ≤ k → k < n → s k w = 0) :
    fpsFinSum s n w = fpsFinSum s m w := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst this; rfl
  | succ j ih =>
    rcases Decidable.em (m ≤ j) with hmj | hmj
    · simp only [fpsFinSum, fpsAdd]
      rw [ih hmj (fun k hk1 hk2 => hz k hk1 (Nat.lt_succ_of_lt hk2))]
      rw [hz j hmj (Nat.lt_succ_self j), Rat.add_zero]
    · have : m = j + 1 := Nat.le_antisymm hmn (Nat.lt_of_not_le hmj)
      subst this; rfl

private theorem fpsListSum_eval (fs : List FPS) (w : Word) :
    fpsListSum fs w = ratSum (fs.map (fun f => f w)) := by
  induction fs with
  | nil => rfl
  | cons f t ih => simp only [fpsListSum, fpsAdd, List.map_cons, ratSum, ih]

private theorem hasOrderGe_mono {k1 k2 : Nat} {f : FPS}
    (hle : k1 ≤ k2) (h : HasOrderGe k2 f) : HasOrderGe k1 f :=
  fun w hw => h w (Nat.lt_of_lt_of_le hw hle)

private theorem hasOrderGe_zero (k : Nat) : HasOrderGe k fpsZero :=
  fun _ _ => rfl

private theorem hasOrderGe_add {k : Nat} {f g : FPS}
    (hf : HasOrderGe k f) (hg : HasOrderGe k g) : HasOrderGe k (fpsAdd f g) := by
  intro w hw
  simp only [fpsAdd, hf w hw, hg w hw, Rat.add_zero]

private theorem hasOrderGe_neg {k : Nat} {f : FPS} (hf : HasOrderGe k f) :
    HasOrderGe k (fpsNeg f) := by
  intro w hw
  simp only [fpsNeg, hf w hw, rat_neg_zero]

private theorem hasOrderGe_sub {k : Nat} {f g : FPS}
    (hf : HasOrderGe k f) (hg : HasOrderGe k g) : HasOrderGe k (fpsSub f g) := by
  rw [fpsSub_eq_add_neg]
  exact hasOrderGe_add hf (hasOrderGe_neg hg)

private theorem hasOrderGe_smul {k : Nat} (c : Rat) {f : FPS} (hf : HasOrderGe k f) :
    HasOrderGe k (fpsSmul c f) := by
  intro w hw
  simp only [fpsSmul, hf w hw, Rat.mul_zero]

private theorem hasOrderGe_mul {a b : Nat} {f g : FPS}
    (hf : HasOrderGe a f) (hg : HasOrderGe b g) : HasOrderGe (a + b) (fpsMul f g) := by
  intro w hw
  simp only [fpsMul]
  apply ratSum_eq_zero_of_forall
  intro p hp
  have hlen := wordSplits_len hp
  rcases Decidable.em (p.1.length < a) with ha | ha
  · rw [hf p.1 ha, Rat.zero_mul]
  · have hb : p.2.length < b := by omega
    rw [hg p.2 hb, Rat.mul_zero]

private theorem hasOrderGe_pow {a : Nat} {f : FPS} (hf : HasOrderGe a f) (n : Nat) :
    HasOrderGe (n * a) (fpsPow f n) := by
  induction n with
  | zero =>
    intro w hw
    rw [Nat.zero_mul] at hw
    exact absurd hw (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [fpsPow]
    rw [Nat.succ_mul]
    exact hasOrderGe_mul ih hf

private theorem hasOrderGe_pow_one {f : FPS} (hf : HasOrderGe 1 f) (n : Nat) :
    HasOrderGe n (fpsPow f n) := by
  have h := hasOrderGe_pow hf n
  rw [Nat.mul_one] at h
  exact h

private theorem hasOrderGe_listSum {k : Nat} {fs : List FPS}
    (h : ∀ f ∈ fs, HasOrderGe k f) : HasOrderGe k (fpsListSum fs) := by
  induction fs with
  | nil => exact hasOrderGe_zero k
  | cons f t ih =>
    exact hasOrderGe_add (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem f hg)))

private theorem hasOrderGe_finSum {k : Nat} {s : Nat → FPS} {n : Nat}
    (h : ∀ i, i < n → HasOrderGe k (s i)) : HasOrderGe k (fpsFinSum s n) := by
  induction n with
  | zero => exact hasOrderGe_zero k
  | succ m ih =>
    exact hasOrderGe_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h m (Nat.lt_succ_self m))

private theorem hasOrderGe_one_iff (f : FPS) : HasOrderGe 1 f ↔ f [] = 0 := by
  constructor
  · intro h; exact h [] (by decide)
  · intro h w hw
    cases w with
    | nil => exact h
    | cons _ _ => exact absurd hw (by simp)

private theorem hasOrderGe_varX : HasOrderGe 1 varX := (hasOrderGe_one_iff varX).mpr rfl
private theorem hasOrderGe_varY : HasOrderGe 1 varY := (hasOrderGe_one_iff varY).mpr rfl

private theorem hasOrderGe_lieBracket {a b : Nat} {f g : FPS}
    (hf : HasOrderGe a f) (hg : HasOrderGe b g) : HasOrderGe (a + b) (lieBracket f g) := by
  unfold lieBracket
  have h1 := hasOrderGe_mul hf hg
  have h2 := hasOrderGe_mul hg hf
  rw [Nat.add_comm] at h2
  exact hasOrderGe_sub h1 h2


/-!
## Section 3: 1-variable formal power series, exp/log inversion, and BCH leading terms
-/

/-- 1-variable formal power series Q[[t]]. -/
private abbrev FPS1 := Nat → Rat

private def ratFinSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => ratFinSum f n + f n

private theorem ratFinSum_zero_fn (n : Nat) : ratFinSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ratFinSum, ih, Rat.add_zero]

private theorem ratFinSum_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : ratFinSum f n = ratFinSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [ratFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem ratFinSum_add (f g : Nat → Rat) (n : Nat) :
    ratFinSum (fun k => f k + g k) n = ratFinSum f n + ratFinSum g n := by
  induction n with
  | zero => simp [ratFinSum, Rat.add_zero]
  | succ m ih =>
    simp only [ratFinSum, ih]
    rw [Rat.add_assoc, rat_add_left_comm (ratFinSum g m), ← Rat.add_assoc]

private theorem ratFinSum_neg (f : Nat → Rat) (n : Nat) :
    ratFinSum (fun k => -(f k)) n = -(ratFinSum f n) := by
  induction n with
  | zero => exact rat_neg_zero.symm
  | succ m ih => simp only [ratFinSum, ih, Rat.neg_add]

private theorem ratFinSum_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratFinSum (fun k => c * f k) n = c * ratFinSum f n := by
  induction n with
  | zero => simp [ratFinSum, Rat.mul_zero]
  | succ m ih => simp only [ratFinSum, ih, Rat.mul_add]

private theorem ratFinSum_mul_right (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratFinSum (fun k => f k * c) n = ratFinSum f n * c := by
  induction n with
  | zero => simp [ratFinSum, Rat.zero_mul]
  | succ m ih => simp only [ratFinSum, ih, Rat.add_mul]

private theorem ratFinSum_swap (m n : Nat) (f : Nat → Nat → Rat) :
    ratFinSum (fun i => ratFinSum (fun j => f i j) n) m =
    ratFinSum (fun j => ratFinSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [ratFinSum]
    symm
    exact ratFinSum_zero_fn n
  | succ k ih =>
    simp only [ratFinSum, ih]
    rw [← ratFinSum_add]

private theorem ratFinSum_eq_of_zero_above {f : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (hz : ∀ k, m ≤ k → k < n → f k = 0) :
    ratFinSum f n = ratFinSum f m := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst this; rfl
  | succ j ih =>
    rcases Decidable.em (m ≤ j) with hmj | hmj
    · simp only [ratFinSum]
      rw [ih hmj (fun k hk1 hk2 => hz k hk1 (Nat.lt_succ_of_lt hk2))]
      rw [hz j hmj (Nat.lt_succ_self j), Rat.add_zero]
    · have : m = j + 1 := Nat.le_antisymm hmn (Nat.lt_of_not_le hmj)
      subst this; rfl

private theorem ratFinSum_succ_shift (f : Nat → Rat) (n : Nat) :
    ratFinSum f (n + 1) = f 0 + ratFinSum (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [ratFinSum, Rat.zero_add, Rat.add_zero]
  | succ m ih =>
    change ratFinSum f (m + 1) + f (m + 1) = f 0 + (ratFinSum (fun k => f (k + 1)) m + f (m + 1))
    rw [ih, Rat.add_assoc]

private theorem ratFinSum_reverse (f : Nat → Rat) (n : Nat) :
    ratFinSum (fun i => f (n - i)) (n + 1) = ratFinSum f (n + 1) := by
  induction n generalizing f with
  | zero => simp [ratFinSum]
  | succ m ih =>
    rw [ratFinSum_succ_shift]
    have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
    rw [h0]
    have hshift : ratFinSum (fun k => f (m + 1 - (k + 1))) (m + 1) =
                  ratFinSum (fun k => f (m - k)) (m + 1) := by
      apply ratFinSum_congr
      intro k _
      rw [Nat.succ_sub_succ]
    rw [hshift, ih f, Rat.add_comm]
    rfl

private theorem ratFinSum_tri_swap (n : Nat) (f : Nat → Nat → Rat) :
    ratFinSum (fun i => ratFinSum (fun j => f i j) (n + 1 - i)) (n + 1) =
    ratFinSum (fun s => ratFinSum (fun i => f i (s - i)) (s + 1)) (n + 1) := by
  induction n generalizing f with
  | zero => simp [ratFinSum]
  | succ m ih =>
    change ratFinSum (fun i => ratFinSum (fun j => f i j) (m + 2 - i)) (m + 1) +
             ratFinSum (fun j => f (m + 1) j) (m + 2 - (m + 1)) =
           ratFinSum (fun s => ratFinSum (fun i => f i (s - i)) (s + 1)) (m + 1) +
             (ratFinSum (fun i => f i (m + 1 - i)) (m + 1) + f (m + 1) (m + 1 - (m + 1)))
    have hlastL : m + 2 - (m + 1) = 1 := by omega
    rw [hlastL]
    have h1 : ratFinSum (fun j => f (m + 1) j) 1 = f (m + 1) 0 := by
      simp [ratFinSum, Rat.zero_add]
    rw [h1]
    have hsplitL :
        ratFinSum (fun i => ratFinSum (fun j => f i j) (m + 2 - i)) (m + 1) =
        ratFinSum (fun i => ratFinSum (fun j => f i j) (m + 1 - i)) (m + 1) +
        ratFinSum (fun i => f i (m + 1 - i)) (m + 1) := by
      rw [← ratFinSum_add]
      apply ratFinSum_congr
      intro i hi
      have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
      rw [hsub]
      rfl
    rw [hsplitL, ih f, Rat.add_assoc, Nat.sub_self]

private def fps1Zero : FPS1 := fun _ => 0
private def fps1One : FPS1 := fun n => if n == 0 then 1 else 0
private def fps1X : FPS1 := fun n => if n == 1 then 1 else 0
private def fps1Add (p q : FPS1) : FPS1 := fun n => p n + q n
private def fps1Neg (p : FPS1) : FPS1 := fun n => -(p n)
private def fps1Sub (p q : FPS1) : FPS1 := fun n => p n - q n
private def fps1Smul (c : Rat) (p : FPS1) : FPS1 := fun n => c * p n

private def fps1Mul (p q : FPS1) : FPS1 := fun n =>
  ratFinSum (fun i => p i * q (n - i)) (n + 1)

private def fps1Pow (p : FPS1) : Nat → FPS1
  | 0 => fps1One
  | k + 1 => fps1Mul (fps1Pow p k) p

private def fps1Deriv (p : FPS1) : FPS1 := fun n => ((n + 1 : Nat) : Rat) * p (n + 1)

private theorem fps1_ext {p q : FPS1} (h : ∀ n, p n = q n) : p = q := funext h

private theorem fps1Mul_comm (p q : FPS1) : fps1Mul p q = fps1Mul q p := by
  apply fps1_ext
  intro n
  unfold fps1Mul
  have h1 := ratFinSum_reverse (fun i => p i * q (n - i)) n
  rw [← h1]
  apply ratFinSum_congr
  intro i hi
  have hsub : n - (n - i) = i := Nat.sub_sub_self (Nat.lt_succ_iff.mp hi)
  rw [hsub, Rat.mul_comm]

private theorem fps1Mul_assoc (p q r : FPS1) :
    fps1Mul (fps1Mul p q) r = fps1Mul p (fps1Mul q r) := by
  apply fps1_ext
  intro n
  unfold fps1Mul
  have hL :
      ratFinSum (fun s => ratFinSum (fun i => p i * q (s - i)) (s + 1) * r (n - s)) (n + 1) =
      ratFinSum (fun s => ratFinSum (fun i => p i * (q (s - i) * r (n - s))) (s + 1)) (n + 1) := by
    apply ratFinSum_congr
    intro s _
    rw [← ratFinSum_mul_right]
    apply ratFinSum_congr
    intro i _
    exact Rat.mul_assoc _ _ _
  rw [hL]
  have hR :
      ratFinSum (fun i => p i * ratFinSum (fun j => q j * r (n - i - j)) (n - i + 1)) (n + 1) =
      ratFinSum (fun i => ratFinSum (fun j => p i * (q j * r (n - (i + j)))) (n + 1 - i)) (n + 1) := by
    apply ratFinSum_congr
    intro i hi
    have hlen : n - i + 1 = n + 1 - i := by omega
    rw [hlen, ← ratFinSum_mul_left]
    apply ratFinSum_congr
    intro j _
    rw [Nat.sub_sub]
  rw [hR, ratFinSum_tri_swap n (fun i j => p i * (q j * r (n - (i + j))))]
  apply ratFinSum_congr
  intro s _
  apply ratFinSum_congr
  intro i hi
  have hadd : i + (s - i) = s := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)
  rw [hadd]

private theorem fps1One_mul (p : FPS1) : fps1Mul fps1One p = p := by
  apply fps1_ext
  intro n
  unfold fps1Mul
  rw [ratFinSum_succ_shift]
  have h0 : fps1One 0 * p (n - 0) = p n := by simp [fps1One, Rat.one_mul]
  rw [h0]
  have hz : ratFinSum (fun k => fps1One (k + 1) * p (n - (k + 1))) n = 0 := by
    have : ratFinSum (fun k => fps1One (k + 1) * p (n - (k + 1))) n = ratFinSum (fun _ => 0) n := by
      apply ratFinSum_congr
      intro k _
      simp [fps1One, Rat.zero_mul]
    rw [this, ratFinSum_zero_fn]
  rw [hz, Rat.add_zero]

private theorem fps1Mul_one (p : FPS1) : fps1Mul p fps1One = p := by
  rw [fps1Mul_comm, fps1One_mul]

private theorem fps1Mul_add (p q r : FPS1) :
    fps1Mul p (fps1Add q r) = fps1Add (fps1Mul p q) (fps1Mul p r) := by
  apply fps1_ext
  intro n
  simp only [fps1Mul, fps1Add]
  rw [← ratFinSum_add]
  apply ratFinSum_congr
  intro i _
  exact Rat.mul_add _ _ _

private theorem fps1Add_mul (p q r : FPS1) :
    fps1Mul (fps1Add p q) r = fps1Add (fps1Mul p r) (fps1Mul q r) := by
  rw [fps1Mul_comm, fps1Mul_add, fps1Mul_comm r p, fps1Mul_comm r q]

private theorem fps1Smul_mul (c : Rat) (p q : FPS1) :
    fps1Mul (fps1Smul c p) q = fps1Smul c (fps1Mul p q) := by
  apply fps1_ext
  intro n
  simp only [fps1Mul, fps1Smul]
  rw [← ratFinSum_mul_left]
  apply ratFinSum_congr
  intro i _
  exact Rat.mul_assoc _ _ _

private theorem fps1Neg_mul (p q : FPS1) :
    fps1Mul (fps1Neg p) q = fps1Neg (fps1Mul p q) := by
  apply fps1_ext
  intro n
  simp only [fps1Mul, fps1Neg]
  rw [← ratFinSum_neg]
  apply ratFinSum_congr
  intro i _
  exact Rat.neg_mul _ _

private theorem fps1Mul_neg (p q : FPS1) :
    fps1Mul p (fps1Neg q) = fps1Neg (fps1Mul p q) := by
  rw [fps1Mul_comm, fps1Neg_mul, fps1Mul_comm]

private theorem fps1Deriv_add (p q : FPS1) :
    fps1Deriv (fps1Add p q) = fps1Add (fps1Deriv p) (fps1Deriv q) :=
  fps1_ext (fun _ => Rat.mul_add _ _ _)

private theorem fps1Deriv_smul (c : Rat) (p : FPS1) :
    fps1Deriv (fps1Smul c p) = fps1Smul c (fps1Deriv p) := by
  apply fps1_ext
  intro n
  simp only [fps1Deriv, fps1Smul]
  rw [← Rat.mul_assoc, Rat.mul_comm ((n + 1 : Nat) : Rat) c, Rat.mul_assoc]

private theorem fps1Deriv_mul (p q : FPS1) :
    fps1Deriv (fps1Mul p q) = fps1Add (fps1Mul (fps1Deriv p) q) (fps1Mul p (fps1Deriv q)) := by
  apply fps1_ext
  intro n
  simp only [fps1Deriv, fps1Mul, fps1Add]
  rw [← ratFinSum_mul_left]
  have hsplit :
      ratFinSum (fun i => ((n + 1 : Nat) : Rat) * (p i * q (n + 1 - i))) (n + 2) =
      ratFinSum (fun i => ((i : Nat) : Rat) * p i * q (n + 1 - i)) (n + 2) +
      ratFinSum (fun i => p i * (((n + 1 - i : Nat) : Rat) * q (n + 1 - i))) (n + 2) := by
    rw [← ratFinSum_add]
    apply ratFinSum_congr
    intro i hi
    have hsum : i + (n + 1 - i) = n + 1 := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)
    have hcast : ((n + 1 : Nat) : Rat) = (i : Rat) + ((n + 1 - i : Nat) : Rat) := by
      calc ((n + 1 : Nat) : Rat) = ((i + (n + 1 - i) : Nat) : Rat) := by rw [hsum]
        _ = (i : Rat) + ((n + 1 - i : Nat) : Rat) := Rat.natCast_add i (n + 1 - i)
    rw [hcast, Rat.add_mul, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm ((n + 1 - i : Nat) : Rat) (p i), Rat.mul_assoc]
  rw [hsplit]
  congr 1
  · rw [ratFinSum_succ_shift]
    have h0 : ((0 : Nat) : Rat) * p 0 * q (n + 1 - 0) = 0 := by
      change (0 : Rat) * p 0 * q (n + 1) = 0
      rw [Rat.zero_mul, Rat.zero_mul]
    rw [h0, Rat.zero_add]
    apply ratFinSum_congr
    intro k _
    rw [Nat.succ_sub_succ]
  · change ratFinSum (fun i => p i * (((n + 1 - i : Nat) : Rat) * q (n + 1 - i))) (n + 1) +
             p (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * q (n + 1 - (n + 1))) =
           ratFinSum (fun i => p i * (((n - i + 1 : Nat) : Rat) * q (n - i + 1))) (n + 1)
    have hlast : p (n + 1) * (((n + 1 - (n + 1) : Nat) : Rat) * q (n + 1 - (n + 1))) = 0 := by
      rw [Nat.sub_self]
      change p (n + 1) * ((0 : Rat) * q 0) = 0
      rw [Rat.zero_mul, Rat.mul_zero]
    rw [hlast, Rat.add_zero]
    apply ratFinSum_congr
    intro i hi
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]

private theorem fps1_eq_of_deriv_eq {p q : FPS1}
    (h0 : p 0 = q 0) (hd : fps1Deriv p = fps1Deriv q) : p = q := by
  apply fps1_ext
  intro n
  cases n with
  | zero => exact h0
  | succ k =>
    have hk := congrFun hd k
    simp only [fps1Deriv] at hk
    have hne : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero k)
    have h1 := congrArg (fun x => ((k + 1 : Nat) : Rat)⁻¹ * x) hk
    simpa only [rat_inv_mul_cancel_left hne] using h1

private theorem fps1Pow_zero_of_lt {q : FPS1} (hq0 : q 0 = 0) (k : Nat) :
    ∀ n, n < k → fps1Pow q k n = 0 := by
  induction k with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero _)
  | succ m ih =>
    intro n hn
    simp only [fps1Pow, fps1Mul]
    have : ratFinSum (fun i => fps1Pow q m i * q (n - i)) (n + 1) = ratFinSum (fun _ => 0) (n + 1) := by
      apply ratFinSum_congr
      intro i hi
      rcases Decidable.em (i < m) with him | him
      · rw [ih i him, Rat.zero_mul]
      · have hni : n - i = 0 := by omega
        rw [hni, hq0, Rat.mul_zero]
    rw [this, ratFinSum_zero_fn]

private theorem fps1Deriv_pow (q : FPS1) (k : Nat) :
    fps1Deriv (fps1Pow q (k + 1)) = fps1Smul ((k + 1 : Nat) : Rat) (fps1Mul (fps1Pow q k) (fps1Deriv q)) := by
  induction k with
  | zero =>
    apply fps1_ext
    intro m
    have hpow1 : fps1Pow q 1 = q := fps1One_mul q
    rw [hpow1]
    change fps1Deriv q m = ((1 : Nat) : Rat) * fps1Mul fps1One (fps1Deriv q) m
    rw [fps1One_mul]
    exact (Rat.one_mul _).symm
  | succ m ih =>
    change fps1Deriv (fps1Mul (fps1Pow q (m + 1)) q) = _
    rw [fps1Deriv_mul, ih]
    apply fps1_ext
    intro n
    simp only [fps1Add, fps1Smul]
    have h1 : fps1Mul (fps1Smul ((m + 1 : Nat) : Rat) (fps1Mul (fps1Pow q m) (fps1Deriv q))) q =
              fps1Smul ((m + 1 : Nat) : Rat) (fps1Mul (fps1Pow q (m + 1)) (fps1Deriv q)) := by
      rw [fps1Smul_mul, fps1Mul_assoc, fps1Mul_comm (fps1Deriv q) q, ← fps1Mul_assoc]
      rfl
    rw [h1]
    simp only [fps1Smul]
    have hcast : ((m + 2 : Nat) : Rat) = ((m + 1 : Nat) : Rat) + 1 := Rat.natCast_add (m + 1) 1
    rw [hcast, Rat.add_mul, Rat.one_mul]

/-- Composition p(q(t)) of 1-variable power series (valid for q 0 = 0). -/
private def fps1Comp (p q : FPS1) : FPS1 := fun n =>
  ratFinSum (fun k => p k * fps1Pow q k n) (n + 1)

private theorem fps1Comp_eval_ge {p q : FPS1} (hq0 : q 0 = 0) {n m : Nat} (h : n + 1 ≤ m) :
    ratFinSum (fun k => p k * fps1Pow q k n) m = fps1Comp p q n := by
  unfold fps1Comp
  exact ratFinSum_eq_of_zero_above h (fun k hk _ => by
    rw [fps1Pow_zero_of_lt hq0 k n (by omega), Rat.mul_zero])

private theorem fps1Comp_add (p1 p2 q : FPS1) :
    fps1Comp (fps1Add p1 p2) q = fps1Add (fps1Comp p1 q) (fps1Comp p2 q) := by
  apply fps1_ext
  intro n
  simp only [fps1Comp, fps1Add]
  rw [← ratFinSum_add]
  apply ratFinSum_congr
  intro k _
  exact Rat.add_mul _ _ _

private theorem fps1Comp_one (q : FPS1) : fps1Comp fps1One q = fps1One := by
  apply fps1_ext
  intro n
  unfold fps1Comp
  rw [ratFinSum_succ_shift]
  have h0 : fps1One 0 * fps1Pow q 0 n = fps1One n := by
    change (1 : Rat) * fps1One n = fps1One n
    exact Rat.one_mul _
  rw [h0]
  have hz : ratFinSum (fun k => fps1One (k + 1) * fps1Pow q (k + 1) n) n = 0 := by
    have : ratFinSum (fun k => fps1One (k + 1) * fps1Pow q (k + 1) n) n = ratFinSum (fun _ => 0) n := by
      apply ratFinSum_congr
      intro k _
      simp [fps1One, Rat.zero_mul]
    rw [this, ratFinSum_zero_fn]
  rw [hz, Rat.add_zero]

private theorem fps1Comp_X {q : FPS1} (hq0 : q 0 = 0) : fps1Comp fps1X q = q := by
  apply fps1_ext
  intro n
  cases n with
  | zero =>
    unfold fps1Comp
    change 0 + (0 : Rat) * fps1Pow q 0 0 = q 0
    rw [Rat.zero_mul, Rat.add_zero]
    exact hq0.symm
  | succ m =>
    unfold fps1Comp
    rw [ratFinSum_succ_shift, ratFinSum_succ_shift]
    have h0 : fps1X 0 * fps1Pow q 0 (m + 1) = 0 := by simp [fps1X, Rat.zero_mul]
    have h1 : fps1X 1 * fps1Pow q 1 (m + 1) = q (m + 1) := by
      have hp1 : fps1Pow q 1 = q := fps1One_mul q
      rw [hp1]
      simp [fps1X, Rat.one_mul]
    have hz : ratFinSum (fun k => fps1X (k + 2) * fps1Pow q (k + 2) (m + 1)) m = 0 := by
      have : ratFinSum (fun k => fps1X (k + 2) * fps1Pow q (k + 2) (m + 1)) m = ratFinSum (fun _ => 0) m := by
        apply ratFinSum_congr
        intro k _
        simp [fps1X, Rat.zero_mul]
      rw [this, ratFinSum_zero_fn]
    rw [h0, h1, hz, Rat.zero_add, Rat.add_zero]

private theorem fps1Pow_add (q : FPS1) (a b : Nat) :
    fps1Pow q (a + b) = fps1Mul (fps1Pow q a) (fps1Pow q b) := by
  induction b with
  | zero => simp [fps1Pow, fps1Mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [fps1Pow, ih, fps1Mul_assoc]

private theorem fps1Comp_mul (p1 p2 : FPS1) {q : FPS1} (hq0 : q 0 = 0) :
    fps1Comp (fps1Mul p1 p2) q = fps1Mul (fps1Comp p1 q) (fps1Comp p2 q) := by
  apply fps1_ext
  intro n
  -- Expand RHS
  unfold fps1Mul
  have hR :
      ratFinSum (fun i => fps1Comp p1 q i * fps1Comp p2 q (n - i)) (n + 1) =
      ratFinSum (fun a => ratFinSum (fun b =>
        (p1 a * p2 b) * fps1Pow q (a + b) n) (n + 1)) (n + 1) := by
    have hstep1 :
        ratFinSum (fun i => fps1Comp p1 q i * fps1Comp p2 q (n - i)) (n + 1) =
        ratFinSum (fun i =>
          ratFinSum (fun a => ratFinSum (fun b =>
            (p1 a * p2 b) * (fps1Pow q a i * fps1Pow q b (n - i))) (n + 1)) (n + 1)) (n + 1) := by
      apply ratFinSum_congr
      intro i hi
      rw [← fps1Comp_eval_ge hq0 (show i + 1 ≤ n + 1 by omega),
          ← fps1Comp_eval_ge hq0 (show n - i + 1 ≤ n + 1 by omega)]
      rw [← ratFinSum_mul_right]
      apply ratFinSum_congr
      intro a _
      rw [← ratFinSum_mul_left]
      apply ratFinSum_congr
      intro b _
      calc (p1 a * fps1Pow q a i) * (p2 b * fps1Pow q b (n - i))
          = p1 a * (fps1Pow q a i * (p2 b * fps1Pow q b (n - i))) := Rat.mul_assoc _ _ _
        _ = p1 a * ((fps1Pow q a i * p2 b) * fps1Pow q b (n - i)) := by rw [Rat.mul_assoc]
        _ = p1 a * ((p2 b * fps1Pow q a i) * fps1Pow q b (n - i)) := by rw [Rat.mul_comm (fps1Pow q a i) (p2 b)]
        _ = p1 a * (p2 b * (fps1Pow q a i * fps1Pow q b (n - i))) := by rw [Rat.mul_assoc]
        _ = (p1 a * p2 b) * (fps1Pow q a i * fps1Pow q b (n - i)) := (Rat.mul_assoc _ _ _).symm
    rw [hstep1, ratFinSum_swap]
    apply ratFinSum_congr
    intro a _
    rw [ratFinSum_swap]
    apply ratFinSum_congr
    intro b _
    rw [ratFinSum_mul_left, fps1Pow_add]
    rfl
  rw [hR]
  -- Expand LHS using fps1Comp and fps1Mul
  unfold fps1Comp
  dsimp only [fps1Mul]
  have hL :
      ratFinSum (fun s => ratFinSum (fun a => p1 a * p2 (s - a)) (s + 1) * fps1Pow q s n) (n + 1) =
      ratFinSum (fun a => ratFinSum (fun b => (p1 a * p2 b) * fps1Pow q (a + b) n) (n + 1 - a)) (n + 1) := by
    have h1 :
        ratFinSum (fun s => ratFinSum (fun a => p1 a * p2 (s - a)) (s + 1) * fps1Pow q s n) (n + 1) =
        ratFinSum (fun s => ratFinSum (fun a => (p1 a * p2 (s - a)) * fps1Pow q (a + (s - a)) n) (s + 1)) (n + 1) := by
      apply ratFinSum_congr
      intro s _
      rw [← ratFinSum_mul_right]
      apply ratFinSum_congr
      intro a ha
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ha)]
    rw [h1, ← ratFinSum_tri_swap n (fun a b => (p1 a * p2 b) * fps1Pow q (a + b) n)]
  rw [hL]
  apply ratFinSum_congr
  intro a ha
  symm
  exact ratFinSum_eq_of_zero_above (by omega) (fun b hb _ => by
    rw [fps1Pow_zero_of_lt hq0 (a + b) n (by omega), Rat.mul_zero])

private theorem fps1Deriv_comp (p : FPS1) {q : FPS1} (hq0 : q 0 = 0) :
    fps1Deriv (fps1Comp p q) = fps1Mul (fps1Comp (fps1Deriv p) q) (fps1Deriv q) := by
  apply fps1_ext
  intro n
  unfold fps1Deriv fps1Comp
  rw [← ratFinSum_mul_left, ratFinSum_succ_shift]
  have h0 : ((n + 1 : Nat) : Rat) * (p 0 * fps1Pow q 0 (n + 1)) = 0 := by
    change ((n + 1 : Nat) : Rat) * (p 0 * fps1One (n + 1)) = 0
    simp [fps1One, Rat.mul_zero]
  rw [h0, Rat.zero_add]
  have hL :
      ratFinSum (fun k => ((n + 1 : Nat) : Rat) * (p (k + 1) * fps1Pow q (k + 1) (n + 1))) (n + 1) =
      ratFinSum (fun k =>
        (((k + 1 : Nat) : Rat) * p (k + 1)) * fps1Mul (fps1Pow q k) (fps1Deriv q) n) (n + 1) := by
    apply ratFinSum_congr
    intro k _
    have hdp := congrFun (fps1Deriv_pow q k) n
    simp only [fps1Deriv, fps1Smul] at hdp
    calc ((n + 1 : Nat) : Rat) * (p (k + 1) * fps1Pow q (k + 1) (n + 1))
        = p (k + 1) * (((n + 1 : Nat) : Rat) * fps1Pow q (k + 1) (n + 1)) := by
          rw [← Rat.mul_assoc, Rat.mul_comm ((n + 1 : Nat) : Rat), Rat.mul_assoc]
      _ = p (k + 1) * (((k + 1 : Nat) : Rat) * fps1Mul (fps1Pow q k) (fps1Deriv q) n) := by rw [hdp]
      _ = (((k + 1 : Nat) : Rat) * p (k + 1)) * fps1Mul (fps1Pow q k) (fps1Deriv q) n := by
          rw [← Rat.mul_assoc, Rat.mul_comm (p (k + 1))]
  rw [hL]
  dsimp only [fps1Mul]
  have hR :
      ratFinSum (fun i =>
        ratFinSum (fun k => ((k + 1 : Nat) : Rat) * p (k + 1) * fps1Pow q k i) (i + 1) *
        (((n - i + 1 : Nat) : Rat) * q (n - i + 1))) (n + 1) =
      ratFinSum (fun i =>
        ratFinSum (fun k =>
          (((k + 1 : Nat) : Rat) * p (k + 1)) * (fps1Pow q k i * (((n - i + 1 : Nat) : Rat) * q (n - i + 1)))) (n + 1)) (n + 1) := by
    apply ratFinSum_congr
    intro i hi
    have hext := fps1Comp_eval_ge (p := fps1Deriv p) hq0 (show i + 1 ≤ n + 1 by omega)
    unfold fps1Comp fps1Deriv at hext
    rw [← hext, ← ratFinSum_mul_right]
    apply ratFinSum_congr
    intro k _
    exact Rat.mul_assoc _ _ _
  rw [hR, ratFinSum_swap]
  apply ratFinSum_congr
  intro k _
  rw [ratFinSum_mul_left]
  rfl

private def fps1Exp : FPS1 := fun n => 1 / ((natFact n : Nat) : Rat)

private def fps1Log1p : FPS1 := fun n =>
  match n with
  | 0 => 0
  | j + 1 => negOnePow j / ((j + 1 : Nat) : Rat)

private def fps1Inv1p : FPS1 := fun n => negOnePow n

private theorem fps1Deriv_exp : fps1Deriv fps1Exp = fps1Exp := by
  apply fps1_ext
  intro n
  simp only [fps1Deriv, fps1Exp, natFact]
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.natCast_mul]
  have h1 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero n)
  have h2 : ((natFact n : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero n
  have hprod : ((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat) ≠ 0 :=
    rat_mul_ne_zero h1 h2
  have hinv : (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat))⁻¹ =
              ((n + 1 : Nat) : Rat)⁻¹ * ((natFact n : Nat) : Rat)⁻¹ := by
    have hmul : (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat)) *
                (((n + 1 : Nat) : Rat)⁻¹ * ((natFact n : Nat) : Rat)⁻¹) = 1 := by
      rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact n : Nat) : Rat),
          Rat.mul_comm ((natFact n : Nat) : Rat) ((n + 1 : Nat) : Rat)⁻¹,
          Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one, Rat.mul_inv_cancel _ h1]
    have := congrArg (fun x => (((n + 1 : Nat) : Rat) * ((natFact n : Nat) : Rat))⁻¹ * x) hmul
    simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
  rw [hinv, rat_mul_inv_cancel_left h1]

private theorem fps1Deriv_log1p : fps1Deriv fps1Log1p = fps1Inv1p := by
  apply fps1_ext
  intro n
  simp only [fps1Deriv, fps1Log1p, fps1Inv1p]
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm ((n + 1 : Nat) : Rat) (negOnePow n),
      Rat.mul_assoc, Rat.mul_comm ((n + 1 : Nat) : Rat)]
  have hne : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero n)
  rw [Rat.mul_comm ((n + 1 : Nat) : Rat)⁻¹ ((n + 1 : Nat) : Rat),
      Rat.mul_inv_cancel _ hne, Rat.mul_one]

private theorem fps1_one_add_X_mul_inv1p :
    fps1Mul (fps1Add fps1One fps1X) fps1Inv1p = fps1One := by
  apply fps1_ext
  intro n
  cases n with
  | zero =>
    change 0 + (1 + 0) * (1 : Rat) = 1
    rw [Rat.add_zero, Rat.one_mul, Rat.zero_add]
  | succ m =>
    unfold fps1Mul
    rw [ratFinSum_succ_shift, ratFinSum_succ_shift]
    have h0 : fps1Add fps1One fps1X 0 * fps1Inv1p (m + 1 - 0) = negOnePow (m + 1) := by
      simp [fps1Add, fps1One, fps1X, fps1Inv1p, Rat.add_zero, Rat.one_mul]
    have h1 : fps1Add fps1One fps1X 1 * fps1Inv1p (m + 1 - 1) = negOnePow m := by
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      simp [fps1Add, fps1One, fps1X, fps1Inv1p, Rat.zero_add, Rat.one_mul]
    have hz : ratFinSum (fun k => fps1Add fps1One fps1X (k + 2) * fps1Inv1p (m + 1 - (k + 2))) m = 0 := by
      have : ratFinSum (fun k => fps1Add fps1One fps1X (k + 2) * fps1Inv1p (m + 1 - (k + 2))) m =
             ratFinSum (fun _ => 0) m := by
        apply ratFinSum_congr
        intro k _
        simp [fps1Add, fps1One, fps1X, Rat.add_zero, Rat.zero_mul]
      rw [this, ratFinSum_zero_fn]
    rw [h0, h1, hz, Rat.add_zero]
    simp only [negOnePow, fps1One]
    exact rat_neg_add (negOnePow m)

private theorem fps1Deriv_inv1p :
    fps1Deriv fps1Inv1p = fps1Neg (fps1Mul fps1Inv1p fps1Inv1p) := by
  have h1 := congrArg fps1Deriv fps1_one_add_X_mul_inv1p
  rw [fps1Deriv_mul] at h1
  have hd1 : fps1Deriv (fps1Add fps1One fps1X) = fps1One := by
    apply fps1_ext
    intro n
    cases n with
    | zero =>
      change ((1 : Nat) : Rat) * (0 + 1) = 1
      rw [rat_natCast_one, Rat.zero_add, Rat.one_mul]
    | succ k => simp [fps1Deriv, fps1Add, fps1One, fps1X, Rat.add_zero, Rat.mul_zero]
  have hd0 : fps1Deriv fps1One = fps1Zero := by
    apply fps1_ext
    intro n
    simp [fps1Deriv, fps1One, fps1Zero, Rat.mul_zero]
  rw [hd1, hd0, fps1One_mul] at h1
  -- Multiply h1 on the left by fps1Inv1p
  have h2 := congrArg (fps1Mul fps1Inv1p) h1
  rw [fps1Mul_add, ← fps1Mul_assoc, fps1Mul_comm fps1Inv1p (fps1Add fps1One fps1X),
      fps1_one_add_X_mul_inv1p, fps1One_mul] at h2
  have hz : fps1Mul fps1Inv1p fps1Zero = fps1Zero := by
    apply fps1_ext; intro n; unfold fps1Mul fps1Zero
    have : ratFinSum (fun i => fps1Inv1p i * (0 : Rat)) (n + 1) = ratFinSum (fun _ => 0) (n + 1) :=
      ratFinSum_congr (fun _ _ => Rat.mul_zero _)
    rw [this, ratFinSum_zero_fn]
  rw [hz] at h2
  apply fps1_ext
  intro n
  have hn := congrFun h2 n
  simp only [fps1Add, fps1Zero] at hn
  have h3 := congrArg (fun x => x + -(fps1Mul fps1Inv1p fps1Inv1p n)) hn
  rw [Rat.zero_add, Rat.add_comm (fps1Mul fps1Inv1p fps1Inv1p n), Rat.add_assoc,
      Rat.add_neg_cancel, Rat.add_zero] at h3
  exact h3

private theorem fps1Comp_exp_log1p :
    fps1Comp fps1Exp fps1Log1p = fps1Add fps1One fps1X := by
  have hq0 : fps1Log1p 0 = 0 := rfl
  let g := fps1Mul fps1Inv1p (fps1Comp fps1Exp fps1Log1p)
  have hdg : fps1Deriv g = fps1Deriv fps1One := by
    change fps1Deriv (fps1Mul fps1Inv1p (fps1Comp fps1Exp fps1Log1p)) = fps1Deriv fps1One
    rw [fps1Deriv_mul, fps1Deriv_inv1p, fps1Deriv_comp fps1Exp hq0, fps1Deriv_exp, fps1Deriv_log1p]
    rw [fps1Neg_mul, fps1Mul_assoc, fps1Mul_comm (fps1Comp fps1Exp fps1Log1p) fps1Inv1p, ← fps1Mul_assoc]
    apply fps1_ext
    intro n
    change -(fps1Mul (fps1Mul fps1Inv1p fps1Inv1p) (fps1Comp fps1Exp fps1Log1p) n) +
            fps1Mul (fps1Mul fps1Inv1p fps1Inv1p) (fps1Comp fps1Exp fps1Log1p) n =
           ((n + 1 : Nat) : Rat) * 0
    rw [Rat.mul_zero]
    exact rat_neg_add _
  have hg0 : g 0 = fps1One 0 := by
    change 0 + (1 : Rat) * (0 + (1 / ((1 : Nat) : Rat)) * (1 : Rat)) = 1
    rw [rat_one_div_one, Rat.one_mul, Rat.zero_add, Rat.one_mul, Rat.zero_add]
  have hg : g = fps1One := fps1_eq_of_deriv_eq hg0 hdg
  have hmul := congrArg (fps1Mul (fps1Add fps1One fps1X)) hg
  change fps1Mul (fps1Add fps1One fps1X) (fps1Mul fps1Inv1p (fps1Comp fps1Exp fps1Log1p)) =
         fps1Mul (fps1Add fps1One fps1X) fps1One at hmul
  rw [← fps1Mul_assoc, fps1_one_add_X_mul_inv1p, fps1One_mul, fps1Mul_one] at hmul
  exact hmul

private theorem fps1Comp_log1p_expSubOne :
    fps1Comp fps1Log1p (fps1Sub fps1Exp fps1One) = fps1X := by
  let e1 := fps1Sub fps1Exp fps1One
  have he1_0 : e1 0 = 0 := by
    change (1 / ((1 : Nat) : Rat)) - 1 = 0
    rw [rat_one_div_one, rat_sub_self]
  have hcomp_add : fps1Comp (fps1Add fps1One fps1X) e1 = fps1Exp := by
    rw [fps1Comp_add, fps1Comp_one, fps1Comp_X he1_0]
    apply fps1_ext
    intro n
    simp only [fps1Add, e1, fps1Sub]
    rw [Rat.sub_eq_add_neg, Rat.add_comm (fps1Exp n), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have hinv_e1 : fps1Mul fps1Exp (fps1Comp fps1Inv1p e1) = fps1One := by
    rw [← hcomp_add, ← fps1Comp_mul (fps1Add fps1One fps1X) fps1Inv1p he1_0,
        fps1_one_add_X_mul_inv1p, fps1Comp_one]
  have hde1 : fps1Deriv e1 = fps1Exp := by
    apply fps1_ext
    intro n
    simp only [fps1Deriv, e1, fps1Sub]
    have : fps1One (n + 1) = 0 := rfl
    rw [this, Rat.sub_eq_add_neg, rat_neg_zero, Rat.add_zero]
    exact congrFun fps1Deriv_exp n
  have hd : fps1Deriv (fps1Comp fps1Log1p e1) = fps1Deriv fps1X := by
    rw [fps1Deriv_comp fps1Log1p he1_0, fps1Deriv_log1p, hde1, fps1Mul_comm, hinv_e1]
    apply fps1_ext
    intro n
    cases n with
    | zero =>
      change (1 : Rat) = ((1 : Nat) : Rat) * 1
      rw [rat_natCast_one, Rat.one_mul]
    | succ k => simp [fps1Deriv, fps1One, fps1X, Rat.mul_zero]
  have h0 : fps1Comp fps1Log1p e1 0 = fps1X 0 := by
    change 0 + (0 : Rat) * (1 : Rat) = 0
    rw [Rat.zero_mul, Rat.add_zero]
  exact fps1_eq_of_deriv_eq h0 hd

/-- Evaluate a 1-variable power series p at f in Q<<X, Y>> (valid for HasOrderGe 1 f). -/
private def fpsEval1 (p : FPS1) (f : FPS) : FPS := fun w =>
  fpsFinSum (fun k => fpsSmul (p k) (fpsPow f k)) (w.length + 1) w

private theorem fpsEval1_exp (f : FPS) : fpsEval1 fps1Exp f = fpsExp f := rfl

private theorem fpsEval1_log1p (u : FPS) : fpsEval1 fps1Log1p u = fpsLog1p u := by
  apply fps_ext
  intro w
  unfold fpsEval1 fpsLog1p
  apply fpsFinSum_congr_at
  intro k _
  cases k with
  | zero => simp [fps1Log1p, fpsSmul, fpsZero, Rat.zero_mul]
  | succ j => rfl

private theorem fpsEval1_ge {p : FPS1} {f : FPS} (hf : HasOrderGe 1 f) {w : Word} {m : Nat}
    (hm : w.length + 1 ≤ m) :
    fpsFinSum (fun k => fpsSmul (p k) (fpsPow f k)) m w = fpsEval1 p f w := by
  unfold fpsEval1
  exact fpsFinSum_eq_of_zero_above hm (fun k hk _ => by
    simp only [fpsSmul]
    rw [hasOrderGe_pow_one hf k w (by omega), Rat.mul_zero])

private theorem fpsEval1_one (f : FPS) : fpsEval1 fps1One f = fpsOne := by
  apply fps_ext
  intro w
  unfold fpsEval1
  have h1 : fpsFinSum (fun k => fpsSmul (fps1One k) (fpsPow f k)) (w.length + 1) w =
            fpsFinSum (fun k => fpsSmul (fps1One k) (fpsPow f k)) 1 w := by
    exact fpsFinSum_eq_of_zero_above (Nat.succ_le_succ (Nat.zero_le _)) (fun k hk _ => by
      cases k with
      | zero => omega
      | succ j => simp [fps1One, fpsSmul, Rat.zero_mul])
  rw [h1]
  simp [fpsFinSum, fpsAdd, fpsZero, fpsSmul, fps1One, fpsPow, Rat.zero_add, Rat.one_mul]

private theorem fpsEval1_X {f : FPS} (hf : HasOrderGe 1 f) : fpsEval1 fps1X f = f := by
  apply fps_ext
  intro w
  cases w with
  | nil =>
    unfold fpsEval1
    change (0 : Rat) + (0 : Rat) * fpsPow f 0 [] = f []
    rw [Rat.zero_mul, Rat.add_zero]
    exact ((hasOrderGe_one_iff f).mp hf).symm
  | cons a t =>
    unfold fpsEval1
    have h2 : fpsFinSum (fun k => fpsSmul (fps1X k) (fpsPow f k)) ((a :: t).length + 1) (a :: t) =
              fpsFinSum (fun k => fpsSmul (fps1X k) (fpsPow f k)) 2 (a :: t) := by
      exact fpsFinSum_eq_of_zero_above (by simp) (fun k hk _ => by
        have hne : (k == 1) = false := by
          cases k with
          | zero => omega
          | succ j =>
            cases j with
            | zero => omega
            | succ _ => rfl
        simp [fps1X, hne, fpsSmul, Rat.zero_mul])
    rw [h2]
    change ((0 : Rat) + (0 : Rat) * fpsPow f 0 (a :: t)) + (1 : Rat) * fpsPow f 1 (a :: t) = f (a :: t)
    have hp1 : fpsPow f 1 = f := fpsOne_mul f
    rw [hp1, Rat.zero_mul, Rat.add_zero, Rat.zero_add, Rat.one_mul]

private theorem fpsEval1_add (p q : FPS1) (f : FPS) :
    fpsEval1 (fps1Add p q) f = fpsAdd (fpsEval1 p f) (fpsEval1 q f) := by
  apply fps_ext
  intro w
  unfold fpsEval1
  change fpsFinSum (fun k => fpsSmul (fps1Add p q k) (fpsPow f k)) (w.length + 1) w =
         fpsAdd (fpsFinSum (fun k => fpsSmul (p k) (fpsPow f k)) (w.length + 1))
                (fpsFinSum (fun k => fpsSmul (q k) (fpsPow f k)) (w.length + 1)) w
  rw [← fpsFinSum_add]
  apply fpsFinSum_congr_at
  intro k _
  simp only [fpsAdd, fpsSmul, fps1Add]
  exact Rat.add_mul _ _ _

private theorem fpsEval1_mul (p q : FPS1) {f : FPS} (hf : HasOrderGe 1 f) :
    fpsEval1 (fps1Mul p q) f = fpsMul (fpsEval1 p f) (fpsEval1 q f) := by
  apply fps_ext
  intro w
  let N := w.length + 1
  -- Replace RHS fpsEval1 p f and fpsEval1 q f on subwords of w by finite sums up to N
  have hR : fpsMul (fpsEval1 p f) (fpsEval1 q f) w =
            fpsMul (fpsFinSum (fun i => fpsSmul (p i) (fpsPow f i)) N)
                   (fpsFinSum (fun j => fpsSmul (q j) (fpsPow f j)) N) w := by
    simp only [fpsMul]
    apply ratSum_congr
    intro sp hsp
    have hlen := wordSplits_len hsp
    rw [← fpsEval1_ge hf (show sp.1.length + 1 ≤ N by omega),
        ← fpsEval1_ge hf (show sp.2.length + 1 ≤ N by omega)]
  rw [hR, fpsFinSum_mul_right]
  have hR2 :
      fpsFinSum (fun i => fpsMul (fpsSmul (p i) (fpsPow f i))
        (fpsFinSum (fun j => fpsSmul (q j) (fpsPow f j)) N)) N w =
      ratFinSum (fun i => ratFinSum (fun j => (p i * q j) * fpsPow f (i + j) w) N) N := by
    have hconv : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m w = ratFinSum (fun k => s k w) m := by
      intro s m
      induction m with
      | zero => rfl
      | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
    rw [hconv]
    apply ratFinSum_congr
    intro i _
    rw [fpsFinSum_mul_left, hconv]
    apply ratFinSum_congr
    intro j _
    rw [fpsSmul_mul, fpsMul_smul, fpsSmul_smul, ← fpsPow_add]
    rfl
  rw [hR2]
  -- Now expand LHS
  unfold fpsEval1
  have hconv : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m w = ratFinSum (fun k => s k w) m := by
    intro s m
    induction m with
    | zero => rfl
    | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
  rw [hconv]
  have hL :
      ratFinSum (fun s => fpsSmul (fps1Mul p q s) (fpsPow f s) w) N =
      ratFinSum (fun i => ratFinSum (fun j => (p i * q j) * fpsPow f (i + j) w) (N - i)) N := by
    have h1 :
        ratFinSum (fun s => fpsSmul (fps1Mul p q s) (fpsPow f s) w) N =
        ratFinSum (fun s => ratFinSum (fun i => (p i * q (s - i)) * fpsPow f (i + (s - i)) w) (s + 1)) N := by
      apply ratFinSum_congr
      intro s _
      simp only [fpsSmul, fps1Mul]
      rw [← ratFinSum_mul_right]
      apply ratFinSum_congr
      intro i hi
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)]
    rw [h1]
    exact (ratFinSum_tri_swap w.length (fun i j => (p i * q j) * fpsPow f (i + j) w)).symm
  rw [hL]
  apply ratFinSum_congr
  intro i _
  symm
  exact ratFinSum_eq_of_zero_above (by omega) (fun j hj _ => by
    rw [hasOrderGe_pow_one hf (i + j) w (by omega), Rat.mul_zero])

private theorem fpsEval1_pow (q : FPS1) {f : FPS} (hf : HasOrderGe 1 f) (k : Nat) :
    fpsEval1 (fps1Pow q k) f = fpsPow (fpsEval1 q f) k := by
  induction k with
  | zero => exact fpsEval1_one f
  | succ m ih =>
    simp only [fps1Pow, fpsPow]
    rw [fpsEval1_mul _ _ hf, ih]

private theorem hasOrderGe_eval1 {q : FPS1} (hq0 : q 0 = 0) (f : FPS) :
    HasOrderGe 1 (fpsEval1 q f) := by
  rw [hasOrderGe_one_iff]
  unfold fpsEval1
  change (0 : Rat) + q 0 * fpsPow f 0 [] = 0
  rw [hq0, Rat.zero_mul, Rat.add_zero]

private theorem fpsEval1_comp (p : FPS1) {q : FPS1} (hq0 : q 0 = 0) {f : FPS} (hf : HasOrderGe 1 f) :
    fpsEval1 (fps1Comp p q) f = fpsEval1 p (fpsEval1 q f) := by
  apply fps_ext
  intro w
  let N := w.length + 1
  have hconv : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m w = ratFinSum (fun k => s k w) m := by
    intro s m
    induction m with
    | zero => rfl
    | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
  unfold fpsEval1
  rw [hconv, hconv]
  have hL :
      ratFinSum (fun n => fps1Comp p q n * fpsPow f n w) N =
      ratFinSum (fun n => ratFinSum (fun k => p k * (fps1Pow q k n * fpsPow f n w)) N) N := by
    apply ratFinSum_congr
    intro n hn
    rw [← fps1Comp_eval_ge hq0 (show n + 1 ≤ N by omega), ← ratFinSum_mul_right]
    apply ratFinSum_congr
    intro k _
    exact Rat.mul_assoc _ _ _
  change ratFinSum (fun n => fps1Comp p q n * fpsPow f n w) N =
         ratFinSum (fun k => p k * fpsPow (fpsEval1 q f) k w) N
  rw [hL, ratFinSum_swap]
  apply ratFinSum_congr
  intro k _
  rw [ratFinSum_mul_left, ← fpsEval1_pow q hf k]
  congr 1
  unfold fpsEval1
  rw [hconv]
  rfl

private theorem fpsExp_fpsLog1p {u : FPS} (hu : HasOrderGe 1 u) :
    fpsExp (fpsLog1p u) = fpsAdd fpsOne u := by
  rw [← fpsEval1_exp, ← fpsEval1_log1p, ← fpsEval1_comp fps1Exp rfl hu,
      fps1Comp_exp_log1p, fpsEval1_add, fpsEval1_one, fpsEval1_X hu]

private theorem fpsLog1p_fpsExp {f : FPS} (hf : HasOrderGe 1 f) :
    fpsLog1p (fpsSub (fpsExp f) fpsOne) = f := by
  have hsub : fpsSub (fpsExp f) fpsOne = fpsEval1 (fps1Sub fps1Exp fps1One) f := by
    apply fps_ext
    intro w
    have h1 : fps1Sub fps1Exp fps1One = fps1Add fps1Exp (fps1Neg fps1One) :=
      fps1_ext (fun n => Rat.sub_eq_add_neg _ _)
    have h2 : fpsEval1 (fps1Neg fps1One) f = fpsNeg (fpsEval1 fps1One f) := by
      apply fps_ext
      intro z
      unfold fpsEval1 fpsNeg
      have hconv : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m z = ratFinSum (fun k => s k z) m := by
        intro s m; induction m with | zero => rfl | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
      dsimp only
      rw [hconv, hconv, ← ratFinSum_neg]
      apply ratFinSum_congr
      intro k _
      exact Rat.neg_mul _ _
    rw [h1, fpsEval1_add, h2, fpsEval1_exp, fpsEval1_one, ← fpsSub_eq_add_neg]
  have he1_0 : (fps1Sub fps1Exp fps1One) 0 = 0 := by
    change (1 / ((1 : Nat) : Rat)) - 1 = 0
    rw [rat_one_div_one, rat_sub_self]
  rw [hsub, ← fpsEval1_log1p, ← fpsEval1_comp fps1Log1p he1_0 hf,
      fps1Comp_log1p_expSubOne, fpsEval1_X hf]

private theorem fpsExp_nil (f : FPS) : fpsExp f [] = 1 := by
  change (0 : Rat) + (1 / ((1 : Nat) : Rat)) * (1 : Rat) = 1
  rw [rat_one_div_one, Rat.one_mul, Rat.zero_add]

private theorem hasOrderGe_expSubOne (f : FPS) :
    HasOrderGe 1 (fpsSub (fpsExp f) fpsOne) := by
  rw [hasOrderGe_one_iff]
  change fpsExp f [] - 1 = 0
  rw [fpsExp_nil, rat_sub_self]

private theorem hasOrderGe_mul_expSubOne (A B : FPS) :
    HasOrderGe 1 (fpsSub (fpsMul (fpsExp A) (fpsExp B)) fpsOne) := by
  rw [hasOrderGe_one_iff]
  change (fpsExp A [] * fpsExp B [] + 0) - 1 = 0
  rw [fpsExp_nil, fpsExp_nil, Rat.one_mul, Rat.add_zero, rat_sub_self]

private theorem hasOrderGe_log1p (u : FPS) :
    HasOrderGe 1 (fpsLog1p u) := by
  rw [← fpsEval1_log1p]
  exact hasOrderGe_eval1 rfl u

private theorem hasOrderGe_bch (A B : FPS) :
    HasOrderGe 1 (bch A B) :=
  hasOrderGe_log1p (fpsSub (fpsMul (fpsExp A) (fpsExp B)) fpsOne)

private theorem fpsExp_bch (A B : FPS) :
    fpsExp (bch A B) = fpsMul (fpsExp A) (fpsExp B) := by
  unfold bch
  rw [fpsExp_fpsLog1p (hasOrderGe_mul_expSubOne A B)]
  apply fps_ext
  intro w
  simp only [fpsAdd, fpsSub]
  rw [Rat.sub_eq_add_neg, Rat.add_comm (fpsMul (fpsExp A) (fpsExp B) w),
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem fpsExp_add_comm {A B : FPS}
    (hA : HasOrderGe 1 A) (hB : HasOrderGe 1 B) (hcomm : fpsMul A B = fpsMul B A) :
    fpsExp (fpsAdd A B) = fpsMul (fpsExp A) (fpsExp B) := by
  -- Use binomial expansion: (A + B)^n / n! = sum_{i+j=n} (A^i / i!) * (B^j / j!)
  have hbinom : ∀ n : Nat,
      fpsSmul (1 / ((natFact n : Nat) : Rat)) (fpsPow (fpsAdd A B) n) =
      fpsFinSum (fun i =>
        fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
               (fpsSmul (1 / ((natFact (n - i) : Nat) : Rat)) (fpsPow B (n - i)))) (n + 1) := by
    intro n
    induction n with
    | zero =>
      apply fps_ext; intro w
      change (1 / ((1 : Nat) : Rat)) * fpsOne w =
             0 + fpsMul (fpsSmul (1 / ((1 : Nat) : Rat)) fpsOne) (fpsSmul (1 / ((1 : Nat) : Rat)) fpsOne) w
      have h1 : (1 / ((1 : Nat) : Rat)) = 1 := rat_one_div_one
      rw [h1, fpsOne_smul, fpsOne_mul, Rat.one_mul, Rat.zero_add]
    | succ m ih =>
      -- Multiply ih on the right by (A + B) and divide by (m + 1)
      have hne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero m)
      have hscale : fpsSmul (1 / ((natFact (m + 1) : Nat) : Rat)) (fpsPow (fpsAdd A B) (m + 1)) =
                    fpsSmul (1 / ((m + 1 : Nat) : Rat))
                      (fpsMul (fpsSmul (1 / ((natFact m : Nat) : Rat)) (fpsPow (fpsAdd A B) m)) (fpsAdd A B)) := by
        rw [fpsSmul_mul, fpsSmul_smul]
        congr 1
        simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
        have h2 : ((natFact m : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero m
        have hprod : ((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hne h2
        have hmul : (((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat)) *
                    (((m + 1 : Nat) : Rat)⁻¹ * ((natFact m : Nat) : Rat)⁻¹) = 1 := by
          rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact m : Nat) : Rat),
              Rat.mul_comm ((natFact m : Nat) : Rat) ((m + 1 : Nat) : Rat)⁻¹,
              Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one, Rat.mul_inv_cancel _ hne]
        have := congrArg (fun x => (((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat))⁻¹ * x) hmul
        simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
      rw [hscale, ih, fpsFinSum_mul_right]
      -- Simplify each summand * (A + B)
      let termA (i : Nat) : FPS :=
        fpsSmul (1 / ((natFact i : Nat) : Rat) * (1 / ((natFact (m - i) : Nat) : Rat)))
          (fpsMul (fpsPow A (i + 1)) (fpsPow B (m - i)))
      let termB (i : Nat) : FPS :=
        fpsSmul (1 / ((natFact i : Nat) : Rat) * (1 / ((natFact (m - i) : Nat) : Rat)))
          (fpsMul (fpsPow A i) (fpsPow B (m - i + 1)))
      have hterm : ∀ i,
          fpsMul (fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                         (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow B (m - i)))) (fpsAdd A B) =
          fpsAdd (termA i) (termB i) := by
        intro i
        rw [fpsSmul_mul, fpsMul_smul, fpsSmul_smul, fpsSmul_mul, fpsMul_add, fpsSmul_add]
        congr 1
        · congr 1
          rw [fpsMul_assoc, ← fpsMul_comm_pow_right hcomm (m - i), ← fpsMul_assoc]
          rfl
        · congr 1
          rw [fpsMul_assoc]
          rfl
      have hsum_split :
          fpsFinSum (fun i =>
            fpsMul (fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                           (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow B (m - i)))) (fpsAdd A B)) (m + 1) =
          fpsAdd (fpsFinSum termA (m + 1)) (fpsFinSum termB (m + 1)) := by
        rw [← fpsFinSum_add]
        exact fpsFinSum_congr (fun i _ => hterm i)
      rw [hsum_split]
      -- Check equality pointwise by multiplying both sides by (m + 1)
      apply fps_ext
      intro w
      have hconv : ∀ (s : Nat → FPS) (k : Nat), fpsFinSum s k w = ratFinSum (fun j => s j w) k := by
        intro s k; induction k with | zero => rfl | succ j ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
      simp only [fpsSmul, fpsAdd]
      rw [hconv, hconv, hconv]
      have hgoal :
          ratFinSum (fun i => termA i w) (m + 1) + ratFinSum (fun i => termB i w) (m + 1) =
          ((m + 1 : Nat) : Rat) *
            ratFinSum (fun i =>
              fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                     (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow B (m + 1 - i))) w) (m + 2) := by
        rw [← ratFinSum_mul_left]
        -- Split RHS into i = 0, middle 1..m, and i = m + 1; compare with shifted termA + termB
        have hRHS_split :
            ratFinSum (fun i => ((m + 1 : Nat) : Rat) *
              fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                     (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow B (m + 1 - i))) w) (m + 2) =
            ratFinSum (fun i => ((i : Nat) : Rat) *
              fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                     (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow B (m + 1 - i))) w) (m + 2) +
            ratFinSum (fun i => ((m + 1 - i : Nat) : Rat) *
              fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                     (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow B (m + 1 - i))) w) (m + 2) := by
          rw [← ratFinSum_add]
          apply ratFinSum_congr
          intro i hi
          have hsum : i + (m + 1 - i) = m + 1 := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)
          have hcast : ((m + 1 : Nat) : Rat) = (i : Rat) + ((m + 1 - i : Nat) : Rat) := by
            calc ((m + 1 : Nat) : Rat) = ((i + (m + 1 - i) : Nat) : Rat) := by rw [hsum]
              _ = (i : Rat) + ((m + 1 - i : Nat) : Rat) := Rat.natCast_add i (m + 1 - i)
          rw [hcast, Rat.add_mul]
        rw [hRHS_split]
        congr 1
        · symm
          rw [ratFinSum_succ_shift]
          have h0 : ((0 : Nat) : Rat) *
              fpsMul (fpsSmul (1 / ((natFact 0 : Nat) : Rat)) (fpsPow A 0))
                     (fpsSmul (1 / ((natFact (m + 1 - 0) : Nat) : Rat)) (fpsPow B (m + 1 - 0))) w = 0 := by
            change (0 : Rat) * _ = 0; exact Rat.zero_mul _
          rw [h0, Rat.zero_add]
          symm
          apply ratFinSum_congr
          intro i _
          rw [Nat.succ_sub_succ]
          simp only [termA, fpsSmul_mul, fpsMul_smul, fpsSmul]
          rw [← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 1
          rw [Rat.mul_assoc, Rat.mul_comm (1 / ((natFact (m - i) : Nat) : Rat)) (1 / ((natFact (i + 1) : Nat) : Rat)),
              ← Rat.mul_assoc]
          congr 1
          simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
          have hi1 : ((i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero i)
          have hi2 : ((natFact i : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero i
          have hprod : ((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hi1 hi2
          have hinv : (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat))⁻¹ =
                      ((i + 1 : Nat) : Rat)⁻¹ * ((natFact i : Nat) : Rat)⁻¹ := by
            have hmul : (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat)) *
                        (((i + 1 : Nat) : Rat)⁻¹ * ((natFact i : Nat) : Rat)⁻¹) = 1 := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact i : Nat) : Rat),
                  Rat.mul_comm ((natFact i : Nat) : Rat) ((i + 1 : Nat) : Rat)⁻¹,
                  Rat.mul_assoc, Rat.mul_inv_cancel _ hi2, Rat.mul_one, Rat.mul_inv_cancel _ hi1]
            have := congrArg (fun x => (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat))⁻¹ * x) hmul
            simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
          rw [hinv, rat_mul_inv_cancel_left hi1]
        · change ratFinSum (fun i => termB i w) (m + 1) =
                 ratFinSum (fun i => ((m + 1 - i : Nat) : Rat) *
                   fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                          (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow B (m + 1 - i))) w) (m + 1) +
                 ((m + 1 - (m + 1) : Nat) : Rat) *
                   fpsMul (fpsSmul (1 / ((natFact (m + 1) : Nat) : Rat)) (fpsPow A (m + 1)))
                          (fpsSmul (1 / ((natFact (m + 1 - (m + 1)) : Nat) : Rat)) (fpsPow B (m + 1 - (m + 1)))) w
          have hlast : ((m + 1 - (m + 1) : Nat) : Rat) *
              fpsMul (fpsSmul (1 / ((natFact (m + 1) : Nat) : Rat)) (fpsPow A (m + 1)))
                     (fpsSmul (1 / ((natFact (m + 1 - (m + 1)) : Nat) : Rat)) (fpsPow B (m + 1 - (m + 1)))) w = 0 := by
            rw [Nat.sub_self]; change (0 : Rat) * _ = 0; exact Rat.zero_mul _
          rw [hlast, Rat.add_zero]
          apply ratFinSum_congr
          intro i hi
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]
          simp only [termB, fpsSmul_mul, fpsMul_smul, fpsSmul]
          rw [← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 1
          rw [Rat.mul_comm ((((m - i) + 1 : Nat) : Rat) * (1 / ((natFact (m - i + 1) : Nat) : Rat))) (1 / ((natFact i : Nat) : Rat))]
          congr 1
          simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
          have hj1 : ((m - i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero (m - i))
          have hj2 : ((natFact (m - i) : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero (m - i)
          have hprod : ((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hj1 hj2
          have hinv : (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat))⁻¹ =
                      ((m - i + 1 : Nat) : Rat)⁻¹ * ((natFact (m - i) : Nat) : Rat)⁻¹ := by
            have hmul : (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat)) *
                        (((m - i + 1 : Nat) : Rat)⁻¹ * ((natFact (m - i) : Nat) : Rat)⁻¹) = 1 := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact (m - i) : Nat) : Rat),
                  Rat.mul_comm ((natFact (m - i) : Nat) : Rat) ((m - i + 1 : Nat) : Rat)⁻¹,
                  Rat.mul_assoc, Rat.mul_inv_cancel _ hj2, Rat.mul_one, Rat.mul_inv_cancel _ hj1]
            have := congrArg (fun x => (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat))⁻¹ * x) hmul
            simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
          rw [hinv, rat_mul_inv_cancel_left hj1]
      rw [hgoal, Rat.div_def, Rat.one_mul, rat_inv_mul_cancel_left hne]
  -- Now sum over n = 0..w.length
  apply fps_ext
  intro w
  let N := w.length + 1
  have hconv : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m w = ratFinSum (fun k => s k w) m := by
    intro s m; induction m with | zero => rfl | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
  unfold fpsExp
  have hL :
      fpsFinSum (fun n => fpsSmul (1 / ((natFact n : Nat) : Rat)) (fpsPow (fpsAdd A B) n)) N w =
      ratFinSum (fun i => ratFinSum (fun j =>
        fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
               (fpsSmul (1 / ((natFact j : Nat) : Rat)) (fpsPow B j)) w) (N - i)) N := by
    rw [hconv]
    have h1 :
        ratFinSum (fun n => fpsSmul (1 / ((natFact n : Nat) : Rat)) (fpsPow (fpsAdd A B) n) w) N =
        ratFinSum (fun n => ratFinSum (fun i =>
          fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                 (fpsSmul (1 / ((natFact (n - i) : Nat) : Rat)) (fpsPow B (n - i))) w) (n + 1)) N := by
      apply ratFinSum_congr
      intro n _
      rw [hbinom n, hconv]
    rw [h1]
    exact (ratFinSum_tri_swap w.length (fun i j =>
      fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
             (fpsSmul (1 / ((natFact j : Nat) : Rat)) (fpsPow B j)) w)).symm
  rw [hL]
  have hR1 : fpsMul (fpsExp A) (fpsExp B) w =
             fpsMul (fpsFinSum (fun i => fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i)) N)
                    (fpsFinSum (fun j => fpsSmul (1 / ((natFact j : Nat) : Rat)) (fpsPow B j)) N) w := by
    simp only [fpsMul]
    apply ratSum_congr
    intro sp hsp
    have hlen := wordSplits_len hsp
    have hEA := (fpsEval1_ge (p := fps1Exp) hA (show sp.1.length + 1 ≤ N by omega)).symm
    have hEB := (fpsEval1_ge (p := fps1Exp) hB (show sp.2.length + 1 ≤ N by omega)).symm
    change fpsEval1 fps1Exp A sp.1 * fpsEval1 fps1Exp B sp.2 = _
    rw [hEA, hEB]
    rfl
  change ratFinSum _ N = fpsMul (fpsExp A) (fpsExp B) w
  rw [hR1, fpsFinSum_mul_right, hconv]
  apply ratFinSum_congr
  intro i _
  rw [fpsFinSum_mul_left, hconv]
  symm
  exact ratFinSum_eq_of_zero_above (by omega) (fun j hj _ => by
    have hord : HasOrderGe (i + j)
        (fpsMul (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                (fpsSmul (1 / ((natFact j : Nat) : Rat)) (fpsPow B j))) :=
      hasOrderGe_mul (hasOrderGe_smul _ (hasOrderGe_pow_one hA i))
                     (hasOrderGe_smul _ (hasOrderGe_pow_one hB j))
    exact hord w (by omega))

private theorem fpsExp_neg_mul {A : FPS} (hA : HasOrderGe 1 A) :
    fpsMul (fpsExp (fpsNeg A)) (fpsExp A) = fpsOne := by
  have hcomm : fpsMul (fpsNeg A) A = fpsMul A (fpsNeg A) := by
    rw [fpsNeg_mul, fpsMul_neg]
  rw [← fpsExp_add_comm (hasOrderGe_neg hA) hA hcomm, fpsNeg_add]
  apply fps_ext
  intro w
  unfold fpsExp
  have h1 := fpsFinSum_eq_of_zero_above (s := fun k => fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow fpsZero k))
    (w := w) (m := 1) (n := w.length + 1) (Nat.succ_le_succ (Nat.zero_le _)) (fun k hk _ => by
      cases k with
      | zero => omega
      | succ j => simp [fpsPow, fpsMul_zero, fpsSmul, fpsZero, Rat.mul_zero])
  rw [h1]
  change (0 : Rat) + (1 / ((1 : Nat) : Rat)) * fpsOne w = fpsOne w
  have h1 : (1 / ((1 : Nat) : Rat)) = 1 := rat_one_div_one
  rw [h1, Rat.zero_add, Rat.one_mul]

private theorem fpsExp_mul_neg {A : FPS} (hA : HasOrderGe 1 A) :
    fpsMul (fpsExp A) (fpsExp (fpsNeg A)) = fpsOne := by
  have h := fpsExp_neg_mul (hasOrderGe_neg hA)
  rwa [fpsNeg_neg] at h

private theorem grpComm_eq_log (A B : FPS) :
    grpComm A B =
    fpsLog1p (fpsSub (fpsMul (fpsMul (fpsMul (fpsExp (fpsNeg A)) (fpsExp (fpsNeg B))) (fpsExp A)) (fpsExp B)) fpsOne) := by
  unfold grpComm
  change fpsLog1p (fpsSub (fpsMul (fpsExp (bch (bch (fpsNeg A) (fpsNeg B)) A)) (fpsExp B)) fpsOne) = _
  rw [fpsExp_bch, fpsExp_bch]

private theorem hasOrderGe_exp_sub_one_sub {a : Nat} {A : FPS} (ha : 1 ≤ a) (hA : HasOrderGe a A) :
    HasOrderGe (2 * a) (fpsSub (fpsExp A) (fpsAdd fpsOne A)) := by
  intro w hw
  simp only [fpsSub, fpsAdd, fpsExp]
  have htrunc :
      fpsFinSum (fun k => fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k)) (w.length + 1) w =
      fpsFinSum (fun k => fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k)) 2 w := by
    rcases Decidable.em (w.length + 1 ≤ 2) with hlen | hlen
    · symm
      exact fpsFinSum_eq_of_zero_above hlen (fun k hk _ => by
        simp only [fpsSmul]
        have hka : k * 1 ≤ k * a := Nat.mul_le_mul_left k ha
        rw [Nat.mul_one] at hka
        rw [hasOrderGe_pow hA k w (by omega), Rat.mul_zero])
    · exact fpsFinSum_eq_of_zero_above (by omega) (fun k hk _ => by
        simp only [fpsSmul]
        have hka : 2 * a ≤ k * a := Nat.mul_le_mul_right a hk
        rw [hasOrderGe_pow hA k w (by omega), Rat.mul_zero])
  rw [htrunc]
  change (((0 : Rat) + (1 / ((1 : Nat) : Rat)) * fpsPow A 0 w) +
          (1 / ((1 : Nat) : Rat)) * fpsPow A 1 w) - (fpsOne w + A w) = 0
  have hp1 : fpsPow A 1 = A := fpsOne_mul A
  have h1 : (1 / ((1 : Nat) : Rat)) = 1 := rat_one_div_one
  rw [hp1, h1, Rat.zero_add, Rat.one_mul, Rat.one_mul]
  exact rat_sub_self _

private theorem hasOrderGe_log1p_sub {a : Nat} {u : FPS} (ha : 1 ≤ a) (hu : HasOrderGe a u) :
    HasOrderGe (2 * a) (fpsSub (fpsLog1p u) u) := by
  intro w hw
  change fpsFinSum (fun k => match k with
    | 0 => fpsZero
    | j + 1 => fpsSmul (negOnePow j / ((j + 1 : Nat) : Rat)) (fpsPow u (j + 1))) (w.length + 1) w - u w = 0
  have htrunc :
      fpsFinSum (fun k => match k with
        | 0 => fpsZero
        | j + 1 => fpsSmul (negOnePow j / ((j + 1 : Nat) : Rat)) (fpsPow u (j + 1))) (w.length + 1) w =
      fpsFinSum (fun k => match k with
        | 0 => fpsZero
        | j + 1 => fpsSmul (negOnePow j / ((j + 1 : Nat) : Rat)) (fpsPow u (j + 1))) 2 w := by
    rcases Decidable.em (w.length + 1 ≤ 2) with hlen | hlen
    · symm
      exact fpsFinSum_eq_of_zero_above hlen (fun k hk _ => by
        cases k with
        | zero => rfl
        | succ j =>
          simp only [fpsSmul]
          have hka : (j + 1) * 1 ≤ (j + 1) * a := Nat.mul_le_mul_left (j + 1) ha
          rw [Nat.mul_one] at hka
          rw [hasOrderGe_pow hu (j + 1) w (by omega), Rat.mul_zero])
    · exact fpsFinSum_eq_of_zero_above (by omega) (fun k hk _ => by
        cases k with
        | zero => rfl
        | succ j =>
          simp only [fpsSmul]
          have hka : 2 * a ≤ (j + 1) * a := Nat.mul_le_mul_right a hk
          rw [hasOrderGe_pow hu (j + 1) w (by omega), Rat.mul_zero])
  rw [htrunc]
  change (((0 : Rat) + 0) + (1 / ((1 : Nat) : Rat)) * fpsPow u 1 w) - u w = 0
  have hp1 : fpsPow u 1 = u := fpsOne_mul u
  have h1 : (1 / ((1 : Nat) : Rat)) = 1 := rat_one_div_one
  rw [hp1, h1, Rat.zero_add, Rat.zero_add, Rat.one_mul, rat_sub_self]

private theorem lieBracket_one_left (f : FPS) : lieBracket fpsOne f = fpsZero := by
  unfold lieBracket
  rw [fpsOne_mul, fpsMul_one, fpsSub_self]

private theorem lieBracket_one_right (f : FPS) : lieBracket f fpsOne = fpsZero := by
  unfold lieBracket
  rw [fpsMul_one, fpsOne_mul, fpsSub_self]

private theorem lieBracket_add_left (f g h : FPS) :
    lieBracket (fpsAdd f g) h = fpsAdd (lieBracket f h) (lieBracket g h) := by
  apply fps_ext; intro w
  simp only [lieBracket, fpsAdd_mul, fpsMul_add, fpsSub, fpsAdd]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  rw [Rat.add_assoc, rat_add_left_comm (fpsMul g h w), ← Rat.add_assoc]

private theorem lieBracket_add_right (f g h : FPS) :
    lieBracket f (fpsAdd g h) = fpsAdd (lieBracket f g) (lieBracket f h) := by
  apply fps_ext; intro w
  simp only [lieBracket, fpsAdd_mul, fpsMul_add, fpsSub, fpsAdd]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  rw [Rat.add_assoc, rat_add_left_comm (fpsMul f h w), ← Rat.add_assoc]

private theorem lieBracket_neg_left (f g : FPS) :
    lieBracket (fpsNeg f) g = fpsNeg (lieBracket f g) := by
  apply fps_ext; intro w
  simp only [lieBracket, fpsNeg_mul, fpsMul_neg, fpsSub, fpsNeg]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]

private theorem lieBracket_antisymm (f g : FPS) :
    lieBracket f g = fpsNeg (lieBracket g f) := by
  apply fps_ext; intro w
  simp only [lieBracket, fpsSub, fpsNeg]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]

private theorem grpComm_order_and_leading {a b : Nat} {A B : FPS}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hA : HasOrderGe a A) (hB : HasOrderGe b B) :
    HasOrderGe (a + b) (grpComm A B) ∧
    HasOrderGe (a + b + 1) (fpsSub (grpComm A B) (lieBracket A B)) := by
  have hA1 : HasOrderGe 1 A := hasOrderGe_mono ha hA
  have hB1 : HasOrderGe 1 B := hasOrderGe_mono hb hB
  let U := fpsSub (fpsMul (fpsMul (fpsMul (fpsExp (fpsNeg A)) (fpsExp (fpsNeg B))) (fpsExp A)) (fpsExp B)) fpsOne
  -- Key exact identity: U = exp(-A) * [exp(-B), exp(A)] * exp(B)
  have hU_eq : U = fpsMul (fpsMul (fpsExp (fpsNeg A)) (lieBracket (fpsExp (fpsNeg B)) (fpsExp A))) (fpsExp B) := by
    unfold U lieBracket
    rw [fpsMul_sub, fpsSub_mul]
    congr 1
    · rw [← fpsMul_assoc (fpsExp (fpsNeg A))]
    · rw [← fpsMul_assoc (fpsExp (fpsNeg A)) (fpsExp A) (fpsExp (fpsNeg B)),
          fpsExp_neg_mul hA1, fpsOne_mul, fpsExp_neg_mul hB1]
  -- Expand [exp(-B), exp(A)] = [A, B] + (order >= a + b + 1)
  let RB := fpsSub (fpsExp (fpsNeg B)) (fpsAdd fpsOne (fpsNeg B))
  let RA := fpsSub (fpsExp A) (fpsAdd fpsOne A)
  have hRB : HasOrderGe (2 * b) RB := hasOrderGe_exp_sub_one_sub hb (hasOrderGe_neg hB)
  have hRA : HasOrderGe (2 * a) RA := hasOrderGe_exp_sub_one_sub ha hA
  have hEB_decomp : fpsExp (fpsNeg B) = fpsAdd (fpsAdd fpsOne (fpsNeg B)) RB := by
    apply fps_ext; intro w; simp only [RB, fpsAdd, fpsSub]
    rw [Rat.sub_eq_add_neg, Rat.add_comm (fpsExp (fpsNeg B) w), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have hEA_decomp : fpsExp A = fpsAdd (fpsAdd fpsOne A) RA := by
    apply fps_ext; intro w; simp only [RA, fpsAdd, fpsSub]
    rw [Rat.sub_eq_add_neg, Rat.add_comm (fpsExp A w), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have hbr_diff : HasOrderGe (a + b + 1)
      (fpsSub (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) (lieBracket A B)) := by
    rw [hEB_decomp, hEA_decomp, lieBracket_add_left, lieBracket_add_left,
        lieBracket_one_left, fpsZero_add,
        lieBracket_add_right, lieBracket_add_right, lieBracket_one_right, fpsZero_add,
        lieBracket_add_right, lieBracket_add_right, lieBracket_one_right, fpsZero_add]
    have hmain_br : lieBracket (fpsNeg B) A = lieBracket A B := by
      rw [lieBracket_neg_left, lieBracket_antisymm B A, fpsNeg_neg]
    rw [hmain_br]
    have hcancel :
        fpsSub (fpsAdd (fpsAdd (lieBracket A B) (lieBracket (fpsNeg B) RA))
                       (fpsAdd (lieBracket RB A) (lieBracket RB RA)))
               (lieBracket A B) =
        fpsAdd (lieBracket (fpsNeg B) RA) (fpsAdd (lieBracket RB A) (lieBracket RB RA)) := by
      apply fps_ext; intro w; simp only [fpsSub, fpsAdd]
      rw [Rat.add_assoc, Rat.sub_eq_add_neg, Rat.add_comm (lieBracket A B w),
          Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [hcancel]
    exact hasOrderGe_add
      (hasOrderGe_mono (by omega) (hasOrderGe_lieBracket (hasOrderGe_neg hB) hRA))
      (hasOrderGe_add
        (hasOrderGe_mono (by omega) (hasOrderGe_lieBracket hRB hA))
        (hasOrderGe_mono (by omega) (hasOrderGe_lieBracket hRB hRA)))
  have hbr_ord : HasOrderGe (a + b) (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) := by
    have h1 := hasOrderGe_add (hasOrderGe_mono (by omega) hbr_diff) (hasOrderGe_lieBracket hA hB)
    have heq : fpsAdd (fpsSub (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) (lieBracket A B)) (lieBracket A B) =
               lieBracket (fpsExp (fpsNeg B)) (fpsExp A) := by
      apply fps_ext; intro w; simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, rat_neg_add, Rat.add_zero]
    rwa [heq] at h1
  -- Now show U - [A, B] has order >= a + b + 1
  let EA' := fpsSub (fpsExp (fpsNeg A)) fpsOne
  let EB' := fpsSub (fpsExp B) fpsOne
  have hEA' : HasOrderGe 1 EA' := hasOrderGe_expSubOne (fpsNeg A)
  have hEB' : HasOrderGe 1 EB' := hasOrderGe_expSubOne B
  have hEA_eq : fpsExp (fpsNeg A) = fpsAdd fpsOne EA' := by
    apply fps_ext; intro w; simp only [EA', fpsAdd, fpsSub]
    rw [Rat.sub_eq_add_neg, Rat.add_comm (fpsExp (fpsNeg A) w), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have hEB_eq : fpsExp B = fpsAdd fpsOne EB' := by
    apply fps_ext; intro w; simp only [EB', fpsAdd, fpsSub]
    rw [Rat.sub_eq_add_neg, Rat.add_comm (fpsExp B w), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add]
  have hU_diff_br : HasOrderGe (a + b + 1) (fpsSub U (lieBracket (fpsExp (fpsNeg B)) (fpsExp A))) := by
    rw [hU_eq, hEA_eq, hEB_eq, fpsAdd_mul, fpsOne_mul, fpsAdd_mul,
        fpsMul_add, fpsMul_one, fpsMul_add, fpsMul_one]
    have hcancel :
        fpsSub (fpsAdd (fpsAdd (lieBracket (fpsExp (fpsNeg B)) (fpsExp A))
                               (fpsMul (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) EB'))
                       (fpsAdd (fpsMul EA' (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)))
                               (fpsMul (fpsMul EA' (lieBracket (fpsExp (fpsNeg B)) (fpsExp A))) EB')))
               (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) =
        fpsAdd (fpsMul (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) EB')
               (fpsAdd (fpsMul EA' (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)))
                       (fpsMul (fpsMul EA' (lieBracket (fpsExp (fpsNeg B)) (fpsExp A))) EB')) := by
      apply fps_ext; intro w; simp only [fpsSub, fpsAdd]
      rw [Rat.add_assoc, Rat.sub_eq_add_neg, Rat.add_comm (lieBracket (fpsExp (fpsNeg B)) (fpsExp A) w),
          Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    rw [hcancel]
    exact hasOrderGe_add
      (hasOrderGe_mul hbr_ord hEB')
      (hasOrderGe_add
        (hasOrderGe_mono (by omega) (hasOrderGe_mul hEA' hbr_ord))
        (hasOrderGe_mono (by omega) (hasOrderGe_mul (hasOrderGe_mul hEA' hbr_ord) hEB')))
  have hU_diff : HasOrderGe (a + b + 1) (fpsSub U (lieBracket A B)) := by
    have h := hasOrderGe_add hU_diff_br hbr_diff
    have heq : fpsAdd (fpsSub U (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)))
                      (fpsSub (lieBracket (fpsExp (fpsNeg B)) (fpsExp A)) (lieBracket A B)) =
               fpsSub U (lieBracket A B) := by
      apply fps_ext; intro w; simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
          ← Rat.add_assoc (-(lieBracket (fpsExp (fpsNeg B)) (fpsExp A) w)),
          rat_neg_add, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rwa [heq] at h
  have hU_ord : HasOrderGe (a + b) U := by
    have h := hasOrderGe_add (hasOrderGe_mono (by omega) hU_diff) (hasOrderGe_lieBracket hA hB)
    have heq : fpsAdd (fpsSub U (lieBracket A B)) (lieBracket A B) = U := by
      apply fps_ext; intro w; simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, rat_neg_add, Rat.add_zero]
    rwa [heq] at h
  -- Finally apply log1p to U
  have hlog_sub : HasOrderGe (2 * (a + b)) (fpsSub (fpsLog1p U) U) :=
    hasOrderGe_log1p_sub (by omega) hU_ord
  have hgc_eq : grpComm A B = fpsLog1p U := grpComm_eq_log A B
  have hgc_diff : HasOrderGe (a + b + 1) (fpsSub (grpComm A B) (lieBracket A B)) := by
    rw [hgc_eq]
    have h := hasOrderGe_add (hasOrderGe_mono (by omega) hlog_sub) hU_diff
    have heq : fpsAdd (fpsSub (fpsLog1p U) U) (fpsSub U (lieBracket A B)) =
               fpsSub (fpsLog1p U) (lieBracket A B) := by
      apply fps_ext; intro w; simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
          ← Rat.add_assoc (-(U w)), rat_neg_add, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rwa [heq] at h
  have hgc_ord : HasOrderGe (a + b) (grpComm A B) := by
    have h := hasOrderGe_add (hasOrderGe_mono (by omega) hgc_diff) (hasOrderGe_lieBracket hA hB)
    have heq : fpsAdd (fpsSub (grpComm A B) (lieBracket A B)) (lieBracket A B) = grpComm A B := by
      apply fps_ext; intro w; simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, rat_neg_add, Rat.add_zero]
    rwa [heq] at h
  exact ⟨hgc_ord, hgc_diff⟩


/-!
## Section 4: Tensor square FPS2, coproduct, primitive closure under BCH, and Dynkin-Specht-Wever
-/

/-- Completed tensor square Q<<X, Y>> (x) Q<<X, Y>>. -/
private abbrev FPS2 := Word → Word → Rat

private def fps2Zero : FPS2 := fun _ _ => 0
private def fps2One : FPS2 := fun u v => match u, v with | [], [] => 1 | _, _ => 0
private def fps2Add (F G : FPS2) : FPS2 := fun u v => F u v + G u v
private def fps2Smul (c : Rat) (F : FPS2) : FPS2 := fun u v => c * F u v

private def fps2Mul (F G : FPS2) : FPS2 := fun u v =>
  ratSum ((wordSplits u).map (fun pu =>
    ratSum ((wordSplits v).map (fun pv => F pu.1 pv.1 * G pu.2 pv.2))))

private def fps2Pow (F : FPS2) : Nat → FPS2
  | 0 => fps2One
  | k + 1 => fps2Mul (fps2Pow F k) F

private def fps2FinSum (seq : Nat → FPS2) : Nat → FPS2
  | 0 => fps2Zero
  | n + 1 => fps2Add (fps2FinSum seq n) (seq n)

private def fps2Exp (F : FPS2) : FPS2 := fun u v =>
  fps2FinSum (fun k => fps2Smul (1 / ((natFact k : Nat) : Rat)) (fps2Pow F k))
    (u.length + v.length + 1) u v

private def tensorL (f : FPS) : FPS2 := fun u v => match v with | [] => f u | _ :: _ => 0
private def tensorR (g : FPS) : FPS2 := fun u v => match u with | [] => g v | _ :: _ => 0
private def tensorProd (f g : FPS) : FPS2 := fun u v => f u * g v

private theorem fps2_ext {F G : FPS2} (h : ∀ u v, F u v = G u v) : F = G :=
  funext (fun u => funext (fun v => h u v))

private theorem fps2Add_zero (F : FPS2) : fps2Add F fps2Zero = F :=
  fps2_ext (fun u v => Rat.add_zero (F u v))

private theorem fps2Zero_add (F : FPS2) : fps2Add fps2Zero F = F :=
  fps2_ext (fun u v => Rat.zero_add (F u v))

private theorem fps2Smul_add (c : Rat) (F G : FPS2) :
    fps2Smul c (fps2Add F G) = fps2Add (fps2Smul c F) (fps2Smul c G) :=
  fps2_ext (fun u v => Rat.mul_add c (F u v) (G u v))

private theorem fps2Smul_smul (c d : Rat) (F : FPS2) :
    fps2Smul c (fps2Smul d F) = fps2Smul (c * d) F :=
  fps2_ext (fun u v => (Rat.mul_assoc c d (F u v)).symm)

private theorem fps2Mul_add (F G H : FPS2) :
    fps2Mul F (fps2Add G H) = fps2Add (fps2Mul F G) (fps2Mul F H) := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, fps2Add]
  rw [← ratSum_map_add]
  apply ratSum_congr; intro pu _
  rw [← ratSum_map_add]
  apply ratSum_congr; intro pv _
  exact Rat.mul_add _ _ _

private theorem fps2Add_mul (F G H : FPS2) :
    fps2Mul (fps2Add F G) H = fps2Add (fps2Mul F H) (fps2Mul G H) := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, fps2Add]
  rw [← ratSum_map_add]
  apply ratSum_congr; intro pu _
  rw [← ratSum_map_add]
  apply ratSum_congr; intro pv _
  exact Rat.add_mul _ _ _

private theorem fps2Smul_mul (c : Rat) (F G : FPS2) :
    fps2Mul (fps2Smul c F) G = fps2Smul c (fps2Mul F G) := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, fps2Smul]
  rw [← ratSum_map_mul_left]
  apply ratSum_congr; intro pu _
  rw [← ratSum_map_mul_left]
  apply ratSum_congr; intro pv _
  exact Rat.mul_assoc _ _ _

private theorem fps2Mul_smul (c : Rat) (F G : FPS2) :
    fps2Mul F (fps2Smul c G) = fps2Smul c (fps2Mul F G) := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, fps2Smul]
  rw [← ratSum_map_mul_left]
  apply ratSum_congr; intro pu _
  rw [← ratSum_map_mul_left]
  apply ratSum_congr; intro pv _
  rw [← Rat.mul_assoc, Rat.mul_comm (F pu.1 pv.1) c, Rat.mul_assoc]

private theorem fps2Zero_mul (F : FPS2) : fps2Mul fps2Zero F = fps2Zero := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, fps2Zero]
  exact ratSum_eq_zero_of_forall (fun _ _ => ratSum_eq_zero_of_forall (fun _ _ => Rat.zero_mul _))

private theorem fps2One_mul (F : FPS2) : fps2Mul fps2One F = F := by
  apply fps2_ext; intro u v
  cases u with
  | nil =>
    cases v with
    | nil => simp [fps2Mul, wordSplits, fps2One, ratSum, Rat.one_mul, Rat.add_zero]
    | cons b tv =>
      simp only [fps2Mul, wordSplits, List.map_cons, List.map_nil, ratSum, fps2One,
        Rat.one_mul, Rat.add_zero]
      rw [ratSum_map_comp]
      have hz : ratSum ((wordSplits tv).map (fun x => (0 : Rat) * F [] x.2)) = 0 :=
        ratSum_eq_zero_of_forall (fun _ _ => Rat.zero_mul _)
      rw [hz, Rat.add_zero]
  | cons a tu =>
    simp only [fps2Mul, wordSplits, List.map_cons, ratSum]
    have hrest : ratSum (((wordSplits tu).map (fun p => (a :: p.1, p.2))).map
        (fun pu => ratSum ((wordSplits v).map (fun pv => fps2One pu.1 pv.1 * F pu.2 pv.2)))) = 0 := by
      rw [ratSum_map_comp]
      exact ratSum_eq_zero_of_forall (fun _ _ =>
        ratSum_eq_zero_of_forall (fun _ _ => by simp [fps2One, Rat.zero_mul]))
    rw [hrest, Rat.add_zero]
    cases v with
    | nil => simp [wordSplits, fps2One, ratSum, Rat.one_mul, Rat.add_zero]
    | cons b tv =>
      simp only [wordSplits, List.map_cons, ratSum, fps2One, Rat.one_mul]
      rw [ratSum_map_comp]
      have hz : ratSum ((wordSplits tv).map (fun x => (0 : Rat) * F (a :: tu) x.2)) = 0 :=
        ratSum_eq_zero_of_forall (fun _ _ => Rat.zero_mul _)
      rw [hz, Rat.add_zero]

private theorem fps2Mul_tensorProd (f1 g1 f2 g2 : FPS) :
    fps2Mul (tensorProd f1 g1) (tensorProd f2 g2) = tensorProd (fpsMul f1 f2) (fpsMul g1 g2) := by
  apply fps2_ext; intro u v
  simp only [fps2Mul, tensorProd, fpsMul]
  rw [← ratSum_map_mul_right]
  apply ratSum_congr; intro pu _
  rw [← ratSum_map_mul_left]
  apply ratSum_congr; intro pv _
  calc f1 pu.1 * g1 pv.1 * (f2 pu.2 * g2 pv.2)
      = f1 pu.1 * (g1 pv.1 * (f2 pu.2 * g2 pv.2)) := Rat.mul_assoc _ _ _
    _ = f1 pu.1 * ((g1 pv.1 * f2 pu.2) * g2 pv.2) := by rw [Rat.mul_assoc]
    _ = f1 pu.1 * ((f2 pu.2 * g1 pv.1) * g2 pv.2) := by rw [Rat.mul_comm (g1 pv.1) (f2 pu.2)]
    _ = f1 pu.1 * (f2 pu.2 * (g1 pv.1 * g2 pv.2)) := by rw [Rat.mul_assoc]
    _ = f1 pu.1 * f2 pu.2 * (g1 pv.1 * g2 pv.2) := (Rat.mul_assoc _ _ _).symm

private theorem tensorL_eq_prod (f : FPS) : tensorL f = tensorProd f fpsOne := by
  apply fps2_ext; intro u v
  cases v with
  | nil => simp [tensorL, tensorProd, fpsOne, Rat.mul_one]
  | cons _ _ => simp [tensorL, tensorProd, fpsOne, Rat.mul_zero]

private theorem tensorR_eq_prod (g : FPS) : tensorR g = tensorProd fpsOne g := by
  apply fps2_ext; intro u v
  cases u with
  | nil => simp [tensorR, tensorProd, fpsOne, Rat.one_mul]
  | cons _ _ => simp [tensorR, tensorProd, fpsOne, Rat.zero_mul]

private theorem fps2FinSum_add (s1 s2 : Nat → FPS2) (n : Nat) :
    fps2FinSum (fun k => fps2Add (s1 k) (s2 k)) n = fps2Add (fps2FinSum s1 n) (fps2FinSum s2 n) := by
  induction n with
  | zero => simp [fps2FinSum, fps2Add_zero]
  | succ m ih =>
    simp only [fps2FinSum, ih]
    apply fps2_ext; intro u v
    simp only [fps2Add]
    rw [Rat.add_assoc, rat_add_left_comm (fps2FinSum s2 m u v), ← Rat.add_assoc]

private theorem fps2FinSum_congr {s1 s2 : Nat → FPS2} {n : Nat}
    (h : ∀ k, k < n → s1 k = s2 k) : fps2FinSum s1 n = fps2FinSum s2 n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fps2FinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem fps2FinSum_mul_right (s : Nat → FPS2) (G : FPS2) (n : Nat) :
    fps2Mul (fps2FinSum s n) G = fps2FinSum (fun k => fps2Mul (s k) G) n := by
  induction n with
  | zero => simp [fps2FinSum, fps2Zero_mul]
  | succ m ih => simp only [fps2FinSum, fps2Add_mul, ih]

private theorem fps2FinSum_eq_of_zero_above {s : Nat → FPS2} {u v : Word} {m n : Nat}
    (hmn : m ≤ n) (hz : ∀ k, m ≤ k → k < n → s k u v = 0) :
    fps2FinSum s n u v = fps2FinSum s m u v := by
  induction n with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst this; rfl
  | succ j ih =>
    rcases Decidable.em (m ≤ j) with hmj | hmj
    · simp only [fps2FinSum, fps2Add]
      rw [ih hmj (fun k hk1 hk2 => hz k hk1 (Nat.lt_succ_of_lt hk2))]
      rw [hz j hmj (Nat.lt_succ_self j), Rat.add_zero]
    · have : m = j + 1 := Nat.le_antisymm hmn (Nat.lt_of_not_le hmj)
      subst this; rfl

private theorem fps2Pow_zero_of_lt {F : FPS2} (hF : F [] [] = 0) (k : Nat) :
    ∀ u v : Word, u.length + v.length < k → fps2Pow F k u v = 0 := by
  induction k with
  | zero => intro u v h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro u v h
    simp only [fps2Pow, fps2Mul]
    apply ratSum_eq_zero_of_forall; intro pu hpu
    apply ratSum_eq_zero_of_forall; intro pv hpv
    have hlu := wordSplits_len hpu
    have hlv := wordSplits_len hpv
    rcases Decidable.em (pu.1.length + pv.1.length < m) with h1 | h1
    · rw [ih pu.1 pv.1 h1, Rat.zero_mul]
    · have h2 : pu.2.length = 0 ∧ pv.2.length = 0 := by omega
      have hu2 : pu.2 = [] := List.eq_nil_of_length_eq_zero h2.1
      have hv2 : pv.2 = [] := List.eq_nil_of_length_eq_zero h2.2
      rw [hu2, hv2, hF, Rat.mul_zero]

private theorem fps2Pow_congr_of_lt {F G : FPS2} (hF : F [] [] = 0) (hG : G [] [] = 0)
    {n : Nat} (heq : ∀ u v : Word, u.length + v.length < n → F u v = G u v) :
    ∀ k : Nat, 2 ≤ k → ∀ u v : Word, u.length + v.length ≤ n → fps2Pow F k u v = fps2Pow G k u v := by
  -- First prove for k >= 1 on strictly smaller lengths < n
  have hlt : ∀ k : Nat, ∀ u v : Word, u.length + v.length < n → fps2Pow F k u v = fps2Pow G k u v := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro u v hlen
      simp only [fps2Pow, fps2Mul]
      apply ratSum_congr; intro pu hpu
      apply ratSum_congr; intro pv hpv
      have hlu := wordSplits_len hpu
      have hlv := wordSplits_len hpv
      rw [ih pu.1 pv.1 (by omega), heq pu.2 pv.2 (by omega)]
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    intro u v hlen
    simp only [fps2Pow, fps2Mul]
    apply ratSum_congr; intro pu hpu
    apply ratSum_congr; intro pv hpv
    have hlu := wordSplits_len hpu
    have hlv := wordSplits_len hpv
    rcases Decidable.em (pu.1.length + pv.1.length = 0) with h1 | h1
    · have hzm : fps2Pow F m pu.1 pv.1 = 0 := fps2Pow_zero_of_lt hF m pu.1 pv.1 (by omega)
      have hzg : fps2Pow G m pu.1 pv.1 = 0 := fps2Pow_zero_of_lt hG m pu.1 pv.1 (by omega)
      rw [hzm, hzg, Rat.zero_mul, Rat.zero_mul]
    · rcases Decidable.em (pu.2.length + pv.2.length = 0) with h2 | h2
      · have hu2 : pu.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv2 : pv.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hu2, hv2, hF, hG, Rat.mul_zero, Rat.mul_zero]
      · rw [hlt m pu.1 pv.1 (by omega), heq pu.2 pv.2 (by omega)]

/-- Injectivity of fps2Exp on augmented elements of FPS2. -/
private theorem fps2Exp_inj {F G : FPS2} (hF : F [] [] = 0) (hG : G [] [] = 0)
    (hexp : fps2Exp F = fps2Exp G) : F = G := by
  have hstrong : ∀ n : Nat, ∀ u v : Word, u.length + v.length ≤ n → F u v = G u v := by
    intro n
    induction n with
    | zero =>
      intro u v hlen
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hu, hv, hF, hG]
    | succ m ih =>
      intro u v hlen
      rcases Decidable.em (u.length + v.length ≤ m) with hlt | hlt
      · exact ih u v hlt
      · have heqn : u.length + v.length = m + 1 := by omega
        have hEq := congrFun (congrFun hexp u) v
        unfold fps2Exp at hEq
        rw [heqn] at hEq
        have hconv : ∀ (s : Nat → FPS2) (k : Nat), fps2FinSum s k u v = ratFinSum (fun j => s j u v) k := by
          intro s k; induction k with | zero => rfl | succ j ihk => simp only [fps2FinSum, fps2Add, ratFinSum, ihk]
        rw [hconv, hconv] at hEq
        rw [ratFinSum_succ_shift, ratFinSum_succ_shift, ratFinSum_succ_shift, ratFinSum_succ_shift] at hEq
        have htail :
            ratFinSum (fun k => fps2Smul (1 / ((natFact (k + 2) : Nat) : Rat)) (fps2Pow F (k + 2)) u v) m =
            ratFinSum (fun k => fps2Smul (1 / ((natFact (k + 2) : Nat) : Rat)) (fps2Pow G (k + 2)) u v) m := by
          apply ratFinSum_congr
          intro k _
          simp only [fps2Smul]
          congr 1
          exact fps2Pow_congr_of_lt hF hG (fun u' v' h' => ih u' v' (Nat.lt_succ_iff.mp h'))
            (k + 2) (Nat.le_add_left 2 k) u v hlen
        have hpow1F : fps2Pow F 1 = F := fps2One_mul F
        have hpow1G : fps2Pow G 1 = G := fps2One_mul G
        have h1F : fps2Smul (1 / ((natFact 1 : Nat) : Rat)) (fps2Pow F 1) u v = F u v := by
          simp only [fps2Smul, hpow1F, natFact]
          change (1 / ((1 : Nat) : Rat)) * F u v = F u v
          rw [rat_one_div_one, Rat.one_mul]
        have h1G : fps2Smul (1 / ((natFact 1 : Nat) : Rat)) (fps2Pow G 1) u v = G u v := by
          simp only [fps2Smul, hpow1G, natFact]
          change (1 / ((1 : Nat) : Rat)) * G u v = G u v
          rw [rat_one_div_one, Rat.one_mul]
        have h0eq : fps2Smul (1 / ((natFact 0 : Nat) : Rat)) (fps2Pow F 0) u v =
                    fps2Smul (1 / ((natFact 0 : Nat) : Rat)) (fps2Pow G 0) u v := rfl
        rw [h0eq, h1F, h1G, htail] at hEq
        -- Cancel left constant and right tail
        have h2 := congrArg (fun x => -(fps2Smul (1 / ((natFact 0 : Nat) : Rat)) (fps2Pow G 0) u v) + x) hEq
        simp only [← Rat.add_assoc, rat_neg_add, Rat.zero_add] at h2
        have h3 := congrArg (fun x => x + -(ratFinSum (fun k => fps2Smul (1 / ((natFact (k + 2) : Nat) : Rat)) (fps2Pow G (k + 2)) u v) m)) h2
        simp only [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h3
        exact h3
  exact fps2_ext (fun u v => hstrong (u.length + v.length) u v (Nat.le_refl _))

/-- Binomial identity for exp(A (x) 1 + 1 (x) A) = exp(A) (x) exp(A) in FPS2. -/
private theorem fps2Exp_tensorL_add_tensorR {A : FPS} (hA : HasOrderGe 1 A) :
    fps2Exp (fps2Add (tensorL A) (tensorR A)) = tensorProd (fpsExp A) (fpsExp A) := by
  have hbinom : ∀ n : Nat,
      fps2Smul (1 / ((natFact n : Nat) : Rat)) (fps2Pow (fps2Add (tensorL A) (tensorR A)) n) =
      fps2FinSum (fun i =>
        tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                   (fpsSmul (1 / ((natFact (n - i) : Nat) : Rat)) (fpsPow A (n - i)))) (n + 1) := by
    intro n
    induction n with
    | zero =>
      apply fps2_ext; intro u v
      change (1 / ((1 : Nat) : Rat)) * fps2One u v =
             0 + ((1 / ((1 : Nat) : Rat)) * fpsOne u) * ((1 / ((1 : Nat) : Rat)) * fpsOne v)
      rw [rat_one_div_one, Rat.one_mul, Rat.one_mul, Rat.one_mul, Rat.zero_add]
      cases u <;> cases v <;> simp [fps2One, fpsOne, Rat.mul_zero]
    | succ m ih =>
      have hne : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero m)
      have hscale :
          fps2Smul (1 / ((natFact (m + 1) : Nat) : Rat)) (fps2Pow (fps2Add (tensorL A) (tensorR A)) (m + 1)) =
          fps2Smul (1 / ((m + 1 : Nat) : Rat))
            (fps2Mul (fps2Smul (1 / ((natFact m : Nat) : Rat)) (fps2Pow (fps2Add (tensorL A) (tensorR A)) m))
                     (fps2Add (tensorL A) (tensorR A))) := by
        rw [fps2Smul_mul, fps2Smul_smul]
        congr 1
        simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
        have h2 : ((natFact m : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero m
        have hprod : ((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hne h2
        have hmul : (((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat)) *
                    (((m + 1 : Nat) : Rat)⁻¹ * ((natFact m : Nat) : Rat)⁻¹) = 1 := by
          rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact m : Nat) : Rat),
              Rat.mul_comm ((natFact m : Nat) : Rat) ((m + 1 : Nat) : Rat)⁻¹,
              Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one, Rat.mul_inv_cancel _ hne]
        have := congrArg (fun x => (((m + 1 : Nat) : Rat) * ((natFact m : Nat) : Rat))⁻¹ * x) hmul
        simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
      rw [hscale, ih, fps2FinSum_mul_right]
      let tL (i : Nat) : FPS2 :=
        tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A (i + 1)))
                   (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow A (m - i)))
      let tR (i : Nat) : FPS2 :=
        tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                   (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow A (m - i + 1)))
      have hterm : ∀ i,
          fps2Mul (tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                              (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow A (m - i))))
                  (fps2Add (tensorL A) (tensorR A)) =
          fps2Add (tL i) (tR i) := by
        intro i
        rw [fps2Mul_add, tensorL_eq_prod, tensorR_eq_prod, fps2Mul_tensorProd, fps2Mul_tensorProd]
        congr 1
        · simp only [tL, fpsSmul_mul, fpsMul_one]; rfl
        · simp only [tR, fpsSmul_mul, fpsMul_one]; rfl
      have hsum :
          fps2FinSum (fun i =>
            fps2Mul (tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                                (fpsSmul (1 / ((natFact (m - i) : Nat) : Rat)) (fpsPow A (m - i))))
                    (fps2Add (tensorL A) (tensorR A))) (m + 1) =
          fps2Add (fps2FinSum tL (m + 1)) (fps2FinSum tR (m + 1)) := by
        rw [← fps2FinSum_add]
        exact fps2FinSum_congr (fun i _ => hterm i)
      rw [hsum]
      apply fps2_ext; intro u v
      have hconv : ∀ (s : Nat → FPS2) (k : Nat), fps2FinSum s k u v = ratFinSum (fun j => s j u v) k := by
        intro s k; induction k with | zero => rfl | succ j ihk => simp only [fps2FinSum, fps2Add, ratFinSum, ihk]
      simp only [fps2Smul, fps2Add]
      rw [hconv, hconv, hconv]
      have hgoal :
          ratFinSum (fun i => tL i u v) (m + 1) + ratFinSum (fun i => tR i u v) (m + 1) =
          ((m + 1 : Nat) : Rat) *
            ratFinSum (fun i =>
              tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                         (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow A (m + 1 - i))) u v) (m + 2) := by
        rw [← ratFinSum_mul_left]
        have hRHS_split :
            ratFinSum (fun i => ((m + 1 : Nat) : Rat) *
              tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                         (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow A (m + 1 - i))) u v) (m + 2) =
            ratFinSum (fun i => ((i : Nat) : Rat) *
              tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                         (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow A (m + 1 - i))) u v) (m + 2) +
            ratFinSum (fun i => ((m + 1 - i : Nat) : Rat) *
              tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                         (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow A (m + 1 - i))) u v) (m + 2) := by
          rw [← ratFinSum_add]
          apply ratFinSum_congr; intro i hi
          have hsum : i + (m + 1 - i) = m + 1 := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)
          have hcast : ((m + 1 : Nat) : Rat) = (i : Rat) + ((m + 1 - i : Nat) : Rat) := by
            calc ((m + 1 : Nat) : Rat) = ((i + (m + 1 - i) : Nat) : Rat) := by rw [hsum]
              _ = (i : Rat) + ((m + 1 - i : Nat) : Rat) := Rat.natCast_add i (m + 1 - i)
          rw [hcast, Rat.add_mul]
        rw [hRHS_split]
        congr 1
        · symm
          rw [ratFinSum_succ_shift]
          have h0 : ((0 : Nat) : Rat) *
              tensorProd (fpsSmul (1 / ((natFact 0 : Nat) : Rat)) (fpsPow A 0))
                         (fpsSmul (1 / ((natFact (m + 1 - 0) : Nat) : Rat)) (fpsPow A (m + 1 - 0))) u v = 0 := by
            change (0 : Rat) * _ = 0; exact Rat.zero_mul _
          rw [h0, Rat.zero_add]
          symm
          apply ratFinSum_congr; intro i _
          rw [Nat.succ_sub_succ]
          simp only [tL, tensorProd, fpsSmul]
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc]
          congr 1
          congr 1
          simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
          have hi1 : ((i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero i)
          have hi2 : ((natFact i : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero i
          have hprod : ((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hi1 hi2
          have hinv : (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat))⁻¹ =
                      ((i + 1 : Nat) : Rat)⁻¹ * ((natFact i : Nat) : Rat)⁻¹ := by
            have hmul : (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat)) *
                        (((i + 1 : Nat) : Rat)⁻¹ * ((natFact i : Nat) : Rat)⁻¹) = 1 := by
              rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact i : Nat) : Rat),
                  Rat.mul_comm ((natFact i : Nat) : Rat) ((i + 1 : Nat) : Rat)⁻¹,
                  Rat.mul_assoc, Rat.mul_inv_cancel _ hi2, Rat.mul_one, Rat.mul_inv_cancel _ hi1]
            have := congrArg (fun x => (((i + 1 : Nat) : Rat) * ((natFact i : Nat) : Rat))⁻¹ * x) hmul
            simpa only [rat_inv_mul_cancel_left hprod, Rat.mul_one] using this.symm
          rw [hinv, Rat.mul_assoc ((i + 1 : Nat) : Rat)⁻¹, rat_mul_inv_cancel_left hi1]
        · change ratFinSum (fun i => tR i u v) (m + 1) =
                 ratFinSum (fun i => ((m + 1 - i : Nat) : Rat) *
                   tensorProd (fpsSmul (1 / ((natFact i : Nat) : Rat)) (fpsPow A i))
                              (fpsSmul (1 / ((natFact (m + 1 - i) : Nat) : Rat)) (fpsPow A (m + 1 - i))) u v) (m + 1) +
                 ((m + 1 - (m + 1) : Nat) : Rat) *
                   tensorProd (fpsSmul (1 / ((natFact (m + 1) : Nat) : Rat)) (fpsPow A (m + 1)))
                              (fpsSmul (1 / ((natFact (m + 1 - (m + 1)) : Nat) : Rat)) (fpsPow A (m + 1 - (m + 1)))) u v
          have hlast : ((m + 1 - (m + 1) : Nat) : Rat) *
              tensorProd (fpsSmul (1 / ((natFact (m + 1) : Nat) : Rat)) (fpsPow A (m + 1)))
                         (fpsSmul (1 / ((natFact (m + 1 - (m + 1)) : Nat) : Rat)) (fpsPow A (m + 1 - (m + 1)))) u v = 0 := by
            rw [Nat.sub_self]; change (0 : Rat) * _ = 0; exact Rat.zero_mul _
          rw [hlast, Rat.add_zero]
          apply ratFinSum_congr; intro i hi
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [hsub]
          simp only [tR, tensorProd, fpsSmul]
          have hfact_eq : 1 / ((natFact (m - i) : Nat) : Rat) =
                          ((m - i + 1 : Nat) : Rat) * (1 / ((natFact (m - i + 1) : Nat) : Rat)) := by
            simp only [natFact, Rat.div_def, Rat.one_mul, Rat.natCast_mul]
            have hj1 : ((m - i + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero (m - i))
            have hj2 : ((natFact (m - i) : Nat) : Rat) ≠ 0 := rat_natFact_ne_zero (m - i)
            have hprod : ((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat) ≠ 0 := rat_mul_ne_zero hj1 hj2
            have hinv : (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat))⁻¹ =
                        ((m - i + 1 : Nat) : Rat)⁻¹ * ((natFact (m - i) : Nat) : Rat)⁻¹ := by
              have hmul : (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat)) *
                          (((m - i + 1 : Nat) : Rat)⁻¹ * ((natFact (m - i) : Nat) : Rat)⁻¹) = 1 := by
                rw [Rat.mul_assoc, ← Rat.mul_assoc ((natFact (m - i) : Nat) : Rat),
                    Rat.mul_comm ((natFact (m - i) : Nat) : Rat) ((m - i + 1 : Nat) : Rat)⁻¹,
                    Rat.mul_assoc, Rat.mul_inv_cancel _ hj2, Rat.mul_one, Rat.mul_inv_cancel _ hj1]
              have := congrArg (fun x => (((m - i + 1 : Nat) : Rat) * ((natFact (m - i) : Nat) : Rat))⁻¹ * x) hmul
              rw [rat_inv_mul_cancel_left hprod, Rat.mul_one] at this
              exact this.symm
            rw [hinv, rat_mul_inv_cancel_left hj1]
          have hfact_eq' : 1 / ((natFact (m - i) : Nat) : Rat) =
                           ((m - i + 1 : Nat) : Rat) * (1 / ((natFact (m - i + 1) : Nat) : Rat)) := hfact_eq
          have hcalc :
              (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
                (1 / ((natFact (m - i) : Nat) : Rat) * fpsPow A (m - i + 1) v) =
              ((m - i + 1 : Nat) : Rat) *
                ((1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
                 (1 / ((natFact (m - i + 1) : Nat) : Rat) * fpsPow A (m - i + 1) v)) := by
            rw [hfact_eq]
            calc (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
                   ((((m - i + 1 : Nat) : Rat) * (1 / ((natFact (m - i + 1) : Nat) : Rat))) * fpsPow A (m - i + 1) v)
                = (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
                    (((m - i + 1 : Nat) : Rat) * (1 / ((natFact (m - i + 1) : Nat) : Rat) * fpsPow A (m - i + 1) v)) := by
                  congr 1; exact Rat.mul_assoc _ _ _
              _ = ((1 / ((natFact i : Nat) : Rat) * fpsPow A i u) * ((m - i + 1 : Nat) : Rat)) *
                    (1 / ((natFact (m - i + 1) : Nat) : Rat) * fpsPow A (m - i + 1) v) := (Rat.mul_assoc _ _ _).symm
              _ = (((m - i + 1 : Nat) : Rat) * (1 / ((natFact i : Nat) : Rat) * fpsPow A i u)) *
                    (1 / ((natFact (m - i + 1) : Nat) : Rat) * fpsPow A (m - i + 1) v) := by
                  rw [Rat.mul_comm (1 / ((natFact i : Nat) : Rat) * fpsPow A i u)]
              _ = ((m - i + 1 : Nat) : Rat) *
                    ((1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
                     (1 / ((natFact (m - i + 1) : Nat) : Rat) * fpsPow A (m - i + 1) v)) := Rat.mul_assoc _ _ _
          exact hcalc
      rw [hgoal, Rat.div_def, Rat.one_mul, rat_inv_mul_cancel_left hne]
  -- Sum over n = 0 .. u.length + v.length
  apply fps2_ext; intro u v
  let N := u.length + v.length + 1
  have hconv2 : ∀ (s : Nat → FPS2) (m : Nat), fps2FinSum s m u v = ratFinSum (fun k => s k u v) m := by
    intro s m; induction m with | zero => rfl | succ k ih => simp only [fps2FinSum, fps2Add, ratFinSum, ih]
  unfold fps2Exp
  rw [hconv2]
  have hL :
      ratFinSum (fun n => fps2Smul (1 / ((natFact n : Nat) : Rat)) (fps2Pow (fps2Add (tensorL A) (tensorR A)) n) u v) N =
      ratFinSum (fun i => ratFinSum (fun j =>
        (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
        (1 / ((natFact j : Nat) : Rat) * fpsPow A j v)) (N - i)) N := by
    have h1 :
        ratFinSum (fun n => fps2Smul (1 / ((natFact n : Nat) : Rat)) (fps2Pow (fps2Add (tensorL A) (tensorR A)) n) u v) N =
        ratFinSum (fun n => ratFinSum (fun i =>
          (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
          (1 / ((natFact (n - i) : Nat) : Rat) * fpsPow A (n - i) v)) (n + 1)) N := by
      apply ratFinSum_congr; intro n _
      rw [hbinom n, hconv2]
      rfl
    rw [h1]
    exact (ratFinSum_tri_swap (u.length + v.length) (fun i j =>
      (1 / ((natFact i : Nat) : Rat) * fpsPow A i u) *
      (1 / ((natFact j : Nat) : Rat) * fpsPow A j v))).symm
  rw [hL]
  -- Expand RHS tensorProd (fpsExp A) (fpsExp A) u v
  have hEA_u : fpsExp A u = ratFinSum (fun i => 1 / ((natFact i : Nat) : Rat) * fpsPow A i u) N := by
    have h := (fpsEval1_ge (p := fps1Exp) hA (show u.length + 1 ≤ N by omega)).symm
    change fpsEval1 fps1Exp A u = _
    rw [h]
    have hconv1 : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m u = ratFinSum (fun k => s k u) m := by
      intro s m; induction m with | zero => rfl | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
    rw [hconv1]; rfl
  have hEA_v : fpsExp A v = ratFinSum (fun j => 1 / ((natFact j : Nat) : Rat) * fpsPow A j v) N := by
    have h := (fpsEval1_ge (p := fps1Exp) hA (show v.length + 1 ≤ N by omega)).symm
    change fpsEval1 fps1Exp A v = _
    rw [h]
    have hconv1 : ∀ (s : Nat → FPS) (m : Nat), fpsFinSum s m v = ratFinSum (fun k => s k v) m := by
      intro s m; induction m with | zero => rfl | succ k ih => simp only [fpsFinSum, fpsAdd, ratFinSum, ih]
    rw [hconv1]; rfl
  unfold tensorProd
  rw [hEA_u, hEA_v, ← ratFinSum_mul_right]
  apply ratFinSum_congr; intro i _
  rw [← ratFinSum_mul_left]
  symm
  exact ratFinSum_eq_of_zero_above (by omega) (fun j hj _ => by
    rcases Decidable.em (u.length < i) with hi | hi
    · rw [hasOrderGe_pow_one hA i u hi, Rat.mul_zero, Rat.zero_mul]
    · have hjv : v.length < j := by omega
      rw [hasOrderGe_pow_one hA j v hjv, Rat.mul_zero, Rat.mul_zero])

/-- Shuffle product of two words (with multiplicities). -/
private def shuffles : Word → Word → List Word
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
    (shuffles u (b :: v)).map (fun w => a :: w) ++
    (shuffles (a :: u) v).map (fun w => b :: w)

/-- Coproduct Delta : Q<<X, Y>> -> Q<<X, Y>> (x) Q<<X, Y>> dual to the shuffle product. -/
private def coprod (f : FPS) : FPS2 := fun u v => ratSum ((shuffles u v).map f)

private theorem coprod_zero : coprod fpsZero = fps2Zero := by
  apply fps2_ext; intro u v
  exact ratSum_map_zero (shuffles u v)

private theorem coprod_one : coprod fpsOne = fps2One := by
  apply fps2_ext; intro u v
  cases u with
  | nil =>
    cases v with
    | nil => simp [coprod, shuffles, fpsOne, fps2One, ratSum, Rat.add_zero]
    | cons _ _ => simp [coprod, shuffles, fpsOne, fps2One, ratSum, Rat.add_zero]
  | cons a tu =>
    cases v with
    | nil => simp [coprod, shuffles, fpsOne, fps2One, ratSum, Rat.add_zero]
    | cons b tv =>
      simp only [coprod, shuffles, List.map_append, ratSum_append, fps2One]
      rw [ratSum_map_comp, ratSum_map_comp]
      have h1 : ratSum ((shuffles tu (b :: tv)).map (fun w => fpsOne (a :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun _ _ => rfl)
      have h2 : ratSum ((shuffles (a :: tu) tv).map (fun w => fpsOne (b :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun _ _ => rfl)
      rw [h1, h2, Rat.add_zero]

private theorem coprod_add (f g : FPS) : coprod (fpsAdd f g) = fps2Add (coprod f) (coprod g) := by
  apply fps2_ext; intro u v
  exact ratSum_map_add (shuffles u v) f g

private theorem coprod_neg (f : FPS) : coprod (fpsNeg f) = fun u v => -(coprod f u v) := by
  apply fps2_ext; intro u v
  exact ratSum_map_neg (shuffles u v) f

private theorem coprod_smul (c : Rat) (f : FPS) : coprod (fpsSmul c f) = fps2Smul c (coprod f) := by
  apply fps2_ext; intro u v
  exact ratSum_map_mul_left c (shuffles u v) f

private theorem coprod_finSum (s : Nat → FPS) (n : Nat) :
    coprod (fpsFinSum s n) = fps2FinSum (fun k => coprod (s k)) n := by
  induction n with
  | zero => exact coprod_zero
  | succ m ih => simp only [fpsFinSum, fps2FinSum, coprod_add, ih]

private theorem shuffles_len {u v w : Word} (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  induction u generalizing v w with
  | nil =>
    simp only [shuffles, List.mem_singleton] at h
    subst h; simp
  | cons a tu ihu =>
    induction v generalizing w with
    | nil =>
      simp only [shuffles, List.mem_singleton] at h
      subst h; simp
    | cons b tv ihv =>
      simp only [shuffles, List.mem_append, List.mem_map] at h
      rcases h with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · have := ihu hw'; simp only [List.length_cons] at *; omega
      · have := ihv hw'; simp only [List.length_cons] at *; omega

/-- Key Hopf-algebra homomorphism property: Delta(f * g) = Delta(f) * Delta(g). -/
private theorem coprod_mul (f g : FPS) : coprod (fpsMul f g) = fps2Mul (coprod f) (coprod g) := by
  have hmain : ∀ u v : Word, ∀ f g : FPS, coprod (fpsMul f g) u v = fps2Mul (coprod f) (coprod g) u v := by
    intro u
    induction u with
    | nil =>
      intro v f g
      simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
        fps2Mul, wordSplits]
      apply ratSum_congr; intro pv _
      rfl
    | cons a tu ihu =>
      intro v
      induction v with
      | nil =>
        intro f g
        simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
          fps2Mul, wordSplits, fpsMul]
        rw [ratSum_map_comp, ratSum_map_comp]
        congr 1
        apply ratSum_congr; intro x _
        cases x.2 <;> simp [shuffles, ratSum, Rat.add_zero]
      | cons b tv ihv =>
        intro f g
        -- Expand LHS using shuffles (a :: tu) (b :: tv)
        simp only [coprod, shuffles, List.map_append, ratSum_append]
        rw [ratSum_map_comp, ratSum_map_comp]
        -- On each a :: w, fpsMul f g (a :: w) = f [] * g (a :: w) + fpsMul (fun z => f (a :: z)) g w
        have hcons : ∀ (c : Bool) (w : Word),
            fpsMul f g (c :: w) = f [] * g (c :: w) + fpsMul (fun z => f (c :: z)) g w := by
          intro c w
          simp only [fpsMul, wordSplits, List.map_cons, ratSum]
          rw [ratSum_map_comp]
        have hL1 :
            ratSum ((shuffles tu (b :: tv)).map (fun w => fpsMul f g (a :: w))) =
            f [] * ratSum ((shuffles tu (b :: tv)).map (fun w => g (a :: w))) +
            coprod (fpsMul (fun z => f (a :: z)) g) tu (b :: tv) := by
          have h1 := ratSum_congr (l := shuffles tu (b :: tv)) (fun w _ => hcons a w)
          rw [h1, ratSum_map_add, ratSum_map_mul_left]
          rfl
        have hL2 :
            ratSum ((shuffles (a :: tu) tv).map (fun w => fpsMul f g (b :: w))) =
            f [] * ratSum ((shuffles (a :: tu) tv).map (fun w => g (b :: w))) +
            coprod (fpsMul (fun z => f (b :: z)) g) (a :: tu) tv := by
          have h1 := ratSum_congr (l := shuffles (a :: tu) tv) (fun w _ => hcons b w)
          rw [h1, ratSum_map_add, ratSum_map_mul_left]
          rfl
        rw [hL1, hL2, ihu (b :: tv) (fun z => f (a :: z)) g, ihv (fun z => f (b :: z)) g]
        -- Expand RHS fps2Mul (coprod f) (coprod g) (a :: tu) (b :: tv)
        have hRHS_exp :
            fps2Mul (coprod f) (coprod g) (a :: tu) (b :: tv) =
            (coprod f [] [] * coprod g (a :: tu) (b :: tv) +
             ratSum ((wordSplits tv).map (fun pv => coprod f [] (b :: pv.1) * coprod g (a :: tu) pv.2))) +
            ratSum ((wordSplits tu).map (fun x =>
              ratSum ((wordSplits (b :: tv)).map (fun pv => coprod f (a :: x.1) pv.1 * coprod g x.2 pv.2)))) := by
          unfold fps2Mul
          simp only [wordSplits, List.map_cons, ratSum, ratSum_map_comp]
        rw [hRHS_exp]
        -- Split the inner wordSplits (b :: tv) in both terms of LHS and RHS
        have hhead :
            f [] * ratSum ((shuffles tu (b :: tv)).map (fun w => g (a :: w))) +
            f [] * ratSum ((shuffles (a :: tu) tv).map (fun w => g (b :: w))) =
            coprod f [] [] * coprod g (a :: tu) (b :: tv) := by
          rw [← Rat.mul_add]
          simp only [coprod, shuffles, List.map_cons, List.map_nil, List.map_append,
            ratSum, ratSum_append, ratSum_map_comp, Rat.add_zero]
        -- Split ihu term: wordSplits (b :: tv) = ([], b :: tv) :: map (b :: ·) (wordSplits tv)
        have hA :
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits (b :: tv)).map (fun pv =>
                coprod (fun z => f (a :: z)) pu.1 pv.1 * coprod g pu.2 pv.2)))) =
            ratSum ((wordSplits tu).map (fun pu =>
              coprod f (a :: pu.1) [] * coprod g pu.2 (b :: tv))) +
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod (fun z => f (a :: z)) pu.1 (b :: pv.1) * coprod g pu.2 pv.2)))) := by
          rw [← ratSum_map_add]
          apply ratSum_congr; intro pu _
          simp only [wordSplits, List.map_cons, ratSum, ratSum_map_comp]
          congr 1
          congr 1
          cases pu.1 <;> simp [coprod, shuffles, ratSum]
        -- Split ihv term: wordSplits (a :: tu) = ([], a :: tu) :: map (a :: ·) (wordSplits tu)
        have hB :
            ratSum ((wordSplits (a :: tu)).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod (fun z => f (b :: z)) pu.1 pv.1 * coprod g pu.2 pv.2)))) =
            ratSum ((wordSplits tv).map (fun pv =>
              coprod f [] (b :: pv.1) * coprod g (a :: tu) pv.2)) +
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod (fun z => f (b :: z)) (a :: pu.1) pv.1 * coprod g pu.2 pv.2)))) := by
          simp only [wordSplits, List.map_cons, ratSum, ratSum_map_comp]
          congr 1
          apply ratSum_congr; intro pv _
          congr 1
          simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum]
        -- Combine the two (tu, tv) double sums into coprod f (a :: pu.1) (b :: pv.1)
        have hAB :
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod (fun z => f (a :: z)) pu.1 (b :: pv.1) * coprod g pu.2 pv.2)))) +
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod (fun z => f (b :: z)) (a :: pu.1) pv.1 * coprod g pu.2 pv.2)))) =
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod f (a :: pu.1) (b :: pv.1) * coprod g pu.2 pv.2)))) := by
          rw [← ratSum_map_add]
          apply ratSum_congr; intro pu _
          rw [← ratSum_map_add]
          apply ratSum_congr; intro pv _
          rw [← Rat.add_mul]
          congr 1
          simp only [coprod, shuffles, List.map_append, ratSum_append, ratSum_map_comp]
        -- Split RHS second term
        have hR2 :
            ratSum ((wordSplits tu).map (fun pu =>
              coprod f (a :: pu.1) [] * coprod g pu.2 (b :: tv) +
              ratSum ((wordSplits tv).map (fun pv =>
                coprod f (a :: pu.1) (b :: pv.1) * coprod g pu.2 pv.2)))) =
            ratSum ((wordSplits tu).map (fun pu =>
              coprod f (a :: pu.1) [] * coprod g pu.2 (b :: tv))) +
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod f (a :: pu.1) (b :: pv.1) * coprod g pu.2 pv.2)))) :=
          ratSum_map_add _ _ _
        -- Put all pieces together by commutativity/associativity of Rat addition
        have hR2' :
            ratSum ((wordSplits tu).map (fun x =>
              ratSum ((wordSplits (b :: tv)).map (fun pv => coprod f (a :: x.1) pv.1 * coprod g x.2 pv.2)))) =
            ratSum ((wordSplits tu).map (fun pu =>
              coprod f (a :: pu.1) [] * coprod g pu.2 (b :: tv))) +
            ratSum ((wordSplits tu).map (fun pu =>
              ratSum ((wordSplits tv).map (fun pv =>
                coprod f (a :: pu.1) (b :: pv.1) * coprod g pu.2 pv.2)))) := by
          rw [← hR2]
          apply ratSum_congr; intro x _
          simp only [wordSplits, List.map_cons, ratSum, ratSum_map_comp]
        change (f [] * ratSum ((shuffles tu (b :: tv)).map (fun w => g (a :: w))) +
                ratSum ((wordSplits tu).map (fun pu =>
                  ratSum ((wordSplits (b :: tv)).map (fun pv =>
                    coprod (fun z => f (a :: z)) pu.1 pv.1 * coprod g pu.2 pv.2))))) +
               (f [] * ratSum ((shuffles (a :: tu) tv).map (fun w => g (b :: w))) +
                ratSum ((wordSplits (a :: tu)).map (fun pu =>
                  ratSum ((wordSplits tv).map (fun pv =>
                    coprod (fun z => f (b :: z)) pu.1 pv.1 * coprod g pu.2 pv.2))))) = _
        rw [hA, hB]
        rw [hR2', ← hhead, ← hAB]
        let H1 := f [] * ratSum ((shuffles tu (b :: tv)).map (fun w => g (a :: w)))
        let H2 := f [] * ratSum ((shuffles (a :: tu) tv).map (fun w => g (b :: w)))
        let A1 := ratSum ((wordSplits tu).map (fun pu => coprod f (a :: pu.1) [] * coprod g pu.2 (b :: tv)))
        let A2 := ratSum ((wordSplits tu).map (fun pu =>
          ratSum ((wordSplits tv).map (fun pv =>
            coprod (fun z => f (a :: z)) pu.1 (b :: pv.1) * coprod g pu.2 pv.2))))
        let B1 := ratSum ((wordSplits tv).map (fun pv => coprod f [] (b :: pv.1) * coprod g (a :: tu) pv.2))
        let B2 := ratSum ((wordSplits tu).map (fun pu =>
          ratSum ((wordSplits tv).map (fun pv =>
            coprod (fun z => f (b :: z)) (a :: pu.1) pv.1 * coprod g pu.2 pv.2))))
        change (H1 + (A1 + A2)) + (H2 + (B1 + B2)) = ((H1 + H2) + B1) + (A1 + (A2 + B2))
        calc (H1 + (A1 + A2)) + (H2 + (B1 + B2))
            = H1 + ((A1 + A2) + (H2 + (B1 + B2))) := Rat.add_assoc _ _ _
          _ = H1 + (H2 + ((A1 + A2) + (B1 + B2))) := by rw [rat_add_left_comm (A1 + A2) H2]
          _ = (H1 + H2) + ((A1 + A2) + (B1 + B2)) := (Rat.add_assoc _ _ _).symm
          _ = (H1 + H2) + (B1 + ((A1 + A2) + B2)) := by
              congr 1
              rw [← Rat.add_assoc (A1 + A2) B1 B2, Rat.add_comm (A1 + A2) B1, Rat.add_assoc]
          _ = ((H1 + H2) + B1) + ((A1 + A2) + B2) := (Rat.add_assoc _ _ _).symm
          _ = ((H1 + H2) + B1) + (A1 + (A2 + B2)) := by rw [Rat.add_assoc A1 A2 B2]
  exact fps2_ext (fun u v => hmain u v f g)

private theorem coprod_pow (f : FPS) (k : Nat) :
    coprod (fpsPow f k) = fps2Pow (coprod f) k := by
  induction k with
  | zero => exact coprod_one
  | succ m ih => simp only [fpsPow, fps2Pow, coprod_mul, ih]

private theorem coprod_exp {A : FPS} (hA : HasOrderGe 1 A) :
    coprod (fpsExp A) = fps2Exp (coprod A) := by
  apply fps2_ext; intro u v
  let N := u.length + v.length + 1
  unfold coprod fps2Exp
  have h1 : ratSum ((shuffles u v).map (fpsExp A)) =
            ratSum ((shuffles u v).map (fpsFinSum (fun k => fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k)) N)) := by
    apply ratSum_congr; intro w hw
    have hlen := shuffles_len hw
    have hge := fpsEval1_ge (p := fps1Exp) hA (show w.length + 1 ≤ N by omega)
    exact hge.symm
  change ratSum ((shuffles u v).map (fpsExp A)) = _
  rw [h1]
  change coprod (fpsFinSum (fun k => fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k)) N) u v = _
  rw [coprod_finSum]
  have h2 : fps2FinSum (fun k => coprod (fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k))) N u v =
            fps2FinSum (fun k => fps2Smul (1 / ((natFact k : Nat) : Rat)) (fps2Pow (coprod A) k)) N u v := by
    have h2' : fps2FinSum (fun k => coprod (fpsSmul (1 / ((natFact k : Nat) : Rat)) (fpsPow A k))) N =
               fps2FinSum (fun k => fps2Smul (1 / ((natFact k : Nat) : Rat)) (fps2Pow (coprod A) k)) N := by
      apply fps2FinSum_congr; intro k _
      rw [coprod_smul, coprod_pow]
    exact congrFun (congrFun h2' u) v
  exact h2

/-- Primitive elements in Q<<X, Y>>: augmented elements satisfying Delta(f) = f (x) 1 + 1 (x) f. -/
private def IsPrimitive (f : FPS) : Prop :=
  HasOrderGe 1 f ∧ coprod f = fps2Add (tensorL f) (tensorR f)

private theorem isPrimitive_zero : IsPrimitive fpsZero := by
  refine ⟨hasOrderGe_zero 1, ?_⟩
  rw [coprod_zero]
  apply fps2_ext; intro u v
  cases u <;> cases v <;> simp [fps2Zero, fps2Add, tensorL, tensorR, fpsZero, Rat.add_zero]

private theorem isPrimitive_varX : IsPrimitive varX := by
  refine ⟨hasOrderGe_varX, ?_⟩
  apply fps2_ext; intro u v
  cases u with
  | nil =>
    cases v with
    | nil => simp [coprod, shuffles, varX, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero]
    | cons b tv =>
      simp [coprod, shuffles, varX, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero, Rat.zero_add]
  | cons a tu =>
    cases v with
    | nil =>
      simp [coprod, shuffles, varX, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero]
    | cons b tv =>
      simp only [coprod, shuffles, List.map_append, ratSum_append, fps2Add, tensorL, tensorR, Rat.add_zero]
      rw [ratSum_map_comp, ratSum_map_comp]
      have h1 : ratSum ((shuffles tu (b :: tv)).map (fun w => varX (a :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun w hw => by
          have hl := shuffles_len hw
          have hne : (a :: w == [false]) = false := by
            cases w with
            | nil => simp at hl
            | cons _ _ => cases a <;> rfl
          simp [varX, hne])
      have h2 : ratSum ((shuffles (a :: tu) tv).map (fun w => varX (b :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun w hw => by
          have hl := shuffles_len hw
          have hne : (b :: w == [false]) = false := by
            cases w with
            | nil => simp at hl; omega
            | cons _ _ => cases b <;> rfl
          simp [varX, hne])
      rw [h1, h2, Rat.add_zero]

private theorem isPrimitive_varY : IsPrimitive varY := by
  refine ⟨hasOrderGe_varY, ?_⟩
  apply fps2_ext; intro u v
  cases u with
  | nil =>
    cases v with
    | nil => simp [coprod, shuffles, varY, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero]
    | cons b tv =>
      simp [coprod, shuffles, varY, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero, Rat.zero_add]
  | cons a tu =>
    cases v with
    | nil =>
      simp [coprod, shuffles, varY, fps2Add, tensorL, tensorR, ratSum, Rat.add_zero]
    | cons b tv =>
      simp only [coprod, shuffles, List.map_append, ratSum_append, fps2Add, tensorL, tensorR, Rat.add_zero]
      rw [ratSum_map_comp, ratSum_map_comp]
      have h1 : ratSum ((shuffles tu (b :: tv)).map (fun w => varY (a :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun w hw => by
          have hl := shuffles_len hw
          have hne : (a :: w == [true]) = false := by
            cases w with
            | nil => simp at hl
            | cons _ _ => cases a <;> rfl
          simp [varY, hne])
      have h2 : ratSum ((shuffles (a :: tu) tv).map (fun w => varY (b :: w))) = 0 :=
        ratSum_eq_zero_of_forall (fun w hw => by
          have hl := shuffles_len hw
          have hne : (b :: w == [true]) = false := by
            cases w with
            | nil => simp at hl; omega
            | cons _ _ => cases b <;> rfl
          simp [varY, hne])
      rw [h1, h2, Rat.add_zero]

private theorem isPrimitive_add {f g : FPS} (hf : IsPrimitive f) (hg : IsPrimitive g) :
    IsPrimitive (fpsAdd f g) := by
  refine ⟨hasOrderGe_add hf.1 hg.1, ?_⟩
  rw [coprod_add, hf.2, hg.2]
  apply fps2_ext; intro u v
  cases u <;> cases v <;> simp [fps2Add, tensorL, tensorR, fpsAdd, Rat.add_zero, Rat.zero_add]
  rw [Rat.add_assoc (f []) (g []) (f [] + g []), rat_add_left_comm (g []) (f []), ← Rat.add_assoc, Rat.add_assoc (f [] + f [])]
  exact Rat.add_assoc _ _ _

private theorem isPrimitive_neg {f : FPS} (hf : IsPrimitive f) : IsPrimitive (fpsNeg f) := by
  refine ⟨hasOrderGe_neg hf.1, ?_⟩
  rw [coprod_neg, hf.2]
  apply fps2_ext; intro u v
  cases u <;> cases v <;> simp [fps2Add, tensorL, tensorR, fpsNeg, Rat.add_zero, Rat.zero_add]
  exact Rat.neg_add

private theorem isPrimitive_sub {f g : FPS} (hf : IsPrimitive f) (hg : IsPrimitive g) :
    IsPrimitive (fpsSub f g) := by
  rw [fpsSub_eq_add_neg]
  exact isPrimitive_add hf (isPrimitive_neg hg)

private theorem isPrimitive_smul (c : Rat) {f : FPS} (hf : IsPrimitive f) :
    IsPrimitive (fpsSmul c f) := by
  refine ⟨hasOrderGe_smul c hf.1, ?_⟩
  rw [coprod_smul, hf.2]
  apply fps2_ext; intro u v
  cases u <;> cases v <;> simp [fps2Smul, fps2Add, tensorL, tensorR, fpsSmul, Rat.mul_add, Rat.mul_zero]

private theorem isPrimitive_listSum {fs : List FPS} (h : ∀ f ∈ fs, IsPrimitive f) :
    IsPrimitive (fpsListSum fs) := by
  induction fs with
  | nil => exact isPrimitive_zero
  | cons f t ih =>
    exact isPrimitive_add (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem f hg)))

private theorem isPrimitive_bch {A B : FPS} (hA : IsPrimitive A) (hB : IsPrimitive B) :
    IsPrimitive (bch A B) := by
  have hC1 : HasOrderGe 1 (bch A B) := hasOrderGe_bch A B
  refine ⟨hC1, ?_⟩
  have hF0 : coprod (bch A B) [] [] = 0 := by
    simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum, Rat.add_zero]
    exact (hasOrderGe_one_iff (bch A B)).mp hC1
  have hG0 : fps2Add (tensorL (bch A B)) (tensorR (bch A B)) [] [] = 0 := by
    simp only [fps2Add, tensorL, tensorR]
    rw [(hasOrderGe_one_iff (bch A B)).mp hC1, Rat.add_zero]
  apply fps2Exp_inj hF0 hG0
  rw [← coprod_exp hC1, fpsExp_bch, coprod_mul, coprod_exp hA.1, coprod_exp hB.1,
      hA.2, hB.2, fps2Exp_tensorL_add_tensorR hA.1, fps2Exp_tensorL_add_tensorR hB.1,
      fps2Mul_tensorProd, ← fpsExp_bch, fps2Exp_tensorL_add_tensorR hC1]

private theorem isPrimitive_grpComm {A B : FPS} (hA : IsPrimitive A) (hB : IsPrimitive B) :
    IsPrimitive (grpComm A B) :=
  isPrimitive_bch (isPrimitive_bch (isPrimitive_bch (isPrimitive_neg hA) (isPrimitive_neg hB)) hA) hB

private theorem isPrimitive_lieBracket {A B : FPS} (hA : IsPrimitive A) (hB : IsPrimitive B) :
    IsPrimitive (lieBracket A B) := by
  have hord : HasOrderGe 1 (lieBracket A B) :=
    hasOrderGe_mono (by decide) (hasOrderGe_lieBracket hA.1 hB.1)
  refine ⟨hord, ?_⟩
  unfold lieBracket
  rw [fpsSub_eq_add_neg, coprod_add, coprod_neg, coprod_mul, coprod_mul, hA.2, hB.2]
  rw [fps2Add_mul, fps2Mul_add, fps2Mul_add, fps2Add_mul, fps2Mul_add, fps2Mul_add]
  rw [tensorL_eq_prod, tensorR_eq_prod, tensorL_eq_prod, tensorR_eq_prod]
  rw [fps2Mul_tensorProd, fps2Mul_tensorProd, fps2Mul_tensorProd, fps2Mul_tensorProd,
      fps2Mul_tensorProd, fps2Mul_tensorProd, fps2Mul_tensorProd, fps2Mul_tensorProd]
  simp only [fpsMul_one, fpsOne_mul]
  apply fps2_ext; intro u v
  simp only [fps2Add, tensorProd, tensorL, tensorR]
  cases u with
  | nil =>
    cases v with
    | nil =>
      have hA0 := (hasOrderGe_one_iff A).mp hA.1
      have hB0 := (hasOrderGe_one_iff B).mp hB.1
      have hAB0 : fpsMul A B [] = 0 := by
        simp [fpsMul, wordSplits, ratSum, hA0, Rat.zero_mul, Rat.add_zero]
      have hBA0 : fpsMul B A [] = 0 := by
        simp [fpsMul, wordSplits, ratSum, hB0, Rat.zero_mul, Rat.add_zero]
      simp [fpsAdd, fpsNeg, hA0, hB0, hAB0, hBA0, Rat.mul_zero, Rat.add_zero]
    | cons b tv =>
      have hA0 := (hasOrderGe_one_iff A).mp hA.1
      have hB0 := (hasOrderGe_one_iff B).mp hB.1
      simp only [fpsOne, hA0, hB0, Rat.mul_zero, Rat.zero_mul, Rat.one_mul, Rat.add_zero, Rat.zero_add]
      rfl
  | cons a tu =>
    cases v with
    | nil =>
      have hA0 := (hasOrderGe_one_iff A).mp hA.1
      have hB0 := (hasOrderGe_one_iff B).mp hB.1
      simp only [fpsOne, hA0, hB0, Rat.mul_zero, Rat.zero_mul, Rat.mul_one, Rat.add_zero]
      rfl
    | cons b tv =>
      simp only [fpsOne, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
      rw [Rat.add_comm (B (a :: tu) * A (b :: tv)), Rat.add_neg_cancel]

/-!
### Dynkin-Specht-Wever Theorem
-/

/-- Indicator power series of a single word w. -/
private def wordBasis (w : Word) : FPS := fun z => if z == w then 1 else 0

private theorem wordBasis_mul (u v : Word) :
    fpsMul (wordBasis u) (wordBasis v) = wordBasis (u ++ v) := by
  apply fps_ext; intro w
  induction u generalizing w with
  | nil =>
    have h1 : wordBasis [] = fpsOne := by
      apply fps_ext; intro z; cases z <;> rfl
    rw [h1, fpsOne_mul]; rfl
  | cons a tu ih =>
    cases w with
    | nil =>
      simp [fpsMul, wordSplits, wordBasis, ratSum, Rat.zero_mul, Rat.add_zero]
    | cons c tw =>
      simp only [fpsMul, wordSplits, List.map_cons, ratSum, wordBasis]
      rw [ratSum_map_comp]
      have h0 : (if ([] == a :: tu) = true then (1 : Rat) else 0) * (if (c :: tw == v) = true then 1 else 0) = 0 := by
        simp [Rat.zero_mul]
      rw [h0, Rat.zero_add]
      rcases Decidable.em (c = a) with hca | hca
      · subst hca
        have hstep :
            ratSum ((wordSplits tw).map (fun x =>
              (if (c :: x.1 == c :: tu) = true then (1 : Rat) else 0) *
              (if (x.2 == v) = true then 1 else 0))) =
            fpsMul (wordBasis tu) (wordBasis v) tw := by
          unfold fpsMul wordBasis
          apply ratSum_congr; intro x _
          simp
        rw [hstep, ih tw]
        simp [wordBasis]
      · have hzero :
            ratSum ((wordSplits tw).map (fun x =>
              (if (c :: x.1 == a :: tu) = true then (1 : Rat) else 0) *
              (if (x.2 == v) = true then 1 else 0))) = 0 := by
          apply ratSum_eq_zero_of_forall; intro x _
          have hne : (c :: x.1 == a :: tu) = false := by
            cases c <;> cases a <;> simp at hca ⊢
          rw [hne]; simp [Rat.zero_mul]
        rw [hzero]
        have hne : (c :: tw == a :: (tu ++ v)) = false := by
          cases c <;> cases a <;> simp at hca ⊢
        simp [hne]

/-- Left-normed Lie bracketing rho(w) = [[[a_1, a_2], a_3], ..., a_d]. -/
private def rhoWord : Word → FPS
  | [] => fpsZero
  | [a] => wordBasis [a]
  | a :: b :: rest =>
    rest.foldl (fun acc c => lieBracket acc (wordBasis [c]))
      (lieBracket (wordBasis [a]) (wordBasis [b]))

private theorem rhoWord_append_singleton {w : Word} (hw : w ≠ []) (c : Bool) :
    rhoWord (w ++ [c]) = lieBracket (rhoWord w) (wordBasis [c]) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      simp only [List.cons_append, rhoWord, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rhoWord_same_start (a : Bool) (rest : List Bool) :
    rhoWord (a :: a :: rest) = fpsZero := by
  simp only [rhoWord]
  have h0 : lieBracket (wordBasis [a]) (wordBasis [a]) = fpsZero := by
    unfold lieBracket; exact fpsSub_self _
  rw [h0]
  induction rest with
  | nil => rfl
  | cons c t ih =>
    simp only [List.foldl_cons]
    have hz : lieBracket fpsZero (wordBasis [c]) = fpsZero := by
      unfold lieBracket; rw [fpsZero_mul, fpsMul_zero, fpsSub_self]
    rw [hz, ih]

private theorem rhoWord_swap_start (rest : List Bool) :
    rhoWord (true :: false :: rest) = fpsNeg (rhoWord (false :: true :: rest)) := by
  simp only [rhoWord]
  have h0 : lieBracket (wordBasis [true]) (wordBasis [false]) =
            fpsNeg (lieBracket (wordBasis [false]) (wordBasis [true])) :=
    lieBracket_antisymm _ _
  rw [h0]
  have hfold : ∀ (init : FPS) (l : List Bool),
      l.foldl (fun acc c => lieBracket acc (wordBasis [c])) (fpsNeg init) =
      fpsNeg (l.foldl (fun acc c => lieBracket acc (wordBasis [c])) init) := by
    intro init l
    induction l generalizing init with
    | nil => rfl
    | cons c t ih =>
      simp only [List.foldl_cons, lieBracket_neg_left]
      exact ih _
  exact hfold _ rest

/-- Unshuffles of a word w (all 2^|w| ways to split w into two complementary subsequences). -/
private def unshuffles : Word → List (Word × Word)
  | [] => [([], [])]
  | a :: w =>
    (unshuffles w).map (fun p => (a :: p.1, p.2)) ++
    (unshuffles w).map (fun p => (p.1, a :: p.2))

private theorem ratSum_unshuffles_append_singleton (w : Word) (c : Bool) (F : Word → Word → Rat) :
    ratSum ((unshuffles (w ++ [c])).map (fun p => F p.1 p.2)) =
    ratSum ((unshuffles w).map (fun p => F (p.1 ++ [c]) p.2)) +
    ratSum ((unshuffles w).map (fun p => F p.1 (p.2 ++ [c]))) := by
  induction w generalizing F with
  | nil => simp [unshuffles, ratSum, Rat.add_zero]
  | cons a t ih =>
    simp only [List.cons_append, unshuffles, List.map_append, ratSum_append, ratSum_map_comp]
    rw [ih (fun u v => F (a :: u) v), ih (fun u v => F u (a :: v))]
    let X1 := ratSum ((unshuffles t).map (fun p => F (a :: (p.1 ++ [c])) p.2))
    let X2 := ratSum ((unshuffles t).map (fun p => F (a :: p.1) (p.2 ++ [c])))
    let Y1 := ratSum ((unshuffles t).map (fun p => F (p.1 ++ [c]) (a :: p.2)))
    let Y2 := ratSum ((unshuffles t).map (fun p => F p.1 (a :: (p.2 ++ [c]))))
    change (X1 + X2) + (Y1 + Y2) = (X1 + Y1) + (X2 + Y2)
    rw [Rat.add_assoc, rat_add_left_comm X2 Y1, ← Rat.add_assoc]

/-- Antipode convolution mu o (S (x) id) o Delta applied to a word w. -/
private def antipodeConv (w : Word) : FPS := fun z =>
  ratSum ((unshuffles w).map (fun p => negOnePow p.1.length * wordBasis (p.1.reverse ++ p.2) z))

/-- Dynkin-Specht-Wever convolution mu o (S (x) D) o Delta applied to a word w. -/
private def dswWord (w : Word) : FPS := fun z =>
  ratSum ((unshuffles w).map (fun p =>
    (negOnePow p.1.length * (p.2.length : Rat)) * wordBasis (p.1.reverse ++ p.2) z))

private theorem fpsMul_wordBasis_left (a : Bool) (f : FPS) (z : Word) :
    fpsMul (wordBasis [a]) f z = match z with | [] => 0 | c :: t => if c == a then f t else 0 := by
  cases z with
  | nil => simp [fpsMul, wordSplits, wordBasis, ratSum, Rat.zero_mul, Rat.add_zero]
  | cons c t =>
    simp only [fpsMul, wordSplits, List.map_cons, ratSum, wordBasis]
    rw [ratSum_map_comp]
    have h0 : (if ([] == [a]) = true then (1 : Rat) else 0) * f (c :: t) = 0 := by simp [Rat.zero_mul]
    rw [h0, Rat.zero_add]
    cases t with
    | nil =>
      simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero]
      cases c <;> cases a <;> simp [Rat.one_mul, Rat.zero_mul]
    | cons d t' =>
      simp only [wordSplits, List.map_cons, ratSum]
      rw [ratSum_map_comp]
      have hrest :
          ratSum ((wordSplits t').map (fun x =>
            (if (c :: d :: x.1 == [a]) = true then (1 : Rat) else 0) * f x.2)) = 0 := by
        apply ratSum_eq_zero_of_forall; intro x _
        have hne : (c :: d :: x.1 == [a]) = false := by cases c <;> cases a <;> rfl
        rw [hne]; simp [Rat.zero_mul]
      rw [hrest, Rat.add_zero]
      cases c <;> cases a <;> simp [Rat.one_mul, Rat.zero_mul]

private theorem word_reverseRecOn {P : Word → Prop}
    (nil : P []) (append_singleton : ∀ t a, P t → P (t ++ [a])) : ∀ w, P w := by
  intro w
  have h : ∀ r : Word, P r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a t ih =>
      rw [List.reverse_cons]
      exact append_singleton t.reverse a ih
  have := h w.reverse
  rw [List.reverse_reverse] at this
  exact this

private theorem antipodeConv_eq_zero {w : Word} (hw : w ≠ []) :
    antipodeConv w = fpsZero := by
  induction w using word_reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton t a ih =>
    cases t with
    | nil =>
      apply fps_ext; intro z
      simp only [List.nil_append, antipodeConv, unshuffles, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append, ratSum, List.length_cons,
        List.length_nil, negOnePow, List.reverse_cons, List.reverse_nil, fpsZero, Rat.add_zero]
      rw [Rat.neg_mul, Rat.one_mul]
      exact rat_neg_add _
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have iht := ih ht
      apply fps_ext; intro z
      unfold antipodeConv
      rw [ratSum_unshuffles_append_singleton (b :: t') a (fun u v => negOnePow u.length * wordBasis (u.reverse ++ v) z)]
      -- First sum = -(wordBasis [a] * antipodeConv (b :: t')) z
      have h1 :
          ratSum ((unshuffles (b :: t')).map (fun p =>
            negOnePow (p.1 ++ [a]).length * wordBasis ((p.1 ++ [a]).reverse ++ p.2) z)) =
          -(fpsMul (wordBasis [a]) (antipodeConv (b :: t')) z) := by
        have hrev : ∀ p : Word × Word,
            negOnePow (p.1 ++ [a]).length * wordBasis ((p.1 ++ [a]).reverse ++ p.2) z =
            -(negOnePow p.1.length * fpsMul (wordBasis [a]) (wordBasis (p.1.reverse ++ p.2)) z) := by
          intro p
          rw [List.length_append, List.length_singleton, negOnePow, Rat.neg_mul,
              wordBasis_mul, List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
          rfl
        rw [ratSum_congr (fun p _ => hrev p), ratSum_map_neg]
        congr 1
        rw [fpsMul_wordBasis_left]
        cases z with
        | nil =>
          apply ratSum_eq_zero_of_forall; intro p _
          rw [fpsMul_wordBasis_left, Rat.mul_zero]
        | cons c tz =>
          dsimp only
          rcases Decidable.em ((c == a) = true) with hca | hca
          · simp only [hca, ↓reduceIte, antipodeConv]
            apply ratSum_congr; intro p _
            rw [fpsMul_wordBasis_left]; dsimp only; rw [hca]; rfl
          · have hfalse : (c == a) = false := Bool.eq_false_iff.mpr hca
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            apply ratSum_eq_zero_of_forall; intro p _
            rw [fpsMul_wordBasis_left]; dsimp only; rw [hfalse]; simp [Rat.mul_zero]
      -- Second sum = (antipodeConv (b :: t') * wordBasis [a]) z
      have h2 :
          ratSum ((unshuffles (b :: t')).map (fun p =>
            negOnePow p.1.length * wordBasis (p.1.reverse ++ (p.2 ++ [a])) z)) =
          fpsMul (antipodeConv (b :: t')) (wordBasis [a]) z := by
        have hsplit : ∀ p : Word × Word,
            wordBasis (p.1.reverse ++ (p.2 ++ [a])) z =
            fpsMul (wordBasis (p.1.reverse ++ p.2)) (wordBasis [a]) z := by
          intro p; rw [wordBasis_mul, List.append_assoc]
        rw [ratSum_congr (fun p _ => by rw [hsplit p])]
        simp only [fpsMul, antipodeConv]
        have hswap :
            ratSum ((unshuffles (b :: t')).map (fun p =>
              negOnePow p.1.length *
                ratSum ((wordSplits z).map (fun q => wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) =
            ratSum ((unshuffles (b :: t')).map (fun p =>
              ratSum ((wordSplits z).map (fun q =>
                negOnePow p.1.length * wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) := by
          apply ratSum_congr; intro p _
          rw [← ratSum_map_mul_left]
          apply ratSum_congr; intro q _
          exact (Rat.mul_assoc _ _ _).symm
        rw [hswap, ratSum_swap]
        apply ratSum_congr; intro q _
        rw [ratSum_map_mul_right]
      rw [h1, h2, iht, fpsMul_zero, fpsZero_mul]
      simp [fpsZero, Rat.add_zero]

private theorem dswWord_eq_rhoWord {w : Word} (hw : w ≠ []) :
    dswWord w = rhoWord w := by
  induction w using word_reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton t a ih =>
    cases t with
    | nil =>
      apply fps_ext; intro z
      simp only [List.nil_append, dswWord, unshuffles, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, ratSum, List.length_cons, List.length_nil,
        negOnePow, List.reverse_cons, List.reverse_nil, rhoWord, Rat.add_zero]
      change (-(1 : Rat) * (0 : Rat)) * wordBasis [a] z + ((1 : Rat) * ((1 : Nat) : Rat)) * wordBasis [a] z = wordBasis [a] z
      rw [rat_natCast_one, Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.one_mul, Rat.one_mul]
    | cons b t' =>
      have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have iht := ih ht
      rw [rhoWord_append_singleton ht a, ← iht]
      apply fps_ext; intro z
      unfold dswWord
      rw [ratSum_unshuffles_append_singleton (b :: t') a (fun u v => (negOnePow u.length * (v.length : Rat)) * wordBasis (u.reverse ++ v) z)]
      -- First sum = -(wordBasis [a] * dswWord (b :: t')) z
      have h1 :
          ratSum ((unshuffles (b :: t')).map (fun p =>
            (negOnePow (p.1 ++ [a]).length * (p.2.length : Rat)) * wordBasis ((p.1 ++ [a]).reverse ++ p.2) z)) =
          -(fpsMul (wordBasis [a]) (dswWord (b :: t')) z) := by
        have hrev : ∀ p : Word × Word,
            (negOnePow (p.1 ++ [a]).length * (p.2.length : Rat)) * wordBasis ((p.1 ++ [a]).reverse ++ p.2) z =
            -((negOnePow p.1.length * (p.2.length : Rat)) * fpsMul (wordBasis [a]) (wordBasis (p.1.reverse ++ p.2)) z) := by
          intro p
          rw [List.length_append, List.length_singleton, negOnePow, Rat.neg_mul, Rat.neg_mul,
              wordBasis_mul, List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append]
          rfl
        rw [ratSum_congr (fun p _ => hrev p), ratSum_map_neg]
        congr 1
        rw [fpsMul_wordBasis_left]
        cases z with
        | nil =>
          apply ratSum_eq_zero_of_forall; intro p _
          rw [fpsMul_wordBasis_left, Rat.mul_zero]
        | cons c tz =>
          rcases Decidable.em ((c == a) = true) with hca | hca
          · simp only [hca, ↓reduceIte, dswWord]
            apply ratSum_congr; intro p _
            rw [fpsMul_wordBasis_left]; dsimp only; rw [hca]; rfl
          · have hfalse : (c == a) = false := Bool.eq_false_iff.mpr hca
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            apply ratSum_eq_zero_of_forall; intro p _
            rw [fpsMul_wordBasis_left]; dsimp only; rw [hfalse]; simp [Rat.mul_zero]
      -- Second sum = (dswWord (b :: t') * wordBasis [a]) z + (antipodeConv (b :: t') * wordBasis [a]) z
      have h2 :
          ratSum ((unshuffles (b :: t')).map (fun p =>
            (negOnePow p.1.length * ((p.2 ++ [a]).length : Rat)) * wordBasis (p.1.reverse ++ (p.2 ++ [a])) z)) =
          fpsMul (dswWord (b :: t')) (wordBasis [a]) z + fpsMul (antipodeConv (b :: t')) (wordBasis [a]) z := by
        have hsplit : ∀ p : Word × Word,
            (negOnePow p.1.length * ((p.2 ++ [a]).length : Rat)) * wordBasis (p.1.reverse ++ (p.2 ++ [a])) z =
            (negOnePow p.1.length * (p.2.length : Rat)) * fpsMul (wordBasis (p.1.reverse ++ p.2)) (wordBasis [a]) z +
            negOnePow p.1.length * fpsMul (wordBasis (p.1.reverse ++ p.2)) (wordBasis [a]) z := by
          intro p
          rw [List.length_append, List.length_singleton, Rat.natCast_add, rat_natCast_one,
              Rat.mul_add, Rat.mul_one, Rat.add_mul, wordBasis_mul, List.append_assoc]
        rw [ratSum_congr (fun p _ => hsplit p), ratSum_map_add]
        congr 1
        · simp only [fpsMul, dswWord]
          have hswap :
              ratSum ((unshuffles (b :: t')).map (fun p =>
                (negOnePow p.1.length * (p.2.length : Rat)) *
                  ratSum ((wordSplits z).map (fun q => wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) =
              ratSum ((unshuffles (b :: t')).map (fun p =>
                ratSum ((wordSplits z).map (fun q =>
                  (negOnePow p.1.length * (p.2.length : Rat)) * wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) := by
            apply ratSum_congr; intro p _
            rw [← ratSum_map_mul_left]
            apply ratSum_congr; intro q _
            exact (Rat.mul_assoc _ _ _).symm
          rw [hswap, ratSum_swap]
          apply ratSum_congr; intro q _
          rw [ratSum_map_mul_right]
        · simp only [fpsMul, antipodeConv]
          have hswap :
              ratSum ((unshuffles (b :: t')).map (fun p =>
                negOnePow p.1.length *
                  ratSum ((wordSplits z).map (fun q => wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) =
              ratSum ((unshuffles (b :: t')).map (fun p =>
                ratSum ((wordSplits z).map (fun q =>
                  negOnePow p.1.length * wordBasis (p.1.reverse ++ p.2) q.1 * wordBasis [a] q.2)))) := by
            apply ratSum_congr; intro p _
            rw [← ratSum_map_mul_left]
            apply ratSum_congr; intro q _
            exact (Rat.mul_assoc _ _ _).symm
          rw [hswap, ratSum_swap]
          apply ratSum_congr; intro q _
          rw [ratSum_map_mul_right]
      rw [h1, h2, antipodeConv_eq_zero ht, fpsZero_mul]
      simp only [fpsZero, Rat.add_zero, lieBracket, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.add_comm]
      rfl

/-- Duality between unshuffles and shuffles summed over all words of length n. -/
private theorem ratSum_unshuffles_duality (n : Nat) (f : FPS) (G : Word → Word → Rat) :
    ratSum ((allBoolLists n).map (fun z => f z * ratSum ((unshuffles z).map (fun p => G p.1 p.2)))) =
    ratFinSum (fun k =>
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (n - k)).map (fun v => coprod f u v * G u v))))) (n + 1) := by
  induction n generalizing f G with
  | zero =>
    simp [allBoolLists, unshuffles, coprod, shuffles, ratFinSum, ratSum, Rat.add_zero, Rat.zero_add]
  | succ m ih =>
    -- Expand LHS over allBoolLists (m + 1) = map (false :: ·) ++ map (true :: ·)
    simp only [allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
    have hbranch : ∀ a : Bool,
        ratSum ((allBoolLists m).map (fun z =>
          f (a :: z) * ratSum ((unshuffles (a :: z)).map (fun p => G p.1 p.2)))) =
        ratFinSum (fun k =>
          ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (a :: x)) u v * G (a :: u) v))))) (m + 1) +
        ratFinSum (fun k =>
          ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (a :: x)) u v * G u (a :: v)))))) (m + 1) := by
      intro a
      have h1 :
          ratSum ((allBoolLists m).map (fun z =>
            f (a :: z) * ratSum ((unshuffles (a :: z)).map (fun p => G p.1 p.2)))) =
          ratSum ((allBoolLists m).map (fun z =>
            f (a :: z) * ratSum ((unshuffles z).map (fun p => G (a :: p.1) p.2)))) +
          ratSum ((allBoolLists m).map (fun z =>
            f (a :: z) * ratSum ((unshuffles z).map (fun p => G p.1 (a :: p.2))))) := by
        rw [← ratSum_map_add]
        apply ratSum_congr; intro z _
        simp only [unshuffles, List.map_append, ratSum_append, ratSum_map_comp, Rat.mul_add]
      rw [h1, ih (fun x => f (a :: x)) (fun u v => G (a :: u) v),
              ih (fun x => f (a :: x)) (fun u v => G u (a :: v))]
    rw [hbranch false, hbranch true]
    -- Combine false and true into (L1 + L2) where L1 sums over k = 1..m+1 and L2 sums over k = 0..m
    let S1 (k : Nat) : Rat :=
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (m - k)).map (fun v =>
          coprod (fun x => f (false :: x)) u v * G (false :: u) v)))) +
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (m - k)).map (fun v =>
          coprod (fun x => f (true :: x)) u v * G (true :: u) v))))
    let S2 (k : Nat) : Rat :=
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (m - k)).map (fun v =>
          coprod (fun x => f (false :: x)) u v * G u (false :: v))))) +
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (m - k)).map (fun v =>
          coprod (fun x => f (true :: x)) u v * G u (true :: v)))))
    have hrearr :
        (ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (false :: x)) u v * G (false :: u) v))))) (m + 1) +
         ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (false :: x)) u v * G u (false :: v)))))) (m + 1)) +
        (ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (true :: x)) u v * G (true :: u) v))))) (m + 1) +
         ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
            ratSum ((allBoolLists (m - k)).map (fun v =>
              coprod (fun x => f (true :: x)) u v * G u (true :: v)))))) (m + 1)) =
        ratFinSum S1 (m + 1) + ratFinSum S2 (m + 1) := by
      rw [ratFinSum_add, ratFinSum_add]
      rw [Rat.add_assoc, rat_add_left_comm
        (ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
          ratSum ((allBoolLists (m - k)).map (fun v =>
            coprod (fun x => f (false :: x)) u v * G u (false :: v)))))) (m + 1))
        (ratFinSum (fun k => ratSum ((allBoolLists k).map (fun u =>
          ratSum ((allBoolLists (m - k)).map (fun v =>
            coprod (fun x => f (true :: x)) u v * G (true :: u) v))))) (m + 1)),
        ← Rat.add_assoc]
    rw [hrearr]
    -- Now expand RHS: k = 0 gives S2 0, k = m + 1 gives S1 m, and middle k = j + 1 gives S1 j + S2 (j + 1)!
    rw [ratFinSum_succ_shift (fun k =>
      ratSum ((allBoolLists k).map (fun u =>
        ratSum ((allBoolLists (m + 1 - k)).map (fun v => coprod f u v * G u v))))) (m + 1)]
    have hR0 :
        ratSum ((allBoolLists 0).map (fun u =>
          ratSum ((allBoolLists (m + 1 - 0)).map (fun v => coprod f u v * G u v)))) = S2 0 := by
      simp only [S2, Nat.sub_zero, allBoolLists, List.map_cons, List.map_nil, List.map_append,
        ratSum, ratSum_append, ratSum_map_comp, Rat.add_zero]
      congr 1
      · apply ratSum_congr; intro v _
        simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum]
      · apply ratSum_congr; intro v _
        simp only [coprod, shuffles, List.map_cons, List.map_nil, ratSum]
    rw [hR0]
    -- Split the remaining sum k = 1..m+1 (indexed by j = 0..m) into j = 0..m-1 and j = m
    change ratFinSum S1 (m + 1) + ratFinSum S2 (m + 1) =
           S2 0 + (ratFinSum (fun j =>
             ratSum ((allBoolLists (j + 1)).map (fun u =>
               ratSum ((allBoolLists (m + 1 - (j + 1))).map (fun v => coprod f u v * G u v))))) m +
             ratSum ((allBoolLists (m + 1)).map (fun u =>
               ratSum ((allBoolLists (m + 1 - (m + 1))).map (fun v => coprod f u v * G u v)))))
    have hRm :
        ratSum ((allBoolLists (m + 1)).map (fun u =>
          ratSum ((allBoolLists (m + 1 - (m + 1))).map (fun v => coprod f u v * G u v)))) = S1 m := by
      rw [Nat.sub_self]
      simp only [S1, Nat.sub_self, allBoolLists, List.map_append, List.map_cons, List.map_nil,
        ratSum_append, ratSum, ratSum_map_comp, Rat.add_zero]
      congr 1
      · apply ratSum_congr; intro u _
        cases u <;> simp [coprod, shuffles, ratSum]
      · apply ratSum_congr; intro u _
        cases u <;> simp [coprod, shuffles, ratSum]
    rw [hRm]
    have hmid :
        ratFinSum (fun j =>
          ratSum ((allBoolLists (j + 1)).map (fun u =>
            ratSum ((allBoolLists (m + 1 - (j + 1))).map (fun v => coprod f u v * G u v))))) m =
        ratFinSum (fun j => S1 j + S2 (j + 1)) m := by
      apply ratFinSum_congr; intro j hj
      rw [Nat.succ_sub_succ]
      have hmj : m - j = (m - (j + 1)) + 1 := by omega
      rw [hmj]
      -- Expand allBoolLists (j + 1) and allBoolLists ((m - (j + 1)) + 1) and use shuffles definition!
      simp only [allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
      have hcell : ∀ a b : Bool,
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v => coprod f (a :: u) (b :: v) * G (a :: u) (b :: v))))) =
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (a :: x)) u (b :: v) * G (a :: u) (b :: v))))) +
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (b :: x)) (a :: u) v * G (a :: u) (b :: v))))) := by
        intro a b
        rw [← ratSum_map_add]
        apply ratSum_congr; intro u _
        rw [← ratSum_map_add]
        apply ratSum_congr; intro v _
        rw [← Rat.add_mul]
        congr 1
        simp only [coprod, shuffles, List.map_append, ratSum_append, ratSum_map_comp]
      have hrow : ∀ a : Bool,
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v => coprod f (a :: u) (false :: v) * G (a :: u) (false :: v))) +
            ratSum ((allBoolLists (m - (j + 1))).map (fun v => coprod f (a :: u) (true :: v) * G (a :: u) (true :: v))))) =
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists ((m - (j + 1)) + 1)).map (fun v =>
              coprod (fun x => f (a :: x)) u v * G (a :: u) v)))) +
          (ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (false :: x)) (a :: u) v * G (a :: u) (false :: v))))) +
           ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (true :: x)) (a :: u) v * G (a :: u) (true :: v)))))) := by
        intro a
        rw [ratSum_map_add, hcell a false, hcell a true]
        simp only [allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
        rw [ratSum_map_add]
        rw [Rat.add_assoc, rat_add_left_comm
          (ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (false :: x)) (a :: u) v * G (a :: u) (false :: v))))))
          (ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (a :: x)) u (true :: v) * G (a :: u) (true :: v)))))),
          ← Rat.add_assoc]
      rw [hrow false, hrow true]
      simp only [S1, S2, hmj, allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
      -- Regroup (A_f + (B_ff + B_ft)) + (A_t + (B_tf + B_tt)) = (A_f + A_t) + ((B_ff + B_tf) + (B_ft + B_tt))
      let Af := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (false :: x)) u (false :: v) * G (false :: u) (false :: v)) ++
          (allBoolLists (m - (j + 1))).map (fun v =>
            coprod (fun x => f (false :: x)) u (true :: v) * G (false :: u) (true :: v)))))
      let At := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (true :: x)) u (false :: v) * G (true :: u) (false :: v)) ++
          (allBoolLists (m - (j + 1))).map (fun v =>
            coprod (fun x => f (true :: x)) u (true :: v) * G (true :: u) (true :: v)))))
      let Bff := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (false :: x)) (false :: u) v * G (false :: u) (false :: v)))))
      let Bft := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (true :: x)) (false :: u) v * G (false :: u) (true :: v)))))
      let Btf := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (false :: x)) (true :: u) v * G (true :: u) (false :: v)))))
      let Btt := ratSum ((allBoolLists j).map (fun u =>
        ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
          coprod (fun x => f (true :: x)) (true :: u) v * G (true :: u) (true :: v)))))
      have hAf :
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (false :: x)) u (false :: v) * G (false :: u) (false :: v))) +
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (false :: x)) u (true :: v) * G (false :: u) (true :: v))))) = Af := by
        apply ratSum_congr; intro u _; exact (ratSum_append _ _).symm
      have hAt :
          ratSum ((allBoolLists j).map (fun u =>
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (true :: x)) u (false :: v) * G (true :: u) (false :: v))) +
            ratSum ((allBoolLists (m - (j + 1))).map (fun v =>
              coprod (fun x => f (true :: x)) u (true :: v) * G (true :: u) (true :: v))))) = At := by
        apply ratSum_congr; intro u _; exact (ratSum_append _ _).symm
      rw [hAf, hAt]
      change (Af + (Bff + Bft)) + (At + (Btf + Btt)) = (Af + At) + ((Bff + Btf) + (Bft + Btt))
      calc (Af + (Bff + Bft)) + (At + (Btf + Btt))
          = (Af + At) + ((Bff + Bft) + (Btf + Btt)) := by
            rw [Rat.add_assoc, rat_add_left_comm (Bff + Bft) At, ← Rat.add_assoc]
        _ = (Af + At) + ((Bff + Btf) + (Bft + Btt)) := by
            congr 1
            rw [Rat.add_assoc, rat_add_left_comm Bft Btf, ← Rat.add_assoc]
    rw [hmid, ratFinSum_add S1 (fun j => S2 (j + 1)) m]
    have hgoal_rearr : ratFinSum S1 (m + 1) + ratFinSum S2 (m + 1) =
                       S2 0 + ((ratFinSum S1 m + ratFinSum (fun j => S2 (j + 1)) m) + S1 m) := by
      rw [ratFinSum_succ_shift S2 m]
      change (ratFinSum S1 m + S1 m) + (S2 0 + ratFinSum (fun k => S2 (k + 1)) m) =
             S2 0 + ((ratFinSum S1 m + ratFinSum (fun j => S2 (j + 1)) m) + S1 m)
      have h4 : ∀ a b c d : Rat, (a + b) + (c + d) = c + ((a + d) + b) := by
        intro a b c d
        rw [← Rat.add_assoc, Rat.add_comm (a + b) c, Rat.add_assoc,
            Rat.add_assoc a b d, Rat.add_comm b d, ← Rat.add_assoc a d b]
      exact h4 _ _ _ _
    exact hgoal_rearr

private theorem allBoolLists_mem_iff (n : Nat) (w : Word) :
    w ∈ allBoolLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [allBoolLists, List.mem_singleton]
    constructor
    · intro h; subst h; rfl
    · exact List.eq_nil_of_length_eq_zero
  | succ m ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [(ih t).mp ht]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        cases a
        · exact Or.inl ⟨t, (ih t).mpr hlen, rfl⟩
        · exact Or.inr ⟨t, (ih t).mpr hlen, rfl⟩

private theorem ratSum_allBoolLists_wordBasis (n : Nat) (w : Word) (hw : w.length = n) (h : Word → Rat) :
    ratSum ((allBoolLists n).map (fun v => h v * wordBasis v w)) = h w := by
  induction n generalizing w h with
  | zero =>
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hw0
    simp [allBoolLists, wordBasis, ratSum, Rat.mul_one, Rat.add_zero]
  | succ m ih =>
    cases w with
    | nil => simp at hw
    | cons a t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
      simp only [allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
      cases a
      · have hz : ratSum ((allBoolLists m).map (fun v => h (true :: v) * wordBasis (true :: v) (false :: t))) = 0 :=
          ratSum_eq_zero_of_forall (fun v _ => by simp [wordBasis, Rat.mul_zero])
        rw [hz, Rat.add_zero]
        have hstep :
            ratSum ((allBoolLists m).map (fun v => h (false :: v) * wordBasis (false :: v) (false :: t))) =
            ratSum ((allBoolLists m).map (fun v => h (false :: v) * wordBasis v t)) := by
          apply ratSum_congr; intro v _
          simp [wordBasis]
        rw [hstep]
        exact ih t hw (fun v => h (false :: v))
      · have hz : ratSum ((allBoolLists m).map (fun v => h (false :: v) * wordBasis (false :: v) (true :: t))) = 0 :=
          ratSum_eq_zero_of_forall (fun v _ => by simp [wordBasis, Rat.mul_zero])
        rw [hz, Rat.zero_add]
        have hstep :
            ratSum ((allBoolLists m).map (fun v => h (true :: v) * wordBasis (true :: v) (true :: t))) =
            ratSum ((allBoolLists m).map (fun v => h (true :: v) * wordBasis v t)) := by
          apply ratSum_congr; intro v _
          simp [wordBasis]
        rw [hstep]
        exact ih t hw (fun v => h (true :: v))

/-- Dynkin-Specht-Wever Theorem for primitive elements in Q<<X, Y>>:
For any primitive f and any word w of length n + 2,
  f(w) = sum_{bs in allBoolLists n} ((f(false :: true :: bs) - f(true :: false :: bs)) / (n + 2)) * rho(false :: true :: bs)(w). -/
private theorem dsw_primitive {f : FPS} (hf : IsPrimitive f) (n : Nat) (w : Word) (hw : w.length = n + 2) :
    f w = ratSum ((allBoolLists n).map (fun bs =>
      ((f (false :: true :: bs) - f (true :: false :: bs)) / ((n + 2 : Nat) : Rat)) *
      rhoWord (false :: true :: bs) w)) := by
  let d := n + 2
  have hd_ne : ((d : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_ne_zero (n + 1))
  -- Step 1: Compute sum_{|z| = d} f z * rhoWord z w = d * f w via duality
  have hsum_d :
      ratSum ((allBoolLists d).map (fun z => f z * rhoWord z w)) = ((d : Nat) : Rat) * f w := by
    have h1 :
        ratSum ((allBoolLists d).map (fun z => f z * rhoWord z w)) =
        ratSum ((allBoolLists d).map (fun z => f z * dswWord z w)) := by
      apply ratSum_congr; intro z hz
      have hlen := (allBoolLists_mem_iff d z).mp hz
      have hne : z ≠ [] := by intro h0; subst h0; simp [d] at hlen
      rw [dswWord_eq_rhoWord hne]
    rw [h1]
    unfold dswWord
    rw [ratSum_unshuffles_duality d f (fun u v =>
      (negOnePow u.length * (v.length : Rat)) * wordBasis (u.reverse ++ v) w)]
    -- Split k = 0 from k = 1..d
    rw [ratFinSum_succ_shift]
    have hk0 :
        ratSum ((allBoolLists 0).map (fun u =>
          ratSum ((allBoolLists (d - 0)).map (fun v =>
            coprod f u v * ((negOnePow u.length * (v.length : Rat)) * wordBasis (u.reverse ++ v) w))))) =
        ((d : Nat) : Rat) * f w := by
      simp only [Nat.sub_zero, allBoolLists, List.map_cons, List.map_nil, ratSum,
        List.length_nil, negOnePow, List.reverse_nil, List.nil_append, Rat.one_mul, Rat.add_zero]
      have hstep :
          ratSum ((allBoolLists d).map (fun v =>
            coprod f [] v * ((v.length : Rat) * wordBasis v w))) =
          ratSum ((allBoolLists d).map (fun v =>
            (((d : Nat) : Rat) * f v) * wordBasis v w)) := by
        apply ratSum_congr; intro v hv
        have hvl := (allBoolLists_mem_iff d v).mp hv
        have hcv : coprod f [] v = f v := by
          rw [hf.2]
          simp only [fps2Add, tensorL, tensorR]
          cases v with
          | nil => simp [d] at hvl
          | cons _ _ => exact Rat.zero_add _
        rw [hcv, hvl, ← Rat.mul_assoc, Rat.mul_comm (f v)]
      rw [hstep]
      exact ratSum_allBoolLists_wordBasis d w hw (fun v => ((d : Nat) : Rat) * f v)
    have hrest :
        ratFinSum (fun j =>
          ratSum ((allBoolLists (j + 1)).map (fun u =>
            ratSum ((allBoolLists (d - (j + 1))).map (fun v =>
              coprod f u v * ((negOnePow u.length * (v.length : Rat)) * wordBasis (u.reverse ++ v) w)))))) d = 0 := by
      have : ratFinSum (fun j =>
          ratSum ((allBoolLists (j + 1)).map (fun u =>
            ratSum ((allBoolLists (d - (j + 1))).map (fun v =>
              coprod f u v * ((negOnePow u.length * (v.length : Rat)) * wordBasis (u.reverse ++ v) w)))))) d =
          ratFinSum (fun _ => 0) d := by
        apply ratFinSum_congr; intro j _
        apply ratSum_eq_zero_of_forall; intro u hu
        apply ratSum_eq_zero_of_forall; intro v hv
        have hul := (allBoolLists_mem_iff (j + 1) u).mp hu
        have hvl := (allBoolLists_mem_iff (d - (j + 1)) v).mp hv
        cases u with
        | nil => simp at hul
        | cons _ _ =>
          cases v with
          | nil =>
            simp only [List.length_nil]
            change _ * ((_ * (0 : Rat)) * _) = 0
            rw [Rat.mul_zero, Rat.zero_mul, Rat.mul_zero]
          | cons _ _ =>
            rw [hf.2]
            simp only [fps2Add, tensorL, tensorR, Rat.add_zero, Rat.zero_mul]
      rw [this, ratFinSum_zero_fn]
    rw [hk0, hrest, Rat.add_zero]
  -- Step 2: Split allBoolLists (n + 2) by first two letters (false/true, false/true)
  have hsplit2 :
      ratSum ((allBoolLists (n + 2)).map (fun z => f z * rhoWord z w)) =
      ratSum ((allBoolLists n).map (fun bs =>
        (f (false :: true :: bs) - f (true :: false :: bs)) * rhoWord (false :: true :: bs) w)) := by
    simp only [allBoolLists, List.map_append, ratSum_append, ratSum_map_comp]
    have hff : ratSum ((allBoolLists n).map (fun bs => f (false :: false :: bs) * rhoWord (false :: false :: bs) w)) = 0 :=
      ratSum_eq_zero_of_forall (fun bs _ => by rw [rhoWord_same_start]; exact Rat.mul_zero _)
    have htt : ratSum ((allBoolLists n).map (fun bs => f (true :: true :: bs) * rhoWord (true :: true :: bs) w)) = 0 :=
      ratSum_eq_zero_of_forall (fun bs _ => by rw [rhoWord_same_start]; exact Rat.mul_zero _)
    rw [hff, htt, Rat.zero_add, Rat.add_zero]
    have htf :
        ratSum ((allBoolLists n).map (fun bs => f (true :: false :: bs) * rhoWord (true :: false :: bs) w)) =
        ratSum ((allBoolLists n).map (fun bs => -(f (true :: false :: bs) * rhoWord (false :: true :: bs) w))) := by
      apply ratSum_congr; intro bs _
      rw [rhoWord_swap_start]
      exact Rat.mul_neg _ _
    rw [htf, ← ratSum_map_add]
    apply ratSum_congr; intro bs _
    rw [← Rat.sub_eq_add_neg, ← rat_sub_mul]
  -- Step 3: Divide both sides by d = n + 2
  have hcomb : ((d : Nat) : Rat) * f w =
      ratSum ((allBoolLists n).map (fun bs =>
        (f (false :: true :: bs) - f (true :: false :: bs)) * rhoWord (false :: true :: bs) w)) := by
    rw [← hsum_d]; exact hsplit2
  have hdiv := congrArg (fun x => ((d : Nat) : Rat)⁻¹ * x) hcomb
  rw [rat_inv_mul_cancel_left hd_ne, ← ratSum_map_mul_left] at hdiv
  rw [hdiv]
  apply ratSum_congr; intro bs _
  rw [← Rat.mul_assoc, Rat.div_def, Rat.mul_comm ((d : Nat) : Rat)⁻¹]


/-!
## Section 5: Compositions, Repeated Group Commutators, and Main Theorem
-/

private def compToBitsTail (cur : Bool) : List Nat → List Bool
  | [] => []
  | k :: rest => List.replicate k cur ++ compToBitsTail (!cur) rest

private def compToBits : List Nat → List Bool
  | [] => []
  | k :: rest => List.replicate (k - 1) true ++ compToBitsTail false rest

private theorem list_replicate_add (m n : Nat) (x : Bool) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp [List.replicate]
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem compToBitsTail_runLengthStep (cur : Bool) (c : Nat) (bs : List Bool) :
    compToBitsTail cur (runLengthStep cur c bs) = List.replicate c cur ++ bs := by
  induction bs generalizing cur c with
  | nil =>
    simp [runLengthStep, compToBitsTail]
  | cons b rest ih =>
    simp only [runLengthStep]
    rcases Decidable.em ((b == cur) = true) with h | h
    · have hb : b = cur := beq_iff_eq.mp h
      subst hb
      simp only [h, ↓reduceIte]
      rw [ih b (c + 1), list_replicate_add c 1 b]
      simp [List.replicate, List.append_assoc]
    · have hfalse : (b == cur) = false := Bool.eq_false_iff.mpr h
      have hb : b = !cur := by
        cases cur <;> cases b <;> simp at hfalse ⊢
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, compToBitsTail]
      rw [← hb, ih b 1]
      simp [List.replicate]

private theorem runLengthStep_nonempty_and_head (cur : Bool) (c : Nat) (hc : 1 ≤ c) (bs : List Bool) :
    ∃ k rest, runLengthStep cur c bs = k :: rest ∧ 1 ≤ k ∧
      compWeight (k :: rest) = c + bs.length ∧
      ∀ j ∈ k :: rest, 1 ≤ j := by
  induction bs generalizing cur c with
  | nil =>
    refine ⟨c, [], rfl, hc, ?_, ?_⟩
    · simp [compWeight]
    · intro j hj; simp at hj; omega
  | cons b rest ih =>
    simp only [runLengthStep]
    rcases Decidable.em ((b == cur) = true) with h | h
    · simp only [h, ↓reduceIte]
      obtain ⟨k, r, heq, hk, hwt, hall⟩ := ih cur (c + 1) (by omega)
      refine ⟨k, r, heq, hk, ?_, hall⟩
      simp only [List.length_cons]; omega
    · have hfalse : (b == cur) = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, r, heq, hk, hwt, hall⟩ := ih b 1 (Nat.le_refl 1)
      refine ⟨c, runLengthStep b 1 rest, rfl, hc, ?_, ?_⟩
      · rw [heq, compWeight, hwt]; simp only [List.length_cons]; omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hc
        · rw [heq] at hj'
          exact hall j hj'

private theorem compToBits_bitsToComp (bs : List Bool) :
    compToBits (bitsToComp bs) = bs := by
  obtain ⟨k, rest, heq, hk, _, _⟩ := runLengthStep_nonempty_and_head true 1 (Nat.le_refl 1) bs
  have htail := compToBitsTail_runLengthStep true 1 bs
  rw [heq] at htail
  simp only [compToBitsTail, List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append] at htail
  have hk1 : k = (k - 1) + 1 := by omega
  have hcons : true :: compToBits (bitsToComp bs) = true :: bs := by
    unfold bitsToComp
    rw [heq]
    simp only [compToBits]
    rw [← List.cons_append, ← List.replicate_succ]
    have hsucc : (k - 1) + 1 = k := by omega
    rw [hsucc]
    exact htail
  exact List.cons.inj hcons |>.2

private theorem runLengthStep_replicate_same (cur : Bool) (c m : Nat) (rest : List Bool) :
    runLengthStep cur c (List.replicate m cur ++ rest) = runLengthStep cur (c + m) rest := by
  induction m generalizing c with
  | zero => simp [List.replicate]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, runLengthStep, beq_self_eq_true, ↓reduceIte]
    rw [ih (c + 1)]
    congr 1; omega

private theorem runLengthStep_compToBitsTail (cur : Bool) (c : Nat) (e : List Nat)
    (he : ∀ k ∈ e, 1 ≤ k) :
    runLengthStep cur c (compToBitsTail (!cur) e) = c :: e := by
  induction e generalizing cur c with
  | nil => simp [compToBitsTail, runLengthStep]
  | cons k rest ih =>
    have hk : 1 ≤ k := he k (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, 1 ≤ j := fun j hj => he j (List.mem_cons_of_mem k hj)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [compToBitsTail, List.replicate_succ, List.cons_append, runLengthStep]
    have hne : ((!cur) == cur) = false := by cases cur <;> rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [runLengthStep_replicate_same (!cur) 1 m, Nat.add_comm 1 m]
    rw [ih (!cur) (m + 1) hrest]

private theorem bitsToComp_compToBits {e : List Nat} (hne : e ≠ []) (hall : ∀ k ∈ e, 1 ≤ k) :
    bitsToComp (compToBits e) = e := by
  cases e with
  | nil => exact absurd rfl hne
  | cons k rest =>
    have hk : 1 ≤ k := hall k (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, 1 ≤ j := fun j hj => hall j (List.mem_cons_of_mem k hj)
    unfold bitsToComp compToBits
    rw [runLengthStep_replicate_same true 1 (k - 1)]
    have hsum : 1 + (k - 1) = k := by omega
    rw [hsum]
    exact runLengthStep_compToBitsTail true k rest hrest

private theorem compToBitsTail_length (cur : Bool) (e : List Nat) :
    (compToBitsTail cur e).length = compWeight e := by
  induction e generalizing cur with
  | nil => rfl
  | cons k rest ih =>
    simp [compToBitsTail, compWeight, ih (!cur)]

private theorem compToBits_length {e : List Nat} (hne : e ≠ []) (hall : ∀ k ∈ e, 1 ≤ k) :
    (compToBits e).length + 1 = compWeight e := by
  cases e with
  | nil => exact absurd rfl hne
  | cons k rest =>
    have hk : 1 ≤ k := hall k (List.mem_cons_self ..)
    simp only [compToBits, List.length_append, List.length_replicate, compToBitsTail_length, compWeight]
    omega

private theorem list_nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact hl.1 (hinj b a hfb ▸ hb)

private theorem list_nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with ht | h2m
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self ..) h2m

private theorem allBoolLists_nodup (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ m ih =>
    unfold allBoolLists
    apply list_nodup_append
    · exact list_nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · exact list_nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      cases h

private theorem posComps_nodup (n : Nat) : (posComps n).Nodup := by
  cases n with
  | zero => exact List.nodup_nil
  | succ m =>
    unfold posComps
    apply list_nodup_map_inj _ (allBoolLists_nodup m)
    intro x y h
    have := congrArg compToBits h
    rw [compToBits_bitsToComp, compToBits_bitsToComp] at this
    exact this

private theorem posComps_mem_iff (n : Nat) (e : List Nat) :
    e ∈ posComps n ↔ (e ≠ [] ∧ compWeight e = n ∧ ∀ k ∈ e, 1 ≤ k) := by
  cases n with
  | zero =>
    simp only [posComps, List.not_mem_nil, false_iff]
    rintro ⟨hne, hwt, hall⟩
    cases e with
    | nil => exact hne rfl
    | cons k rest =>
      have hk := hall k (List.mem_cons_self ..)
      simp only [compWeight] at hwt
      omega
  | succ m =>
    simp only [posComps, List.mem_map]
    constructor
    · rintro ⟨bs, hbs, rfl⟩
      have hlen := (allBoolLists_mem_iff m bs).mp hbs
      obtain ⟨k, rest, heq, _, hwt, hall⟩ := runLengthStep_nonempty_and_head true 1 (Nat.le_refl 1) bs
      unfold bitsToComp
      rw [heq]
      refine ⟨List.cons_ne_nil k rest, ?_, hall⟩
      omega
    · rintro ⟨hne, hwt, hall⟩
      refine ⟨compToBits e, ?_, bitsToComp_compToBits hne hall⟩
      rw [allBoolLists_mem_iff]
      have hl := compToBits_length hne hall
      omega

/-- Left-normed fold of group-theoretic commutators along a list of letters. -/
private def foldGrpComm (acc : FPS) : List Bool → FPS
  | [] => acc
  | b :: rest => foldGrpComm (grpComm acc (if b then varY else varX)) rest

private theorem repeatedCommAux_runLengthStep (acc : FPS) (useY : Bool) (c : Nat) (bs : List Bool) :
    repeatedCommAux acc useY (runLengthStep useY c bs) =
    foldGrpComm (iterGrpComm acc (if useY then varY else varX) c) bs := by
  induction bs generalizing acc useY c with
  | nil =>
    simp [runLengthStep, repeatedCommAux, foldGrpComm]
  | cons b rest ih =>
    simp only [runLengthStep]
    rcases Decidable.em ((b == useY) = true) with h | h
    · have hb : b = useY := beq_iff_eq.mp h
      subst hb
      simp only [h, ↓reduceIte, foldGrpComm]
      rw [ih acc b (c + 1)]
      rfl
    · have hfalse : (b == useY) = false := Bool.eq_false_iff.mpr h
      have hb : b = !useY := by cases useY <;> cases b <;> simp at hfalse ⊢
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, repeatedCommAux, foldGrpComm]
      rw [← hb, ih (iterGrpComm acc (if useY then varY else varX) c) b 1]
      rfl

private theorem repeatedComm_bitsToComp (bs : List Bool) :
    repeatedComm (bitsToComp bs) = foldGrpComm (grpComm varX varY) bs := by
  unfold repeatedComm bitsToComp
  rw [repeatedCommAux_runLengthStep]
  rfl

private theorem varLetter_eq_wordBasis (b : Bool) :
    (if b then varY else varX) = wordBasis [b] := by
  cases b <;> rfl

private theorem isPrimitive_varLetter (b : Bool) :
    IsPrimitive (if b then varY else varX) := by
  cases b
  · exact isPrimitive_varX
  · exact isPrimitive_varY

private theorem hasOrderGe_varLetter (b : Bool) :
    HasOrderGe 1 (if b then varY else varX) := by
  cases b
  · exact hasOrderGe_varX
  · exact hasOrderGe_varY

private theorem lieBracket_sub_left (f g h : FPS) :
    fpsSub (lieBracket f h) (lieBracket g h) = lieBracket (fpsSub f g) h := by
  apply fps_ext; intro w
  unfold lieBracket
  rw [fpsSub_mul, fpsMul_sub]
  simp only [fpsSub]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.neg_add, Rat.neg_neg]
  rw [Rat.add_assoc, rat_add_left_comm (-(fpsMul h f w)) (-(fpsMul g h w)), ← Rat.add_assoc]

private theorem foldGrpComm_props (acc : FPS) (u : Word) (hu : u ≠ []) (k : Nat) (hk : 1 ≤ k)
    (hprim : IsPrimitive acc) (hord : HasOrderGe k acc)
    (hlead : HasOrderGe (k + 1) (fpsSub acc (rhoWord u))) (bs : List Bool) :
    IsPrimitive (foldGrpComm acc bs) ∧
    HasOrderGe (k + bs.length) (foldGrpComm acc bs) ∧
    HasOrderGe (k + bs.length + 1) (fpsSub (foldGrpComm acc bs) (rhoWord (u ++ bs))) := by
  induction bs generalizing acc u k with
  | nil =>
    simp only [foldGrpComm, List.length_nil, Nat.add_zero, List.append_nil]
    exact ⟨hprim, hord, hlead⟩
  | cons b rest ih =>
    simp only [foldGrpComm, List.length_cons]
    let z := if b then varY else varX
    have hz_prim : IsPrimitive z := isPrimitive_varLetter b
    have hz_ord : HasOrderGe 1 z := hasOrderGe_varLetter b
    have hgc_prim : IsPrimitive (grpComm acc z) := isPrimitive_grpComm hprim hz_prim
    obtain ⟨hgc_ord, hgc_lead⟩ := grpComm_order_and_leading hk (Nat.le_refl 1) hord hz_ord
    have hbr_diff : HasOrderGe (k + 2) (fpsSub (lieBracket acc z) (lieBracket (rhoWord u) z)) := by
      rw [lieBracket_sub_left]
      exact hasOrderGe_mono (by omega) (hasOrderGe_lieBracket hlead hz_ord)
    have hrho_step : lieBracket (rhoWord u) z = rhoWord (u ++ [b]) := by
      dsimp only [z]
      rw [varLetter_eq_wordBasis, rhoWord_append_singleton hu b]
    have hnext_lead : HasOrderGe ((k + 1) + 1) (fpsSub (grpComm acc z) (rhoWord (u ++ [b]))) := by
      rw [← hrho_step]
      have hdecomp : fpsSub (grpComm acc z) (lieBracket (rhoWord u) z) =
          fpsAdd (fpsSub (grpComm acc z) (lieBracket acc z))
                 (fpsSub (lieBracket acc z) (lieBracket (rhoWord u) z)) := by
        apply fps_ext; intro w
        simp only [fpsSub, fpsAdd]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, ← Rat.add_assoc (-(lieBracket acc z w)), Rat.neg_add_cancel, Rat.zero_add]
      rw [hdecomp]
      exact hasOrderGe_add hgc_lead hbr_diff
    have hu' : u ++ [b] ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this
    obtain ⟨hp, ho, hl⟩ := ih (grpComm acc z) (u ++ [b]) hu' (k + 1) (by omega) hgc_prim hgc_ord hnext_lead
    have hlen1 : k + 1 + rest.length = k + (rest.length + 1) := by omega
    have hlen2 : k + 1 + rest.length + 1 = k + (rest.length + 1) + 1 := by omega
    have happ : (u ++ [b]) ++ rest = u ++ (b :: rest) := by simp [List.append_assoc]
    rw [hlen1] at ho
    rw [hlen2, happ] at hl
    exact ⟨hp, ho, hl⟩

private theorem repeatedComm_bitsToComp_props (bs : List Bool) :
    IsPrimitive (repeatedComm (bitsToComp bs)) ∧
    HasOrderGe (bs.length + 2) (repeatedComm (bitsToComp bs)) ∧
    HasOrderGe (bs.length + 3) (fpsSub (repeatedComm (bitsToComp bs)) (rhoWord (false :: true :: bs))) := by
  rw [repeatedComm_bitsToComp]
  have hprim : IsPrimitive (grpComm varX varY) := isPrimitive_grpComm isPrimitive_varX isPrimitive_varY
  obtain ⟨hord, hlead⟩ := grpComm_order_and_leading (Nat.le_refl 1) (Nat.le_refl 1) hasOrderGe_varX hasOrderGe_varY
  have hrho2 : rhoWord [false, true] = lieBracket varX varY := rfl
  rw [← hrho2] at hlead
  obtain ⟨hp, ho, hl⟩ := foldGrpComm_props (grpComm varX varY) [false, true]
    (List.cons_ne_nil _ _) 2 (by decide) hprim hord hlead bs
  have h1 : 2 + bs.length = bs.length + 2 := Nat.add_comm 2 bs.length
  have h2 : 2 + bs.length + 1 = bs.length + 3 := by omega
  rw [h1] at ho
  rw [h2] at hl
  exact ⟨hp, ho, hl⟩

/-- Recursive remainder R_n = [X, Y]_Lie - sum_{j = 0}^{n - 1} v_{j + 1}. -/
private def rem : Nat → FPS
  | 0 => lieBracket varX varY
  | n + 1 =>
    let r := rem n
    let c := fun bs : List Bool =>
      (r (false :: true :: bs) - r (true :: false :: bs)) / ((n + 2 : Nat) : Rat)
    fpsSub r (fpsListSum ((allBoolLists n).map (fun bs => fpsSmul (c bs) (repeatedComm (bitsToComp bs)))))

private def coeffAt (n : Nat) (bs : List Bool) : Rat :=
  (rem n (false :: true :: bs) - rem n (true :: false :: bs)) / ((n + 2 : Nat) : Rat)

private def vStep (n : Nat) : FPS :=
  fpsListSum ((allBoolLists n).map (fun bs => fpsSmul (coeffAt n bs) (repeatedComm (bitsToComp bs))))

private theorem rem_succ (n : Nat) : rem (n + 1) = fpsSub (rem n) (vStep n) := rfl

private theorem hasOrderGe_fpsListSum {k : Nat} {fs : List FPS} (h : ∀ f ∈ fs, HasOrderGe k f) :
    HasOrderGe k (fpsListSum fs) := by
  induction fs with
  | nil => exact hasOrderGe_zero k
  | cons f t ih =>
    exact hasOrderGe_add (h f (List.mem_cons_self ..))
      (ih (fun g hg => h g (List.mem_cons_of_mem f hg)))

private theorem vStep_props (n : Nat) :
    IsPrimitive (vStep n) ∧ HasOrderGe (n + 2) (vStep n) := by
  constructor
  · apply isPrimitive_listSum
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨bs, _, rfl⟩ := hf
    exact isPrimitive_smul _ (repeatedComm_bitsToComp_props bs).1
  · apply hasOrderGe_fpsListSum
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨bs, hbs, rfl⟩ := hf
    have hlen := (allBoolLists_mem_iff n bs).mp hbs
    have ho := (repeatedComm_bitsToComp_props bs).2.1
    rw [hlen] at ho
    exact hasOrderGe_smul _ ho

private theorem rem_props (n : Nat) :
    IsPrimitive (rem n) ∧ HasOrderGe (n + 2) (rem n) := by
  induction n with
  | zero =>
    exact ⟨isPrimitive_lieBracket isPrimitive_varX isPrimitive_varY,
           hasOrderGe_mono (by decide) (hasOrderGe_lieBracket hasOrderGe_varX hasOrderGe_varY)⟩
  | succ m ih =>
    rw [rem_succ]
    obtain ⟨hv_prim, hv_ord⟩ := vStep_props m
    refine ⟨isPrimitive_sub ih.1 hv_prim, ?_⟩
    intro w hw
    simp only [fpsSub]
    rcases Decidable.em (w.length < m + 2) with hlt | hlt
    · rw [ih.2 w hlt, hv_ord w hlt, Rat.sub_self]
    · have heq : w.length = m + 2 := by omega
      have hv_eq : vStep m w = rem m w := by
        unfold vStep
        rw [fpsListSum_eval, List.map_map]
        have hcongr :
            ratSum ((allBoolLists m).map (fun bs =>
              coeffAt m bs * repeatedComm (bitsToComp bs) w)) =
            ratSum ((allBoolLists m).map (fun bs =>
              coeffAt m bs * rhoWord (false :: true :: bs) w)) := by
          apply ratSum_congr; intro bs hbs
          have hbl := (allBoolLists_mem_iff m bs).mp hbs
          have hdiff := (repeatedComm_bitsToComp_props bs).2.2
          rw [hbl] at hdiff
          have h0 : fpsSub (repeatedComm (bitsToComp bs)) (rhoWord (false :: true :: bs)) w = 0 :=
            hdiff w (by omega)
          have hrc : repeatedComm (bitsToComp bs) w = rhoWord (false :: true :: bs) w := by
            have hsub : repeatedComm (bitsToComp bs) w - rhoWord (false :: true :: bs) w = 0 := h0
            have hcan : repeatedComm (bitsToComp bs) w - rhoWord (false :: true :: bs) w +
                rhoWord (false :: true :: bs) w = repeatedComm (bitsToComp bs) w := Rat.sub_add_cancel
            rw [← hcan, hsub, Rat.zero_add]
          rw [hrc]
        change ratSum ((allBoolLists m).map (fun bs => coeffAt m bs * repeatedComm (bitsToComp bs) w)) = rem m w
        rw [hcongr]
        exact (dsw_primitive ih.1 m w heq).symm
      rw [hv_eq, Rat.sub_self]

/-- The explicit coefficient family t_e for the commutator BCH inversion formula. -/
private def tCoeff (e : List Nat) : Rat :=
  match compWeight e with
  | 0 => 0
  | n + 1 => coeffAt n (compToBits e)

private theorem vTerm_zero : vTerm tCoeff 0 = fpsZero := rfl

private theorem vTerm_succ (n : Nat) : vTerm tCoeff (n + 1) = vStep n := by
  unfold vTerm vStep posComps
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro bs hbs
  have hbl := (allBoolLists_mem_iff n bs).mp hbs
  have hwt : compWeight (bitsToComp bs) = n + 1 := by
    obtain ⟨k, rest, heq, _, hwt, _⟩ := runLengthStep_nonempty_and_head true 1 (Nat.le_refl 1) bs
    unfold bitsToComp; rw [heq, hwt, hbl]; omega
  dsimp only [Function.comp_def]
  congr 1
  unfold tCoeff
  rw [hwt, compToBits_bitsToComp]

private theorem hasOrderGe_vTerm (n : Nat) : HasOrderGe (n + 1) (vTerm tCoeff n) := by
  cases n with
  | zero => rw [vTerm_zero]; exact hasOrderGe_zero 1
  | succ m => rw [vTerm_succ]; exact (vStep_props m).2

private theorem partialSum_add_rem (n : Nat) :
    fpsAdd (fpsFinSum (vTerm tCoeff) (n + 1)) (rem n) = lieBracket varX varY := by
  induction n with
  | zero =>
    simp only [fpsFinSum, vTerm_zero, fpsZero_add, rem]
  | succ m ih =>
    rw [fpsFinSum, vTerm_succ, rem_succ]
    have hstep : fpsAdd (fpsAdd (fpsFinSum (vTerm tCoeff) (m + 1)) (vStep m)) (fpsSub (rem m) (vStep m)) =
        fpsAdd (fpsFinSum (vTerm tCoeff) (m + 1)) (rem m) := by
      apply fps_ext; intro w
      simp only [fpsAdd, fpsSub]
      rw [Rat.sub_eq_add_neg, Rat.add_comm (rem m w), Rat.add_assoc,
          ← Rat.add_assoc (vStep m w), Rat.add_neg_cancel, Rat.zero_add]
    rw [hstep, ih]

private theorem lieBracket_eq_formalSum :
    lieBracket varX varY = formalSum (vTerm tCoeff) := by
  apply fps_ext; intro w
  have h := congrFun (partialSum_add_rem w.length) w
  simp only [fpsAdd] at h
  have hrem0 : rem w.length w = 0 := (rem_props w.length).2 w (by omega)
  rw [hrem0, Rat.add_zero] at h
  exact h.symm

/-!
### Exact Low-Degree Coefficients and Non-Degeneracy Witnesses
-/

private theorem fpsFinSum_eval (s : Nat → FPS) (n : Nat) (w : Word) :
    fpsFinSum s n w = ratFinSum (fun k => s k w) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [fpsFinSum, fpsAdd, ratFinSum, ih]

private theorem ratFinSum_eq_zero_of_forall {f : Nat → Rat} {n : Nat}
    (h : ∀ k < n, f k = 0) : ratFinSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [ratFinSum, ih (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m), Rat.add_zero]

private theorem fpsNeg_eq_smul_neg_one (f : FPS) : fpsNeg f = fpsSmul (-1) f := by
  apply fps_ext; intro w
  simp [fpsNeg, fpsSmul, Rat.neg_mul, Rat.one_mul]

private theorem fpsPow_varX_eval (k : Nat) (w : Word) :
    fpsPow varX k w = if w == List.replicate k false then 1 else 0 := by
  induction k generalizing w with
  | zero =>
    cases w <;> rfl
  | succ m ih =>
    have hmul : fpsPow varX (m + 1) = fpsMul varX (fpsPow varX m) := by
      clear ih w
      induction m with
      | zero =>
        simp only [fpsPow]
        rw [fpsOne_mul, fpsMul_one]
      | succ j ihj =>
        calc fpsPow varX (j + 2) = fpsMul (fpsPow varX (j + 1)) varX := rfl
          _ = fpsMul (fpsMul varX (fpsPow varX j)) varX := by rw [ihj]
          _ = fpsMul varX (fpsMul (fpsPow varX j) varX) := fpsMul_assoc _ _ _
    have hwb : fpsMul varX (fpsPow varX m) w = fpsMul (wordBasis [false]) (fpsPow varX m) w := rfl
    rw [hmul, hwb, fpsMul_wordBasis_left]
    cases w with
    | nil => rfl
    | cons c t =>
      dsimp only
      cases c
      · simp only [beq_self_eq_true, ↓reduceIte, List.replicate_succ]
        rw [ih t]
        rfl
      · simp [List.replicate_succ]

private theorem fpsPow_varY_eval (k : Nat) (w : Word) :
    fpsPow varY k w = if w == List.replicate k true then 1 else 0 := by
  induction k generalizing w with
  | zero =>
    cases w <;> rfl
  | succ m ih =>
    have hmul : fpsPow varY (m + 1) = fpsMul varY (fpsPow varY m) := by
      clear ih w
      induction m with
      | zero =>
        simp only [fpsPow]
        rw [fpsOne_mul, fpsMul_one]
      | succ j ihj =>
        calc fpsPow varY (j + 2) = fpsMul (fpsPow varY (j + 1)) varY := rfl
          _ = fpsMul (fpsMul varY (fpsPow varY j)) varY := by rw [ihj]
          _ = fpsMul varY (fpsMul (fpsPow varY j) varY) := fpsMul_assoc _ _ _
    have hwb : fpsMul varY (fpsPow varY m) w = fpsMul (wordBasis [true]) (fpsPow varY m) w := rfl
    rw [hmul, hwb, fpsMul_wordBasis_left]
    cases w with
    | nil => rfl
    | cons c t =>
      dsimp only
      cases c
      · simp [List.replicate_succ]
      · simp only [beq_self_eq_true, ↓reduceIte, List.replicate_succ]
        rw [ih t]
        rfl

private theorem fpsPow_neg_eval (f : FPS) (k : Nat) :
    fpsPow (fpsNeg f) k = fpsSmul (negOnePow k) (fpsPow f k) := by
  induction k with
  | zero =>
    apply fps_ext; intro w
    simp [fpsPow, fpsSmul, negOnePow, Rat.one_mul]
  | succ m ih =>
    apply fps_ext; intro w
    rw [fpsPow, ih, fpsSmul_mul, fpsMul_neg, fpsNeg_eq_smul_neg_one, fpsSmul_smul]
    simp only [fpsPow, fpsSmul, negOnePow]
    rw [Rat.mul_neg, Rat.mul_one, Rat.neg_mul]

private theorem fpsExp_varX_eval (w : Word) :
    fpsExp varX w = if w == List.replicate w.length false then 1 / (natFact w.length : Rat) else 0 := by
  unfold fpsExp
  rw [fpsFinSum_eval]
  have hsingle : ∀ k < w.length + 1, k ≠ w.length →
      fpsSmul (1 / (natFact k : Rat)) (fpsPow varX k) w = 0 := by
    intro k _ hne
    simp only [fpsSmul, fpsPow_varX_eval]
    have hbf : (w == List.replicate k false) = false := by
      cases h : (w == List.replicate k false)
      · rfl
      · exfalso
        have hw := beq_iff_eq.mp h
        have hl := congrArg List.length hw
        simp at hl
        exact hne hl.symm
    rw [hbf]; simp [Rat.mul_zero]
  rw [ratFinSum, ratFinSum_eq_zero_of_forall (fun k hk => hsingle k (by omega) (by omega)), Rat.zero_add]
  simp only [fpsSmul, fpsPow_varX_eval]
  split <;> simp [Rat.mul_one, Rat.mul_zero]

private theorem fpsExp_varY_eval (w : Word) :
    fpsExp varY w = if w == List.replicate w.length true then 1 / (natFact w.length : Rat) else 0 := by
  unfold fpsExp
  rw [fpsFinSum_eval]
  have hsingle : ∀ k < w.length + 1, k ≠ w.length →
      fpsSmul (1 / (natFact k : Rat)) (fpsPow varY k) w = 0 := by
    intro k _ hne
    simp only [fpsSmul, fpsPow_varY_eval]
    have hbf : (w == List.replicate k true) = false := by
      cases h : (w == List.replicate k true)
      · rfl
      · exfalso
        have hw := beq_iff_eq.mp h
        have hl := congrArg List.length hw
        simp at hl
        exact hne hl.symm
    rw [hbf]; simp [Rat.mul_zero]
  rw [ratFinSum, ratFinSum_eq_zero_of_forall (fun k hk => hsingle k (by omega) (by omega)), Rat.zero_add]
  simp only [fpsSmul, fpsPow_varY_eval]
  split <;> simp [Rat.mul_one, Rat.mul_zero]

private theorem fpsExp_neg_varX_eval (w : Word) :
    fpsExp (fpsNeg varX) w =
    if w == List.replicate w.length false then negOnePow w.length / (natFact w.length : Rat) else 0 := by
  unfold fpsExp
  rw [fpsFinSum_eval]
  have hsingle : ∀ k < w.length + 1, k ≠ w.length →
      fpsSmul (1 / (natFact k : Rat)) (fpsPow (fpsNeg varX) k) w = 0 := by
    intro k _ hne
    rw [fpsPow_neg_eval, fpsSmul_smul]
    simp only [fpsSmul, fpsPow_varX_eval]
    have hbf : (w == List.replicate k false) = false := by
      cases h : (w == List.replicate k false)
      · rfl
      · exfalso
        have hw := beq_iff_eq.mp h
        have hl := congrArg List.length hw
        simp at hl
        exact hne hl.symm
    rw [hbf]; simp [Rat.mul_zero]
  rw [ratFinSum, ratFinSum_eq_zero_of_forall (fun k hk => hsingle k (by omega) (by omega)), Rat.zero_add]
  rw [fpsPow_neg_eval, fpsSmul_smul]
  simp only [fpsSmul, fpsPow_varX_eval]
  split
  · rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  · exact Rat.mul_zero _

private theorem fpsExp_neg_varY_eval (w : Word) :
    fpsExp (fpsNeg varY) w =
    if w == List.replicate w.length true then negOnePow w.length / (natFact w.length : Rat) else 0 := by
  unfold fpsExp
  rw [fpsFinSum_eval]
  have hsingle : ∀ k < w.length + 1, k ≠ w.length →
      fpsSmul (1 / (natFact k : Rat)) (fpsPow (fpsNeg varY) k) w = 0 := by
    intro k _ hne
    rw [fpsPow_neg_eval, fpsSmul_smul]
    simp only [fpsSmul, fpsPow_varY_eval]
    have hbf : (w == List.replicate k true) = false := by
      cases h : (w == List.replicate k true)
      · rfl
      · exfalso
        have hw := beq_iff_eq.mp h
        have hl := congrArg List.length hw
        simp at hl
        exact hne hl.symm
    rw [hbf]; simp [Rat.mul_zero]
  rw [ratFinSum, ratFinSum_eq_zero_of_forall (fun k hk => hsingle k (by omega) (by omega)), Rat.zero_add]
  rw [fpsPow_neg_eval, fpsSmul_smul]
  simp only [fpsSmul, fpsPow_varY_eval]
  split
  · rw [Rat.mul_one, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
  · exact Rat.mul_zero _

private theorem lieBracket_XY_eval (w : Word) :
    lieBracket varX varY w = (if w == [false, true] then 1 else 0) - (if w == [true, false] then 1 else 0) := by
  unfold lieBracket fpsSub
  rw [show varX = wordBasis [false] from rfl, show varY = wordBasis [true] from rfl,
      wordBasis_mul, wordBasis_mul]
  rfl

private theorem rat_two_eq : ((2 : Nat) : Rat) = (2 : Rat) := rfl
private theorem rat_three_eq : ((3 : Nat) : Rat) = (3 : Rat) := rfl
private theorem rat_one_add_one : (1 : Rat) + 1 = (2 : Rat) := by
  rw [← rat_natCast_one, ← Rat.natCast_add]; rfl
private theorem rat_two_add_one : (2 : Rat) + 1 = (3 : Rat) := by
  rw [← rat_two_eq, ← rat_natCast_one, ← Rat.natCast_add]; rfl
private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := rat_natCast_ne_zero (by decide)
private theorem rat_three_ne_zero : (3 : Rat) ≠ 0 := rat_natCast_ne_zero (by decide)
private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := rat_natCast_ne_zero (by decide)
private theorem rat_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]
private theorem rat_div_one (a : Rat) : a / 1 = a := by
  rw [Rat.div_def, rat_inv_one, Rat.mul_one]
private theorem rat_neg_div (a b : Rat) : (-a) / b = -(a / b) := by
  rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
private theorem rat_zero_sub (a : Rat) : (0 : Rat) - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem rat_sub_zero (a : Rat) : a - (0 : Rat) = a := by
  rw [Rat.sub_eq_add_neg, rat_neg_zero, Rat.add_zero]
private theorem rat_one_sub_half : (1 : Rat) - (1 / 2 : Rat) = (1 / 2 : Rat) := by
  have h : (1 / 2 : Rat) + (1 / 2 : Rat) = 1 := by
    rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one, Rat.mul_inv_cancel 2 rat_two_ne_zero]
  calc (1 : Rat) - (1 / 2 : Rat)
      = ((1 / 2 : Rat) + (1 / 2 : Rat)) - (1 / 2 : Rat) := by rw [h]
    _ = (1 / 2 : Rat) := Rat.add_sub_cancel

private theorem tCoeff_1 : tCoeff [1] = 1 := by
  change (lieBracket varX varY [false, true] - lieBracket varX varY [true, false]) / ((2 : Nat) : Rat) = 1
  rw [lieBracket_XY_eval, lieBracket_XY_eval]
  have h1 : (([false, true] == [false, true]) = true) := rfl
  have h2 : (([false, true] == [true, false]) = false) := rfl
  have h3 : (([true, false] == [false, true]) = false) := rfl
  have h4 : (([true, false] == [true, false]) = true) := rfl
  simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
  rw [rat_sub_zero, rat_zero_sub, Rat.sub_eq_add_neg, Rat.neg_neg, rat_one_add_one, rat_two_eq,
      rat_div_self rat_two_ne_zero]

private theorem grpComm_XY_eq_W_on_len3 (w : Word) (hw : w.length = 3) :
    grpComm varX varY w =
    fpsMul (fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)))
           (fpsMul (fpsExp varX) (fpsExp varY)) w := by
  let W := fpsSub (fpsMul (fpsMul (fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY))) (fpsExp varX)) (fpsExp varY)) fpsOne
  have hW_ord : HasOrderGe 2 W := by
    have h1 := grpComm_order_and_leading (Nat.le_refl 1) (Nat.le_refl 1) hasOrderGe_varX hasOrderGe_varY
    have hexp : fpsExp (grpComm varX varY) =
        fpsMul (fpsMul (fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY))) (fpsExp varX)) (fpsExp varY) := by
      unfold grpComm
      rw [fpsExp_bch, fpsExp_bch, fpsExp_bch]
    have hW_eq : W = fpsSub (fpsExp (grpComm varX varY)) fpsOne := by
      unfold W; rw [hexp]
    rw [hW_eq]
    intro z hz
    simp only [fpsSub]
    have hgc2 : HasOrderGe 2 (grpComm varX varY) := h1.1
    unfold fpsExp
    rw [fpsFinSum_eval]
    cases z with
    | nil =>
      simp only [List.length_nil, ratFinSum, fpsSmul, fpsPow, fpsOne, natFact, rat_natCast_one,
        rat_div_one, Rat.zero_add, Rat.mul_one, Rat.sub_self]
    | cons a tz =>
      cases tz with
      | nil =>
        have h10 : grpComm varX varY [a] = 0 := hgc2 [a] (by simp)
        simp only [List.length_cons, List.length_nil, ratFinSum, fpsSmul, fpsPow, fpsOne,
          fpsOne_mul, h10, Rat.mul_zero, Rat.add_zero, Rat.sub_self]
      | cons b tz' =>
        simp only [List.length_cons] at hz
        omega
  rw [grpComm_eq_log varX varY]
  change fpsLog1p W w = _
  unfold fpsLog1p
  rw [fpsFinSum_eval, hw]
  have hW2 : fpsPow W 2 w = 0 := hasOrderGe_pow hW_ord 2 w (by omega)
  have hW3 : fpsPow W 3 w = 0 := hasOrderGe_pow hW_ord 3 w (by omega)
  simp only [ratFinSum, fpsZero, fpsSmul, negOnePow]
  rw [hW2, hW3]
  simp only [fpsPow, fpsOne_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  rw [show ((0 + 1 : Nat) : Rat) = 1 from rat_natCast_one, rat_div_one, Rat.one_mul]
  change (fpsMul (fpsMul (fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY))) (fpsExp varX)) (fpsExp varY)) w - fpsOne w = _
  have hone0 : fpsOne w = 0 := by cases w with | nil => simp at hw | cons _ _ => rfl
  rw [hone0, rat_sub_zero, fpsMul_assoc]

private theorem expXY_nil : fpsMul (fpsExp varX) (fpsExp varY) [] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval, List.length_nil, List.replicate_zero,
    beq_self_eq_true, ↓reduceIte, natFact, rat_natCast_one, rat_div_one, Rat.one_mul]

private theorem expXY_X : fpsMul (fpsExp varX) (fpsExp varY) [false] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.mul_zero, Rat.zero_add]

private theorem expXY_Y : fpsMul (fpsExp varX) (fpsExp varY) [true] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.add_zero]

private theorem expXY_XX : fpsMul (fpsExp varX) (fpsExp varY) [false, false] = (1 / 2 : Rat) := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.mul_one, Rat.mul_zero, Rat.zero_add]

private theorem expXY_YY : fpsMul (fpsExp varX) (fpsExp varY) [true, true] = (1 / 2 : Rat) := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.one_mul, Rat.add_zero]

private theorem expXY_XY : fpsMul (fpsExp varX) (fpsExp varY) [false, true] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero]

private theorem expXY_YX : fpsMul (fpsExp varX) (fpsExp varY) [true, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expXY_XYY : fpsMul (fpsExp varX) (fpsExp varY) [false, true, true] = (1 / 2 : Rat) := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [natFact, rat_div_one, Rat.one_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]

private theorem expXY_YXY : fpsMul (fpsExp varX) (fpsExp varY) [true, false, true] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expXY_XYX : fpsMul (fpsExp varX) (fpsExp varY) [false, true, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expXY_YXX : fpsMul (fpsExp varX) (fpsExp varY) [true, false, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_varX_eval, fpsExp_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expNegXY_nil : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval, List.length_nil, List.replicate_zero,
    beq_self_eq_true, ↓reduceIte, negOnePow, natFact, rat_natCast_one, rat_div_one, Rat.one_mul]

private theorem expNegXY_X : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [false] = -1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [negOnePow, natFact, rat_div_one, Rat.mul_one, Rat.mul_zero, Rat.zero_add]

private theorem expNegXY_Y : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [true] = -1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [negOnePow, natFact, rat_div_one, Rat.one_mul, Rat.add_zero]

private theorem expNegXY_XY : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [false, true] = 1 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [negOnePow, natFact, rat_div_one, Rat.mul_neg, Rat.neg_neg,
        Rat.mul_zero, Rat.zero_add, Rat.add_zero]

private theorem expNegXY_YX : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [true, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expNegXY_XYY : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [false, true, true] = -(1 / 2 : Rat) := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [negOnePow, natFact, rat_div_one, Rat.neg_mul,
        Rat.neg_neg, Rat.one_mul, Rat.mul_zero, Rat.zero_mul, Rat.zero_add, Rat.add_zero]

private theorem expNegXY_YXY : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [true, false, true] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expNegXY_XYX : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [false, true, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem expNegXY_YXX : fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) [true, false, false] = 0 := by
  simp only [fpsMul, wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    fpsExp_neg_varX_eval, fpsExp_neg_varY_eval]
  simp [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]

private theorem grpComm_XY_XYY : grpComm varX varY [false, true, true] = (1 / 2 : Rat) := by
  rw [grpComm_XY_eq_W_on_len3 _ rfl]
  change ratSum ((wordSplits [false, true, true]).map (fun q =>
    fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) q.1 *
    fpsMul (fpsExp varX) (fpsExp varY) q.2)) = (1 / 2 : Rat)
  simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    expNegXY_nil, expNegXY_X, expNegXY_XY, expNegXY_XYY,
    expXY_XYY, expXY_YY, expXY_Y, expXY_nil]
  rw [Rat.one_mul, Rat.neg_mul, Rat.one_mul, Rat.one_mul, Rat.mul_one,
      ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg, rat_one_sub_half]

private theorem grpComm_XY_YXY : grpComm varX varY [true, false, true] = -(1 : Rat) := by
  rw [grpComm_XY_eq_W_on_len3 _ rfl]
  change ratSum ((wordSplits [true, false, true]).map (fun q =>
    fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) q.1 *
    fpsMul (fpsExp varX) (fpsExp varY) q.2)) = -(1 : Rat)
  simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    expNegXY_nil, expNegXY_Y, expNegXY_YX, expNegXY_YXY,
    expXY_YXY, expXY_XY, expXY_Y, expXY_nil]
  simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero]

private theorem grpComm_XY_XYX : grpComm varX varY [false, true, false] = (1 : Rat) := by
  rw [grpComm_XY_eq_W_on_len3 _ rfl]
  change ratSum ((wordSplits [false, true, false]).map (fun q =>
    fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) q.1 *
    fpsMul (fpsExp varX) (fpsExp varY) q.2)) = (1 : Rat)
  simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    expNegXY_nil, expNegXY_X, expNegXY_XY, expNegXY_XYX,
    expXY_XYX, expXY_YX, expXY_X, expXY_nil]
  simp [Rat.mul_zero, Rat.zero_add, Rat.add_zero]

private theorem grpComm_XY_YXX : grpComm varX varY [true, false, false] = -(1 / 2 : Rat) := by
  rw [grpComm_XY_eq_W_on_len3 _ rfl]
  change ratSum ((wordSplits [true, false, false]).map (fun q =>
    fpsMul (fpsExp (fpsNeg varX)) (fpsExp (fpsNeg varY)) q.1 *
    fpsMul (fpsExp varX) (fpsExp varY) q.2)) = -(1 / 2 : Rat)
  simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
    expNegXY_nil, expNegXY_Y, expNegXY_YX, expNegXY_YXX,
    expXY_YXX, expXY_XX, expXY_X, expXY_nil]
  simp [Rat.mul_zero, Rat.neg_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero]

private theorem rem1_eq_neg_grpComm_on_len3 (w : Word) (hw : w.length = 3) :
    rem 1 w = -(grpComm varX varY w) := by
  rw [rem_succ]
  simp only [fpsSub, rem, vStep, allBoolLists, List.map_cons, List.map_nil, fpsListSum, fpsAdd,
    fpsZero, fpsSmul, Rat.add_zero]
  have hc0 : coeffAt 0 [] = 1 := tCoeff_1
  have hrc0 : repeatedComm (bitsToComp []) = grpComm varX varY := rfl
  have hlb0 : lieBracket varX varY w = 0 := by
    rw [lieBracket_XY_eval]
    cases w with
    | nil => simp at hw
    | cons a w1 =>
      cases w1 with
      | nil => simp at hw
      | cons b w2 =>
        cases w2 with
        | nil => simp at hw
        | cons c w3 =>
          cases a <;> cases b <;> cases c <;> simp [Rat.sub_self]
  rw [hc0, hrc0, hlb0, Rat.one_mul, rat_zero_sub]

private theorem rat_neg_three_halves_div_three :
    (-(1 / 2 : Rat) - (1 : Rat)) / ((3 : Nat) : Rat) = -(1 / 2 : Rat) := by
  have h2 : (2 : Rat) * (1 / 2 : Rat) = 1 := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel 2 rat_two_ne_zero]
  have hnum : -(1 / 2 : Rat) - (1 : Rat) = -(3 * (1 / 2 : Rat)) := by
    calc -(1 / 2 : Rat) - (1 : Rat)
        = -((1 / 2 : Rat) + (1 : Rat)) := by rw [Rat.sub_eq_add_neg, ← Rat.neg_add]
      _ = -((1 / 2 : Rat) + (2 : Rat) * (1 / 2 : Rat)) := by rw [h2]
      _ = -(((1 : Rat) + 2) * (1 / 2 : Rat)) := by rw [Rat.add_mul, Rat.one_mul]
      _ = -(3 * (1 / 2 : Rat)) := by rw [Rat.add_comm 1 2, rat_two_add_one]
  rw [hnum, rat_three_eq, rat_neg_div, Rat.div_def, Rat.mul_comm 3 (1 / 2 : Rat),
      Rat.mul_assoc, Rat.mul_inv_cancel 3 rat_three_ne_zero, Rat.mul_one]

private theorem tCoeff_2 : tCoeff [2] = -(1 / 2 : Rat) := by
  change (rem 1 [false, true, true] - rem 1 [true, false, true]) / ((3 : Nat) : Rat) = -(1 / 2 : Rat)
  rw [rem1_eq_neg_grpComm_on_len3 _ rfl, rem1_eq_neg_grpComm_on_len3 _ rfl,
      grpComm_XY_XYY, grpComm_XY_YXY, Rat.neg_neg]
  exact rat_neg_three_halves_div_three

private theorem tCoeff_11 : tCoeff [1, 1] = -(1 / 2 : Rat) := by
  change (rem 1 [false, true, false] - rem 1 [true, false, false]) / ((3 : Nat) : Rat) = -(1 / 2 : Rat)
  rw [rem1_eq_neg_grpComm_on_len3 _ rfl, rem1_eq_neg_grpComm_on_len3 _ rfl,
      grpComm_XY_XYX, grpComm_XY_YXX, Rat.neg_neg]
  rw [Rat.sub_eq_add_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  exact rat_neg_three_halves_div_three

private theorem rat_half_ne_zero : (1 / 2 : Rat) ≠ 0 := by
  intro h
  have h2 := congrArg (fun x => x * 2) h
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 rat_two_ne_zero, Rat.zero_mul] at h2
  exact rat_one_ne_zero h2

private theorem lieBracket_ne_grpComm : lieBracket varX varY ≠ grpComm varX varY := by
  intro h
  have hval := congrFun h [false, true, true]
  rw [lieBracket_XY_eval, grpComm_XY_XYY] at hval
  simp only [show ([false, true, true] == [false, true]) = false from rfl,
             show ([false, true, true] == [true, false]) = false from rfl,
             Bool.false_eq_true, ↓reduceIte, Rat.sub_self] at hval
  exact rat_half_ne_zero hval.symm

private theorem bch_ne_fpsAdd : bch varX varY ≠ fpsAdd varX varY := by
  intro h
  have hval := congrFun h [false, true]
  have hadd0 : fpsAdd varX varY [false, true] = 0 := by
    simp [fpsAdd, varX, varY, Rat.add_zero]
  have hbch : bch varX varY [false, true] = (1 / 2 : Rat) := by
    unfold bch fpsLog1p
    rw [fpsFinSum_eval]
    simp only [List.length_cons, List.length_nil, ratFinSum, fpsZero, fpsSmul, fpsPow,
      fpsOne_mul, negOnePow, Rat.zero_add]
    have hU_nil : fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne [] = 0 := by
      simp [fpsSub, expXY_nil, fpsOne, Rat.sub_self]
    have hU_X : fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne [false] = 1 := by
      simp [fpsSub, expXY_X, fpsOne, rat_sub_zero]
    have hU_Y : fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne [true] = 1 := by
      simp [fpsSub, expXY_Y, fpsOne, rat_sub_zero]
    have hU_XY : fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne [false, true] = 1 := by
      simp [fpsSub, expXY_XY, fpsOne, rat_sub_zero]
    have hU2_XY : fpsMul (fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne)
                         (fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne) [false, true] = 1 := by
      change ratSum ((wordSplits [false, true]).map (fun p =>
        fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne p.1 *
        fpsSub (fpsMul (fpsExp varX) (fpsExp varY)) fpsOne p.2)) = 1
      simp only [wordSplits, List.map_cons, List.map_nil, ratSum, Rat.add_zero,
        hU_nil, hU_X, hU_Y, hU_XY, Rat.zero_mul, Rat.mul_zero, Rat.one_mul, Rat.zero_add]
    rw [hU_XY, hU2_XY, show ((0 + 1 : Nat) : Rat) = 1 from rat_natCast_one,
        show ((1 + 1 : Nat) : Rat) = 2 from rat_two_eq, rat_div_one, rat_neg_div,
        Rat.one_mul, Rat.mul_one, ← Rat.sub_eq_add_neg]
    exact rat_one_sub_half
  rw [hbch, hadd0] at hval
  exact rat_half_ne_zero hval

theorem main_proof : type_of% @OMA.S_mo_90731.main := by
  refine ⟨tCoeff, ?_, hasOrderGe_vTerm, lieBracket_eq_formalSum,
    tCoeff_1, tCoeff_2, tCoeff_11, lieBracket_ne_grpComm, bch_ne_fpsAdd⟩
  intro n
  refine ⟨posComps_nodup n, posComps_mem_iff n, ?_⟩
  intro e he
  cases n with
  | zero => simp [posComps] at he
  | succ m =>
    simp only [posComps, List.mem_map] at he
    obtain ⟨bs, hbs, rfl⟩ := he
    have hbl := (allBoolLists_mem_iff m bs).mp hbs
    have ho := (repeatedComm_bitsToComp_props bs).2.1
    rw [hbl] at ho
    exact ho

end OMA.P_mo_90731

theorem OMA.solution : type_of% @OMA.S_mo_90731.main :=
  OMA.P_mo_90731.main_proof
