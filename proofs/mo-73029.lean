import OMAStatements.S_mo_73029

namespace OMA.S_mo_73029

-- ============================================================================
-- Section 1: Basic CommRingData, sumFin, and Lattice Algebra
-- ============================================================================

private def f0 : Fin 2 := ⟨0, by omega⟩
private def f1 : Fin 2 := ⟨1, by omega⟩
private def i0 : Fin 3 := ⟨0, by omega⟩
private def i1 : Fin 3 := ⟨1, by omega⟩
private def i2 : Fin 3 := ⟨2, by omega⟩
private def u0 : Fin 1 := ⟨0, by omega⟩
private def r0 : Fin 4 := ⟨0, by omega⟩
private def r1 : Fin 4 := ⟨1, by omega⟩
private def r2 : Fin 4 := ⟨2, by omega⟩
private def r3 : Fin 4 := ⟨3, by omega⟩

private lemma add_zero (K : CommRingData) (a : K.E) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma add_right_neg (K : CommRingData) (a : K.E) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private lemma mul_one (K : CommRingData) (a : K.E) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma add_left_cancel (K : CommRingData) {a b c : K.E}
    (h : K.add a b = K.add a c) : b = c := by
  calc b = K.add K.zero b := (K.zero_add b).symm
    _ = K.add (K.add (K.neg a) a) b := by rw [K.add_left_neg]
    _ = K.add (K.neg a) (K.add a b) := K.add_assoc _ _ _
    _ = K.add (K.neg a) (K.add a c) := by rw [h]
    _ = K.add (K.add (K.neg a) a) c := (K.add_assoc _ _ _).symm
    _ = K.add K.zero c := by rw [K.add_left_neg]
    _ = c := K.zero_add c

private lemma mul_zero (K : CommRingData) (a : K.E) : K.mul a K.zero = K.zero := by
  apply add_left_cancel K (a := K.mul a K.zero)
  rw [← K.mul_add, K.zero_add, add_zero]

private lemma neg_eq_of_add_eq_zero (K : CommRingData) {a b : K.E}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply add_left_cancel K (a := a)
  rw [h, add_right_neg]

private lemma mul_neg (K : CommRingData) (a b : K.E) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply neg_eq_of_add_eq_zero K
  rw [← K.mul_add, add_right_neg, mul_zero]

private lemma neg_mul (K : CommRingData) (a b : K.E) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private lemma neg_neg (K : CommRingData) (a : K.E) : K.neg (K.neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero K (K.add_left_neg a)

private lemma neg_zero (K : CommRingData) : K.neg K.zero = K.zero := by
  symm
  exact neg_eq_of_add_eq_zero K (K.zero_add K.zero)

private lemma neg_one_mul (K : CommRingData) (a : K.E) :
    K.mul (K.neg K.one) a = K.neg a := by
  rw [neg_mul, K.one_mul]

private lemma neg_one_mul_neg_one (K : CommRingData) :
    K.mul (K.neg K.one) (K.neg K.one) = K.one := by
  rw [neg_one_mul, neg_neg]

private lemma sumFin_one (K : CommRingData) (f : Fin 1 → K.E) :
    sumFin K.zero K.add 1 f = f ⟨0, by omega⟩ := by
  dsimp only [sumFin]
  exact K.zero_add _

private lemma sumFin_two (K : CommRingData) (f : Fin 2 → K.E) :
    sumFin K.zero K.add 2 f = K.add (f f0) (f f1) := by
  dsimp only [sumFin]
  rw [K.zero_add]
  rfl

private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl

private lemma sumFin_int_add {n : Nat} (f g : Fin n → Int) :
    sumFin 0 Int.add n (fun i => f i + g i) =
    sumFin 0 Int.add n f + sumFin 0 Int.add n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [int_add_eq, int_add_eq, int_add_eq, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_int_sub {n : Nat} (f g : Fin n → Int) :
    sumFin 0 Int.add n (fun i => f i - g i) =
    sumFin 0 Int.add n f - sumFin 0 Int.add n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [int_add_eq, int_add_eq, int_add_eq, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_int_neg {n : Nat} (f : Fin n → Int) :
    sumFin 0 Int.add n (fun i => - f i) = - sumFin 0 Int.add n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [int_add_eq, int_add_eq, ih (fun i => f i.castSucc)]
    omega

private lemma sumFin_int_mul_left (c : Int) {n : Nat} (f : Fin n → Int) :
    sumFin 0 Int.add n (fun i => c * f i) = c * sumFin 0 Int.add n f := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp only [sumFin]
    rw [int_add_eq, int_add_eq, ih (fun i => f i.castSucc), ← Int.mul_add]

private def latNeg {d : Nat} (u : Lattice d) : Lattice d := fun i => - u i

private def latScale {d : Nat} (c : Int) (u : Lattice d) : Lattice d := fun i => c * u i

private lemma dot_add {d : Nat} (u v w : Lattice d) :
    dot (latAdd u v) w = dot u w + dot v w := by
  dsimp only [dot, latAdd]
  have h : (fun i => (u i + v i) * w i) = (fun i => u i * w i + v i * w i) := by
    funext i; exact Int.add_mul (u i) (v i) (w i)
  rw [h, sumFin_int_add]

private lemma dot_sub {d : Nat} (u v w : Lattice d) :
    dot (latSub u v) w = dot u w - dot v w := by
  dsimp only [dot, latSub]
  have h : (fun i => (u i - v i) * w i) = (fun i => u i * w i - v i * w i) := by
    funext i; exact Int.sub_mul (u i) (v i) (w i)
  rw [h, sumFin_int_sub]

private lemma dot_neg {d : Nat} (u w : Lattice d) :
    dot (latNeg u) w = - dot u w := by
  dsimp only [dot, latNeg]
  have h : (fun i => (- u i) * w i) = (fun i => - (u i * w i)) := by
    funext i; exact Int.neg_mul (u i) (w i)
  rw [h, sumFin_int_neg]

private lemma dot_scale {d : Nat} (c : Int) (u w : Lattice d) :
    dot (latScale c u) w = c * dot u w := by
  dsimp only [dot, latScale]
  have h : (fun i => (c * u i) * w i) = (fun i => c * (u i * w i)) := by
    funext i; exact Int.mul_assoc c (u i) (w i)
  rw [h, sumFin_int_mul_left]

private lemma dot_lat3 (m : Lattice 3) (a b c : Int) :
    dot m (lat3 a b c) = m i0 * a + m i1 * b + m i2 * c := by
  dsimp only [dot, sumFin]
  change 0 + m i0 * a + m i1 * b + m i2 * c = m i0 * a + m i1 * b + m i2 * c
  omega

private lemma lat3_eq_iff (m : Lattice 3) (a b c : Int) :
    m = lat3 a b c ↔ m i0 = a ∧ m i1 = b ∧ m i2 = c := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2

private lemma fin2_ext {α : Type} {f g : Fin 2 → α}
    (h0 : f f0 = g f0) (h1 : f f1 = g f1) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

-- ============================================================================
-- Section 2: Part 1 — Cartier Vanishing and Hom Identification
-- ============================================================================

private def cartierRes {d : Nat} (σ : ToricCone d) (K : CommRingData) (F : WeilDiv σ)
    (m₀ : Lattice d) (hm₀ : ∀ j : Fin σ.r, dot m₀ (σ.ray j) = F j) :
    GradedFreeRes σ K F where
  rk
    | 0 => 1
    | _ + 1 => 0
  shift
    | 0, _ => latNeg m₀
    | _ + 1, α => Fin.elim0 α
  aug := fun _ => K.one
  diff
    | 0, _, β => Fin.elim0 β
    | _ + 1, α, _ => Fin.elim0 α
  aug_valid := by
    intro _ hnot
    exfalso
    apply hnot
    intro j
    rw [dot_neg, hm₀ j]
    omega
  diff_valid := by
    intro n α β
    cases n with
    | zero => exact Fin.elim0 β
    | succ _ => exact Fin.elim0 α
  aug_comp_diff := fun β => Fin.elim0 β
  diff_comp_diff := by
    intro n α γ
    cases n with
    | zero => exact Fin.elim0 γ
    | succ _ => exact Fin.elim0 α

private theorem part1_cartier_vanishing
    (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ)
    (hF : IsCartier F) :
    ∃ res : GradedFreeRes σ K F,
      IsExactFreeRes res ∧
      (∀ m : Lattice d, Ext0IsoDivAt res G m (divSub G F)) ∧
      (∀ (i : Nat) (m : Lattice d), i ≥ 1 → ExtVanishesAt res G i m) := by
  rcases hF with ⟨m₀, hm₀⟩
  refine ⟨cartierRes σ K F m₀ hm₀, ?_, ?_, ?_⟩
  · -- IsExactFreeRes
    refine ⟨?_, ?_, ?_⟩
    · intro m c hm
      refine ⟨fun _ => c, ?_, ?_⟩
      · intro α hnot
        exfalso
        apply hnot
        intro j
        dsimp only [cartierRes]
        rw [dot_sub, dot_neg, hm₀ j]
        have hj := hm j
        omega
      · dsimp only [augApply, cartierRes]
        rw [sumFin_one, K.one_mul]
    · intro m v _ hv
      refine ⟨Fin.elim0, fun α => Fin.elim0 α, ?_⟩
      dsimp only [augApply, cartierRes] at hv
      rw [sumFin_one, K.one_mul] at hv
      funext ⟨i, hi⟩
      change diffApply (cartierRes σ K F m₀ hm₀) 0 Fin.elim0 ⟨i, hi⟩ = v ⟨i, hi⟩
      have hi' : i < 1 := hi
      have hi0 : (⟨i, hi'⟩ : Fin 1) = u0 := Fin.ext (by dsimp only [u0]; omega)
      have hveq : v ⟨i, hi⟩ = v u0 := congrArg v hi0
      rw [hveq]
      dsimp only [diffApply, cartierRes, sumFin]
      exact hv.symm
    · intro n m v _ _
      refine ⟨Fin.elim0, fun α => Fin.elim0 α, ?_⟩
      funext α
      exact Fin.elim0 α
  · -- Ext0IsoDivAt
    intro m
    have hiff : InDiv σ G (latAdd m (latNeg m₀)) ↔ InDiv σ (divSub G F) m := by
      constructor
      · intro h j
        have hj := h j
        rw [dot_add, dot_neg, hm₀ j] at hj
        dsimp only [divSub]
        omega
      · intro h j
        have hj := h j
        dsimp only [divSub] at hj
        rw [dot_add, dot_neg, hm₀ j]
        omega
    constructor
    · intro hnot φ ⟨hsupp, _⟩
      funext ⟨i, hi⟩
      have hi' : i < 1 := hi
      have hi0 : (⟨i, hi'⟩ : Fin 1) = u0 := Fin.ext (by dsimp only [u0]; omega)
      have hφeq : φ ⟨i, hi⟩ = φ u0 := congrArg φ hi0
      rw [hφeq]
      apply hsupp u0
      dsimp only [cartierRes]
      exact fun h => hnot (hiff.mp h)
    · intro hmem
      refine ⟨fun _ => K.one, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro α hnot
          exfalso
          dsimp only [cartierRes] at hnot
          exact hnot (hiff.mpr hmem)
        · funext β; exact Fin.elim0 β
      · intro φ _
        refine ⟨φ u0, ?_⟩
        funext ⟨i, hi⟩
        have hi' : i < 1 := hi
        have hi0 : (⟨i, hi'⟩ : Fin 1) = u0 := Fin.ext (by dsimp only [u0]; omega)
        have hφeq : φ ⟨i, hi⟩ = φ u0 := congrArg φ hi0
        rw [hφeq, mul_one]
      · intro c hc
        have h0 := congrFun hc u0
        rw [mul_one] at h0
        exact h0
  · -- ExtVanishesAt for i ≥ 1
    intro i m hi
    cases i with
    | zero => omega
    | succ n =>
      intro φ _
      refine ⟨fun _ => K.zero, fun _ _ => rfl, ?_⟩
      funext β
      exact Fin.elim0 β

-- ============================================================================
-- Section 3: Part 2a & 2b — Cartier-Twist Invariance & Effective Reduction
-- ============================================================================

private lemma latSub_latSub_cancel {d : Nat} (a b m₀ : Lattice d) :
    latSub (latSub a m₀) (latSub b m₀) = latSub a b := by
  funext i; dsimp only [latSub]; omega

private lemma latAdd_latSub_eq {d : Nat} (a b m₀ : Lattice d) :
    latAdd a (latSub b m₀) = latSub (latAdd a b) m₀ := by
  funext i; dsimp only [latAdd, latSub]; omega

private lemma inDiv_twist_iff {d : Nat} {σ : ToricCone d} (D : WeilDiv σ) (m₀ x : Lattice d) :
    InDiv σ (divAdd D (fun j => dot m₀ (σ.ray j))) (latSub x m₀) ↔ InDiv σ D x := by
  constructor
  · intro h j
    have hj := h j
    dsimp only [divAdd] at hj
    rw [dot_sub] at hj
    omega
  · intro h j
    have hj := h j
    dsimp only [divAdd]
    rw [dot_sub]
    omega

private def twistRes {d : Nat} {σ : ToricCone d} {K : CommRingData} {F : WeilDiv σ}
    (res : GradedFreeRes σ K F) (m₀ : Lattice d) :
    GradedFreeRes σ K (divAdd F (fun j => dot m₀ (σ.ray j))) where
  rk := res.rk
  shift := fun n α => latSub (res.shift n α) m₀
  aug := res.aug
  diff := res.diff
  aug_valid := by
    intro α hnot
    exact res.aug_valid α (fun h => hnot ((inDiv_twist_iff F m₀ (res.shift 0 α)).mpr h))
  diff_valid := by
    intro n α β hnot
    rw [latSub_latSub_cancel] at hnot
    exact res.diff_valid n α β hnot
  aug_comp_diff := res.aug_comp_diff
  diff_comp_diff := res.diff_comp_diff

private theorem part2a_cartier_twist_invariance
    (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ)
    (res : GradedFreeRes σ K F) (m₀ : Lattice d)
    (hexact : IsExactFreeRes res) :
    let H : WeilDiv σ := fun j => dot m₀ (σ.ray j)
    ∃ res' : GradedFreeRes σ K (divAdd F H),
      IsExactFreeRes res' ∧
      (∀ i m, ExtVanishesAt res G i m ↔ ExtVanishesAt res' (divAdd G H) i m) ∧
      (∀ n m, ExtIsoRingAt res G n m ↔ ExtIsoRingAt res' (divAdd G H) n m) := by
  intro H
  let res' := twistRes res m₀
  have hFree : ∀ n m v, InFreeDeg res' n m v ↔ InFreeDeg res n (latAdd m m₀) v := by
    intro n m v
    have hlat : ∀ α, latSub m (latSub (res.shift n α) m₀) = latSub (latAdd m m₀) (res.shift n α) := by
      intro α; funext i; dsimp only [latSub, latAdd]; omega
    constructor
    · intro h α hnot
      apply h α
      dsimp only [res', twistRes]
      rw [hlat α]
      exact hnot
    · intro h α hnot
      apply h α
      dsimp only [res', twistRes] at hnot
      rw [hlat α] at hnot
      exact hnot
  have hHom : ∀ n m φ, InHomDeg res' (divAdd G H) n m φ ↔ InHomDeg res G n m φ := by
    intro n m φ
    constructor
    · intro h α hnot
      apply h α
      dsimp only [res', twistRes]
      rw [latAdd_latSub_eq, inDiv_twist_iff G m₀]
      exact hnot
    · intro h α hnot
      apply h α
      dsimp only [res', twistRes] at hnot
      rw [latAdd_latSub_eq, inDiv_twist_iff G m₀] at hnot
      exact hnot
  have hCoc : ∀ n m φ, IsCocycle res' (divAdd G H) n m φ ↔ IsCocycle res G n m φ := by
    intro n m φ
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hHom n m φ).mp h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hHom n m φ).mpr h1, h2⟩⟩
  have hCob : ∀ n m φ, IsCoboundary res' (divAdd G H) n m φ ↔ IsCoboundary res G n m φ := by
    intro n m φ
    constructor
    · rintro ⟨ψ, h1, h2⟩; exact ⟨ψ, (hHom n m ψ).mp h1, h2⟩
    · rintro ⟨ψ, h1, h2⟩; exact ⟨ψ, (hHom n m ψ).mpr h1, h2⟩
  refine ⟨res', ?_, ?_, ?_⟩
  · -- IsExactFreeRes res'
    refine ⟨?_, ?_, ?_⟩
    · intro m c hm
      have hm' : InDiv σ F (latAdd m m₀) := by
        have hsub : latSub (latAdd m m₀) m₀ = m := by funext i; dsimp only [latSub, latAdd]; omega
        rw [← hsub] at hm
        exact (inDiv_twist_iff F m₀ (latAdd m m₀)).mp hm
      rcases hexact.1 (latAdd m m₀) c hm' with ⟨v, hv, haug⟩
      exact ⟨v, (hFree 0 m v).mpr hv, haug⟩
    · intro m v hv haug
      rcases hexact.2.1 (latAdd m m₀) v ((hFree 0 m v).mp hv) haug with ⟨w, hw, hdiff⟩
      exact ⟨w, (hFree 1 m w).mpr hw, hdiff⟩
    · intro n m v hv hdiff
      rcases hexact.2.2 n (latAdd m m₀) v ((hFree (n + 1) m v).mp hv) hdiff with ⟨w, hw, hwdiff⟩
      exact ⟨w, (hFree (n + 2) m w).mpr hw, hwdiff⟩
  · -- ExtVanishesAt iff
    intro i m
    cases i with
    | zero =>
      constructor
      · intro h φ hφ; exact h φ ((hCoc 0 m φ).mp hφ)
      · intro h φ hφ; exact h φ ((hCoc 0 m φ).mpr hφ)
    | succ n =>
      constructor
      · intro h φ hφ; exact (hCob n m φ).mpr (h φ ((hCoc (n + 1) m φ).mp hφ))
      · intro h φ hφ; exact (hCob n m φ).mp (h φ ((hCoc (n + 1) m φ).mpr hφ))
  · -- ExtIsoRingAt iff
    intro n m
    constructor
    · rintro ⟨gen, hgen, hspan, hinj⟩
      exact ⟨gen, (hCoc (n + 1) m gen).mpr hgen,
        fun φ hφ => by
          rcases hspan φ ((hCoc (n + 1) m φ).mp hφ) with ⟨c, hc⟩
          exact ⟨c, (hCob n m _).mpr hc⟩,
        fun c hc => hinj c ((hCob n m _).mp hc)⟩
    · rintro ⟨gen, hgen, hspan, hinj⟩
      exact ⟨gen, (hCoc (n + 1) m gen).mp hgen,
        fun φ hφ => by
          rcases hspan φ ((hCoc (n + 1) m φ).mpr hφ) with ⟨c, hc⟩
          exact ⟨c, (hCob n m _).mp hc⟩,
        fun c hc => hinj c ((hCob n m _).mpr hc)⟩

private def maxNegBound : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
    let prev := maxNegBound k (fun i => f i.castSucc)
    let cur := - f ⟨k, Nat.lt_succ_self k⟩
    if prev ≥ cur then prev else cur

private lemma maxNegBound_nonneg (n : Nat) (f : Fin n → Int) :
    maxNegBound n f ≥ 0 := by
  induction n with
  | zero => dsimp only [maxNegBound]; omega
  | succ k ih =>
    dsimp only [maxNegBound]
    have hprev := ih (fun i => f i.castSucc)
    by_cases h : maxNegBound k (fun i => f i.castSucc) ≥ - f ⟨k, Nat.lt_succ_self k⟩
    · rw [if_pos h]; exact hprev
    · rw [if_neg h]; omega

private lemma maxNegBound_ge (n : Nat) (f : Fin n → Int) (j : Fin n) :
    maxNegBound n f ≥ - f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp only [maxNegBound]
    by_cases hlast : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [hj]
      by_cases h : maxNegBound k (fun i => f i.castSucc) ≥ - f ⟨k, Nat.lt_succ_self k⟩
      · rw [if_pos h]; exact h
      · rw [if_neg h]; omega
    · have hlt : j.val < k := by have := j.isLt; omega
      have hj : j = (⟨j.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hj]
      have hprev := ih (fun i => f i.castSucc) ⟨j.val, hlt⟩
      by_cases h : maxNegBound k (fun i => f i.castSucc) ≥ - f ⟨k, Nat.lt_succ_self k⟩
      · rw [if_pos h]; exact hprev
      · rw [if_neg h]; omega

private theorem part2b_effective_reduction
    (d : Nat) (σ : ToricCone d) (F G : WeilDiv σ) (hconv : IsStrictlyConvex σ) :
    ∃ H : WeilDiv σ, IsCartier H ∧ IsEffective (divAdd F H) ∧ IsEffective (divAdd G H) := by
  rcases hconv with ⟨u, hu⟩
  let cf := maxNegBound σ.r F
  let cg := maxNegBound σ.r G
  let c : Int := if cf ≥ cg then cf else cg
  have hc0 : c ≥ 0 := by
    have h1 := maxNegBound_nonneg σ.r F
    have h2 := maxNegBound_nonneg σ.r G
    dsimp only [c, cf, cg]
    by_cases h : maxNegBound σ.r F ≥ maxNegBound σ.r G
    · rw [if_pos h]; exact h1
    · rw [if_neg h]; exact h2
  have hcf : c ≥ cf := by
    dsimp only [c]
    by_cases h : cf ≥ cg
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have hcg : c ≥ cg := by
    dsimp only [c]
    by_cases h : cf ≥ cg
    · rw [if_pos h]; exact h
    · rw [if_neg h]; omega
  let m₀ := latScale c u
  let H : WeilDiv σ := fun j => dot m₀ (σ.ray j)
  refine ⟨H, ⟨m₀, fun _ => rfl⟩, ?_, ?_⟩
  · intro j
    dsimp only [divAdd, H, m₀]
    rw [dot_scale]
    have huj : dot u (σ.ray j) ≥ 1 := hu j
    have hmul : c * dot u (σ.ray j) ≥ c := by
      have hdiff : c * (dot u (σ.ray j) - 1) ≥ 0 := Int.mul_nonneg hc0 (by omega)
      rw [Int.mul_sub, Int.mul_one] at hdiff
      omega
    have hFj := maxNegBound_ge σ.r F j
    omega
  · intro j
    dsimp only [divAdd, H, m₀]
    rw [dot_scale]
    have huj : dot u (σ.ray j) ≥ 1 := hu j
    have hmul : c * dot u (σ.ray j) ≥ c := by
      have hdiff : c * (dot u (σ.ray j) - 1) ≥ 0 := Int.mul_nonneg hc0 (by omega)
      rw [Int.mul_sub, Int.mul_one] at hdiff
      omega
    have hGj := maxNegBound_ge σ.r G j
    omega

-- ============================================================================
-- Section 4: Part 3a — 3D Conifold Convexity & Non-Cartierness
-- ============================================================================

private lemma conifold_inS_iff (m : Lattice 3) :
    InS conifoldCone m ↔
    m i0 ≥ 0 ∧ m i1 ≥ 0 ∧ m i0 + m i2 ≥ 0 ∧ m i1 + m i2 ≥ 0 := by
  constructor
  · intro h
    have h0 := h r0
    have h1 := h r1
    have h2 := h r2
    have h3 := h r3
    dsimp only [conifoldCone, r0, r1, r2, r3] at h0 h1 h2 h3
    rw [dot_lat3] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ ⟨j, hj⟩
    dsimp only [conifoldCone]
    match j, hj with
    | 0, _ => rw [dot_lat3]; omega
    | 1, _ => rw [dot_lat3]; omega
    | 2, _ => rw [dot_lat3]; omega
    | 3, _ => rw [dot_lat3]; omega

private lemma conifold_inDiv_zero_iff (m : Lattice 3) :
    InDiv conifoldCone (fun _ => 0) m ↔
    m i0 ≥ 0 ∧ m i1 ≥ 0 ∧ m i0 + m i2 ≥ 0 ∧ m i1 + m i2 ≥ 0 := by
  constructor
  · intro h
    have h0 := h r0
    have h1 := h r1
    have h2 := h r2
    have h3 := h r3
    dsimp only [conifoldCone, r0, r1, r2, r3] at h0 h1 h2 h3
    rw [dot_lat3] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ ⟨j, hj⟩
    dsimp only [conifoldCone]
    match j, hj with
    | 0, _ => rw [dot_lat3]; omega
    | 1, _ => rw [dot_lat3]; omega
    | 2, _ => rw [dot_lat3]; omega
    | 3, _ => rw [dot_lat3]; omega

private lemma conifold_inDiv_negD1_iff (m : Lattice 3) :
    InDiv conifoldCone (divNeg conifoldD1) m ↔
    m i0 ≥ 1 ∧ m i1 ≥ 0 ∧ m i0 + m i2 ≥ 0 ∧ m i1 + m i2 ≥ 0 := by
  constructor
  · intro h
    have h0 : dot m (lat3 1 0 0) ≥ -(-1) := h r0
    have h1 : dot m (lat3 0 1 0) ≥ -(-0) := h r1
    have h2 : dot m (lat3 1 0 1) ≥ -(-0) := h r2
    have h3 : dot m (lat3 0 1 1) ≥ -(-0) := h r3
    rw [dot_lat3] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ ⟨j, hj⟩
    match j, hj with
    | 0, _ => change dot m (lat3 1 0 0) ≥ -(-1); rw [dot_lat3]; omega
    | 1, _ => change dot m (lat3 0 1 0) ≥ -(-0); rw [dot_lat3]; omega
    | 2, _ => change dot m (lat3 1 0 1) ≥ -(-0); rw [dot_lat3]; omega
    | 3, _ => change dot m (lat3 0 1 1) ≥ -(-0); rw [dot_lat3]; omega

private lemma conifold_inDiv_posD1_iff (m : Lattice 3) :
    InDiv conifoldCone conifoldD1 m ↔
    m i0 ≥ -1 ∧ m i1 ≥ 0 ∧ m i0 + m i2 ≥ 0 ∧ m i1 + m i2 ≥ 0 := by
  constructor
  · intro h
    have h0 : dot m (lat3 1 0 0) ≥ -1 := h r0
    have h1 : dot m (lat3 0 1 0) ≥ -0 := h r1
    have h2 : dot m (lat3 1 0 1) ≥ -0 := h r2
    have h3 : dot m (lat3 0 1 1) ≥ -0 := h r3
    rw [dot_lat3] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ ⟨j, hj⟩
    match j, hj with
    | 0, _ => change dot m (lat3 1 0 0) ≥ -1; rw [dot_lat3]; omega
    | 1, _ => change dot m (lat3 0 1 0) ≥ -0; rw [dot_lat3]; omega
    | 2, _ => change dot m (lat3 1 0 1) ≥ -0; rw [dot_lat3]; omega
    | 3, _ => change dot m (lat3 0 1 1) ≥ -0; rw [dot_lat3]; omega


private instance (m : Lattice 3) : Decidable (InS conifoldCone m) :=
  decidable_of_iff _ (conifold_inS_iff m).symm

private instance (m : Lattice 3) : Decidable (InDiv conifoldCone (fun _ => 0) m) :=
  decidable_of_iff _ (conifold_inDiv_zero_iff m).symm

private instance (m : Lattice 3) : Decidable (InDiv conifoldCone (divNeg conifoldD1) m) :=
  decidable_of_iff _ (conifold_inDiv_negD1_iff m).symm

private instance (m : Lattice 3) : Decidable (InDiv conifoldCone conifoldD1 m) :=
  decidable_of_iff _ (conifold_inDiv_posD1_iff m).symm

private theorem part3a_conifold_non_cartier :
    IsStrictlyConvex conifoldCone ∧ ¬ IsCartier conifoldD1 ∧ ¬ IsCartier (divNeg conifoldD1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨lat3 1 1 0, fun ⟨j, hj⟩ => ?_⟩
    dsimp only [conifoldCone]
    match j, hj with
    | 0, _ => rw [dot_lat3]; dsimp only [lat3, i0, i1, i2]; omega
    | 1, _ => rw [dot_lat3]; dsimp only [lat3, i0, i1, i2]; omega
    | 2, _ => rw [dot_lat3]; dsimp only [lat3, i0, i1, i2]; omega
    | 3, _ => rw [dot_lat3]; dsimp only [lat3, i0, i1, i2]; omega
  · rintro ⟨m₀, hm₀⟩
    have h0 : dot m₀ (lat3 1 0 0) = 1 := hm₀ r0
    have h1 : dot m₀ (lat3 0 1 0) = 0 := hm₀ r1
    have h2 : dot m₀ (lat3 1 0 1) = 0 := hm₀ r2
    have h3 : dot m₀ (lat3 0 1 1) = 0 := hm₀ r3
    rw [dot_lat3] at h0 h1 h2 h3
    omega
  · rintro ⟨m₀, hm₀⟩
    have h0 : dot m₀ (lat3 1 0 0) = -1 := hm₀ r0
    have h1 : dot m₀ (lat3 0 1 0) = 0 := hm₀ r1
    have h2 : dot m₀ (lat3 1 0 1) = 0 := hm₀ r2
    have h3 : dot m₀ (lat3 0 1 1) = 0 := hm₀ r3
    rw [dot_lat3] at h0 h1 h2 h3
    omega

-- ============================================================================
-- Section 5: Part 3b — 2-Periodic Free Resolution of R(-D_1) on the 3D Conifold
-- ============================================================================

private def conifoldShift (n : Nat) (α : Fin 2) : Lattice 3 :=
  let k : Int := (n / 2 : Nat)
  if n % 2 = 0 then
    match α with
    | ⟨0, _⟩ => lat3 (k + 1) k 0
    | ⟨1, _⟩ => lat3 (k + 1) (k + 1) (-1)
  else
    match α with
    | ⟨0, _⟩ => lat3 (k + 2) (k + 1) (-1)
    | ⟨1, _⟩ => lat3 (k + 1) (k + 1) 0

private def conifoldDiff (K : CommRingData) (n : Nat) (α β : Fin 2) : K.E :=
  if n % 2 = 0 then
    match α, β with
    | ⟨0, _⟩, ⟨0, _⟩ => K.neg K.one
    | ⟨0, _⟩, ⟨1, _⟩ => K.one
    | ⟨1, _⟩, ⟨0, _⟩ => K.one
    | ⟨1, _⟩, ⟨1, _⟩ => K.neg K.one
  else
    K.neg K.one

private lemma conifoldShift_even_val (n : Nat) (hp : n % 2 = 0) :
    conifoldShift n f0 = lat3 ((n / 2 : Nat) + 1) (n / 2 : Nat) 0 ∧
    conifoldShift n f1 = lat3 ((n / 2 : Nat) + 1) ((n / 2 : Nat) + 1) (-1) := by
  constructor <;> (dsimp only [conifoldShift, f0, f1]; rw [if_pos hp])

private lemma conifoldShift_odd_val (n : Nat) (hp : n % 2 ≠ 0) :
    conifoldShift n f0 = lat3 ((n / 2 : Nat) + 2) ((n / 2 : Nat) + 1) (-1) ∧
    conifoldShift n f1 = lat3 ((n / 2 : Nat) + 1) ((n / 2 : Nat) + 1) 0 := by
  constructor <;> (dsimp only [conifoldShift, f0, f1]; rw [if_neg hp])

private lemma conifoldDiff_even_val (K : CommRingData) (n : Nat) (hp : n % 2 = 0) :
    conifoldDiff K n f0 f0 = K.neg K.one ∧
    conifoldDiff K n f0 f1 = K.one ∧
    conifoldDiff K n f1 f0 = K.one ∧
    conifoldDiff K n f1 f1 = K.neg K.one := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [conifoldDiff, f0, f1]; rw [if_pos hp])

private lemma conifoldDiff_odd_val (K : CommRingData) (n : Nat) (hp : n % 2 ≠ 0) (α β : Fin 2) :
    conifoldDiff K n α β = K.neg K.one := by
  dsimp only [conifoldDiff]; rw [if_neg hp]

private def conifoldRes (K : CommRingData) :
    GradedFreeRes conifoldCone K (divNeg conifoldD1) where
  rk := fun _ => 2
  shift := conifoldShift
  aug := fun _ => K.one
  diff := conifoldDiff K
  aug_valid := by
    intro ⟨α, hα⟩ hnot
    exfalso
    apply hnot
    rw [conifold_inDiv_negD1_iff]
    dsimp only [conifoldShift, i0, i1, i2]
    rw [if_pos (by omega)]
    match α, hα with
    | 0, _ => dsimp only [lat3]; omega
    | 1, _ => dsimp only [lat3]; omega
  diff_valid := by
    intro n ⟨α, hα⟩ ⟨β, hβ⟩ hnot
    exfalso
    apply hnot
    rw [conifold_inS_iff]
    dsimp only [latSub, conifoldShift, i0, i1, i2]
    by_cases hp : n % 2 = 0
    · have hp1 : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [if_pos hp, if_neg hp1, hdiv]
      match α, hα, β, hβ with
      | 0, _, 0, _ => dsimp only [lat3]; omega
      | 0, _, 1, _ => dsimp only [lat3]; omega
      | 1, _, 0, _ => dsimp only [lat3]; omega
      | 1, _, 1, _ => dsimp only [lat3]; omega
    · have hp1 : (n + 1) % 2 = 0 := by omega
      have hdiv : ((n + 1) / 2 : Int) = ((n / 2 : Nat) : Int) + 1 := by omega
      rw [if_neg hp, if_pos hp1]
      match α, hα, β, hβ with
      | 0, _, 0, _ => dsimp only [lat3]; omega
      | 0, _, 1, _ => dsimp only [lat3]; omega
      | 1, _, 0, _ => dsimp only [lat3]; omega
      | 1, _, 1, _ => dsimp only [lat3]; omega
  aug_comp_diff := by
    intro ⟨β, hβ⟩
    rw [sumFin_two]
    have h0 := conifoldDiff_even_val K 0 (by omega)
    match β, hβ with
    | 0, _ => rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, h0.1, h0.2.2.1, K.one_mul, K.one_mul, K.add_left_neg]
    | 1, _ => rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, h0.2.1, h0.2.2.2, K.one_mul, K.one_mul, add_right_neg]
  diff_comp_diff := by
    intro n ⟨α, hα⟩ ⟨γ, hγ⟩
    rw [sumFin_two]
    by_cases hp : n % 2 = 0
    · have hp1 : (n + 1) % 2 ≠ 0 := by omega
      have he := conifoldDiff_even_val K n hp
      have ho0 := conifoldDiff_odd_val K (n + 1) hp1 f0 ⟨γ, hγ⟩
      have ho1 := conifoldDiff_odd_val K (n + 1) hp1 f1 ⟨γ, hγ⟩
      rw [ho0, ho1]
      match α, hα with
      | 0, _ =>
        rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, he.1, he.2.1, neg_one_mul_neg_one, K.one_mul, add_right_neg]
      | 1, _ =>
        rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, he.2.2.1, he.2.2.2, K.one_mul, neg_one_mul_neg_one, K.add_left_neg]
    · have hp1 : (n + 1) % 2 = 0 := by omega
      have he := conifoldDiff_even_val K (n + 1) hp1
      have ho0 := conifoldDiff_odd_val K n hp ⟨α, hα⟩ f0
      have ho1 := conifoldDiff_odd_val K n hp ⟨α, hα⟩ f1
      rw [ho0, ho1]
      match γ, hγ with
      | 0, _ =>
        rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, he.1, he.2.2.1, neg_one_mul_neg_one, mul_one, add_right_neg]
      | 1, _ =>
        rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, he.2.1, he.2.2.2, mul_one, neg_one_mul_neg_one, K.add_left_neg]

private lemma conifoldShift_even (k : Nat) :
    conifoldShift (2 * k) f0 = lat3 ((k : Int) + 1) (k : Int) 0 ∧
    conifoldShift (2 * k) f1 = lat3 ((k : Int) + 1) ((k : Int) + 1) (-1) := by
  have h := conifoldShift_even_val (2 * k) (by omega)
  have hd : (2 * k) / 2 = k := by omega
  rw [hd] at h
  exact h

private lemma conifoldShift_odd (k : Nat) :
    conifoldShift (2 * k + 1) f0 = lat3 ((k : Int) + 2) ((k : Int) + 1) (-1) ∧
    conifoldShift (2 * k + 1) f1 = lat3 ((k : Int) + 1) ((k : Int) + 1) 0 := by
  have h := conifoldShift_odd_val (2 * k + 1) (by omega)
  have hd : (2 * k + 1) / 2 = k := by omega
  rw [hd] at h
  exact h

private lemma diffApply_even (K : CommRingData) (k : Nat) (w : Fin 2 → K.E) :
    diffApply (conifoldRes K) (2 * k) w f0 = K.add (K.neg (w f0)) (w f1) ∧
    diffApply (conifoldRes K) (2 * k) w f1 = K.add (w f0) (K.neg (w f1)) := by
  have he := conifoldDiff_even_val K (2 * k) (by omega)
  constructor
  · dsimp only [diffApply, conifoldRes]; rw [sumFin_two, he.1, he.2.1, neg_one_mul, K.one_mul]
  · dsimp only [diffApply, conifoldRes]; rw [sumFin_two, he.2.2.1, he.2.2.2, K.one_mul, neg_one_mul]

private lemma diffApply_odd (K : CommRingData) (k : Nat) (w : Fin 2 → K.E) :
    diffApply (conifoldRes K) (2 * k + 1) w f0 = K.add (K.neg (w f0)) (K.neg (w f1)) ∧
    diffApply (conifoldRes K) (2 * k + 1) w f1 = K.add (K.neg (w f0)) (K.neg (w f1)) := by
  have hp : (2 * k + 1) % 2 ≠ 0 := by omega
  constructor
  · dsimp only [diffApply, conifoldRes]
    rw [sumFin_two, conifoldDiff_odd_val K _ hp f0 f0, conifoldDiff_odd_val K _ hp f0 f1,
        neg_one_mul, neg_one_mul]
  · dsimp only [diffApply, conifoldRes]
    rw [sumFin_two, conifoldDiff_odd_val K _ hp f1 f0, conifoldDiff_odd_val K _ hp f1 f1,
        neg_one_mul, neg_one_mul]

private lemma codiffApply_even (K : CommRingData) (k : Nat) (φ : Fin 2 → K.E) :
    codiffApply (conifoldRes K) (2 * k) φ f0 = K.add (K.neg (φ f0)) (φ f1) ∧
    codiffApply (conifoldRes K) (2 * k) φ f1 = K.add (φ f0) (K.neg (φ f1)) := by
  have he := conifoldDiff_even_val K (2 * k) (by omega)
  constructor
  · dsimp only [codiffApply, conifoldRes]; rw [sumFin_two, he.1, he.2.2.1, neg_one_mul, K.one_mul]
  · dsimp only [codiffApply, conifoldRes]; rw [sumFin_two, he.2.1, he.2.2.2, K.one_mul, neg_one_mul]

private lemma codiffApply_odd (K : CommRingData) (k : Nat) (φ : Fin 2 → K.E) :
    codiffApply (conifoldRes K) (2 * k + 1) φ f0 = K.add (K.neg (φ f0)) (K.neg (φ f1)) ∧
    codiffApply (conifoldRes K) (2 * k + 1) φ f1 = K.add (K.neg (φ f0)) (K.neg (φ f1)) := by
  have hp : (2 * k + 1) % 2 ≠ 0 := by omega
  constructor
  · dsimp only [codiffApply, conifoldRes]
    rw [sumFin_two, conifoldDiff_odd_val K _ hp f0 f0, conifoldDiff_odd_val K _ hp f1 f0,
        neg_one_mul, neg_one_mul]
  · dsimp only [codiffApply, conifoldRes]
    rw [sumFin_two, conifoldDiff_odd_val K _ hp f0 f1, conifoldDiff_odd_val K _ hp f1 f1,
        neg_one_mul, neg_one_mul]

private def pair2 {α : Type} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y


private lemma pair2_f0 {α : Type} (x y : α) : pair2 x y f0 = x := rfl
private lemma pair2_f1 {α : Type} (x y : α) : pair2 x y f1 = y := rfl

private lemma conifoldRes_exact_at_even (K : CommRingData) (k : Nat) (m : Lattice 3)
    (v : Fin 2 → K.E) (hv : InFreeDeg (conifoldRes K) (2 * k) m v)
    (hsum : K.add (v f0) (v f1) = K.zero) :
    ∃ w, InFreeDeg (conifoldRes K) (2 * k + 1) m w ∧ diffApply (conifoldRes K) (2 * k) w = v := by
  have hv1 : v f1 = K.neg (v f0) := neg_eq_of_add_eq_zero K hsum
  have hsh0 := (conifoldShift_even k).1
  have hsh1 := (conifoldShift_even k).2
  have hsh10 := (conifoldShift_odd k).1
  have hsh11 := (conifoldShift_odd k).2
  by_cases hboth :
      InS conifoldCone (latSub m (conifoldShift (2 * k) f0)) ∧
      InS conifoldCone (latSub m (conifoldShift (2 * k) f1))
  · rcases hboth with ⟨hs0, hs1⟩
    rw [hsh0, conifold_inS_iff] at hs0
    rw [hsh1, conifold_inS_iff] at hs1
    dsimp only [latSub, lat3, i0, i1, i2] at hs0 hs1
    by_cases hbc : m i1 + m i2 ≥ (k : Int) + 1
    · refine ⟨pair2 K.zero (v f0), ?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        match α, hα with
        | 0, _ => rfl
        | 1, _ =>
          exfalso; apply hnot
          dsimp only [conifoldRes]
          rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh11, conifold_inS_iff]
          dsimp only [latSub, lat3, i0, i1, i2] at hbc ⊢; omega
      · apply fin2_ext
        · rw [(diffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add]
        · rw [(diffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [K.zero_add, hv1]
    · refine ⟨pair2 (K.neg (v f0)) K.zero, ?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        match α, hα with
        | 0, _ =>
          exfalso; apply hnot
          dsimp only [conifoldRes]
          rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh10, conifold_inS_iff]
          dsimp only [latSub, lat3, i0, i1, i2] at hbc ⊢; omega
        | 1, _ => rfl
      · apply fin2_ext
        · rw [(diffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, add_zero]
        · rw [(diffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, add_zero, hv1]
  · have hv0 : v f0 = K.zero := by
      by_cases h0 : InS conifoldCone (latSub m (conifoldShift (2 * k) f0))
      · have h1 : ¬ InS conifoldCone (latSub m (conifoldShift (2 * k) f1)) :=
          fun h1 => hboth ⟨h0, h1⟩
        have hv1z : v f1 = K.zero := hv f1 h1
        rw [hv1z, add_zero] at hsum
        exact hsum
      · exact hv f0 h0
    have hv1z : v f1 = K.zero := by rw [hv1, hv0, neg_zero]
    refine ⟨pair2 K.zero K.zero, fun ⟨α, hα⟩ _ => by match α, hα with | 0, _ => rfl | 1, _ => rfl, ?_⟩
    apply fin2_ext
    · rw [(diffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add, hv0]
    · rw [(diffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add, hv1z]

private lemma conifoldRes_exact (K : CommRingData) :
    IsExactFreeRes (conifoldRes K) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Surjective augmentation
    intro m c hm
    rw [conifold_inDiv_negD1_iff] at hm
    have hsh0 := (conifoldShift_even 0).1
    have hsh1 := (conifoldShift_even 0).2
    by_cases hac : m i0 + m i2 ≥ 1
    · refine ⟨pair2 c K.zero, ?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        match α, hα with
        | 0, _ =>
          exfalso; apply hnot
          change InS conifoldCone (latSub m (conifoldShift (2 * 0) f0))
          rw [hsh0, conifold_inS_iff]
          dsimp only [latSub, lat3, i0, i1, i2] at hm hac ⊢; omega
        | 1, _ => rfl
      · dsimp only [augApply, conifoldRes]
        rw [sumFin_two]; simp only [pair2_f0, pair2_f1]; rw [K.one_mul, mul_zero, add_zero]
    · refine ⟨pair2 K.zero c, ?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        match α, hα with
        | 0, _ => rfl
        | 1, _ =>
          exfalso; apply hnot
          change InS conifoldCone (latSub m (conifoldShift (2 * 0) f1))
          rw [hsh1, conifold_inS_iff]
          dsimp only [latSub, lat3, i0, i1, i2] at hm hac ⊢; omega
      · dsimp only [augApply, conifoldRes]
        rw [sumFin_two]; simp only [pair2_f0, pair2_f1]; rw [mul_zero, K.one_mul, K.zero_add]
  · -- Exact at degree 0
    intro m v hv haug
    dsimp only [augApply, conifoldRes] at haug
    rw [sumFin_two, K.one_mul, K.one_mul] at haug
    exact conifoldRes_exact_at_even K 0 m v hv haug
  · -- Exact at degree n + 1
    intro n m v hv hdiff
    by_cases hp : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have hd0 := congrFun hdiff f0
      rw [(diffApply_even K k v).1] at hd0
      have hv_eq : v f1 = v f0 := by
        have h := neg_eq_of_add_eq_zero K hd0
        rw [neg_neg] at h
        exact h
      have hsh10 := (conifoldShift_odd k).1
      have hsh11 := (conifoldShift_odd k).2
      have hsh20 := (conifoldShift_even (k + 1)).1
      have hsh21 := (conifoldShift_even (k + 1)).2
      by_cases hboth :
          InS conifoldCone (latSub m (conifoldShift (2 * k + 1) f0)) ∧
          InS conifoldCone (latSub m (conifoldShift (2 * k + 1) f1))
      · rcases hboth with ⟨hs0, hs1⟩
        rw [hsh10, conifold_inS_iff] at hs0
        rw [hsh11, conifold_inS_iff] at hs1
        dsimp only [latSub, lat3, i0, i1, i2] at hs0 hs1
        by_cases hac : m i0 + m i2 ≥ (k : Int) + 2
        · refine ⟨pair2 (K.neg (v f0)) K.zero, ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show 2 * k + 2 = 2 * (k + 1) from by omega, show (⟨0, _⟩ : Fin 2) = f0 from rfl,
                  hsh20, conifold_inS_iff]
              dsimp only [latSub, lat3, i0, i1, i2] at hac ⊢; omega
            | 1, _ => rfl
          · apply fin2_ext
            · rw [(diffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero]
            · rw [(diffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero, hv_eq]
        · refine ⟨pair2 K.zero (K.neg (v f0)), ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ => rfl
            | 1, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show 2 * k + 2 = 2 * (k + 1) from by omega, show (⟨1, _⟩ : Fin 2) = f1 from rfl,
                  hsh21, conifold_inS_iff]
              dsimp only [latSub, lat3, i0, i1, i2] at hac ⊢; omega
          · apply fin2_ext
            · rw [(diffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add]
            · rw [(diffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add, hv_eq]
      · have hv0 : v f0 = K.zero := by
          by_cases h0 : InS conifoldCone (latSub m (conifoldShift (2 * k + 1) f0))
          · have h1 : ¬ InS conifoldCone (latSub m (conifoldShift (2 * k + 1) f1)) :=
              fun h1 => hboth ⟨h0, h1⟩
            rw [← hv_eq]
            exact hv f1 h1
          · exact hv f0 h0
        have hv1 : v f1 = K.zero := by rw [hv_eq, hv0]
        refine ⟨pair2 K.zero K.zero, fun ⟨α, hα⟩ _ => by match α, hα with | 0, _ => rfl | 1, _ => rfl, ?_⟩
        apply fin2_ext
        · rw [(diffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add, hv0]
        · rw [(diffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add, hv1]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have hd0 := congrFun hdiff f0
      rw [(diffApply_odd K k v).1] at hd0
      have hsum : K.add (v f0) (v f1) = K.zero := by
        have h := neg_eq_of_add_eq_zero K hd0
        rw [neg_neg] at h
        rw [← h, K.add_left_neg]
      have heq1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have heq2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      rw [heq1] at hv ⊢
      rw [heq2]
      exact conifoldRes_exact_at_even K (k + 1) m v hv hsum

-- ============================================================================
-- Section 6: Part 3b — All-Degree Ext^i Computations on the 3D Conifold
-- ============================================================================

private lemma cocycle_even_eq (K : CommRingData) (G : WeilDiv conifoldCone) (k : Nat)
    (m : Lattice 3) (φ : Fin 2 → K.E)
    (hφ : IsCocycle (conifoldRes K) G (2 * k) m φ) :
    φ f1 = φ f0 := by
  have h0 := congrFun hφ.2 f0
  rw [(codiffApply_even K k φ).1] at h0
  have h := neg_eq_of_add_eq_zero K h0
  rw [neg_neg] at h
  exact h

private lemma cocycle_odd_neg (K : CommRingData) (G : WeilDiv conifoldCone) (k : Nat)
    (m : Lattice 3) (φ : Fin 2 → K.E)
    (hφ : IsCocycle (conifoldRes K) G (2 * k + 1) m φ) :
    φ f1 = K.neg (φ f0) := by
  have h0 := congrFun hφ.2 f0
  rw [(codiffApply_odd K k φ).1] at h0
  have h := neg_eq_of_add_eq_zero K h0
  rw [neg_neg] at h
  have h2 : K.add (φ f0) (φ f1) = K.zero := by
    rw [← h, K.add_left_neg]
  exact neg_eq_of_add_eq_zero K h2

private lemma zero_is_coboundary (K : CommRingData) (G : WeilDiv conifoldCone)
    (n : Nat) (m : Lattice 3) :
    IsCoboundary (conifoldRes K) G n m (fun _ => K.zero) := by
  refine ⟨fun _ => K.zero, fun _ _ => rfl, ?_⟩
  funext β
  dsimp only [codiffApply, conifoldRes]
  rw [sumFin_two, mul_zero, mul_zero, K.zero_add]

private lemma conifold_ext0_G0 (K : CommRingData) (m : Lattice 3) :
    Ext0IsoDivAt (conifoldRes K) (fun _ => 0) m conifoldD1 := by
  have hsh0 := (conifoldShift_even 0).1
  have hsh1 := (conifoldShift_even 0).2
  constructor
  · intro hnot φ hφ
    have heq := cocycle_even_eq K (fun _ => 0) 0 m φ hφ
    have h0z : φ f0 = K.zero := by
      by_cases h0 : InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift 0 f0))
      · have h1 : ¬ InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift 0 f1)) := by
          intro h1
          apply hnot
          rw [conifold_inDiv_posD1_iff]
          rw [show (0 : Nat) = 2 * 0 from rfl, hsh0, conifold_inDiv_zero_iff] at h0
          rw [show (0 : Nat) = 2 * 0 from rfl, hsh1, conifold_inDiv_zero_iff] at h1
          dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1 ⊢
          omega
        rw [← heq]
        exact hφ.1 f1 h1
      · exact hφ.1 f0 h0
    apply fin2_ext
    · exact h0z
    · rw [heq, h0z]
  · intro hmem
    rw [conifold_inDiv_posD1_iff] at hmem
    refine ⟨pair2 K.one K.one, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        exfalso; apply hnot
        dsimp only [conifoldRes]
        match α, hα with
        | 0, _ =>
          change InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * 0) f0))
          rw [hsh0, conifold_inDiv_zero_iff]
          dsimp only [latAdd, lat3, i0, i1, i2] at hmem ⊢; omega
        | 1, _ =>
          change InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * 0) f1))
          rw [hsh1, conifold_inDiv_zero_iff]
          dsimp only [latAdd, lat3, i0, i1, i2] at hmem ⊢; omega
      · apply fin2_ext
        · rw [show (0 : Nat) = 2 * 0 from rfl, (codiffApply_even K 0 _).1]
          simp only [pair2_f0, pair2_f1]; exact K.add_left_neg K.one
        · rw [show (0 : Nat) = 2 * 0 from rfl, (codiffApply_even K 0 _).2]
          simp only [pair2_f0, pair2_f1]; exact add_right_neg K K.one
    · intro φ hφ
      have heq := cocycle_even_eq K (fun _ => 0) 0 m φ hφ
      refine ⟨φ f0, ?_⟩
      apply fin2_ext
      · rw [pair2_f0, mul_one]
      · rw [pair2_f1, mul_one, heq]
    · intro c hc
      have h0 := congrFun hc f0
      rw [pair2_f0] at h0
      rw [mul_one] at h0
      exact h0

private lemma conifold_ext_pos_G0 (K : CommRingData) (m : Lattice 3) (i : Nat) (hi : i ≥ 1) :
    ExtVanishesAt (conifoldRes K) (fun _ => 0) i m := by
  cases i with
  | zero => omega
  | succ n =>
    by_cases hp : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      intro φ hφ
      have hneg := cocycle_odd_neg K (fun _ => 0) k m φ hφ
      have hsh00 := (conifoldShift_even k).1
      have hsh01 := (conifoldShift_even k).2
      have hsh10 := (conifoldShift_odd k).1
      have hsh11 := (conifoldShift_odd k).2
      by_cases hboth :
          InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * k + 1) f0)) ∧
          InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * k + 1) f1))
      · rcases hboth with ⟨h0, h1⟩
        rw [hsh10, conifold_inDiv_zero_iff] at h0
        rw [hsh11, conifold_inDiv_zero_iff] at h1
        dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
        by_cases hb : m i1 + (k : Int) ≥ 0
        · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh00, conifold_inDiv_zero_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at hb ⊢; omega
            | 1, _ => rfl
          · apply fin2_ext
            · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, add_zero]
            · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, add_zero, hneg]
        · refine ⟨pair2 K.zero (φ f0), ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ => rfl
            | 1, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh01, conifold_inDiv_zero_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at hb ⊢; omega
          · apply fin2_ext
            · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add]
            · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [K.zero_add, hneg]
      · have h0z : φ f0 = K.zero := by
          by_cases h0 : InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * k + 1) f0))
          · have h1 : ¬ InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * k + 1) f1)) :=
              fun h1 => hboth ⟨h0, h1⟩
            have h1z := hφ.1 f1 h1
            rw [hneg] at h1z
            have := congrArg K.neg h1z
            rw [neg_neg, neg_zero] at this
            exact this
          · exact hφ.1 f0 h0
        have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [hneg, h0z, neg_zero])
        rw [hφz]
        exact zero_is_coboundary K (fun _ => 0) (2 * k) m
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      intro φ hφ
      have heq : φ f1 = φ f0 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] at hφ
        exact cocycle_even_eq K (fun _ => 0) (k + 1) m φ hφ
      have hsh10 := (conifoldShift_odd k).1
      have hsh11 := (conifoldShift_odd k).2
      have hsh20 := (conifoldShift_even (k + 1)).1
      have hsh21 := (conifoldShift_even (k + 1)).2
      by_cases hboth :
          InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * (k + 1)) f0)) ∧
          InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * (k + 1)) f1))
      · rcases hboth with ⟨h0, h1⟩
        rw [hsh20, conifold_inDiv_zero_iff] at h0
        rw [hsh21, conifold_inDiv_zero_iff] at h1
        dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
        by_cases ha : m i0 + (k : Int) + 1 ≥ 0
        · refine ⟨pair2 K.zero (K.neg (φ f0)), ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ => rfl
            | 1, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh11, conifold_inDiv_zero_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at ha ⊢; omega
          · apply fin2_ext
            · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add]
            · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add, heq]
        · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh10, conifold_inDiv_zero_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at ha ⊢; omega
            | 1, _ => rfl
          · apply fin2_ext
            · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero]
            · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero, heq]
      · have h0z : φ f0 = K.zero := by
          by_cases h0 : InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * (k + 1)) f0))
          · have h1 : ¬ InDiv conifoldCone (fun _ => 0) (latAdd m (conifoldShift (2 * (k + 1)) f1)) :=
              fun h1 => hboth ⟨h0, h1⟩
            rw [← heq]
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] at hφ
            exact hφ.1 f1 h1
          · rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] at hφ
            exact hφ.1 f0 h0
        have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [heq, h0z])
        rw [hφz]
        exact zero_is_coboundary K (fun _ => 0) (2 * k + 1) m

private lemma conifold_ext0_negD1 (K : CommRingData) (m : Lattice 3) :
    Ext0IsoDivAt (conifoldRes K) (divNeg conifoldD1) m (fun _ => 0) := by
  have hsh0 := (conifoldShift_even 0).1
  have hsh1 := (conifoldShift_even 0).2
  constructor
  · intro hnot φ hφ
    have heq := cocycle_even_eq K (divNeg conifoldD1) 0 m φ hφ
    have h0z : φ f0 = K.zero := by
      by_cases h0 : InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift 0 f0))
      · have h1 : ¬ InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift 0 f1)) := by
          intro h1
          apply hnot
          rw [conifold_inDiv_zero_iff]
          rw [show (0 : Nat) = 2 * 0 from rfl, hsh0, conifold_inDiv_negD1_iff] at h0
          rw [show (0 : Nat) = 2 * 0 from rfl, hsh1, conifold_inDiv_negD1_iff] at h1
          dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1 ⊢
          omega
        rw [← heq]
        exact hφ.1 f1 h1
      · exact hφ.1 f0 h0
    apply fin2_ext
    · exact h0z
    · rw [heq, h0z]
  · intro hmem
    rw [conifold_inDiv_zero_iff] at hmem
    refine ⟨pair2 K.one K.one, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        exfalso; apply hnot
        dsimp only [conifoldRes]
        match α, hα with
        | 0, _ =>
          change InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * 0) f0))
          rw [hsh0, conifold_inDiv_negD1_iff]
          dsimp only [latAdd, lat3, i0, i1, i2] at hmem ⊢; omega
        | 1, _ =>
          change InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * 0) f1))
          rw [hsh1, conifold_inDiv_negD1_iff]
          dsimp only [latAdd, lat3, i0, i1, i2] at hmem ⊢; omega
      · apply fin2_ext
        · rw [show (0 : Nat) = 2 * 0 from rfl, (codiffApply_even K 0 _).1]
          simp only [pair2_f0, pair2_f1]; exact K.add_left_neg K.one
        · rw [show (0 : Nat) = 2 * 0 from rfl, (codiffApply_even K 0 _).2]
          simp only [pair2_f0, pair2_f1]; exact add_right_neg K K.one
    · intro φ hφ
      have heq := cocycle_even_eq K (divNeg conifoldD1) 0 m φ hφ
      refine ⟨φ f0, ?_⟩
      apply fin2_ext
      · rw [pair2_f0, mul_one]
      · rw [pair2_f1, mul_one, heq]
    · intro c hc
      have h0 := congrFun hc f0
      rw [pair2_f0] at h0
      rw [mul_one] at h0
      exact h0

private lemma conifold_ext_self (K : CommRingData) (k : Nat) :
    (∀ m, ExtVanishesAt (conifoldRes K) (divNeg conifoldD1) (2 * k + 1) m) ∧
    (∀ m, m ≠ lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0 →
      ExtVanishesAt (conifoldRes K) (divNeg conifoldD1) (2 * k + 2) m) ∧
    ExtIsoRingAt (conifoldRes K) (divNeg conifoldD1) (2 * k + 1)
      (lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0) := by
  have hsh00 := (conifoldShift_even k).1
  have hsh01 := (conifoldShift_even k).2
  have hsh10 := (conifoldShift_odd k).1
  have hsh11 := (conifoldShift_odd k).2
  have hsh20 := (conifoldShift_even (k + 1)).1
  have hsh21 := (conifoldShift_even (k + 1)).2
  refine ⟨?_, ?_, ?_⟩
  · -- Odd degree 2k + 1 vanishes everywhere
    intro m φ hφ
    have hneg := cocycle_odd_neg K (divNeg conifoldD1) k m φ hφ
    by_cases hboth :
        InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * k + 1) f0)) ∧
        InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * k + 1) f1))
    · rcases hboth with ⟨h0, h1⟩
      rw [hsh10, conifold_inDiv_negD1_iff] at h0
      rw [hsh11, conifold_inDiv_negD1_iff] at h1
      dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
      by_cases hb : m i1 + (k : Int) ≥ 0
      · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh00, conifold_inDiv_negD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at hb ⊢; omega
          | 1, _ => rfl
        · apply fin2_ext
          · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, add_zero]
          · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, add_zero, hneg]
      · refine ⟨pair2 K.zero (φ f0), ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ => rfl
          | 1, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh01, conifold_inDiv_negD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at hb ⊢; omega
        · apply fin2_ext
          · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add]
          · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [K.zero_add, hneg]
    · have h0z : φ f0 = K.zero := by
        by_cases h0 : InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * k + 1) f0))
        · have h1 : ¬ InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * k + 1) f1)) :=
            fun h1 => hboth ⟨h0, h1⟩
          have h1z := hφ.1 f1 h1
          rw [hneg] at h1z
          have := congrArg K.neg h1z
          rw [neg_neg, neg_zero] at this
          exact this
        · exact hφ.1 f0 h0
      have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [hneg, h0z, neg_zero])
      rw [hφz]
      exact zero_is_coboundary K (divNeg conifoldD1) (2 * k) m
  · -- Even degree 2k + 2 vanishes away from (-k-1, -k-1, 0)
    intro m hmne φ hφ
    have heq : φ f1 = φ f0 := by
      rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
      exact cocycle_even_eq K (divNeg conifoldD1) (k + 1) m φ hφ
    by_cases hboth :
        InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * (k + 1)) f0)) ∧
        InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * (k + 1)) f1))
    · rcases hboth with ⟨h0, h1⟩
      rw [hsh20, conifold_inDiv_negD1_iff] at h0
      rw [hsh21, conifold_inDiv_negD1_iff] at h1
      dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
      by_cases ha : m i0 + (k : Int) + 1 ≥ 1
      · refine ⟨pair2 K.zero (K.neg (φ f0)), ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ => rfl
          | 1, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh11, conifold_inDiv_negD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at ha ⊢; omega
        · apply fin2_ext
          · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add]
          · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add, heq]
      · by_cases hbc : m i1 + (k : Int) + 1 + m i2 ≥ 1
        · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh10, conifold_inDiv_negD1_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at ha hbc ⊢; omega
            | 1, _ => rfl
          · apply fin2_ext
            · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero]
            · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero, heq]
        · exfalso
          apply hmne
          rw [lat3_eq_iff]
          dsimp only [i0, i1, i2] at ha hbc ⊢
          omega
    · have h0z : φ f0 = K.zero := by
        by_cases h0 : InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * (k + 1)) f0))
        · have h1 : ¬ InDiv conifoldCone (divNeg conifoldD1) (latAdd m (conifoldShift (2 * (k + 1)) f1)) :=
            fun h1 => hboth ⟨h0, h1⟩
          rw [← heq]
          rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
          exact hφ.1 f1 h1
        · rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
          exact hφ.1 f0 h0
      have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [heq, h0z])
      rw [hφz]
      exact zero_is_coboundary K (divNeg conifoldD1) (2 * k + 1) m
  · -- At m = (-k-1, -k-1, 0), Ext^{2k+2} ≅ K generated by (1, 1)
    let m₀ := lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0
    refine ⟨pair2 K.one K.one, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        exfalso; apply hnot
        dsimp only [conifoldRes]
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega]
        match α, hα with
        | 0, _ =>
          rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh20, conifold_inDiv_negD1_iff]
          dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
        | 1, _ =>
          rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh21, conifold_inDiv_negD1_iff]
          dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega]
        apply fin2_ext
        · rw [(codiffApply_even K (k + 1) _).1]; simp only [pair2_f0, pair2_f1]; exact K.add_left_neg K.one
        · rw [(codiffApply_even K (k + 1) _).2]; simp only [pair2_f0, pair2_f1]; exact add_right_neg K K.one
    · intro φ hφ
      have heq : φ f1 = φ f0 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega] at hφ
        exact cocycle_even_eq K (divNeg conifoldD1) (k + 1) m₀ φ hφ
      refine ⟨φ f0, ?_⟩
      have hzero : (fun α => K.add (φ α) (K.neg (K.mul (φ f0) (pair2 K.one K.one α)))) =
          fun _ => K.zero := by
        apply fin2_ext
        · rw [pair2_f0, mul_one, add_right_neg]
        · rw [pair2_f1, mul_one, heq, add_right_neg]
      rw [hzero]
      exact zero_is_coboundary K (divNeg conifoldD1) (2 * k + 1) m₀
    · rintro c ⟨ψ, hψ, hcod⟩
      have hψ0 : ψ f0 = K.zero := by
        apply hψ f0
        dsimp only [conifoldRes]; rw [hsh10, conifold_inDiv_negD1_iff]
        dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      have hψ1 : ψ f1 = K.zero := by
        apply hψ f1
        dsimp only [conifoldRes]; rw [hsh11, conifold_inDiv_negD1_iff]
        dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      have h0 := congrFun hcod f0
      rw [(codiffApply_odd K k ψ).1, hψ0, hψ1, neg_zero, K.zero_add] at h0
      rw [pair2_f0] at h0
      rw [mul_one] at h0
      exact h0.symm

private lemma conifold_ext_opposite (K : CommRingData) (k : Nat) :
    (∀ m, ExtVanishesAt (conifoldRes K) conifoldD1 (2 * k + 2) m) ∧
    (∀ m, m ≠ lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1 →
      ExtVanishesAt (conifoldRes K) conifoldD1 (2 * k + 1) m) ∧
    ExtIsoRingAt (conifoldRes K) conifoldD1 (2 * k)
      (lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1) := by
  have hsh00 := (conifoldShift_even k).1
  have hsh01 := (conifoldShift_even k).2
  have hsh10 := (conifoldShift_odd k).1
  have hsh11 := (conifoldShift_odd k).2
  have hsh20 := (conifoldShift_even (k + 1)).1
  have hsh21 := (conifoldShift_even (k + 1)).2
  refine ⟨?_, ?_, ?_⟩
  · -- Even degree 2k + 2 vanishes everywhere
    intro m φ hφ
    have heq : φ f1 = φ f0 := by
      rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
      exact cocycle_even_eq K conifoldD1 (k + 1) m φ hφ
    by_cases hboth :
        InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * (k + 1)) f0)) ∧
        InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * (k + 1)) f1))
    · rcases hboth with ⟨h0, h1⟩
      rw [hsh20, conifold_inDiv_posD1_iff] at h0
      rw [hsh21, conifold_inDiv_posD1_iff] at h1
      dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
      by_cases ha : m i0 + (k : Int) + 1 ≥ -1
      · refine ⟨pair2 K.zero (K.neg (φ f0)), ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ => rfl
          | 1, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh11, conifold_inDiv_posD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at ha ⊢; omega
        · apply fin2_ext
          · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add]
          · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, neg_neg, K.zero_add, heq]
      · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh10, conifold_inDiv_posD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at ha ⊢; omega
          | 1, _ => rfl
        · apply fin2_ext
          · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero]
          · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, neg_zero, add_zero, heq]
    · have h0z : φ f0 = K.zero := by
        by_cases h0 : InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * (k + 1)) f0))
        · have h1 : ¬ InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * (k + 1)) f1)) :=
            fun h1 => hboth ⟨h0, h1⟩
          rw [← heq]
          rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
          exact hφ.1 f1 h1
        · rw [show 2 * k + 2 = 2 * (k + 1) from by omega] at hφ
          exact hφ.1 f0 h0
      have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [heq, h0z])
      rw [hφz]
      exact zero_is_coboundary K conifoldD1 (2 * k + 1) m
  · -- Odd degree 2k + 1 vanishes away from (-k-2, -k-1, 1)
    intro m hmne φ hφ
    have hneg := cocycle_odd_neg K conifoldD1 k m φ hφ
    by_cases hboth :
        InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * k + 1) f0)) ∧
        InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * k + 1) f1))
    · rcases hboth with ⟨h0, h1⟩
      rw [hsh10, conifold_inDiv_posD1_iff] at h0
      rw [hsh11, conifold_inDiv_posD1_iff] at h1
      dsimp only [latAdd, lat3, i0, i1, i2] at h0 h1
      by_cases hb : m i1 + (k : Int) ≥ 0
      · refine ⟨pair2 (K.neg (φ f0)) K.zero, ?_, ?_⟩
        · intro ⟨α, hα⟩ hnot
          match α, hα with
          | 0, _ =>
            exfalso; apply hnot
            dsimp only [conifoldRes]
            rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh00, conifold_inDiv_posD1_iff]
            dsimp only [latAdd, lat3, i0, i1, i2] at hb ⊢; omega
          | 1, _ => rfl
        · apply fin2_ext
          · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, add_zero]
          · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, add_zero, hneg]
      · by_cases hac : m i0 + (k : Int) + m i2 ≥ 0
        · refine ⟨pair2 K.zero (φ f0), ?_, ?_⟩
          · intro ⟨α, hα⟩ hnot
            match α, hα with
            | 0, _ => rfl
            | 1, _ =>
              exfalso; apply hnot
              dsimp only [conifoldRes]
              rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh01, conifold_inDiv_posD1_iff]
              dsimp only [latAdd, lat3, i0, i1, i2] at hb hac ⊢; omega
          · apply fin2_ext
            · rw [(codiffApply_even K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_zero, K.zero_add]
            · rw [(codiffApply_even K k _).2]; simp only [pair2_f0, pair2_f1]; rw [K.zero_add, hneg]
        · exfalso
          apply hmne
          rw [lat3_eq_iff]
          dsimp only [i0, i1, i2] at hb hac ⊢
          omega
    · have h0z : φ f0 = K.zero := by
        by_cases h0 : InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * k + 1) f0))
        · have h1 : ¬ InDiv conifoldCone conifoldD1 (latAdd m (conifoldShift (2 * k + 1) f1)) :=
            fun h1 => hboth ⟨h0, h1⟩
          have h1z := hφ.1 f1 h1
          rw [hneg] at h1z
          have := congrArg K.neg h1z
          rw [neg_neg, neg_zero] at this
          exact this
        · exact hφ.1 f0 h0
      have hφz : φ = fun _ => K.zero := fin2_ext h0z (by rw [hneg, h0z, neg_zero])
      rw [hφz]
      exact zero_is_coboundary K conifoldD1 (2 * k) m
  · -- At m = (-k-2, -k-1, 1), Ext^{2k+1} ≅ K generated by (1, -1)
    let m₀ := lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1
    refine ⟨pair2 K.one (K.neg K.one), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro ⟨α, hα⟩ hnot
        exfalso; apply hnot
        dsimp only [conifoldRes]
        match α, hα with
        | 0, _ =>
          rw [show (⟨0, _⟩ : Fin 2) = f0 from rfl, hsh10, conifold_inDiv_posD1_iff]
          dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
        | 1, _ =>
          rw [show (⟨1, _⟩ : Fin 2) = f1 from rfl, hsh11, conifold_inDiv_posD1_iff]
          dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      · apply fin2_ext
        · rw [(codiffApply_odd K k _).1]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, K.add_left_neg]
        · rw [(codiffApply_odd K k _).2]; simp only [pair2_f0, pair2_f1]; rw [neg_neg, K.add_left_neg]
    · intro φ hφ
      have hneg := cocycle_odd_neg K conifoldD1 k m₀ φ hφ
      refine ⟨φ f0, ?_⟩
      have hzero : (fun α => K.add (φ α) (K.neg (K.mul (φ f0) (pair2 K.one (K.neg K.one) α)))) =
          fun _ => K.zero := by
        apply fin2_ext
        · rw [pair2_f0, mul_one, add_right_neg]
        · rw [pair2_f1, mul_neg, mul_one, neg_neg, hneg, K.add_left_neg]
      rw [hzero]
      exact zero_is_coboundary K conifoldD1 (2 * k) m₀
    · rintro c ⟨ψ, hψ, hcod⟩
      have hψ0 : ψ f0 = K.zero := by
        apply hψ f0
        dsimp only [conifoldRes]; rw [hsh00, conifold_inDiv_posD1_iff]
        dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      have hψ1 : ψ f1 = K.zero := by
        apply hψ f1
        dsimp only [conifoldRes]; rw [hsh01, conifold_inDiv_posD1_iff]
        dsimp only [m₀, latAdd, lat3, i0, i1, i2]; omega
      have h0 := congrFun hcod f0
      rw [(codiffApply_even K k ψ).1, hψ0, hψ1, neg_zero, K.zero_add] at h0
      rw [pair2_f0] at h0
      rw [mul_one] at h0
      exact h0.symm

private theorem part3b_conifold_ext (K : CommRingData) :
    ∃ res : GradedFreeRes conifoldCone K (divNeg conifoldD1),
      IsExactFreeRes res ∧
      (∀ m, Ext0IsoDivAt res (fun _ => 0) m conifoldD1 ∧
        ∀ i, i ≥ 1 → ExtVanishesAt res (fun _ => 0) i m) ∧
      (∀ m, Ext0IsoDivAt res (divNeg conifoldD1) m (fun _ => 0)) ∧
      (∀ k : Nat,
        (∀ m, ExtVanishesAt res (divNeg conifoldD1) (2 * k + 1) m) ∧
        (∀ m, m ≠ lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0 →
          ExtVanishesAt res (divNeg conifoldD1) (2 * k + 2) m) ∧
        ExtIsoRingAt res (divNeg conifoldD1) (2 * k + 1)
          (lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0)) ∧
      (∀ k : Nat,
        (∀ m, ExtVanishesAt res conifoldD1 (2 * k + 2) m) ∧
        (∀ m, m ≠ lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1 →
          ExtVanishesAt res conifoldD1 (2 * k + 1) m) ∧
        ExtIsoRingAt res conifoldD1 (2 * k)
          (lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1)) :=
  ⟨conifoldRes K,
   conifoldRes_exact K,
   fun m => ⟨conifold_ext0_G0 K m, conifold_ext_pos_G0 K m⟩,
   conifold_ext0_negD1 K,
   conifold_ext_self K,
   conifold_ext_opposite K⟩

end OMA.S_mo_73029

theorem OMA.solution : type_of% @OMA.S_mo_73029.main :=
  ⟨OMA.S_mo_73029.part1_cartier_vanishing,
   OMA.S_mo_73029.part2a_cartier_twist_invariance,
   OMA.S_mo_73029.part2b_effective_reduction,
   OMA.S_mo_73029.part3a_conifold_non_cartier,
   OMA.S_mo_73029.part3b_conifold_ext⟩
