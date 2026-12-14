import OMAStatements.S_mo_311346

namespace OMA.P_mo_311346

open OMA.S_mo_311346

/-! ## Section 1: Basic Ring, Module, Homomorphism, and Finite Sum Lemmas -/

private theorem ring_add_zero (R : CommRingData) (a : R.α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CommRingData) (a : R.α) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_neg_neg (R : CommRingData) (a : R.α) : R.neg (R.neg a) = a := by
  have h1 := R.add_left_neg (R.neg a)
  have h2 := congrArg (R.add a) h1
  rw [ring_add_zero, R.add_comm a, R.add_assoc, R.add_left_neg, ring_add_zero] at h2
  exact h2

private theorem ring_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [ring_add_zero] at h
  exact h

private theorem ring_neg_eq_of_add_eq_zero (R : CommRingData) {a b : R.α} (h : R.add a b = R.zero) :
    a = R.neg b := by
  have h1 := congrArg (fun u => R.add u (R.neg b)) h
  rw [R.zero_add, R.add_assoc, ring_add_right_neg, ring_add_zero] at h1
  exact h1

private theorem ring_neg_add (R : CommRingData) (a b : R.α) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply ring_neg_eq_of_add_eq_zero
  rw [R.add_assoc, ← R.add_assoc (R.neg b), R.add_comm (R.neg b) a, R.add_assoc a,
      R.add_left_neg, ring_add_zero, R.add_left_neg]

private theorem ring_mul_zero (R : CommRingData) (a : R.α) : R.mul a R.zero = R.zero := by
  have h1 := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private theorem ring_zero_mul (R : CommRingData) (a : R.α) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_one (R : CommRingData) (a : R.α) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRingData) (a b c : R.α) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_neg (R : CommRingData) (a b : R.α) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_neg_eq_of_add_eq_zero
  rw [← R.left_distrib, R.add_left_neg, ring_mul_zero]

private theorem ring_neg_mul (R : CommRingData) (a b : R.α) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem mod_add_zero {R : CommRingData} (M : RMod R) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_neg_eq_of_add_eq_zero {R : CommRingData} (M : RMod R) {x y : M.carrier}
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun u => M.add u (M.neg y)) h
  rw [M.zero_add, M.add_assoc, mod_add_right_neg, mod_add_zero] at h1
  exact h1

private theorem mod_eq_of_sub_eq_zero {R : CommRingData} (M : RMod R) {x y : M.carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun u => M.add u y) h
  rw [M.zero_add, M.add_assoc, M.add_left_neg, mod_add_zero] at h1
  exact h1

private theorem mod_neg_neg {R : CommRingData} (M : RMod R) (x : M.carrier) : M.neg (M.neg x) = x := by
  have h := M.add_left_neg (M.neg x)
  have h1 := congrArg (M.add x) h
  rw [mod_add_zero, M.add_comm x, M.add_assoc, M.add_left_neg, mod_add_zero] at h1
  exact h1

private theorem mod_neg_zero {R : CommRingData} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [mod_add_zero] at h
  exact h

private theorem mod_neg_add {R : CommRingData} (M : RMod R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_eq_of_add_eq_zero
  rw [M.add_assoc, ← M.add_assoc (M.neg y), M.add_comm (M.neg y) x, M.add_assoc x,
      M.add_left_neg, mod_add_zero, M.add_left_neg]

private theorem mod_add_four {R : CommRingData} (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem mod_smul_zero {R : CommRingData} (M : RMod R) (r : R.α) :
    M.smul r M.zero = M.zero := by
  have h1 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem mod_zero_smul {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h1 := M.add_smul R.zero R.zero x
  rw [R.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul R.zero x))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private theorem mod_smul_neg {R : CommRingData} (M : RMod R) (r : R.α) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_eq_of_add_eq_zero
  rw [← M.smul_add, M.add_left_neg, mod_smul_zero]

private theorem mod_neg_smul {R : CommRingData} (M : RMod R) (r : R.α) (x : M.carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_neg_eq_of_add_eq_zero
  rw [← M.add_smul, R.add_left_neg, mod_zero_smul]

private theorem hom_map_zero {R : CommRingData} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

private theorem hom_map_neg {R : CommRingData} {M N : RMod R} (f : RModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_eq_of_add_eq_zero
  rw [← f.map_add, M.add_left_neg, hom_map_zero]

private theorem hom_ext {R : CommRingData} {M N : RMod R} {f g : RModHom M N}
    (h : ∀ x : M.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem chainMap_ext {R : CommRingData} {C D : ChainComplex R} {f g : ChainMap C D}
    (h : ∀ (n : Int) (x : (C.mod n).carrier), (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext (fun n => hom_ext (h n))
  cases hf
  rfl

private def zeroHom {R : CommRingData} (M N : RMod R) : RModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (mod_smul_zero N r).symm

private def addHom {R : CommRingData} {M N : RMod R} (f g : RModHom M N) : RModHom M N where
  toFun x := N.add (f.toFun x) (g.toFun x)
  map_add x y := by rw [f.map_add, g.map_add, mod_add_four]
  map_smul r x := by rw [f.map_smul, g.map_smul, N.smul_add]

private def negHom {R : CommRingData} {M N : RMod R} (f : RModHom M N) : RModHom M N where
  toFun x := N.neg (f.toFun x)
  map_add x y := by rw [f.map_add, mod_neg_add]
  map_smul r x := by rw [f.map_smul, mod_smul_neg]

private def smulHom {R : CommRingData} {M N : RMod R} (s : R.α) (f : RModHom M N) : RModHom M N where
  toFun x := N.smul s (f.toFun x)
  map_add x y := by rw [f.map_add, N.smul_add]
  map_smul r x := by rw [f.map_smul, ← N.mul_smul, R.mul_comm s r, N.mul_smul]

private theorem signAct_add {R : CommRingData} (p : Int) (M : RMod R) (x y : M.carrier) :
    signAct p M (M.add x y) = M.add (signAct p M x) (signAct p M y) := by
  dsimp only [signAct]; split
  · rfl
  · exact mod_neg_add M x y

private theorem signAct_smul {R : CommRingData} (p : Int) (M : RMod R) (r : R.α) (x : M.carrier) :
    signAct p M (M.smul r x) = M.smul r (signAct p M x) := by
  dsimp only [signAct]; split
  · rfl
  · exact (mod_smul_neg M r x).symm

private theorem signAct_zero {R : CommRingData} (p : Int) (M : RMod R) :
    signAct p M M.zero = M.zero := by
  dsimp only [signAct]; split
  · rfl
  · exact mod_neg_zero M

private theorem signAct_map {R : CommRingData} (p : Int) {M N : RMod R} (f : RModHom M N) (x : M.carrier) :
    f.toFun (signAct p M x) = signAct p N (f.toFun x) := by
  dsimp only [signAct]; split
  · rfl
  · exact hom_map_neg f x

private theorem signAct_mul {R : CommRingData} (a b : Int) (M : RMod R) (x : M.carrier) :
    signAct a M (signAct b M x) = signAct (a + b) M x := by
  dsimp only [signAct]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [if_pos ha, if_pos hb, if_pos hab]
  · have hab : ¬ (a + b) % 2 = 0 := by omega
    simp only [if_pos ha, if_neg hb, if_neg hab]
  · have hab : ¬ (a + b) % 2 = 0 := by omega
    simp only [if_neg ha, if_pos hb, if_neg hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [if_neg ha, if_neg hb, if_pos hab, mod_neg_neg]

private theorem signAct_mod {R : CommRingData} {a b : Int} (h : a % 2 = b % 2)
    (M : RMod R) (x : M.carrier) : signAct a M x = signAct b M x := by
  dsimp only [signAct]; rw [h]

private theorem finSum_zero {R : CommRingData} (M : RMod R) :
    ∀ {n : Nat}, finSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by
    dsimp only [finSum]
    rw [M.zero_add]
    exact finSum_zero M (n := n)

private theorem finSum_congr {R : CommRingData} (M : RMod R) :
    ∀ {n : Nat} {f g : Fin n -> M.carrier}, (∀ i, f i = g i) -> finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    dsimp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, finSum_congr M (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem finSum_add {R : CommRingData} (M : RMod R) :
    ∀ {n : Nat} (f g : Fin n -> M.carrier),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | _ + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add M (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                     (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    exact mod_add_four M _ _ _ _

private theorem finSum_smul {R : CommRingData} (M : RMod R) (r : R.α) :
    ∀ {n : Nat} (f : Fin n -> M.carrier),
      finSum M (fun i => M.smul r (f i)) = M.smul r (finSum M f)
  | 0, _ => (mod_smul_zero M r).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_smul M r (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), M.smul_add]

private theorem finSum_map {R : CommRingData} {M N : RMod R} (h : RModHom M N) :
    ∀ {n : Nat} (f : Fin n -> M.carrier),
      h.toFun (finSum M f) = finSum N (fun i => h.toFun (f i))
  | 0, _ => hom_map_zero h
  | _ + 1, f => by
    dsimp only [finSum]
    rw [h.map_add, finSum_map h (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem finSum_cast {R : CommRingData} (M : RMod R) {a b : Nat} (h : a = b)
    (f : Fin a -> M.carrier) :
    finSum M f = finSum M (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSum_append {R : CommRingData} (M : RMod R) :
    ∀ {m n : Nat} (f : Fin m -> M.carrier) (g : Fin n -> M.carrier),
      finSum M (fun i : Fin (m + n) =>
        if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val - m, by omega⟩) =
      M.add (finSum M f) (finSum M g)
  | 0, n, f, g => by
    dsimp only [finSum]
    rw [M.zero_add, finSum_cast M (Nat.zero_add n)]
    apply finSum_congr
    intro i
    have hlt : ¬ i.val < 0 := Nat.not_lt_zero i.val
    simp only [dif_neg hlt, Nat.sub_zero]
  | m + 1, n, f, g => by
    rw [finSum_cast M (Nat.succ_add m n)]
    dsimp only [finSum]
    have h0 : (0 : Nat) < m + 1 := Nat.zero_lt_succ m
    simp only [dif_pos h0]
    have htail :
        finSum M (fun i : Fin (m + n) =>
          if h : i.val + 1 < m + 1 then f ⟨i.val + 1, h⟩ else g ⟨i.val + 1 - (m + 1), by omega⟩) =
        finSum M (fun i : Fin (m + n) =>
          if h : i.val < m then f ⟨i.val + 1, Nat.succ_lt_succ h⟩ else g ⟨i.val - m, by omega⟩) := by
      apply finSum_congr
      intro i
      by_cases h : i.val < m
      · have h1 : i.val + 1 < m + 1 := Nat.succ_lt_succ h
        simp only [dif_pos h, dif_pos h1]
      · have h1 : ¬ i.val + 1 < m + 1 := by omega
        simp only [dif_neg h, dif_neg h1]
        have hsub : i.val + 1 - (m + 1) = i.val - m := by omega
        congr 1
        exact Fin.ext hsub
    rw [htail, finSum_append M (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) g, M.add_assoc]

/-! ## Section 2: List Sums and Evaluation on Tensor Products -/

private def listSum {R : CommRingData} (M : RMod R) : List M.carrier -> M.carrier
  | [] => M.zero
  | x :: xs => M.add x (listSum M xs)

private theorem listSum_append {R : CommRingData} (M : RMod R) (l1 l2 : List M.carrier) :
    listSum M (l1 ++ l2) = M.add (listSum M l1) (listSum M l2) := by
  induction l1 with
  | nil => exact (M.zero_add _).symm
  | cons x xs ih =>
    dsimp only [List.cons_append, listSum]
    rw [ih, M.add_assoc]

private theorem listSum_map {R : CommRingData} {M N : RMod R} (f : RModHom M N) (l : List M.carrier) :
    f.toFun (listSum M l) = listSum N (l.map f.toFun) := by
  induction l with
  | nil => exact hom_map_zero f
  | cons x xs ih =>
    dsimp only [listSum, List.map]
    rw [f.map_add, ih]

private theorem listSum_eq_finSum {R : CommRingData} (M : RMod R) {α : Type}
    (l : List α) (g : α -> M.carrier) :
    listSum M (l.map g) = finSum M (fun i : Fin l.length => g (l.get i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, listSum, finSum, List.get]
    rw [ih]
    rfl

private theorem listSum_zero {R : CommRingData} (M : RMod R) {α : Type}
    (l : List α) (g : α -> M.carrier) (h : ∀ a ∈ l, g a = M.zero) :
    listSum M (l.map g) = M.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, listSum]
    rw [h x (List.Mem.head _), M.zero_add]
    exact ih (fun a ha => h a (List.Mem.tail _ ha))

private theorem evalTensorRaw_eq_listSum {R : CommRingData} {C D : ChainComplex R} {n : Int} {W : RMod R}
    (B : ∀ p : Int, (C.mod p).carrier -> (D.mod (n - p)).carrier -> W.carrier)
    (l : TensorRaw C D n) :
    evalTensorRaw B l = listSum W (l.map (fun t => B t.1 t.2.1 t.2.2)) := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨p, c, d⟩
    dsimp only [evalTensorRaw, List.map, listSum]
    rw [ih]

/-! ## Section 3: Chain Homotopy Equivalence Calculus -/

private theorem chainHomotopy_refl {R : CommRingData} {C D : ChainComplex R} (f : ChainMap C D) :
    ChainHomotopy f f := by
  refine ⟨fun n => zeroHom (C.mod n) (D.mod (n + 1)), fun n x => ?_⟩
  have h1 : (D.d (n + 1)).toFun (D.mod (n + 1)).zero = (D.mod (n + 1 - 1)).zero :=
    hom_map_zero (D.d (n + 1))
  have h2 : ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun (D.mod (n + 1)).zero) = (D.mod n).zero := by
    rw [h1]
    exact (show ∀ (k : Int) (h : k = n), (h ▸ (D.mod k).zero) = (D.mod n).zero from
      fun _ h => by subst h; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1)
  have h3 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).zero) = (D.mod n).zero :=
    (show ∀ (k : Int) (h : k = n), (h ▸ (D.mod k).zero) = (D.mod n).zero from
      fun _ h => by subst h; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1)
  dsimp only [zeroHom]
  rw [h2, h3, (D.mod n).zero_add, mod_add_right_neg]

private theorem chainHomotopy_of_eq {R : CommRingData} {C D : ChainComplex R} {f g : ChainMap C D}
    (h : f = g) : ChainHomotopy f g := by
  subst h; exact chainHomotopy_refl f

private theorem chainHomotopy_symm {R : CommRingData} {C D : ChainComplex R} {f g : ChainMap C D}
    (h : ChainHomotopy f g) : ChainHomotopy g f := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => negHom (s n), fun n x => ?_⟩
  dsimp only [negHom]
  have h1 : (D.d (n + 1)).toFun ((D.mod (n + 1)).neg ((s n).toFun x)) =
      (D.mod (n + 1 - 1)).neg ((D.d (n + 1)).toFun ((s n).toFun x)) :=
    hom_map_neg (D.d (n + 1)) _
  have hc1 : ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((D.mod (n + 1)).neg ((s n).toFun x))) =
      (D.mod n).neg ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((s n).toFun x)) := by
    rw [h1]
    exact (show ∀ (k : Int) (hk : k = n) (u : (D.mod k).carrier),
      (hk ▸ (D.mod k).neg u) = (D.mod n).neg (hk ▸ u) from
      fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _
  have hc2 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).neg ((s (n - 1)).toFun ((C.d n).toFun x))) =
      (D.mod n).neg ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((C.d n).toFun x)) :=
    (show ∀ (k : Int) (hk : k = n) (u : (D.mod k).carrier),
      (hk ▸ (D.mod k).neg u) = (D.mod n).neg (hk ▸ u) from
      fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _
  rw [hc1, hc2, ← mod_neg_add, hs n x, mod_neg_add, mod_neg_neg, (D.mod n).add_comm]

private theorem chainHomotopy_trans {R : CommRingData} {C D : ChainComplex R} {f g h : ChainMap C D}
    (h1 : ChainHomotopy f g) (h2 : ChainHomotopy g h) : ChainHomotopy f h := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  refine ⟨fun n => addHom (s1 n) (s2 n), fun n x => ?_⟩
  dsimp only [addHom]
  have hc1 : ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((D.mod (n + 1)).add ((s1 n).toFun x) ((s2 n).toFun x))) =
      (D.mod n).add
        ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((s1 n).toFun x))
        ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((s2 n).toFun x)) := by
    rw [(D.d (n + 1)).map_add]
    exact (show ∀ (k : Int) (hk : k = n) (u v : (D.mod k).carrier),
      (hk ▸ (D.mod k).add u v) = (D.mod n).add (hk ▸ u) (hk ▸ v) from
      fun _ hk _ _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _ _
  have hc2 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).add ((s1 (n - 1)).toFun ((C.d n).toFun x)) ((s2 (n - 1)).toFun ((C.d n).toFun x))) =
      (D.mod n).add
        ((Int.sub_add_cancel n 1) ▸ (s1 (n - 1)).toFun ((C.d n).toFun x))
        ((Int.sub_add_cancel n 1) ▸ (s2 (n - 1)).toFun ((C.d n).toFun x)) :=
    (show ∀ (k : Int) (hk : k = n) (u v : (D.mod k).carrier),
      (hk ▸ (D.mod k).add u v) = (D.mod n).add (hk ▸ u) (hk ▸ v) from
      fun _ hk _ _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _ _
  rw [hc1, hc2, mod_add_four, hs1 n x, hs2 n x]
  rw [(D.mod n).add_assoc, ← (D.mod n).add_assoc ((D.mod n).neg ((g.f n).toFun x)),
      (D.mod n).add_left_neg, (D.mod n).zero_add]

private theorem chainHomotopy_comp_left {R : CommRingData} {C D E : ChainComplex R}
    (k : ChainMap D E) {f g : ChainMap C D} (h : ChainHomotopy f g) :
    ChainHomotopy (ChainMap.comp k f) (ChainMap.comp k g) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => RModHom.comp (k.f (n + 1)) (s n), fun n x => ?_⟩
  dsimp only [ChainMap.comp, RModHom.comp]
  have hc1 : ((Int.add_sub_cancel n 1) ▸ (E.d (n + 1)).toFun ((k.f (n + 1)).toFun ((s n).toFun x))) =
      (k.f n).toFun ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((s n).toFun x)) := by
    rw [k.comm (n + 1)]
    exact (show ∀ (m : Int) (hm : m = n) (u : (D.mod m).carrier),
      (hm ▸ (k.f m).toFun u) = (k.f n).toFun (hm ▸ u) from
      fun _ hm _ => by subst hm; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _
  have hc2 : ((Int.sub_add_cancel n 1) ▸ (k.f (n - 1 + 1)).toFun ((s (n - 1)).toFun ((C.d n).toFun x))) =
      (k.f n).toFun ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((C.d n).toFun x)) :=
    (show ∀ (m : Int) (hm : m = n) (u : (D.mod m).carrier),
      (hm ▸ (k.f m).toFun u) = (k.f n).toFun (hm ▸ u) from
      fun _ hm _ => by subst hm; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _
  rw [hc1, hc2, ← (k.f n).map_add, hs n x, (k.f n).map_add, hom_map_neg]

private theorem chainHomotopy_comp_right {R : CommRingData} {C D E : ChainComplex R}
    {f g : ChainMap D E} (h : ChainHomotopy f g) (k : ChainMap C D) :
    ChainHomotopy (ChainMap.comp f k) (ChainMap.comp g k) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => RModHom.comp (s n) (k.f n), fun n x => ?_⟩
  dsimp only [ChainMap.comp, RModHom.comp]
  rw [← k.comm n x]
  exact hs n ((k.f n).toFun x)

private theorem chainHomotopyEquiv_refl {R : CommRingData} (C : ChainComplex R) :
    ChainHomotopyEquiv C C :=
  ⟨ChainMap.id C, ChainMap.id C, chainHomotopy_refl _, chainHomotopy_refl _⟩

private theorem chainHomotopyEquiv_symm {R : CommRingData} {C D : ChainComplex R}
    (h : ChainHomotopyEquiv C D) : ChainHomotopyEquiv D C := by
  rcases h with ⟨f, g, hgf, hfg⟩
  exact ⟨g, f, hfg, hgf⟩

private theorem chainHomotopyEquiv_trans {R : CommRingData} {C D E : ChainComplex R}
    (h1 : ChainHomotopyEquiv C D) (h2 : ChainHomotopyEquiv D E) :
    ChainHomotopyEquiv C E := by
  rcases h1 with ⟨f1, g1, hgf1, hfg1⟩
  rcases h2 with ⟨f2, g2, hgf2, hfg2⟩
  refine ⟨ChainMap.comp f2 f1, ChainMap.comp g1 g2, ?_, ?_⟩
  · have ha : ChainMap.comp (ChainMap.comp g1 g2) (ChainMap.comp f2 f1) =
        ChainMap.comp g1 (ChainMap.comp (ChainMap.comp g2 f2) f1) :=
      chainMap_ext (fun _ _ => rfl)
    rw [ha]
    have hb := chainHomotopy_comp_left g1 (chainHomotopy_comp_right hgf2 f1)
    have hc : ChainMap.comp g1 (ChainMap.comp (ChainMap.id D) f1) = ChainMap.comp g1 f1 :=
      chainMap_ext (fun _ _ => rfl)
    rw [hc] at hb
    exact chainHomotopy_trans hb hgf1
  · have ha : ChainMap.comp (ChainMap.comp f2 f1) (ChainMap.comp g1 g2) =
        ChainMap.comp f2 (ChainMap.comp (ChainMap.comp f1 g1) g2) :=
      chainMap_ext (fun _ _ => rfl)
    rw [ha]
    have hb := chainHomotopy_comp_left f2 (chainHomotopy_comp_right hfg1 g2)
    have hc : ChainMap.comp f2 (ChainMap.comp (ChainMap.id D) g2) = ChainMap.comp f2 g2 :=
      chainMap_ext (fun _ _ => rfl)
    rw [hc] at hb
    exact chainHomotopy_trans hb hfg2

/-! ## Section 4: Part 1 — Strong Dualizability in Ch(R) iff Bounded F.G. Projective -/

private def listMinDeg {R : CommRingData} {C D : ChainComplex R} : TensorRaw C D 0 -> Int
  | [] => 0
  | ⟨p, _, _⟩ :: [] => p
  | ⟨p, _, _⟩ :: ts => min p (listMinDeg ts)

private def listMaxDeg {R : CommRingData} {C D : ChainComplex R} : TensorRaw C D 0 -> Int
  | [] => 0
  | ⟨p, _, _⟩ :: [] => p
  | ⟨p, _, _⟩ :: ts => max p (listMaxDeg ts)

private theorem mem_deg_bounds {R : CommRingData} {C D : ChainComplex R}
    (l : TensorRaw C D 0) (t : Σ p : Int, (C.mod p).carrier × (D.mod (0 - p)).carrier)
    (ht : t ∈ l) : listMinDeg l ≤ t.1 ∧ t.1 ≤ listMaxDeg l := by
  induction l with
  | nil => cases ht
  | cons a ts ih =>
    rcases a with ⟨p, c, d⟩
    cases ts with
    | nil =>
      cases ht with
      | head => exact ⟨Int.le_refl _, Int.le_refl _⟩
      | tail _ h => cases h
    | cons b bs =>
      dsimp only [listMinDeg, listMaxDeg]
      cases ht with
      | head =>
        exact ⟨Int.min_le_left _ _, Int.le_max_left _ _⟩
      | tail _ hmem =>
        have ⟨hlo, hhi⟩ := ih hmem
        exact ⟨Int.le_trans (Int.min_le_right _ _) hlo, Int.le_trans hhi (Int.le_max_right _ _)⟩

private theorem stronglyDualizableCh_imp_boundedFGProj {R : CommRingData} (C : ChainComplex R)
    (h : StronglyDualizableCh C) : IsBoundedFGProj C := by
  rcases h with ⟨D, eta, eps, hL, hR⟩
  have heta : ∀ (n : Int) (x : (C.mod n).carrier),
      (leftTriangleEval eps n x).toFun ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)) = x := by
    intro n x
    have h1 := congrArg (fun (m : ChainMap C C) => (m.f n).toFun x) hL
    exact h1
  generalize hq : (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q at heta
  clear hq hL hR eta
  induction q using Quot.ind with
  | _ lst =>
    constructor
    · refine ⟨listMinDeg lst, listMaxDeg lst, fun n hn x => ?_⟩
      have hx := (heta n x).symm
      rw [hx]
      dsimp only [leftTriangleEval, tensorLift]
      rw [evalTensorRaw_eq_listSum]
      apply listSum_zero
      intro t ht
      have ⟨hlo, hhi⟩ := mem_deg_bounds lst t ht
      have hne : ¬ t.1 = n := by omega
      simp only [dif_neg hne]
    · intro n
      refine ⟨lst.length,
        fun i => if h : (lst.get i).1 = n then h ▸ (lst.get i).2.1 else (C.mod n).zero,
        fun i => {
          toFun := fun x =>
            if h : (lst.get i).1 = n then
              (eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x))
            else R.zero
          map_add := fun x1 x2 => by
            by_cases h : (lst.get i).1 = n
            · simp only [dif_pos h]
              have hcast : ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).add x1 x2) =
                  (C.mod (0 - (0 - (lst.get i).1))).add
                    ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x1)
                    ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x2) :=
                (show ∀ (k : Int) (hk : k = n),
                  (hk ▸ (C.mod n).add x1 x2) = (C.mod k).add (hk ▸ x1) (hk ▸ x2)
                  from fun _ hk => by subst hk; rfl) (0 - (0 - (lst.get i).1)) (by omega)
              have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                    ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).add x1 x2) =
                  (tensorMod D C 0).add
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x1))
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x2)) := by
                rw [hcast]; exact Quot.sound (TensorRel.add_right _ _ _ _)
              rw [htp]
              exact (eps.f 0).map_add _ _
            · simp only [dif_neg h]
              exact (R.zero_add R.zero).symm
          map_smul := fun r x => by
            by_cases h : (lst.get i).1 = n
            · simp only [dif_pos h]
              have hcast : ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).smul r x) =
                  (C.mod (0 - (0 - (lst.get i).1))).smul r ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x) :=
                (show ∀ (k : Int) (hk : k = n),
                  (hk ▸ (C.mod n).smul r x) = (C.mod k).smul r (hk ▸ x)
                  from fun _ hk => by subst hk; rfl) (0 - (0 - (lst.get i).1)) (by omega)
              have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                    ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).smul r x) =
                  (tensorMod D C 0).smul r
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x)) := by
                rw [hcast]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
              rw [htp]
              exact (eps.f 0).map_smul r _
            · simp only [dif_neg h]
              exact (ring_mul_zero R r).symm
        }, fun x => ?_⟩
      have hx := heta n x
      dsimp only [leftTriangleEval, tensorLift] at hx
      rw [evalTensorRaw_eq_listSum, listSum_eq_finSum] at hx
      have hgoal : finSum (C.mod n) (fun i =>
          (C.mod n).smul
            (if h : (lst.get i).1 = n then
              (eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x))
            else R.zero)
            (if h : (lst.get i).1 = n then h ▸ (lst.get i).2.1 else (C.mod n).zero)) =
          finSum (C.mod n) (fun i =>
            if h : (lst.get i).1 = n then
              (C.mod n).smul ((eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x))) (h ▸ (lst.get i).2.1)
            else (C.mod n).zero) := by
        apply finSum_congr
        intro i
        by_cases h : (lst.get i).1 = n
        · simp only [dif_pos h]
        · simp only [dif_neg h, mod_zero_smul]
      exact hgoal.trans hx

/-- The R-module of R-linear maps M -> R. -/
private abbrev dualMod {R : CommRingData} (M : RMod R) : RMod R where
  carrier := RModHom M (regMod R)
  zero := zeroHom M (regMod R)
  add := addHom
  neg := negHom
  smul := smulHom
  add_assoc _ _ _ := hom_ext (fun _ => R.add_assoc _ _ _)
  zero_add _ := hom_ext (fun _ => R.zero_add _)
  add_comm _ _ := hom_ext (fun _ => R.add_comm _ _)
  add_left_neg _ := hom_ext (fun _ => R.add_left_neg _)
  smul_add r _ _ := hom_ext (fun _ => R.left_distrib r _ _)
  add_smul r s _ := hom_ext (fun _ => ring_right_distrib R r s _)
  mul_smul r s _ := hom_ext (fun _ => R.mul_assoc r s _)
  one_smul _ := hom_ext (fun _ => R.one_mul _)

/-- The internal dual chain complex C^* with (C^*)_n = Hom_R(C_{-n}, R)
    and Koszul dual differential (d phi)(x) = -(-1)^n phi(d_C(x)). -/
private abbrev dualComplex {R : CommRingData} (C : ChainComplex R) : ChainComplex R where
  mod n := dualMod (C.mod (-n))
  d n := {
    toFun := fun phi => {
      toFun := fun x =>
        R.neg (signAct n (regMod R) (phi.toFun ((by omega : -(n - 1) - 1 = -n) ▸ (C.d (-(n - 1))).toFun x)))
      map_add := fun x1 x2 => by
        rw [(C.d (-(n - 1))).map_add]
        have hcast : ((by omega : -(n - 1) - 1 = -n) ▸ (C.mod (-(n - 1) - 1)).add ((C.d (-(n - 1))).toFun x1) ((C.d (-(n - 1))).toFun x2)) =
            (C.mod (-n)).add ((by omega : -(n - 1) - 1 = -n) ▸ (C.d (-(n - 1))).toFun x1)
                             ((by omega : -(n - 1) - 1 = -n) ▸ (C.d (-(n - 1))).toFun x2) :=
          (show ∀ (k : Int) (hk : -(n - 1) - 1 = k),
            (hk ▸ (C.mod (-(n - 1) - 1)).add ((C.d (-(n - 1))).toFun x1) ((C.d (-(n - 1))).toFun x2)) =
            (C.mod k).add (hk ▸ (C.d (-(n - 1))).toFun x1) (hk ▸ (C.d (-(n - 1))).toFun x2)
            from fun _ hk => by subst hk; rfl) (-n) (by omega)
        rw [hcast, phi.map_add, signAct_add, ring_neg_add]
      map_smul := fun r x => by
        rw [(C.d (-(n - 1))).map_smul]
        have hcast : ((by omega : -(n - 1) - 1 = -n) ▸ (C.mod (-(n - 1) - 1)).smul r ((C.d (-(n - 1))).toFun x)) =
            (C.mod (-n)).smul r ((by omega : -(n - 1) - 1 = -n) ▸ (C.d (-(n - 1))).toFun x) :=
          (show ∀ (k : Int) (hk : -(n - 1) - 1 = k),
            (hk ▸ (C.mod (-(n - 1) - 1)).smul r ((C.d (-(n - 1))).toFun x)) =
            (C.mod k).smul r (hk ▸ (C.d (-(n - 1))).toFun x)
            from fun _ hk => by subst hk; rfl) (-n) (by omega)
        rw [hcast, phi.map_smul, signAct_smul]; exact (ring_mul_neg R _ _).symm
    }
    map_add := fun phi1 phi2 => hom_ext (fun x => by
      dsimp only [dualMod, addHom]
      rw [signAct_add, ring_neg_add])
    map_smul := fun r phi => hom_ext (fun x => by
      dsimp only [dualMod, smulHom]
      rw [signAct_smul, ring_mul_neg])
  }
  d_sq n phi := hom_ext (fun x => by
    dsimp only [dualMod, zeroHom]
    have hdsq : ((by omega : -(n - 1) - 1 = -n) ▸ (C.d (-(n - 1))).toFun ((by omega : -(n - 1 - 1) - 1 = -(n - 1)) ▸ (C.d (-(n - 1 - 1))).toFun x)) =
        (C.mod (-n)).zero :=
      (show ∀ (k1 k2 : Int) (h1 : -(n - 1 - 1) - 1 = k1) (h2 : k1 - 1 = k2),
        (h2 ▸ (C.d k1).toFun (h1 ▸ (C.d (-(n - 1 - 1))).toFun x)) = (C.mod k2).zero
        from fun _ _ h1 h2 => by subst h1; subst h2; exact C.d_sq (-(n - 1 - 1)) x)
        (-(n - 1)) (-n) (by omega) (by omega)
    rw [hdsq, hom_map_zero, signAct_zero, ring_neg_zero, signAct_zero, ring_neg_zero])

/-- Canonical evaluation map eps : C^* tensor_R C -> R[0]. -/
private def dualEval {R : CommRingData} (C : ChainComplex R) :
    ChainMap (tensorComplex (dualComplex C) C) (unitComplex R) where
  f n :=
    if h : n = 0 then
      tensorLift (C := dualComplex C) (D := C) (n := n) (W := (unitComplex R).mod n)
        (fun p phi x =>
          (show R.α = ((unitComplex R).mod n).carrier from by subst h; rfl) ▸
            phi.toFun ((by omega : n - p = -p) ▸ x))
        (fun p phi1 phi2 x => by
          subst h; rfl)
        (fun p phi x1 x2 => by
          subst h
          have hcast : ((by omega : 0 - p = -p) ▸ (C.mod (0 - p)).add x1 x2) =
              (C.mod (-p)).add ((by omega : 0 - p = -p) ▸ x1) ((by omega : 0 - p = -p) ▸ x2) :=
            (show ∀ (k : Int) (hk : 0 - p = k),
              (hk ▸ (C.mod (0 - p)).add x1 x2) = (C.mod k).add (hk ▸ x1) (hk ▸ x2)
              from fun _ hk => by subst hk; rfl) (-p) (by omega)
          rw [hcast]; exact phi.map_add _ _)
        (fun p r phi x => by subst h; rfl)
        (fun p r phi x => by
          subst h
          have hcast : ((by omega : 0 - p = -p) ▸ (C.mod (0 - p)).smul r x) =
              (C.mod (-p)).smul r ((by omega : 0 - p = -p) ▸ x) :=
            (show ∀ (k : Int) (hk : 0 - p = k),
              (hk ▸ (C.mod (0 - p)).smul r x) = (C.mod k).smul r (hk ▸ x)
              from fun _ hk => by subst hk; rfl) (-p) (by omega)
          rw [hcast]; exact phi.map_smul r _)
        (fun p x => by subst h; rfl)
        (fun p phi => by
          subst h
          have hcast : ((by omega : 0 - p = -p) ▸ (C.mod (0 - p)).zero) = (C.mod (-p)).zero :=
            (show ∀ (k : Int) (hk : 0 - p = k), (hk ▸ (C.mod (0 - p)).zero) = (C.mod k).zero
              from fun _ hk => by subst hk; rfl) (-p) (by omega)
          rw [hcast]; exact hom_map_zero phi)
    else
      zeroHom (tensorMod (dualComplex C) C n) ((unitComplex R).mod n)
  comm n z := by
    by_cases h1 : n - 1 = 0
    · have hn : n = 1 := by omega
      subst hn
      simp only [show (1 - 1 : Int) = 0 from rfl, ↓reduceDIte]
      change ((unitComplex R).mod (1 - 1)).zero = _
      induction z using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          have hd0 : ((tensorComplex (dualComplex C) C).d 1).toFun (tensorMod (dualComplex C) C 1).zero =
              (tensorMod (dualComplex C) C (1 - 1)).zero := hom_map_zero _
          rw [hd0]
          exact (hom_map_zero _).symm
        | cons t ts ih =>
          rcases t with ⟨p, phi, x⟩
          have hcons : Quot.mk (TensorRel (dualComplex C) C 1) (⟨p, phi, x⟩ :: ts) =
              (tensorMod (dualComplex C) C 1).add (pureTensor p phi x) (Quot.mk (TensorRel (dualComplex C) C 1) ts) := rfl
          rw [hcons, ((tensorComplex (dualComplex C) C).d 1).map_add, (tensorLift _ _ _ _ _ _ _).map_add, ← ih,
              mod_add_zero]
          have hd_pure : ((tensorComplex (dualComplex C) C).d 1).toFun (pureTensor p phi x) =
              (tensorMod (dualComplex C) C (1 - 1)).add
                (pureTensor (n := 1 - 1) (p - 1) (((dualComplex C).d p).toFun phi) ((by omega : 1 - p = 1 - 1 - (p - 1)) ▸ x))
                (pureTensor (n := 1 - 1) p (signAct p ((dualComplex C).mod p) phi) ((by omega : 1 - p - 1 = 1 - 1 - p) ▸ (C.d (1 - p)).toFun x)) := by
            dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel (dualComplex C) C (1 - 1))) (List.append_nil _)
          rw [hd_pure, RModHom.map_add]
          dsimp only [tensorLift, pureTensor, evalTensorRaw, dualComplex]
          change R.zero = R.add (R.add _ R.zero) (R.add _ R.zero)
          rw [ring_add_zero, ring_add_zero]
          have harg1 : ((by omega : -(p - 1) - 1 = -p) ▸ (C.d (-(p - 1))).toFun
                ((by omega : 1 - 1 - (p - 1) = -(p - 1)) ▸ ((by omega : 1 - p = 1 - 1 - (p - 1)) ▸ x))) =
              ((by omega : 1 - p - 1 = -p) ▸ (C.d (1 - p)).toFun x) :=
            (show ∀ (k1 k2 : Int) (h1 : 1 - p = k1) (h2 : k1 = k2) (h3 : k2 - 1 = -p) (h4 : 1 - p - 1 = -p),
              (h3 ▸ (C.d k2).toFun (h2 ▸ (h1 ▸ x))) = (h4 ▸ (C.d (1 - p)).toFun x)
              from fun _ _ h1 h2 _ _ => by subst h1; subst h2; rfl)
              (1 - 1 - (p - 1)) (-(p - 1)) (by omega) (by omega) (by omega) (by omega)
          have harg2 : ((by omega : 1 - 1 - p = -p) ▸ ((by omega : 1 - p - 1 = 1 - 1 - p) ▸ (C.d (1 - p)).toFun x)) =
              ((by omega : 1 - p - 1 = -p) ▸ (C.d (1 - p)).toFun x) :=
            (show ∀ (k : Int) (h1 : 1 - p - 1 = k) (h2 : k = -p) (h3 : 1 - p - 1 = -p),
              (h2 ▸ (h1 ▸ (C.d (1 - p)).toFun x)) = (h3 ▸ (C.d (1 - p)).toFun x)
              from fun _ h1 _ _ => by subst h1; rfl) (1 - 1 - p) (by omega) (by omega) (by omega)
          have hsa : (signAct p (dualMod (C.mod (-p))) phi).toFun ((by omega : 1 - p - 1 = -p) ▸ (C.d (1 - p)).toFun x) =
              signAct p (regMod R) (phi.toFun ((by omega : 1 - p - 1 = -p) ▸ (C.d (1 - p)).toFun x)) := by
            dsimp only [signAct]; split <;> rfl
          rw [harg1, harg2, hsa]
          exact (R.add_left_neg _).symm
    · simp only [dif_neg h1]
      rfl

/-- Constructive finite extraction of dual bases across a bounded range [a, a + m). -/
private theorem extract_finite_dual_basis {R : CommRingData} (C : ChainComplex R) :
    ∀ (m : Nat) (a : Int),
      (∀ j : Nat, j < m -> IsFGProj (C.mod (a + j))) ->
      ∃ l : List (Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)),
        (∀ t ∈ l, a ≤ t.1 ∧ t.1 < a + m) ∧
        (∀ (n : Int), a ≤ n -> n < a + m -> ∀ x : (C.mod n).carrier,
          listSum (C.mod n) (l.map (fun t =>
            if h : t.1 = n then (C.mod n).smul (t.2.2.toFun (h.symm ▸ x)) (h ▸ t.2.1)
            else (C.mod n).zero)) = x)
  | 0, a, _ =>
    ⟨[], (fun _ h => by cases h), (fun n hlo hhi _ => by omega)⟩
  | m + 1, a, hfg => by
    have ⟨l, hmem, hsum⟩ := extract_finite_dual_basis C m a (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
    rcases hfg m (Nat.lt_succ_self m) with ⟨r, e, phi, hbasis⟩
    let extra : List (Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)) :=
      (List.finRange r).map (fun i => ⟨a + m, e i, phi i⟩)
    refine ⟨l ++ extra, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h1 | h2
      · have ⟨hlo, hhi⟩ := hmem t h1
        exact ⟨hlo, by omega⟩
      · rcases List.mem_map.mp h2 with ⟨i, _, hi⟩
        subst hi
        dsimp only; exact ⟨by omega, by omega⟩
    · intro n hlo hhi x
      rw [List.map_append, listSum_append]
      by_cases hnm : n = a + m
      · subst hnm
        have hl0 : listSum (C.mod (a + m)) (l.map (fun t =>
            if h : t.1 = a + m then (C.mod (a + m)).smul (t.2.2.toFun (h.symm ▸ x)) (h ▸ t.2.1)
            else (C.mod (a + m)).zero)) = (C.mod (a + m)).zero := by
          apply listSum_zero
          intro t ht
          have ⟨_, hlt⟩ := hmem t ht
          have hne : ¬ t.1 = a + m := by omega
          simp only [dif_neg hne]
        rw [hl0, (C.mod (a + m)).zero_add]
        have hextra :
            listSum (C.mod (a + m)) (extra.map (fun t =>
              if h : t.1 = a + m then (C.mod (a + m)).smul (t.2.2.toFun (h.symm ▸ x)) (h ▸ t.2.1)
              else (C.mod (a + m)).zero)) =
            finSum (C.mod (a + m)) (fun i => (C.mod (a + m)).smul ((phi i).toFun x) (e i)) := by
          dsimp only [extra]
          rw [List.map_map, listSum_eq_finSum]
          have hlen : (List.finRange r).length = r := List.length_finRange
          have hconv :
              finSum (C.mod (a + m)) (fun i : Fin (List.finRange r).length =>
                (C.mod (a + m)).smul ((phi ((List.finRange r).get i)).toFun x) (e ((List.finRange r).get i))) =
              finSum (C.mod (a + m)) (fun i : Fin r => (C.mod (a + m)).smul ((phi i).toFun x) (e i)) := by
            rw [finSum_cast (C.mod (a + m)) hlen]
            apply finSum_congr
            intro i
            have hget : (List.finRange r).get ⟨i.val, hlen.symm ▸ i.isLt⟩ = i := by
              apply Fin.ext; simp only [List.get_eq_getElem, List.getElem_finRange]; rfl
            rw [hget]
          rw [← hconv]
          apply finSum_congr
          intro i
          simp only [Function.comp, ↓reduceDIte]
        rw [hextra, hbasis x]
      · have hlt : n < a + m := by omega
        have he0 : listSum (C.mod n) (extra.map (fun t =>
            if h : t.1 = n then (C.mod n).smul (t.2.2.toFun (h.symm ▸ x)) (h ▸ t.2.1)
            else (C.mod n).zero)) = (C.mod n).zero := by
          apply listSum_zero
          intro t ht
          rcases List.mem_map.mp ht with ⟨i, _, hi⟩
          subst hi
          have hne : ¬ (a + (m : Int)) = n := by omega
          simp only [dif_neg hne]
        rw [he0, mod_add_zero]
        exact hsum n hlo hlt x

/-- Helper: double sum identity in tensor product C tensor D for finite lists. -/
private theorem pureTensor_listSum_left {R : CommRingData} {C D : ChainComplex R} {n p : Int}
    (l : List (C.mod p).carrier) (y : (D.mod (n - p)).carrier) :
    pureTensor (n := n) p (listSum (C.mod p) l) y =
    listSum (tensorMod C D n) (l.map (fun x => pureTensor (n := n) p x y)) := by
  induction l with
  | nil => exact Quot.sound (TensorRel.zero_left p y)
  | cons x xs ih =>
    dsimp only [listSum, List.map]
    rw [← ih]
    exact Quot.sound (TensorRel.add_left p x (listSum (C.mod p) xs) y)

private theorem pureTensor_listSum_right {R : CommRingData} {C D : ChainComplex R} {n p : Int}
    (x : (C.mod p).carrier) (l : List (D.mod (n - p)).carrier) :
    pureTensor (n := n) p x (listSum (D.mod (n - p)) l) =
    listSum (tensorMod C D n) (l.map (fun y => pureTensor (n := n) p x y)) := by
  induction l with
  | nil => exact Quot.sound (TensorRel.zero_right p x)
  | cons y ys ih =>
    dsimp only [listSum, List.map]
    rw [← ih]
    exact Quot.sound (TensorRel.add_right p x y (listSum (D.mod (n - p)) ys))

private theorem listSum_swap {R : CommRingData} (M : RMod R) {α β : Type}
    (la : List α) (lb : List β) (F : α -> β -> M.carrier) :
    listSum M (la.map (fun a => listSum M (lb.map (fun b => F a b)))) =
    listSum M (lb.map (fun b => listSum M (la.map (fun a => F a b)))) := by
  induction la with
  | nil =>
    dsimp only [List.map, listSum]
    symm
    exact listSum_zero M lb (fun _ => M.zero) (fun _ _ => rfl)
  | cons a as iha =>
    dsimp only [List.map, listSum]
    rw [iha]
    clear iha
    induction lb with
    | nil => exact M.zero_add M.zero
    | cons b bs ihb =>
      dsimp only [List.map, listSum]
      rw [← ihb]
      exact (mod_add_four M _ _ _ _).symm

private theorem listSum_neg {R : CommRingData} (M : RMod R) {α : Type}
    (l : List α) (g : α -> M.carrier) :
    M.neg (listSum M (l.map g)) = listSum M (l.map (fun a => M.neg (g a))) := by
  induction l with
  | nil => exact mod_neg_zero M
  | cons a as ih =>
    dsimp only [List.map, listSum]
    rw [mod_neg_add, ih]

private theorem listSum_add {R : CommRingData} (M : RMod R) {α : Type}
    (l : List α) (f g : α -> M.carrier) :
    listSum M (l.map (fun a => M.add (f a) (g a))) =
    M.add (listSum M (l.map f)) (listSum M (l.map g)) := by
  induction l with
  | nil => exact (M.zero_add M.zero).symm
  | cons a as ih =>
    dsimp only [List.map, listSum]
    rw [ih]
    exact mod_add_four M _ _ _ _

private theorem listSum_congr {R : CommRingData} (M : RMod R) {α : Type}
    (l : List α) (f g : α -> M.carrier) (h : ∀ a ∈ l, f a = g a) :
    listSum M (l.map f) = listSum M (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    dsimp only [List.map, listSum]
    rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

private theorem boundedFGProj_imp_stronglyDualizableCh {R : CommRingData} (C : ChainComplex R)
    (h : IsBoundedFGProj C) : StronglyDualizableCh C := by
  rcases h with ⟨⟨a, b, hbd⟩, hfg⟩
  let m : Nat := if a ≤ b then (b - a + 1).toNat else 0
  have hrange : ∀ n : Int, (n < a ∨ a + m ≤ n) -> ∀ x : (C.mod n).carrier, x = (C.mod n).zero := by
    intro n hn x
    apply hbd n
    by_cases hab : a ≤ b
    · have hm : (m : Int) = b - a + 1 := by
        dsimp only [m]; rw [if_pos hab]; omega
      omega
    · omega
  have ⟨l, _, hsum⟩ := extract_finite_dual_basis C m a (fun j _ => hfg (a + j))
  -- Extend hsum to ALL integers n!
  have hsum_all : ∀ (n : Int) (x : (C.mod n).carrier),
      listSum (C.mod n) (l.map (fun t =>
        if h : t.1 = n then (C.mod n).smul (t.2.2.toFun (h.symm ▸ x)) (h ▸ t.2.1)
        else (C.mod n).zero)) = x := by
    intro n x
    by_cases hlo : a ≤ n
    · by_cases hhi : n < a + m
      · exact hsum n hlo hhi x
      · have hx0 : x = (C.mod n).zero := hrange n (Or.inr (by omega)) x
        rw [hx0]
        apply listSum_zero
        intro t _
        by_cases ht : t.1 = n
        · simp only [dif_pos ht]
          have hc0 : (ht.symm ▸ (C.mod n).zero) = (C.mod t.1).zero := by subst ht; rfl
          rw [hc0, hom_map_zero, mod_zero_smul]
        · simp only [dif_neg ht]
    · have hx0 : x = (C.mod n).zero := hrange n (Or.inl (by omega)) x
      rw [hx0]
      apply listSum_zero
      intro t _
      by_cases ht : t.1 = n
      · simp only [dif_pos ht]
        have hc0 : (ht.symm ▸ (C.mod n).zero) = (C.mod t.1).zero := by subst ht; rfl
        rw [hc0, hom_map_zero, mod_zero_smul]
      · simp only [dif_neg ht]
  -- Define coevaluation element eta0 in (C tensor dualComplex C)_0
  let toDual : ∀ (p : Int), RModHom (C.mod p) (regMod R) -> ((dualComplex C).mod (0 - p)).carrier :=
    fun p phi => {
      toFun := fun x => phi.toFun ((by omega : -(0 - p) = p) ▸ x)
      map_add := fun x1 x2 => by
        have hc : ((by omega : -(0 - p) = p) ▸ (C.mod (-(0 - p))).add x1 x2) =
            (C.mod p).add ((by omega : -(0 - p) = p) ▸ x1) ((by omega : -(0 - p) = p) ▸ x2) :=
          (show ∀ (k : Int) (hk : k = p) (u v : (C.mod k).carrier), (hk ▸ (C.mod k).add u v) = (C.mod p).add (hk ▸ u) (hk ▸ v)
            from fun _ hk _ _ => by subst hk; rfl) (-(0 - p)) (by omega) x1 x2
        rw [hc, phi.map_add]
      map_smul := fun r x => by
        have hc : ((by omega : -(0 - p) = p) ▸ (C.mod (-(0 - p))).smul r x) =
            (C.mod p).smul r ((by omega : -(0 - p) = p) ▸ x) :=
          (show ∀ (k : Int) (hk : k = p) (u : (C.mod k).carrier), (hk ▸ (C.mod k).smul r u) = (C.mod p).smul r (hk ▸ u)
            from fun _ hk _ => by subst hk; rfl) (-(0 - p)) (by omega) x
        rw [hc, phi.map_smul]
    }
  let eta0 : (tensorMod C (dualComplex C) 0).carrier :=
    listSum (tensorMod C (dualComplex C) 0)
      (l.map (fun t => pureTensor (n := 0) t.1 t.2.1 (toDual t.1 t.2.2)))
  -- Key cycle property: d_0(eta0) = 0 in (C tensor dualComplex C)_{-1}
  have hd_eta0 : ((tensorComplex C (dualComplex C)).d 0).toFun eta0 =
      (tensorMod C (dualComplex C) (0 - 1)).zero := by
    dsimp only [eta0]
    rw [listSum_map ((tensorComplex C (dualComplex C)).d 0), List.map_map]
    dsimp only [Function.comp]
    change listSum (tensorMod C (dualComplex C) (0 - 1))
      (l.map (fun t => ((tensorComplex C (dualComplex C)).d 0).toFun
        (pureTensor (n := 0) t.1 t.2.1 (toDual t.1 t.2.2)))) = _
    have hsplit :
        listSum (tensorMod C (dualComplex C) (0 - 1))
          (l.map (fun t => ((tensorComplex C (dualComplex C)).d 0).toFun
            (pureTensor (n := 0) t.1 t.2.1 (toDual t.1 t.2.2)))) =
        (tensorMod C (dualComplex C) (0 - 1)).add
          (listSum (tensorMod C (dualComplex C) (0 - 1))
            (l.map (fun t => pureTensor (n := 0 - 1) (t.1 - 1) ((C.d t.1).toFun t.2.1)
              ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2))))
          (listSum (tensorMod C (dualComplex C) (0 - 1))
            (l.map (fun t => pureTensor (n := 0 - 1) t.1 (signAct t.1 (C.mod t.1) t.2.1)
              ((by omega : 0 - t.1 - 1 = 0 - 1 - t.1) ▸ ((dualComplex C).d (0 - t.1)).toFun (toDual t.1 t.2.2))))) := by
      rw [← listSum_add]
      apply listSum_congr
      intro t _
      dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
      exact congrArg (Quot.mk (TensorRel C (dualComplex C) (0 - 1))) (List.append_nil _)
    rw [hsplit]
    -- Show Term 1 + Term 2 = 0 by expanding d_C(t.2.1) via hsum_all and swapping sums!
    have hterm1 :
        listSum (tensorMod C (dualComplex C) (0 - 1))
          (l.map (fun t => pureTensor (n := 0 - 1) (t.1 - 1) ((C.d t.1).toFun t.2.1)
            ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2))) =
        listSum (tensorMod C (dualComplex C) (0 - 1))
          (l.map (fun s =>
            pureTensor (n := 0 - 1) s.1 s.2.1
              (listSum ((dualComplex C).mod (0 - 1 - s.1))
                (l.map (fun t =>
                  if h : t.1 - 1 = s.1 then
                    ((dualComplex C).mod (0 - 1 - s.1)).smul
                      (s.2.2.toFun (h ▸ (C.d t.1).toFun t.2.1))
                      ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2)
                  else ((dualComplex C).mod (0 - 1 - s.1)).zero))))) := by
      have hexp :
          listSum (tensorMod C (dualComplex C) (0 - 1))
            (l.map (fun t => pureTensor (n := 0 - 1) (t.1 - 1) ((C.d t.1).toFun t.2.1)
              ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2))) =
          listSum (tensorMod C (dualComplex C) (0 - 1))
            (l.map (fun t => listSum (tensorMod C (dualComplex C) (0 - 1))
              (l.map (fun s =>
                if h : s.1 = t.1 - 1 then
                  (tensorMod C (dualComplex C) (0 - 1)).smul
                    (s.2.2.toFun (h.symm ▸ (C.d t.1).toFun t.2.1))
                    (pureTensor (n := 0 - 1) s.1 s.2.1 ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2))
                else (tensorMod C (dualComplex C) (0 - 1)).zero)))) := by
        apply listSum_congr
        intro t _
        have hLHS : pureTensor (n := 0 - 1) (t.1 - 1) ((C.d t.1).toFun t.2.1) ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2) =
            listSum (tensorMod C (dualComplex C) (0 - 1)) (List.map (fun s =>
              pureTensor (n := 0 - 1) (t.1 - 1)
                (if h : s.1 = t.1 - 1 then (C.mod (t.1 - 1)).smul (s.2.2.toFun (h.symm ▸ (C.d t.1).toFun t.2.1)) (h ▸ s.2.1) else (C.mod (t.1 - 1)).zero)
                ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2)) l) := by
          have h1 := congrArg (fun z => pureTensor (n := 0 - 1) (t.1 - 1) z ((by omega : 0 - t.1 = 0 - 1 - (t.1 - 1)) ▸ toDual t.1 t.2.2)) (hsum_all (t.1 - 1) ((C.d t.1).toFun t.2.1)).symm
          rw [pureTensor_listSum_left, List.map_map] at h1
          exact h1
        rw [hLHS]
        apply listSum_congr
        intro s _
        dsimp only [Function.comp]
        by_cases hs : s.1 = t.1 - 1
        · simp only [dif_pos hs]
          have hpt_smul : ∀ (a b : Int) (hab : a = b) (r : R.α) (x : (C.mod a).carrier)
              (h1 : 0 - t.1 = 0 - 1 - b) (h2 : 0 - t.1 = 0 - 1 - a),
              pureTensor (n := 0 - 1) b ((C.mod b).smul r (hab ▸ x)) (h1 ▸ toDual t.1 t.2.2) =
              (tensorMod C (dualComplex C) (0 - 1)).smul r (pureTensor (n := 0 - 1) a x (h2 ▸ toDual t.1 t.2.2)) := by
            intro a b hab r x h1 h2; subst hab; rfl
          exact hpt_smul s.1 (t.1 - 1) hs _ s.2.1 (by omega) (by omega)
        · simp only [dif_neg hs]
          exact Quot.sound (TensorRel.zero_left _ _)
      rw [hexp, listSum_swap]
      apply listSum_congr
      intro s _
      rw [pureTensor_listSum_right, List.map_map]
      apply listSum_congr
      intro t _
      dsimp only [Function.comp]
      by_cases h : t.1 - 1 = s.1
      · have hs : s.1 = t.1 - 1 := h.symm
        simp only [dif_pos h, dif_pos hs]
        exact Quot.sound (TensorRel.smul_bilin s.1 _ _ _)
      · have hs : ¬ s.1 = t.1 - 1 := fun e => h e.symm
        simp only [dif_neg h, dif_neg hs]
        exact (Quot.sound (TensorRel.zero_right s.1 s.2.1)).symm
    rw [hterm1, ← listSum_add]
    apply listSum_zero
    intro s _
    -- For each s, show the two pure tensors cancel!
    have hneg_move :
        pureTensor (n := 0 - 1) s.1 (signAct s.1 (C.mod s.1) s.2.1)
          ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2)) =
        pureTensor (n := 0 - 1) s.1 s.2.1
          (signAct s.1 ((dualComplex C).mod (0 - 1 - s.1))
            ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))) := by
      dsimp only [signAct]; split
      · rfl
      · have h1 : (tensorMod C (dualComplex C) (0 - 1)).add
            (pureTensor (n := 0 - 1) s.1 ((C.mod s.1).neg s.2.1)
              ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2)))
            (pureTensor (n := 0 - 1) s.1 s.2.1
              ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))) =
            (tensorMod C (dualComplex C) (0 - 1)).zero := by
          have ha := (Quot.sound (TensorRel.add_left (C := C) (D := dualComplex C) (n := 0 - 1) s.1
            ((C.mod s.1).neg s.2.1) s.2.1
            ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2)))).symm
          rw [(C.mod s.1).add_left_neg] at ha
          exact ha.trans (Quot.sound (TensorRel.zero_left _ _))
        have hR : (tensorMod C (dualComplex C) (0 - 1)).add
            (pureTensor (n := 0 - 1) s.1 s.2.1
              (((dualComplex C).mod (0 - 1 - s.1)).neg
                ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))))
            (pureTensor (n := 0 - 1) s.1 s.2.1
              ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))) =
            (tensorMod C (dualComplex C) (0 - 1)).zero := by
          have ha := (Quot.sound (TensorRel.add_right (C := C) (D := dualComplex C) (n := 0 - 1) s.1
            s.2.1 (((dualComplex C).mod (0 - 1 - s.1)).neg
              ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2)))
            ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2)))).symm
          rw [((dualComplex C).mod (0 - 1 - s.1)).add_left_neg] at ha
          exact ha.trans (Quot.sound (TensorRel.zero_right _ _))
        exact (mod_neg_eq_of_add_eq_zero (tensorMod C (dualComplex C) (0 - 1)) h1).trans
          (mod_neg_eq_of_add_eq_zero (tensorMod C (dualComplex C) (0 - 1)) hR).symm
    rw [hneg_move]
    have hcombine := (Quot.sound (TensorRel.add_right (C := C) (D := dualComplex C) (n := 0 - 1) s.1 s.2.1
      (listSum ((dualComplex C).mod (0 - 1 - s.1))
        (l.map (fun (t : Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)) =>
          if h : t.1 - 1 = s.1 then
            ((dualComplex C).mod (0 - 1 - s.1)).smul
              (s.2.2.toFun (h ▸ (C.d t.1).toFun t.2.1))
              ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2)
          else ((dualComplex C).mod (0 - 1 - s.1)).zero)))
      (signAct s.1 ((dualComplex C).mod (0 - 1 - s.1))
        ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))))).symm
    refine hcombine.trans ?_
    have hfun_zero :
        ((dualComplex C).mod (0 - 1 - s.1)).add
          (listSum ((dualComplex C).mod (0 - 1 - s.1))
            (l.map (fun (t : Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)) =>
              if h : t.1 - 1 = s.1 then
                ((dualComplex C).mod (0 - 1 - s.1)).smul
                  (s.2.2.toFun (h ▸ (C.d t.1).toFun t.2.1))
                  ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2)
              else ((dualComplex C).mod (0 - 1 - s.1)).zero)))
          (signAct s.1 ((dualComplex C).mod (0 - 1 - s.1))
            ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))) =
        ((dualComplex C).mod (0 - 1 - s.1)).zero := by
      apply hom_ext
      intro x
      dsimp only [dualComplex, dualMod, addHom, zeroHom]
      -- Evaluate the listSum at x: equals s.2.2(d_C(x))
      have heval_sum :
          (listSum (dualMod (C.mod (-(0 - 1 - s.1))))
            (l.map (fun (t : Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)) =>
              if h : t.1 - 1 = s.1 then
                (dualMod (C.mod (-(0 - 1 - s.1)))).smul
                  (s.2.2.toFun (h ▸ (C.d t.1).toFun t.2.1))
                  ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2)
              else (dualMod (C.mod (-(0 - 1 - s.1)))).zero))).toFun x =
          s.2.2.toFun ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun x) := by
        let evX : RModHom (dualMod (C.mod (-(0 - 1 - s.1)))) (regMod R) :=
          { toFun := fun f => f.toFun x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
        change evX.toFun _ = _
        rw [listSum_map evX, List.map_map]
        have hx_exp := hsum_all (-(0 - 1 - s.1)) x
        have hd_x : (C.d (-(0 - 1 - s.1))).toFun x =
            listSum (C.mod (-(0 - 1 - s.1) - 1))
              (l.map (fun t =>
                if h : t.1 = -(0 - 1 - s.1) then
                  (C.mod (-(0 - 1 - s.1) - 1)).smul (t.2.2.toFun (h.symm ▸ x)) ((C.d (-(0 - 1 - s.1))).toFun (h ▸ t.2.1))
                else (C.mod (-(0 - 1 - s.1) - 1)).zero)) := by
          have hdx := congrArg (C.d (-(0 - 1 - s.1))).toFun hx_exp.symm
          rw [hdx, listSum_map (C.d (-(0 - 1 - s.1))), List.map_map]
          apply listSum_congr
          intro t _
          dsimp only [Function.comp]
          by_cases h : t.1 = -(0 - 1 - s.1)
          · simp only [dif_pos h, (C.d _).map_smul]
          · simp only [dif_neg h, hom_map_zero]
        have hs_d : s.2.2.toFun ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun x) =
            listSum (regMod R)
              (l.map (fun t =>
                if h : t.1 = -(0 - 1 - s.1) then
                  R.mul (t.2.2.toFun (h.symm ▸ x))
                    (s.2.2.toFun ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun (h ▸ t.2.1)))
                else R.zero)) := by
          rw [hd_x]
          let castHom : RModHom (C.mod (-(0 - 1 - s.1) - 1)) (C.mod s.1) :=
            { toFun := fun u => (by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ u
              map_add := fun u1 u2 =>
                (show ∀ (k : Int) (hk : k = s.1) (v1 v2 : (C.mod k).carrier),
                  (hk ▸ (C.mod k).add v1 v2) = (C.mod s.1).add (hk ▸ v1) (hk ▸ v2)
                  from fun _ hk _ _ => by subst hk; rfl) (-(0 - 1 - s.1) - 1) (by omega) u1 u2
              map_smul := fun r u =>
                (show ∀ (k : Int) (hk : k = s.1) (v : (C.mod k).carrier),
                  (hk ▸ (C.mod k).smul r v) = (C.mod s.1).smul r (hk ▸ v)
                  from fun _ hk _ => by subst hk; rfl) (-(0 - 1 - s.1) - 1) (by omega) u }
          change (RModHom.comp s.2.2 castHom).toFun _ = _
          rw [listSum_map (RModHom.comp s.2.2 castHom), List.map_map]
          apply listSum_congr
          intro t _
          dsimp only [Function.comp, RModHom.comp, castHom]
          by_cases h : t.1 = -(0 - 1 - s.1)
          · simp only [dif_pos h]
            have hc : ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.mod (-(0 - 1 - s.1) - 1)).smul (t.2.2.toFun (h.symm ▸ x)) ((C.d (-(0 - 1 - s.1))).toFun (h ▸ t.2.1))) =
                (C.mod s.1).smul (t.2.2.toFun (h.symm ▸ x)) ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun (h ▸ t.2.1)) :=
              (show ∀ (k : Int) (hk : k = s.1) (r : R.α) (u : (C.mod k).carrier),
                (hk ▸ (C.mod k).smul r u) = (C.mod s.1).smul r (hk ▸ u)
                from fun _ hk _ _ => by subst hk; rfl) (-(0 - 1 - s.1) - 1) (by omega) _ _
            rw [hc, s.2.2.map_smul]
          · simp only [dif_neg h]
            have hc0 : ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.mod (-(0 - 1 - s.1) - 1)).zero) = (C.mod s.1).zero :=
              (show ∀ (k : Int) (hk : k = s.1), (hk ▸ (C.mod k).zero) = (C.mod s.1).zero
                from fun _ hk => by subst hk; rfl) (-(0 - 1 - s.1) - 1) (by omega)
            rw [hc0, hom_map_zero]
        rw [hs_d]
        apply listSum_congr
        intro t _
        dsimp only [Function.comp, evX]
        by_cases h1 : t.1 - 1 = s.1
        · have h2 : t.1 = -(0 - 1 - s.1) := by omega
          simp only [dif_pos h1, dif_pos h2]
          dsimp only [dualMod, smulHom]
          rw [R.mul_comm]
          have hphi : (((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2) : RModHom (C.mod (-(0 - 1 - s.1))) (regMod R)).toFun x =
              t.2.2.toFun (h2.symm ▸ x) :=
            (show ∀ (k : Int) (hk : 0 - t.1 = k) (h2' : t.1 = -k),
              ((hk ▸ toDual t.1 t.2.2 : RModHom (C.mod (-k)) (regMod R)).toFun) =
              fun y => t.2.2.toFun (h2'.symm ▸ y)
              from fun _ hk _ => by subst hk; rfl) (0 - 1 - s.1) (by omega) h2 |> fun he => congrFun he x
          have harg : (h1 ▸ (C.d t.1).toFun t.2.1) =
              ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun (h2 ▸ t.2.1)) :=
            (show ∀ (k : Int) (hk : t.1 = k) (h1' : t.1 - 1 = s.1) (h3' : k - 1 = s.1),
              (h1' ▸ (C.d t.1).toFun t.2.1) = (h3' ▸ (C.d k).toFun (hk ▸ t.2.1))
              from fun _ hk _ _ => by subst hk; rfl) (-(0 - 1 - s.1)) h2 h1 (by omega)
          rw [hphi, harg]
        · have h2 : ¬ t.1 = -(0 - 1 - s.1) := by omega
          simp only [dif_neg h1, dif_neg h2]; rfl
      -- Evaluate the second term at x: equals - s.2.2(d_C(x))
      have heval_d :
          (signAct s.1 (dualMod (C.mod (-(0 - 1 - s.1))))
            ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))).toFun x =
          R.neg (s.2.2.toFun ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun x)) := by
        have hstep : ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2) :
            RModHom (C.mod (-(0 - 1 - s.1))) (regMod R)).toFun x =
            R.neg (signAct (0 - s.1) (regMod R) (s.2.2.toFun ((by omega : -(0 - 1 - s.1) - 1 = s.1) ▸ (C.d (-(0 - 1 - s.1))).toFun x))) :=
          (show ∀ (k : Int) (hk : 0 - s.1 - 1 = k) (hm : -k - 1 = s.1),
            ((hk ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2) : RModHom (C.mod (-k)) (regMod R)).toFun) =
            fun y => R.neg (signAct (0 - s.1) (regMod R) (s.2.2.toFun (hm ▸ (C.d (-k)).toFun y)))
            from fun _ hk hm => by
              subst hk
              funext y
              dsimp only [dualComplex, toDual]
              congr 3
              exact (show ∀ (a b : Int) (h1 : a = b) (z : (C.mod a).carrier) (h2 : b = s.1) (h3 : a = s.1),
                (h2 ▸ (h1 ▸ z)) = (h3 ▸ z)
                from fun _ _ h1 _ _ _ => by subst h1; rfl) (-(0 - s.1 - 1) - 1) (-(0 - s.1)) (by omega) ((C.d (-(0 - s.1 - 1))).toFun y) (by omega) hm)
            (0 - 1 - s.1) (by omega) (by omega) |> fun he => congrFun he x
        have hsign_eval : ∀ (z : (dualMod (C.mod (-(0 - 1 - s.1)))).carrier),
            (signAct s.1 (dualMod (C.mod (-(0 - 1 - s.1)))) z).toFun x =
            if s.1 % 2 = 0 then z.toFun x else R.neg (z.toFun x) := by
          intro z; dsimp only [signAct]; split <;> rfl
        rw [hsign_eval, hstep]
        by_cases hp : s.1 % 2 = 0
        · have hp' : (0 - s.1) % 2 = 0 := by omega
          simp only [if_pos hp]
          dsimp only [signAct]
          simp only [if_pos hp']
        · have hp' : ¬ (0 - s.1) % 2 = 0 := by omega
          simp only [if_neg hp]
          dsimp only [signAct]
          simp only [if_neg hp', ring_neg_neg]
      change R.add
        ((listSum (dualMod (C.mod (-(0 - 1 - s.1))))
          (l.map (fun (t : Σ p : Int, (C.mod p).carrier × RModHom (C.mod p) (regMod R)) =>
            if h : t.1 - 1 = s.1 then
              (dualMod (C.mod (-(0 - 1 - s.1)))).smul
                (s.2.2.toFun (h ▸ (C.d t.1).toFun t.2.1))
                ((by omega : 0 - t.1 = 0 - 1 - s.1) ▸ toDual t.1 t.2.2)
            else (dualMod (C.mod (-(0 - 1 - s.1)))).zero))).toFun x)
        ((signAct s.1 (dualMod (C.mod (-(0 - 1 - s.1))))
          ((by omega : 0 - s.1 - 1 = 0 - 1 - s.1) ▸ ((dualComplex C).d (0 - s.1)).toFun (toDual s.1 s.2.2))).toFun x) = R.zero
      rw [heval_sum, heval_d, ring_add_right_neg]
    rw [hfun_zero]
    exact Quot.sound (TensorRel.zero_right _ _)
  -- Build coevaluation chain map eta : unitComplex R -> C tensor dualComplex C
  let eta : ChainMap (unitComplex R) (tensorComplex C (dualComplex C)) := {
    f := fun n =>
      if h : n = 0 then
        { toFun := fun r => (tensorMod C (dualComplex C) n).smul
            ((show ((unitComplex R).mod n).carrier = R.α from by subst h; rfl) ▸ r)
            (h.symm ▸ eta0)
          map_add := fun r1 r2 => by subst h; exact (tensorMod C (dualComplex C) 0).add_smul r1 r2 eta0
          map_smul := fun s r => by subst h; exact (tensorMod C (dualComplex C) 0).mul_smul s r eta0 }
      else
        zeroHom ((unitComplex R).mod n) (tensorMod C (dualComplex C) n)
    comm := fun n r => by
      by_cases h : n = 0
      · subst h
        simp only [↓reduceDIte]
        have hne : ¬ (0 - 1 : Int) = 0 := by omega
        simp only [dif_neg hne]
        dsimp only [zeroHom]
        rw [((tensorComplex C (dualComplex C)).d 0).map_smul, hd_eta0, mod_smul_zero]
      · simp only [dif_neg h]
        dsimp only [zeroHom]
        by_cases h1 : n - 1 = 0
        · have hn1 : n = 1 := by omega
          subst hn1
          have hdz : ((tensorComplex C (dualComplex C)).d 1).toFun (tensorMod C (dualComplex C) 1).zero =
              (tensorMod C (dualComplex C) (1 - 1)).zero := hom_map_zero _
          rw [hdz]
          simp only [dif_pos h1]
          exact (mod_zero_smul (tensorMod C (dualComplex C) (1 - 1)) _).symm
        · simp only [dif_neg h1]
          exact hom_map_zero _
  }
  refine ⟨dualComplex C, eta, dualEval C, ?_, ?_⟩
  · -- Left triangle = ChainMap.id C
    apply chainMap_ext
    intro n x
    dsimp only [leftTriangleMap, ChainMap.id, RModHom.id]
    have heta1 : (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = eta0 := by
      dsimp only [eta]
      simp only [↓reduceDIte]
      exact (tensorMod C (dualComplex C) 0).one_smul eta0
    rw [heta1]
    dsimp only [eta0]
    rw [listSum_map (leftTriangleEval (dualEval C) n x), List.map_map]
    refine (listSum_congr (C.mod n) l _ _ ?_).trans (hsum_all n x)
    intro t _
    dsimp only [Function.comp, leftTriangleEval, tensorLift, pureTensor, evalTensorRaw]
    rw [mod_add_zero]
    by_cases ht : t.1 = n
    · simp only [dif_pos ht]
      congr 1
      dsimp only [dualEval, tensorLift, pureTensor, toDual]
      simp only [↓reduceDIte]
      dsimp only [evalTensorRaw]
      change R.add _ R.zero = _
      rw [ring_add_zero]
      congr 1
      have hcast3 : ∀ (a b c : Int) (h1 : c = a) (h2 : a = b) (h3 : b = t.1) (h4 : c = t.1) (z : (C.mod c).carrier),
          (h3 ▸ (h2 ▸ (h1 ▸ z))) = (h4 ▸ z) := by
        intro a b c h1 h2 h3 h4 z; subst h1; subst h2; subst h3; rfl
      exact hcast3 (0 - (0 - t.1)) (-(0 - t.1)) n (by omega) (by omega) (by omega) ht.symm x
    · simp only [dif_neg ht]
  · -- Right triangle = ChainMap.id (dualComplex C)
    apply chainMap_ext
    intro n psi
    apply hom_ext
    intro x
    dsimp only [rightTriangleMap, leftTriangleMap, ChainMap.id, RModHom.id]
    have heta1 : (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = eta0 := by
      dsimp only [eta]
      simp only [↓reduceDIte]
      exact (tensorMod C (dualComplex C) 0).one_smul eta0
    change ((leftTriangleEval (ChainMap.comp (dualEval C) (tensorSymm C (dualComplex C))) n psi).toFun
      ((tensorSymmHom C (dualComplex C) 0).toFun ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)))).toFun x = psi.toFun x
    rw [heta1]
    dsimp only [eta0]
    rw [listSum_map (tensorSymmHom C (dualComplex C) 0),
        listSum_map (leftTriangleEval (ChainMap.comp (dualEval C) (tensorSymm C (dualComplex C))) n psi),
        List.map_map, List.map_map]
    let evX : RModHom ((dualComplex C).mod n) (regMod R) :=
      { toFun := fun f => f.toFun x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    change evX.toFun _ = psi.toFun x
    rw [listSum_map evX, List.map_map]
    have hpsi := congrArg psi.toFun (hsum_all (-n) x).symm
    rw [hpsi, listSum_map psi, List.map_map]
    apply listSum_congr
    intro t _
    dsimp only [Function.comp, evX]
    have hsymm_t : (tensorSymmHom C (dualComplex C) 0).toFun (pureTensor (n := 0) t.1 t.2.1 (toDual t.1 t.2.2)) =
        pureTensor (n := 0) (0 - t.1) (signAct (t.1 * (0 - t.1)) ((dualComplex C).mod (0 - t.1)) (toDual t.1 t.2.2))
          ((by omega : t.1 = 0 - (0 - t.1)) ▸ t.2.1) := by
      dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
      exact congrArg (Quot.mk (TensorRel (dualComplex C) C 0)) (List.append_nil _)
    rw [hsymm_t]
    dsimp only [leftTriangleEval, tensorLift, pureTensor, evalTensorRaw]
    change R.add _ R.zero = _
    rw [ring_add_zero]
    by_cases ht : 0 - t.1 = n
    · have ht' : t.1 = -n := by omega
      simp only [dif_pos ht, dif_pos ht']
      rw [psi.map_smul]
      dsimp only [dualComplex, dualMod, smulHom]
      rw [R.mul_comm]
      -- Compute the two factors; Koszul signs (-1)^{t.1*(0-t.1)} and (-1)^{(0-n)*n} cancel!
      have heval_eps :
          ((ChainMap.comp (dualEval C) (tensorSymm C (dualComplex C))).f 0).toFun
            (pureTensor (n := 0) (0 - (0 - t.1)) ((by omega : t.1 = 0 - (0 - t.1)) ▸ t.2.1)
              ((by omega : 0 - (0 - (0 - t.1)) = n) ▸ psi)) =
          signAct (t.1 * n) (regMod R) (psi.toFun (ht' ▸ t.2.1)) := by
        dsimp only [ChainMap.comp, RModHom.comp]
        have hs2 : (tensorSymm C (dualComplex C)).f 0 = tensorSymmHom C (dualComplex C) 0 := rfl
        rw [hs2]
        have hstep1 : (tensorSymmHom C (dualComplex C) 0).toFun
            (pureTensor (n := 0) (0 - (0 - t.1)) ((by omega : t.1 = 0 - (0 - t.1)) ▸ t.2.1)
              ((by omega : 0 - (0 - (0 - t.1)) = n) ▸ psi)) =
            pureTensor (n := 0) (0 - (0 - (0 - t.1)))
              (signAct ((0 - (0 - t.1)) * (0 - (0 - (0 - t.1)))) ((dualComplex C).mod (0 - (0 - (0 - t.1))))
                ((by omega : 0 - (0 - (0 - t.1)) = n) ▸ psi))
              ((by omega : 0 - (0 - t.1) = 0 - (0 - (0 - (0 - t.1)))) ▸ ((by omega : t.1 = 0 - (0 - t.1)) ▸ t.2.1)) := by
          dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel (dualComplex C) C 0)) (List.append_nil _)
        rw [hstep1]
        dsimp only [dualEval, tensorLift, pureTensor]
        simp only [↓reduceDIte]
        dsimp only [evalTensorRaw]
        change R.add _ R.zero = _
        rw [ring_add_zero]
        have hmod_s : ((0 - (0 - t.1)) * (0 - (0 - (0 - t.1)))) % 2 = (t.1 * n) % 2 := by
          have heq : (0 - (0 - t.1)) * (0 - (0 - (0 - t.1))) = t.1 * n := by
            have h1 : 0 - (0 - t.1) = t.1 := by omega
            have h2 : 0 - t.1 = n := ht
            rw [h1, h2]
          rw [heq]
        rw [signAct_mod hmod_s]
        have hcast_psi : ∀ (k : Int) (hk : k = n) (harg : 0 - k = -k) (h1 : t.1 = 0 - (0 - t.1))
            (h2 : 0 - (0 - t.1) = 0 - k),
            (signAct (t.1 * n) ((dualComplex C).mod k) (hk ▸ psi)).toFun (harg ▸ (h2 ▸ (h1 ▸ t.2.1))) =
            signAct (t.1 * n) (regMod R) (psi.toFun (ht' ▸ t.2.1)) := by
          intro k hk harg h1 h2
          subst hk
          have harg_eq : (harg ▸ (h2 ▸ (h1 ▸ t.2.1))) = (ht' ▸ t.2.1) :=
            (show ∀ (a b c d : Int) (e1 : a = b) (e2 : b = c) (e3 : c = d) (e4 : a = d) (z : (C.mod a).carrier),
              (e3 ▸ (e2 ▸ (e1 ▸ z))) = (e4 ▸ z) from fun _ _ _ _ e1 e2 e3 _ _ => by subst e1; subst e2; subst e3; rfl)
              t.1 (0 - (0 - t.1)) (0 - k) (-k) h1 h2 harg ht' t.2.1
          rw [harg_eq]
          dsimp only [signAct]; split <;> rfl
        exact hcast_psi (0 - (0 - (0 - t.1))) (by omega) (by omega) (by omega) (by omega)
      dsimp only [pureTensor] at heval_eps
      rw [heval_eps]
      have hcast_dual :
          (ht ▸ signAct (t.1 * (0 - t.1)) ((dualComplex C).mod (0 - t.1)) (toDual t.1 t.2.2)).toFun x =
          signAct (t.1 * n) (regMod R) (t.2.2.toFun (ht'.symm ▸ x)) := by
        have h1 : (ht ▸ signAct (t.1 * (0 - t.1)) ((dualComplex C).mod (0 - t.1)) (toDual t.1 t.2.2)) =
            signAct (t.1 * n) ((dualComplex C).mod n) (ht ▸ toDual t.1 t.2.2) := by
          subst ht; rfl
        rw [h1]
        have h2 : (ht ▸ toDual t.1 t.2.2 : RModHom (C.mod (-n)) (regMod R)).toFun x =
            t.2.2.toFun (ht'.symm ▸ x) := by
          subst ht; rfl
        dsimp only [signAct]; split
        · exact h2
        · dsimp only [dualMod, negHom]; rw [h2]
      rw [hcast_dual]
      dsimp only [signAct]
      split
      · rfl
      · rw [ring_mul_neg, ring_neg_mul, ring_neg_neg]
    · have ht' : ¬ t.1 = -n := by omega
      simp only [dif_neg ht, dif_neg ht']
      exact (hom_map_zero psi).symm

private theorem part1_characterization (R : CommRingData) (C : ChainComplex R) :
    StronglyDualizableCh C ↔ IsBoundedFGProj C :=
  ⟨stronglyDualizableCh_imp_boundedFGProj C, boundedFGProj_imp_stronglyDualizableCh C⟩

/-! ## Section 5: Part 2 (<=) — Homotopy Invariance of Strong Dualizability in Ho(Ch(R)) -/

/-- Functorial action (f tensor g) : C tensor D -> C' tensor D'. -/
private def tensorMapHom {R : CommRingData} {C C' D D' : ChainComplex R}
    (f : ChainMap C C') (g : ChainMap D D') (n : Int) :
    RModHom (tensorMod C D n) (tensorMod C' D' n) :=
  tensorLift (C := C) (D := D) (n := n) (W := tensorMod C' D' n)
    (fun p c d => pureTensor (n := n) p ((f.f p).toFun c) ((g.f (n - p)).toFun d))
    (fun p c1 c2 d => by rw [(f.f p).map_add]; exact Quot.sound (TensorRel.add_left _ _ _ _))
    (fun p c d1 d2 => by rw [(g.f (n - p)).map_add]; exact Quot.sound (TensorRel.add_right _ _ _ _))
    (fun p r c d => by rw [(f.f p).map_smul]; rfl)
    (fun p r c d => by rw [(g.f (n - p)).map_smul]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm)
    (fun p d => by rw [hom_map_zero]; exact Quot.sound (TensorRel.zero_left _ _))
    (fun p c => by rw [hom_map_zero]; exact Quot.sound (TensorRel.zero_right _ _))

private def tensorMap {R : CommRingData} {C C' D D' : ChainComplex R}
    (f : ChainMap C C') (g : ChainMap D D') :
    ChainMap (tensorComplex C D) (tensorComplex C' D') where
  f n := tensorMapHom f g n
  comm n z := by
    induction z using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        have h1 : ((tensorComplex C' D').d n).toFun ((tensorMapHom f g n).toFun (tensorMod C D n).zero) =
            (tensorMod C' D' (n - 1)).zero := by
          rw [hom_map_zero (tensorMapHom f g n), hom_map_zero ((tensorComplex C' D').d n)]
        have h2 : (tensorMapHom f g (n - 1)).toFun (((tensorComplex C D).d n).toFun (tensorMod C D n).zero) =
            (tensorMod C' D' (n - 1)).zero := by
          rw [hom_map_zero ((tensorComplex C D).d n), hom_map_zero (tensorMapHom f g (n - 1))]
        exact h1.trans h2.symm
      | cons t ts ih =>
        rcases t with ⟨p, c, d⟩
        have hcons : Quot.mk (TensorRel C D n) (⟨p, c, d⟩ :: ts) =
            (tensorMod C D n).add (pureTensor p c d) (Quot.mk (TensorRel C D n) ts) := rfl
        rw [hcons, (tensorMapHom f g n).map_add, ((tensorComplex C' D').d n).map_add,
            ((tensorComplex C D).d n).map_add, (tensorMapHom f g (n - 1)).map_add, ih]
        congr 1
        have hL1 : (tensorMapHom f g n).toFun (pureTensor p c d) =
            pureTensor (n := n) p ((f.f p).toFun c) ((g.f (n - p)).toFun d) := by
          dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C' D' n)) (List.append_nil _)
        have hL2 : ((tensorComplex C' D').d n).toFun (pureTensor p ((f.f p).toFun c) ((g.f (n - p)).toFun d)) =
            (tensorMod C' D' (n - 1)).add
              (pureTensor (p - 1) ((C'.d p).toFun ((f.f p).toFun c)) ((by omega : n - p = n - 1 - (p - 1)) ▸ (g.f (n - p)).toFun d))
              (pureTensor p (signAct p (C'.mod p) ((f.f p).toFun c)) ((by omega : n - p - 1 = n - 1 - p) ▸ (D'.d (n - p)).toFun ((g.f (n - p)).toFun d))) := by
          dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C' D' (n - 1))) (List.append_nil _)
        have hR1 : ((tensorComplex C D).d n).toFun (pureTensor p c d) =
            (tensorMod C D (n - 1)).add
              (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : n - p = n - 1 - (p - 1)) ▸ d))
              (pureTensor p (signAct p (C.mod p) c) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d)) := by
          dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C D (n - 1))) (List.append_nil _)
        rw [hL1, hL2, hR1, (tensorMapHom f g (n - 1)).map_add]
        have hRa : (tensorMapHom f g (n - 1)).toFun (pureTensor (p - 1) ((C.d p).toFun c) ((by omega : n - p = n - 1 - (p - 1)) ▸ d)) =
            pureTensor (n := n - 1) (p - 1) ((f.f (p - 1)).toFun ((C.d p).toFun c))
              ((g.f (n - 1 - (p - 1))).toFun ((by omega : n - p = n - 1 - (p - 1)) ▸ d)) := by
          dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C' D' (n - 1))) (List.append_nil _)
        have hRb : (tensorMapHom f g (n - 1)).toFun (pureTensor p (signAct p (C.mod p) c) ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d)) =
            pureTensor (n := n - 1) p ((f.f p).toFun (signAct p (C.mod p) c))
              ((g.f (n - 1 - p)).toFun ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d)) := by
          dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw]
          exact congrArg (Quot.mk (TensorRel C' D' (n - 1))) (List.append_nil _)
        rw [hRa, hRb, f.comm p c, signAct_map p (f.f p) c, g.comm (n - p) d]
        have hcg1 : ((by omega : n - p = n - 1 - (p - 1)) ▸ (g.f (n - p)).toFun d) =
            (g.f (n - 1 - (p - 1))).toFun ((by omega : n - p = n - 1 - (p - 1)) ▸ d) :=
          (show ∀ (k : Int) (hk : n - p = k), (hk ▸ (g.f (n - p)).toFun d) = (g.f k).toFun (hk ▸ d)
            from fun _ hk => by subst hk; rfl) (n - 1 - (p - 1)) (by omega)
        have hcg2 : ((by omega : n - p - 1 = n - 1 - p) ▸ (g.f (n - p - 1)).toFun ((D.d (n - p)).toFun d)) =
            (g.f (n - 1 - p)).toFun ((by omega : n - p - 1 = n - 1 - p) ▸ (D.d (n - p)).toFun d) :=
          (show ∀ (k : Int) (hk : n - p - 1 = k),
            (hk ▸ (g.f (n - p - 1)).toFun ((D.d (n - p)).toFun d)) = (g.f k).toFun (hk ▸ (D.d (n - p)).toFun d)
            from fun _ hk => by subst hk; rfl) (n - 1 - p) (by omega)
        rw [hcg1, hcg2]

private theorem stronglyDualizableHo_of_homotopyEquiv {R : CommRingData} {C P : ChainComplex R}
    (hP : StronglyDualizableCh P) (heq : ChainHomotopyEquiv C P) :
    StronglyDualizableHo C := by
  rcases hP with ⟨D, etaP, epsP, hLP, hRP⟩
  rcases heq with ⟨f, g, hgf, hfg⟩
  let etaC : ChainMap (unitComplex R) (tensorComplex C D) :=
    ChainMap.comp (tensorMap g (ChainMap.id D)) etaP
  let epsC : ChainMap (tensorComplex D C) (unitComplex R) :=
    ChainMap.comp epsP (tensorMap (ChainMap.id D) f)
  refine ⟨D, etaC, epsC, ?_, ?_⟩
  · -- leftTriangleMap etaC epsC = g o f ≃ id_C
    have hEq : leftTriangleMap etaC epsC = ChainMap.comp g f := by
      apply chainMap_ext
      intro n x
      have hLP_fx : (leftTriangleEval epsP n ((f.f n).toFun x)).toFun
          ((etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)) = (f.f n).toFun x :=
        congrArg (fun (m : ChainMap P P) => (m.f n).toFun ((f.f n).toFun x)) hLP
      dsimp only [leftTriangleMap, ChainMap.comp, RModHom.comp, etaC]
      rw [← hLP_fx]
      generalize (etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q
      induction q using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          have h1 : (tensorMapHom g (ChainMap.id D) 0).toFun (tensorMod P D 0).zero = (tensorMod C D 0).zero :=
            hom_map_zero _
          have h2 : (leftTriangleEval epsC n x).toFun (tensorMod C D 0).zero = (C.mod n).zero := hom_map_zero _
          have h3 : (leftTriangleEval epsP n ((f.f n).toFun x)).toFun (tensorMod P D 0).zero = (P.mod n).zero := hom_map_zero _
          change (leftTriangleEval epsC n x).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun (tensorMod P D 0).zero) =
            (g.f n).toFun ((leftTriangleEval epsP n ((f.f n).toFun x)).toFun (tensorMod P D 0).zero)
          rw [h1, h2, h3, hom_map_zero]
        | cons t ts ih =>
          rcases t with ⟨p, c, d⟩
          have hcons : Quot.mk (TensorRel P D 0) (⟨p, c, d⟩ :: ts) =
              (tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts) := rfl
          rw [hcons]
          change (leftTriangleEval epsC n x).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun ((tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts))) =
            (g.f n).toFun ((leftTriangleEval epsP n ((f.f n).toFun x)).toFun ((tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts)))
          change (leftTriangleEval epsC n x).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun (Quot.mk (TensorRel P D 0) ts)) =
            (g.f n).toFun ((leftTriangleEval epsP n ((f.f n).toFun x)).toFun (Quot.mk (TensorRel P D 0) ts)) at ih
          rw [(tensorMapHom g (ChainMap.id D) 0).map_add, (leftTriangleEval epsC n x).map_add,
              (leftTriangleEval epsP n ((f.f n).toFun x)).map_add, (g.f n).map_add, ih]
          congr 1
          have htm : (tensorMapHom g (ChainMap.id D) 0).toFun (pureTensor p c d) =
              pureTensor (n := 0) p ((g.f p).toFun c) d := by
            dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw, ChainMap.id, RModHom.id]
            exact congrArg (Quot.mk (TensorRel C D 0)) (List.append_nil _)
          rw [htm]
          dsimp only [leftTriangleEval, tensorLift, pureTensor, evalTensorRaw]
          rw [mod_add_zero, mod_add_zero]
          by_cases hpn : p = n
          · subst hpn
            simp only [↓reduceDIte, (g.f p).map_smul]
            congr 1
            dsimp only [epsC, ChainMap.comp, RModHom.comp]
            have htm2 : ((tensorMap (ChainMap.id D) f).f 0).toFun
                (pureTensor (n := 0) (0 - p) d ((by omega : p = 0 - (0 - p)) ▸ x)) =
                pureTensor (n := 0) (0 - p) d ((by omega : p = 0 - (0 - p)) ▸ (f.f p).toFun x) := by
              dsimp only [tensorMap, tensorMapHom, tensorLift, pureTensor, evalTensorRaw, ChainMap.id, RModHom.id]
              have hcf : (f.f (0 - (0 - p))).toFun ((by omega : p = 0 - (0 - p)) ▸ x) =
                  ((by omega : p = 0 - (0 - p)) ▸ (f.f p).toFun x) :=
                (show ∀ (k : Int) (hk : p = k), (f.f k).toFun (hk ▸ x) = hk ▸ (f.f p).toFun x
                  from fun _ hk => by subst hk; rfl) (0 - (0 - p)) (by omega)
              rw [hcf]
              exact congrArg (Quot.mk (TensorRel D P 0)) (List.append_nil _)
            change (epsP.f 0).toFun (((tensorMap (ChainMap.id D) f).f 0).toFun (pureTensor (n := 0) (0 - p) d ((by omega : p = 0 - (0 - p)) ▸ x))) =
              (epsP.f 0).toFun (pureTensor (n := 0) (0 - p) d ((by omega : p = 0 - (0 - p)) ▸ (f.f p).toFun x))
            rw [htm2]
          · simp only [dif_neg hpn, hom_map_zero]
    rw [hEq]
    exact hgf
  · -- rightTriangleMap etaC epsC ≃ rightTriangleMap etaP epsP = id_D via hfg : f o g ≃ id_P
    rcases hfg with ⟨h, hh⟩
    -- Define homotopy H : D_n -> D_{n+1} by evaluating epsP(y tensor h(p_i)) * (-1)^{n+1} d_i on etaP(1)
    let H_eval : ∀ (n : Int) (y : (D.mod n).carrier), RModHom (tensorMod P D 0) (D.mod (n + 1)) :=
      fun n y =>
        tensorLift (C := P) (D := D) (n := 0) (W := D.mod (n + 1))
          (fun p c d =>
            if hpn : 0 - p = n + 1 then
              (D.mod (n + 1)).smul
                ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y)
                  ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)))
                (hpn ▸ d)
            else (D.mod (n + 1)).zero)
          (fun p c1 c2 d => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn, (h p).map_add]
              have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                  (P.mod (0 - n)).add ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c1) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c2) :=
                (show ∀ (k : Int) (hk : p + 1 = k),
                  (hk ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                  (P.mod k).add (hk ▸ (h p).toFun c1) (hk ▸ (h p).toFun c2)
                  from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
              have htp : pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                  (tensorMod D P 0).add
                    (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c1))
                    (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c2)) := by
                rw [hc]; exact Quot.sound (TensorRel.add_right _ _ _ _)
              rw [htp]
              have heps_add : (epsP.f 0).toFun ((tensorMod D P 0).add
                  (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c1))
                  (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c2))) =
                  R.add ((epsP.f 0).toFun _) ((epsP.f 0).toFun _) := (epsP.f 0).map_add _ _
              rw [heps_add, (D.mod (n + 1)).add_smul]
            · simp only [dif_neg hpn, (D.mod (n + 1)).zero_add])
          (fun p c d1 d2 => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn]
              have hc : (hpn ▸ (D.mod (0 - p)).add d1 d2) = (D.mod (n + 1)).add (hpn ▸ d1) (hpn ▸ d2) :=
                (show ∀ (k : Int) (hk : k = n + 1) (u v : (D.mod k).carrier),
                  (hk ▸ (D.mod k).add u v) = (D.mod (n + 1)).add (hk ▸ u) (hk ▸ v)
                  from fun _ hk _ _ => by subst hk; rfl) (0 - p) hpn d1 d2
              rw [hc, (D.mod (n + 1)).smul_add]
            · simp only [dif_neg hpn, (D.mod (n + 1)).zero_add])
          (fun p r c d => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn, (h p).map_smul]
              have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) =
                  (P.mod (0 - n)).smul r ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) :=
                (show ∀ (k : Int) (hk : p + 1 = k),
                  (hk ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) = (P.mod k).smul r (hk ▸ (h p).toFun c)
                  from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
              have htp : pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) =
                  (tensorMod D P 0).smul r (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) := by
                rw [hc]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
              rw [htp]
              have heps_smul : (epsP.f 0).toFun ((tensorMod D P 0).smul r
                  (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) =
                  R.mul r ((epsP.f 0).toFun _) := (epsP.f 0).map_smul r _
              rw [heps_smul, (D.mod (n + 1)).mul_smul]
            · simp only [dif_neg hpn, mod_smul_zero])
          (fun p r c d => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn]
              have hc : (hpn ▸ (D.mod (0 - p)).smul r d) = (D.mod (n + 1)).smul r (hpn ▸ d) :=
                (show ∀ (k : Int) (hk : k = n + 1) (u : (D.mod k).carrier),
                  (hk ▸ (D.mod k).smul r u) = (D.mod (n + 1)).smul r (hk ▸ u)
                  from fun _ hk _ => by subst hk; rfl) (0 - p) hpn d
              rw [hc, ← (D.mod (n + 1)).mul_smul, R.mul_comm, (D.mod (n + 1)).mul_smul]
            · simp only [dif_neg hpn, mod_smul_zero])
          (fun p d => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn, hom_map_zero]
              have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).zero) = (P.mod (0 - n)).zero :=
                (show ∀ (k : Int) (hk : p + 1 = k), (hk ▸ (P.mod (p + 1)).zero) = (P.mod k).zero
                  from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
              rw [hc]
              have htp : pureTensor (n := 0) n (signAct n (D.mod n) y) (P.mod (0 - n)).zero = (tensorMod D P 0).zero :=
                Quot.sound (TensorRel.zero_right _ _)
              rw [htp]
              have hz : (epsP.f 0).toFun (tensorMod D P 0).zero = R.zero := hom_map_zero (epsP.f 0)
              rw [hz, mod_zero_smul]
            · simp only [dif_neg hpn])
          (fun p c => by
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn]
              have hc : (hpn ▸ (D.mod (0 - p)).zero) = (D.mod (n + 1)).zero :=
                (show ∀ (k : Int) (hk : k = n + 1), (hk ▸ (D.mod k).zero) = (D.mod (n + 1)).zero
                  from fun _ hk => by subst hk; rfl) (0 - p) hpn
              rw [hc, mod_smul_zero]
            · simp only [dif_neg hpn])
    refine ⟨fun n => {
      toFun := fun y => (H_eval n y).toFun ((etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))
      map_add := fun y1 y2 => by
        generalize (etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q
        induction q using Quot.ind with
        | _ l =>
          induction l with
          | nil => exact ((D.mod (n + 1)).zero_add _).symm
          | cons t ts ih =>
            rcases t with ⟨p, c, d⟩
            have hcons : Quot.mk (TensorRel P D 0) (⟨p, c, d⟩ :: ts) =
                (tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts) := rfl
            rw [hcons, (H_eval n _).map_add, (H_eval n y1).map_add, (H_eval n y2).map_add, ih, mod_add_four]
            congr 1
            change (D.mod (n + 1)).add (if hpn : 0 - p = n + 1 then (D.mod (n + 1)).smul
                ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) ((D.mod n).add y1 y2))
                  ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) (hpn ▸ d) else (D.mod (n + 1)).zero) (D.mod (n + 1)).zero =
              (D.mod (n + 1)).add
                ((D.mod (n + 1)).add (if hpn : 0 - p = n + 1 then (D.mod (n + 1)).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y1)
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) (hpn ▸ d) else (D.mod (n + 1)).zero) (D.mod (n + 1)).zero)
                ((D.mod (n + 1)).add (if hpn : 0 - p = n + 1 then (D.mod (n + 1)).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y2)
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) (hpn ▸ d) else (D.mod (n + 1)).zero) (D.mod (n + 1)).zero)
            rw [mod_add_zero, mod_add_zero, mod_add_zero]
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn, signAct_add]
              have htp : pureTensor (n := 0) n ((D.mod n).add (signAct n (D.mod n) y1) (signAct n (D.mod n) y2))
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) =
                  (tensorMod D P 0).add
                    (pureTensor (n := 0) n (signAct n (D.mod n) y1) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))
                    (pureTensor (n := 0) n (signAct n (D.mod n) y2) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) :=
                Quot.sound (TensorRel.add_left _ _ _ _)
              rw [htp, (epsP.f 0).map_add]
              exact (D.mod (n + 1)).add_smul _ _ _
            · simp only [dif_neg hpn, (D.mod (n + 1)).zero_add]
      map_smul := fun r y => by
        generalize (etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q
        induction q using Quot.ind with
        | _ l =>
          induction l with
          | nil => exact (mod_smul_zero (D.mod (n + 1)) r).symm
          | cons t ts ih =>
            rcases t with ⟨p, c, d⟩
            have hcons : Quot.mk (TensorRel P D 0) (⟨p, c, d⟩ :: ts) =
                (tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts) := rfl
            rw [hcons, (H_eval n _).map_add, (H_eval n y).map_add, ih, (D.mod (n + 1)).smul_add]
            congr 1
            change (D.mod (n + 1)).add (if hpn : 0 - p = n + 1 then (D.mod (n + 1)).smul
                ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) ((D.mod n).smul r y))
                  ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) (hpn ▸ d) else (D.mod (n + 1)).zero) (D.mod (n + 1)).zero =
              (D.mod (n + 1)).smul r ((D.mod (n + 1)).add (if hpn : 0 - p = n + 1 then (D.mod (n + 1)).smul
                ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y)
                  ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) (hpn ▸ d) else (D.mod (n + 1)).zero) (D.mod (n + 1)).zero)
            rw [mod_add_zero, mod_add_zero]
            by_cases hpn : 0 - p = n + 1
            · simp only [dif_pos hpn, signAct_smul]
              have htp : pureTensor (n := 0) n ((D.mod n).smul r (signAct n (D.mod n) y))
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) =
                  (tensorMod D P 0).smul r
                    (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) := rfl
              rw [htp, (epsP.f 0).map_smul]
              exact (D.mod (n + 1)).mul_smul _ _ _
            · simp only [dif_neg hpn, mod_smul_zero]
    }, fun n y => ?_⟩
    -- Replace id_D with rightTriangleMap etaP epsP via hRP
    have hRP_y : ((ChainMap.id D).f n).toFun y = ((rightTriangleMap etaP epsP).f n).toFun y :=
      (congrArg (fun (m : ChainMap D D) => (m.f n).toFun y) hRP).symm
    rw [hRP_y]
    -- Use d_0(etaP(1)) = 0 via a pairing Q : (P tensor D)_{-1} -> D_n
    have hetaP_d : ((tensorComplex P D).d 0).toFun ((etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier)) =
        (tensorMod P D (0 - 1)).zero := by
      rw [etaP.comm 0]; exact hom_map_zero (etaP.f (0 - 1))
    -- Construct pairing Q : (P tensor D)_{-1} -> D_n sending p tensor d (with 0-1-p = n) to epsP(y tensor h(c)) * d
    let Q : RModHom (tensorMod P D (0 - 1)) (D.mod n) :=
      tensorLift (C := P) (D := D) (n := 0 - 1) (W := D.mod n)
        (fun p c d =>
          if hpn : 0 - 1 - p = n then
            (D.mod n).smul
              ((epsP.f 0).toFun (pureTensor (n := 0) n ((D.mod n).neg y)
                ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)))
              (hpn ▸ d)
          else (D.mod n).zero)
        (fun p c1 c2 d => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn, (h p).map_add]
            have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                (P.mod (0 - n)).add ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c1) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c2) :=
              (show ∀ (k : Int) (hk : p + 1 = k),
                (hk ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                (P.mod k).add (hk ▸ (h p).toFun c1) (hk ▸ (h p).toFun c2)
                from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
            have htp : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).add ((h p).toFun c1) ((h p).toFun c2)) =
                (tensorMod D P 0).add
                  (pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c1))
                  (pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c2)) := by
              rw [hc]; exact Quot.sound (TensorRel.add_right _ _ _ _)
            rw [htp, (epsP.f 0).map_add]
            exact (D.mod n).add_smul _ _ _
          · simp only [dif_neg hpn, (D.mod n).zero_add])
        (fun p c d1 d2 => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn]
            have hc : (hpn ▸ (D.mod (0 - 1 - p)).add d1 d2) = (D.mod n).add (hpn ▸ d1) (hpn ▸ d2) := by
              subst hpn; rfl
            rw [hc, (D.mod n).smul_add]
          · simp only [dif_neg hpn, (D.mod n).zero_add])
        (fun p r c d => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn, (h p).map_smul]
            have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) =
                (P.mod (0 - n)).smul r ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) :=
              (show ∀ (k : Int) (hk : p + 1 = k),
                (hk ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) = (P.mod k).smul r (hk ▸ (h p).toFun c)
                from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
            have htp : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).smul r ((h p).toFun c)) =
                (tensorMod D P 0).smul r (pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) := by
              rw [hc]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
            rw [htp, (epsP.f 0).map_smul]
            exact (D.mod n).mul_smul _ _ _
          · simp only [dif_neg hpn, mod_smul_zero])
        (fun p r c d => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn]
            have hc : (hpn ▸ (D.mod (0 - 1 - p)).smul r d) = (D.mod n).smul r (hpn ▸ d) := by
              subst hpn; rfl
            rw [hc, ← (D.mod n).mul_smul, R.mul_comm, (D.mod n).mul_smul]
          · simp only [dif_neg hpn, mod_smul_zero])
        (fun p d => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn, hom_map_zero]
            have hc : ((by omega : p + 1 = 0 - n) ▸ (P.mod (p + 1)).zero) = (P.mod (0 - n)).zero :=
              (show ∀ (k : Int) (hk : p + 1 = k), (hk ▸ (P.mod (p + 1)).zero) = (P.mod k).zero
                from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
            rw [hc]
            have htp : pureTensor (n := 0) n ((D.mod n).neg y) (P.mod (0 - n)).zero = (tensorMod D P 0).zero :=
              Quot.sound (TensorRel.zero_right _ _)
            rw [htp]
            have hz : (epsP.f 0).toFun (tensorMod D P 0).zero = R.zero := hom_map_zero (epsP.f 0)
            rw [hz, mod_zero_smul]
          · simp only [dif_neg hpn])
        (fun p c => by
          by_cases hpn : 0 - 1 - p = n
          · simp only [dif_pos hpn]
            have hc : (hpn ▸ (D.mod (0 - 1 - p)).zero) = (D.mod n).zero := by subst hpn; rfl
            rw [hc, mod_smul_zero]
          · simp only [dif_neg hpn])
    have hQ0 : Q.toFun (((tensorComplex P D).d 0).toFun ((etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))) =
        (D.mod n).zero := by
      rw [hetaP_d]; exact hom_map_zero Q
    -- Helper: rightTriangleMap evaluation on any q in (P tensor D)_0
    have hRT_eval : ∀ (q : (tensorMod P D 0).carrier),
        (D.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((H_eval n y).toFun q))
          ((Int.sub_add_cancel n 1) ▸ (H_eval (n - 1) ((D.d n).toFun y)).toFun q) =
        (D.mod n).add
          (Q.toFun (((tensorComplex P D).d 0).toFun q))
          ((D.mod n).add
            ((leftTriangleEval (ChainMap.comp epsC (tensorSymm C D)) n y).toFun
              ((tensorSymmHom C D 0).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun q)))
            ((D.mod n).neg
              ((leftTriangleEval (ChainMap.comp epsP (tensorSymm P D)) n y).toFun
                ((tensorSymmHom P D 0).toFun q)))) := by
      intro q
      induction q using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          have hz1 : (H_eval n y).toFun (tensorMod P D 0).zero = (D.mod (n + 1)).zero := hom_map_zero _
          have hz2 : (H_eval (n - 1) ((D.d n).toFun y)).toFun (tensorMod P D 0).zero = (D.mod (n - 1 + 1)).zero := hom_map_zero _
          have hz3 : Q.toFun (((tensorComplex P D).d 0).toFun (tensorMod P D 0).zero) = (D.mod n).zero := by
            rw [hom_map_zero ((tensorComplex P D).d 0), hom_map_zero Q]
          have hz4 : (leftTriangleEval (ChainMap.comp epsC (tensorSymm C D)) n y).toFun
              ((tensorSymmHom C D 0).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun (tensorMod P D 0).zero)) =
              (D.mod n).zero := by
            rw [hom_map_zero (tensorMapHom g (ChainMap.id D) 0), hom_map_zero (tensorSymmHom C D 0), hom_map_zero]
          have hz5 : (leftTriangleEval (ChainMap.comp epsP (tensorSymm P D)) n y).toFun
              ((tensorSymmHom P D 0).toFun (tensorMod P D 0).zero) = (D.mod n).zero := by
            rw [hom_map_zero (tensorSymmHom P D 0), hom_map_zero]
          change (D.mod n).add
            ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((H_eval n y).toFun (tensorMod P D 0).zero))
            ((Int.sub_add_cancel n 1) ▸ (H_eval (n - 1) ((D.d n).toFun y)).toFun (tensorMod P D 0).zero) =
            (D.mod n).add
              (Q.toFun (((tensorComplex P D).d 0).toFun (tensorMod P D 0).zero))
              ((D.mod n).add
                ((leftTriangleEval (ChainMap.comp epsC (tensorSymm C D)) n y).toFun
                  ((tensorSymmHom C D 0).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun (tensorMod P D 0).zero)))
                ((D.mod n).neg
                  ((leftTriangleEval (ChainMap.comp epsP (tensorSymm P D)) n y).toFun
                    ((tensorSymmHom P D 0).toFun (tensorMod P D 0).zero))))
          rw [hz1, hz2, hz3, hz4, hz5, hom_map_zero (D.d (n + 1)), mod_neg_zero, (D.mod n).zero_add, (D.mod n).zero_add]
          have hc1 : ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).zero) = (D.mod n).zero :=
            (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
          have hc2 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).zero) = (D.mod n).zero :=
            (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
          rw [hc1, hc2, (D.mod n).zero_add]
        | cons t ts ih =>
          rcases t with ⟨p, c, d⟩
          have hcons : Quot.mk (TensorRel P D 0) (⟨p, c, d⟩ :: ts) =
              (tensorMod P D 0).add (pureTensor p c d) (Quot.mk (TensorRel P D 0) ts) := rfl
          rw [hcons]
          -- Distribute all linear maps over add and separate head from tail
          have hadd_all : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : (D.mod n).carrier),
              (D.mod n).add a1 b1 = (D.mod n).add c1 ((D.mod n).add d1 ((D.mod n).neg e1)) ->
              (D.mod n).add a2 b2 = (D.mod n).add c2 ((D.mod n).add d2 ((D.mod n).neg e2)) ->
              (D.mod n).add ((D.mod n).add a1 a2) ((D.mod n).add b1 b2) =
              (D.mod n).add ((D.mod n).add c1 c2)
                ((D.mod n).add ((D.mod n).add d1 d2) ((D.mod n).neg ((D.mod n).add e1 e2))) := by
            intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 h1 h2
            rw [mod_add_four (D.mod n) a1 a2 b1 b2, h1, h2, mod_neg_add, mod_add_four (D.mod n) c1 ((D.mod n).add d1 ((D.mod n).neg e1)) c2 ((D.mod n).add d2 ((D.mod n).neg e2)), mod_add_four (D.mod n) d1 ((D.mod n).neg e1) d2 ((D.mod n).neg e2)]
          -- Reduce casts on add
          have hc_add1 : ∀ u v, ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).add u v) =
              (D.mod n).add ((Int.add_sub_cancel n 1) ▸ u) ((Int.add_sub_cancel n 1) ▸ v) :=
            (show ∀ (k : Int) (hk : k = n) (u v : (D.mod k).carrier),
              (hk ▸ (D.mod k).add u v) = (D.mod n).add (hk ▸ u) (hk ▸ v)
              from fun _ hk _ _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1)
          have hc_add2 : ∀ u v, ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).add u v) =
              (D.mod n).add ((Int.sub_add_cancel n 1) ▸ u) ((Int.sub_add_cancel n 1) ▸ v) :=
            (show ∀ (k : Int) (hk : k = n) (u v : (D.mod k).carrier),
              (hk ▸ (D.mod k).add u v) = (D.mod n).add (hk ▸ u) (hk ▸ v)
              from fun _ hk _ _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1)
          rw [(H_eval n y).map_add, (D.d (n + 1)).map_add, hc_add1,
              (H_eval (n - 1) ((D.d n).toFun y)).map_add, hc_add2,
              ((tensorComplex P D).d 0).map_add, Q.map_add,
              (tensorMapHom g (ChainMap.id D) 0).map_add, (tensorSymmHom C D 0).map_add,
              (leftTriangleEval _ n y).map_add,
              (tensorSymmHom P D 0).map_add, (leftTriangleEval _ n y).map_add]
          apply hadd_all _ _ _ _ _ _ _ _ _ _ _ ih
          -- Now prove the single pure tensor identity!
          have hd_pure : ((tensorComplex P D).d 0).toFun (pureTensor p c d) =
              (tensorMod P D (0 - 1)).add
                (pureTensor (p - 1) ((P.d p).toFun c) ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d))
                (pureTensor p (signAct p (P.mod p) c) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d)) := by
            dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
            exact congrArg (Quot.mk (TensorRel P D (0 - 1))) (List.append_nil _)
          rw [hd_pure, Q.map_add]
          -- Compute rightTriangle terms on pureTensor p c d
          have hrtC : (leftTriangleEval (ChainMap.comp epsC (tensorSymm C D)) n y).toFun
                ((tensorSymmHom C D 0).toFun ((tensorMapHom g (ChainMap.id D) 0).toFun (pureTensor p c d))) =
              if hpn : 0 - p = n then
                (D.mod n).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ (f.f p).toFun ((g.f p).toFun c))))
                  (hpn ▸ d)
              else (D.mod n).zero := by
            have h1 : (tensorMapHom g (ChainMap.id D) 0).toFun (pureTensor p c d) =
                pureTensor (n := 0) p ((g.f p).toFun c) d := by
              dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw, ChainMap.id, RModHom.id]
              exact congrArg (Quot.mk (TensorRel C D 0)) (List.append_nil _)
            have h2 : (tensorSymmHom C D 0).toFun (pureTensor (n := 0) p ((g.f p).toFun c) d) =
                pureTensor (n := 0) (0 - p) (signAct (p * (0 - p)) (D.mod (0 - p)) d)
                  ((by omega : p = 0 - (0 - p)) ▸ (g.f p).toFun c) := by
              dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
              exact congrArg (Quot.mk (TensorRel D C 0)) (List.append_nil _)
            rw [h1, h2]
            change (D.mod n).add (if hpn : 0 - p = n then (D.mod n).smul
                (((ChainMap.comp epsC (tensorSymm C D)).f 0).toFun
                  (pureTensor (n := 0) (0 - (0 - p)) ((by omega : p = 0 - (0 - p)) ▸ (g.f p).toFun c)
                    ((by omega : 0 - (0 - (0 - p)) = n) ▸ y)))
                (hpn ▸ signAct (p * (0 - p)) (D.mod (0 - p)) d) else (D.mod n).zero) (D.mod n).zero = _
            rw [mod_add_zero]
            by_cases hpn : 0 - p = n
            · simp only [dif_pos hpn]
              dsimp only [ChainMap.comp, RModHom.comp, epsC, tensorMap, tensorSymm]
              have h3 : (tensorSymmHom C D 0).toFun
                  (pureTensor (n := 0) (0 - (0 - p)) ((by omega : p = 0 - (0 - p)) ▸ (g.f p).toFun c)
                    ((by omega : 0 - (0 - (0 - p)) = n) ▸ y)) =
                  pureTensor (n := 0) (0 - (0 - (0 - p)))
                    (signAct ((0 - (0 - p)) * (0 - (0 - (0 - p)))) (D.mod (0 - (0 - (0 - p)))) ((by omega : 0 - (0 - (0 - p)) = n) ▸ y))
                    ((by omega : 0 - (0 - p) = 0 - (0 - (0 - (0 - p)))) ▸ ((by omega : p = 0 - (0 - p)) ▸ (g.f p).toFun c)) := by
                dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
                exact congrArg (Quot.mk (TensorRel D C 0)) (List.append_nil _)
              have h4 : (tensorMapHom (ChainMap.id D) f 0).toFun
                  (pureTensor (n := 0) (0 - (0 - (0 - p)))
                    (signAct ((0 - (0 - p)) * (0 - (0 - (0 - p)))) (D.mod (0 - (0 - (0 - p)))) ((by omega : 0 - (0 - (0 - p)) = n) ▸ y))
                    ((by omega : 0 - (0 - p) = 0 - (0 - (0 - (0 - p)))) ▸ ((by omega : p = 0 - (0 - p)) ▸ (g.f p).toFun c))) =
                  pureTensor (n := 0) n (signAct (p * n) (D.mod n) y)
                    ((by omega : p = 0 - n) ▸ (f.f p).toFun ((g.f p).toFun c)) := by
                dsimp only [tensorMapHom, tensorLift, pureTensor, evalTensorRaw, ChainMap.id, RModHom.id]
                rw [congrArg (Quot.mk (TensorRel D P 0)) (List.append_nil _)]
                have hmod : ((0 - (0 - p)) * (0 - (0 - (0 - p)))) % 2 = (p * n) % 2 := by
                  have h1' : 0 - (0 - p) = p := by omega
                  have h2' : 0 - p = n := hpn
                  rw [h1', h2']
                rw [signAct_mod hmod]
                exact (show ∀ (k q : Int) (hk : k = n) (h1' : p = q) (h2' : q = 0 - k) (h3' : p = 0 - n),
                  pureTensor (n := 0) k (signAct (p * n) (D.mod k) (hk ▸ y)) ((f.f (0 - k)).toFun (h2' ▸ (h1' ▸ (g.f p).toFun c))) =
                  pureTensor (n := 0) n (signAct (p * n) (D.mod n) y) (h3' ▸ (f.f p).toFun ((g.f p).toFun c))
                  from fun k q hk h1' h2' h3' => by
                    subst k; subst h1'; subst h2'; rfl) (0 - (0 - (0 - p))) (0 - (0 - p)) (by omega) (by omega) (by omega) (by omega)
              rw [h3, h4]
              -- Cancel signAct (p * n) on both factors!
              have hcast_d : (hpn ▸ signAct (p * (0 - p)) (D.mod (0 - p)) d) =
                  signAct (p * n) (D.mod n) (hpn ▸ d) :=
                (show ∀ (k : Int) (hk : k = n) (z : (D.mod k).carrier),
                  (hk ▸ signAct (p * k) (D.mod k) z) = signAct (p * n) (D.mod n) (hk ▸ z)
                  from fun _ hk _ => by subst hk; rfl) (0 - p) hpn d
              rw [hcast_d]
              dsimp only [signAct]
              split
              · rfl
              · have htp_neg : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p = 0 - n) ▸ (f.f p).toFun ((g.f p).toFun c)) =
                    (tensorMod D P 0).neg (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ (f.f p).toFun ((g.f p).toFun c))) := rfl
                rw [htp_neg, hom_map_neg (epsP.f 0)]
                change (D.mod n).smul (R.neg _) ((D.mod n).neg _) = _
                rw [mod_neg_smul, mod_smul_neg, mod_neg_neg]
            · simp only [dif_neg hpn]
          have hrtP : (leftTriangleEval (ChainMap.comp epsP (tensorSymm P D)) n y).toFun
                ((tensorSymmHom P D 0).toFun (pureTensor p c d)) =
              if hpn : 0 - p = n then
                (D.mod n).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ c)))
                  (hpn ▸ d)
              else (D.mod n).zero := by
            have h2 : (tensorSymmHom P D 0).toFun (pureTensor (n := 0) p c d) =
                pureTensor (n := 0) (0 - p) (signAct (p * (0 - p)) (D.mod (0 - p)) d)
                  ((by omega : p = 0 - (0 - p)) ▸ c) := by
              dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
              exact congrArg (Quot.mk (TensorRel D P 0)) (List.append_nil _)
            rw [h2]
            change (D.mod n).add (if hpn : 0 - p = n then (D.mod n).smul
                (((ChainMap.comp epsP (tensorSymm P D)).f 0).toFun
                  (pureTensor (n := 0) (0 - (0 - p)) ((by omega : p = 0 - (0 - p)) ▸ c)
                    ((by omega : 0 - (0 - (0 - p)) = n) ▸ y)))
                (hpn ▸ signAct (p * (0 - p)) (D.mod (0 - p)) d) else (D.mod n).zero) (D.mod n).zero = _
            rw [mod_add_zero]
            by_cases hpn : 0 - p = n
            · simp only [dif_pos hpn]
              dsimp only [ChainMap.comp, RModHom.comp, tensorSymm]
              have h3 : (tensorSymmHom P D 0).toFun
                  (pureTensor (n := 0) (0 - (0 - p)) ((by omega : p = 0 - (0 - p)) ▸ c)
                    ((by omega : 0 - (0 - (0 - p)) = n) ▸ y)) =
                  pureTensor (n := 0) n (signAct (p * n) (D.mod n) y) ((by omega : p = 0 - n) ▸ c) := by
                dsimp only [tensorSymmHom, tensorLift, pureTensor, evalTensorRaw]
                rw [congrArg (Quot.mk (TensorRel D P 0)) (List.append_nil _)]
                have hmod : ((0 - (0 - p)) * (0 - (0 - (0 - p)))) % 2 = (p * n) % 2 := by
                  have h1' : 0 - (0 - p) = p := by omega
                  have h2' : 0 - p = n := hpn
                  rw [h1', h2']
                rw [signAct_mod hmod]
                have hpt3 : ∀ (k : Int) (hk : k = n) (h1' : p = 0 - (0 - p)) (h2' : 0 - (0 - p) = 0 - k) (h3' : p = 0 - n),
                    pureTensor (n := 0) k (signAct (p * n) (D.mod k) (hk ▸ y)) (h2' ▸ (h1' ▸ c)) =
                    pureTensor (n := 0) n (signAct (p * n) (D.mod n) y) (h3' ▸ c) := by
                  intro k hk h1' h2' h3'
                  subst hk
                  congr 1
                  exact (show ∀ (a b : Int) (h1 : p = a) (h2 : a = b) (h3 : p = b),
                    (h2 ▸ (h1 ▸ c)) = (h3 ▸ c) from fun _ _ h1 h2 _ => by subst h1; subst h2; rfl)
                    (0 - (0 - p)) (0 - k) h1' h2' h3'
                exact hpt3 (0 - (0 - (0 - p))) (by omega) (by omega) (by omega) (by omega)
              rw [h3]
              have hcast_d : (hpn ▸ signAct (p * (0 - p)) (D.mod (0 - p)) d) =
                  signAct (p * n) (D.mod n) (hpn ▸ d) :=
                (show ∀ (k : Int) (hk : k = n) (z : (D.mod k).carrier),
                  (hk ▸ signAct (p * k) (D.mod k) z) = signAct (p * n) (D.mod n) (hk ▸ z)
                  from fun _ hk _ => by subst hk; rfl) (0 - p) hpn d
              rw [hcast_d]
              dsimp only [signAct]
              split
              · rfl
              · have htp_neg : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p = 0 - n) ▸ c) =
                    (tensorMod D P 0).neg (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ c)) := rfl
                rw [htp_neg, hom_map_neg (epsP.f 0)]
                change (D.mod n).smul (R.neg _) ((D.mod n).neg _) = _
                rw [mod_neg_smul, mod_smul_neg, mod_neg_neg]
            · simp only [dif_neg hpn]
          rw [hrtC, hrtP]
          -- Evaluate H_eval and Q on pureTensor
          have hHev1 : (H_eval n y).toFun (pureTensor p c d) =
              if hpn : 0 - p = n + 1 then
                (D.mod (n + 1)).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)))
                  (hpn ▸ d)
              else (D.mod (n + 1)).zero := by
            dsimp only [H_eval, tensorLift, pureTensor, evalTensorRaw]; exact mod_add_zero _ _
          have hHev2 : (H_eval (n - 1) ((D.d n).toFun y)).toFun (pureTensor p c d) =
              if hpn : 0 - p = n - 1 + 1 then
                (D.mod (n - 1 + 1)).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) (n - 1) (signAct (n - 1) (D.mod (n - 1)) ((D.d n).toFun y))
                    ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c)))
                  (hpn ▸ d)
              else (D.mod (n - 1 + 1)).zero := by
            dsimp only [H_eval, tensorLift, pureTensor, evalTensorRaw]; exact mod_add_zero _ _
          have hQ1 : Q.toFun (pureTensor (p - 1) ((P.d p).toFun c) ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d)) =
              if hpn : 0 - 1 - (p - 1) = n then
                (D.mod n).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n ((D.mod n).neg y)
                    ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c))))
                  (hpn ▸ ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d))
              else (D.mod n).zero := by
            dsimp only [Q, tensorLift, pureTensor, evalTensorRaw]; exact mod_add_zero _ _
          have hQ2 : Q.toFun (pureTensor p (signAct p (P.mod p) c) ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d)) =
              if hpn : 0 - 1 - p = n then
                (D.mod n).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n ((D.mod n).neg y)
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun (signAct p (P.mod p) c))))
                  (hpn ▸ ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d))
              else (D.mod n).zero := by
            dsimp only [Q, tensorLift, pureTensor, evalTensorRaw]; exact mod_add_zero _ _
          rw [hHev1, hHev2, hQ1, hQ2]
          by_cases hpn : 0 - p = n
          · have hne1 : ¬ 0 - p = n + 1 := by omega
            have h2 : 0 - p = n - 1 + 1 := by omega
            have hq1 : 0 - 1 - (p - 1) = n := by omega
            have hq2 : ¬ 0 - 1 - p = n := by omega
            simp only [dif_neg hne1, dif_pos h2, dif_pos hq1, dif_neg hq2, dif_pos hpn,
              hom_map_zero (D.d (n + 1)), mod_add_zero]
            have hc0 : ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).zero) = (D.mod n).zero :=
              (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
            rw [hc0, (D.mod n).zero_add]
            -- Use epsP.comm 1 on y tensor h(c) in (D tensor P)_1
            have heps1 : (epsP.f 0).toFun (((tensorComplex D P).d 1).toFun
                (pureTensor (n := 1) n y ((by omega : p + 1 = 1 - n) ▸ (h p).toFun c))) = R.zero :=
              (epsP.comm 1 (pureTensor (n := 1) n y ((by omega : p + 1 = 1 - n) ▸ (h p).toFun c))).symm
            have hd1 : ((tensorComplex D P).d 1).toFun (pureTensor (n := 1) n y ((by omega : p + 1 = 1 - n) ▸ (h p).toFun c)) =
                (tensorMod D P 0).add
                  (pureTensor (n := 0) (n - 1) ((D.d n).toFun y) ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c))
                  (pureTensor (n := 0) n (signAct n (D.mod n) y)
                    ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c))) := by
              dsimp only [tensorComplex, tensorDiffHom, tensorLift, pureTensor, evalTensorRaw]
              change Quot.mk (TensorRel D P 0) _ = Quot.mk (TensorRel D P 0) _
              rw [List.append_nil]
              have hc1 : ∀ (a b : Int) (h1' : a = b) (x : (P.mod a).carrier)
                  (h2' : b = 0 - (n - 1)) (h3' : a = 0 - (n - 1)),
                  (h2' ▸ (h1' ▸ x)) = (h3' ▸ x) := by
                intro a b h1' x h2' h3'; subst h1'; rfl
              have hc2 : ∀ (a b : Int) (h1' : a = b) (x : (P.mod a).carrier)
                  (h2' : b - 1 = 0 - n) (h3' : a - 1 = 0 - n),
                  (h2' ▸ (P.d b).toFun (h1' ▸ x)) = (h3' ▸ (P.d a).toFun x) := by
                intro a b h1' x h2' h3'; subst h1'; rfl
              rw [hc1 (p + 1) (1 - n) (by omega) ((h p).toFun c) (by omega) (by omega),
                  hc2 (p + 1) (1 - n) (by omega) ((h p).toFun c) (by omega) (by omega)]
            rw [hd1] at heps1
            have hsum_eps : R.add
                ((epsP.f 0).toFun (pureTensor (n := 0) (n - 1) ((D.d n).toFun y) ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c)))
                ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c)))) =
                R.zero := by
              have hma := (epsP.f 0).map_add
                (pureTensor (n := 0) (n - 1) ((D.d n).toFun y) ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c))
                (pureTensor (n := 0) n (signAct n (D.mod n) y) ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c)))
              exact hma.symm.trans heps1
            have hsign_lhs :
                (epsP.f 0).toFun (pureTensor (n := 0) (n - 1) (signAct (n - 1) (D.mod (n - 1)) ((D.d n).toFun y))
                  ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c)) =
                (epsP.f 0).toFun (pureTensor (n := 0) n y
                  ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c))) := by
              have hneg_eps := ring_neg_eq_of_add_eq_zero R hsum_eps
              dsimp only [signAct] at hneg_eps ⊢
              by_cases hn2 : n % 2 = 0
              · have hn1 : ¬ (n - 1) % 2 = 0 := by omega
                simp only [if_pos hn2, if_neg hn1] at hneg_eps ⊢
                have htp : pureTensor (n := 0) (n - 1) ((D.mod (n - 1)).neg ((D.d n).toFun y)) ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c) =
                    (tensorMod D P 0).neg (pureTensor (n := 0) (n - 1) ((D.d n).toFun y) ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c)) := rfl
                rw [htp, hom_map_neg (epsP.f 0), hneg_eps]; exact ring_neg_neg R _
              · have hn1 : (n - 1) % 2 = 0 := by omega
                simp only [if_neg hn2, if_pos hn1] at hneg_eps ⊢
                have htp : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c)) =
                    (tensorMod D P 0).neg (pureTensor (n := 0) n y ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c))) := rfl
                rw [htp, hom_map_neg (epsP.f 0)] at hneg_eps
                change _ = R.neg (R.neg _) at hneg_eps
                rw [ring_neg_neg] at hneg_eps
                exact hneg_eps
            -- Cast LHS smul from n - 1 + 1 to n
            have hlhs_cast : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).smul
                ((epsP.f 0).toFun (pureTensor (n := 0) (n - 1) (signAct (n - 1) (D.mod (n - 1)) ((D.d n).toFun y))
                  ((by omega : p + 1 = 0 - (n - 1)) ▸ (h p).toFun c))) (h2 ▸ d)) =
                (D.mod n).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n y
                    ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c))))
                  (hpn ▸ d) := by
              rw [hsign_lhs]
              exact (show ∀ (k : Int) (hk : k = n) (h2' : 0 - p = k) (r : R.α),
                (hk ▸ (D.mod k).smul r (h2' ▸ d)) = (D.mod n).smul r (hpn ▸ d)
                from fun _ hk _ _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) h2 _
            rw [hlhs_cast]
            -- Simplify cast on d in Q1
            have hd_cast : (hq1 ▸ ((by omega : 0 - p = 0 - 1 - (p - 1)) ▸ d)) = (hpn ▸ d) :=
              (show ∀ (k : Int) (h1' : 0 - p = k) (h2' : k = n), (h2' ▸ (h1' ▸ d)) = (hpn ▸ d)
                from fun _ h1' h2' => by subst h1'; subst h2'; rfl) (0 - 1 - (p - 1)) (by omega) hq1
            rw [hd_cast]
            -- Pull neg out of Q1 and rtP, combine all 3 RHS scalars using homotopy equation hh!
            have hq1_neg : (epsP.f 0).toFun (pureTensor (n := 0) n ((D.mod n).neg y)
                  ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c))) =
                R.neg ((epsP.f 0).toFun (pureTensor (n := 0) n y
                  ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c)))) := by
              have htp : pureTensor (n := 0) n ((D.mod n).neg y) ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c)) =
                  (tensorMod D P 0).neg (pureTensor (n := 0) n y ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c))) := rfl
              rw [htp, hom_map_neg (epsP.f 0)]; rfl
            rw [hq1_neg, ← mod_neg_smul (D.mod n), ← (D.mod n).add_smul, ← (D.mod n).add_smul]
            congr 1
            -- Show scalar identity from hh p c
            have hhp := hh p c
            dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id] at hhp
            -- Apply epsP(y tensor (p = 0-n ▸ _)) to hhp
            let hphi : RModHom (P.mod p) (regMod R) :=
              { toFun := fun z => (epsP.f 0).toFun (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ z))
                map_add := fun z1 z2 => by
                  have hc : ((by omega : p = 0 - n) ▸ (P.mod p).add z1 z2) =
                      (P.mod (0 - n)).add ((by omega : p = 0 - n) ▸ z1) ((by omega : p = 0 - n) ▸ z2) :=
                    (show ∀ (k : Int) (hk : p = k), (hk ▸ (P.mod p).add z1 z2) = (P.mod k).add (hk ▸ z1) (hk ▸ z2)
                      from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
                  rw [hc]
                  have htp : pureTensor (n := 0) n y ((P.mod (0 - n)).add ((by omega : p = 0 - n) ▸ z1) ((by omega : p = 0 - n) ▸ z2)) =
                      (tensorMod D P 0).add (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ z1)) (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ z2)) :=
                    Quot.sound (TensorRel.add_right n y _ _)
                  rw [htp]; exact (epsP.f 0).map_add _ _
                map_smul := fun r z => by
                  have hc : ((by omega : p = 0 - n) ▸ (P.mod p).smul r z) =
                      (P.mod (0 - n)).smul r ((by omega : p = 0 - n) ▸ z) :=
                    (show ∀ (k : Int) (hk : p = k), (hk ▸ (P.mod p).smul r z) = (P.mod k).smul r (hk ▸ z)
                      from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
                  rw [hc]
                  have htp : pureTensor (n := 0) n y ((P.mod (0 - n)).smul r ((by omega : p = 0 - n) ▸ z)) =
                      (tensorMod D P 0).smul r (pureTensor (n := 0) n y ((by omega : p = 0 - n) ▸ z)) :=
                    (Quot.sound (TensorRel.smul_bilin n r y _)).symm
                  rw [htp]; exact (epsP.f 0).map_smul r _ }
            have happ := congrArg hphi.toFun hhp
            rw [hphi.map_add, hphi.map_add, hom_map_neg hphi] at happ
            -- Relate cast terms in happ to our goal
            have hc_dp : ((by omega : p = 0 - n) ▸ ((Int.add_sub_cancel p 1) ▸ (P.d (p + 1)).toFun ((h p).toFun c))) =
                ((by omega : p + 1 - 1 = 0 - n) ▸ (P.d (p + 1)).toFun ((h p).toFun c)) :=
              (show ∀ (k : Int) (h1' : k = p) (h2' : p = 0 - n) (h3' : k = 0 - n) (z : (P.mod k).carrier),
                (h2' ▸ (h1' ▸ z)) = (h3' ▸ z) from fun _ h1' h2' _ _ => by subst h1'; subst h2'; rfl)
                (p + 1 - 1) (Int.add_sub_cancel p 1) (by omega) (by omega) _
            have hc_hd : ((by omega : p = 0 - n) ▸ ((Int.sub_add_cancel p 1) ▸ (h (p - 1)).toFun ((P.d p).toFun c))) =
                ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c)) :=
              (show ∀ (k : Int) (h1' : k = p) (h2' : p = 0 - n) (h3' : k = 0 - n) (z : (P.mod k).carrier),
                (h2' ▸ (h1' ▸ z)) = (h3' ▸ z) from fun _ h1' h2' _ _ => by subst h1'; subst h2'; rfl)
                (p - 1 + 1) (Int.sub_add_cancel p 1) (by omega) (by omega) _
            dsimp only [hphi] at happ
            rw [hc_dp, hc_hd] at happ
            -- happ : a + b = c1 + (-c2), goal : a = (-b) + (c1 + (-c2))
            have hstep := congrArg (R.add (R.neg ((epsP.f 0).toFun (pureTensor (n := 0) n y
              ((by omega : p - 1 + 1 = 0 - n) ▸ (h (p - 1)).toFun ((P.d p).toFun c)))))) happ
            rw [R.add_comm (R.neg _) (R.add _ _), R.add_assoc, ring_add_right_neg, ring_add_zero] at hstep
            exact hstep
          · by_cases hpn1 : 0 - p = n + 1
            · have hne2 : ¬ 0 - p = n - 1 + 1 := by omega
              have hq1 : ¬ 0 - 1 - (p - 1) = n := by omega
              have hq2 : 0 - 1 - p = n := by omega
              simp only [dif_pos hpn1, dif_neg hne2, dif_neg hq1, dif_pos hq2, dif_neg hpn,
                (D.mod n).zero_add, mod_neg_zero, mod_add_zero]
              have hc0 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).zero) = (D.mod n).zero :=
                (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
              rw [hc0, mod_add_zero, (D.d (n + 1)).map_smul]
              -- Simplify cast on LHS smul
              have hlhs_c : ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).smul
                  ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y)
                    ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)))
                  ((D.d (n + 1)).toFun (hpn1 ▸ d))) =
                  (D.mod n).smul
                    ((epsP.f 0).toFun (pureTensor (n := 0) n (signAct n (D.mod n) y)
                      ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)))
                    (hq2 ▸ ((by omega : 0 - p - 1 = 0 - 1 - p) ▸ (D.d (0 - p)).toFun d)) := by
                exact (show ∀ (k : Int) (hk : k = n + 1) (h1' : k - 1 = 0 - 1 - p) (h2' : 0 - 1 - p = n) (r : R.α) (z : (D.mod k).carrier),
                  ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).smul r ((D.d (n + 1)).toFun (hk ▸ z))) =
                  (D.mod n).smul r (h2' ▸ (h1' ▸ (D.d k).toFun z))
                  from fun _ hk h1' h2' r z => by
                    subst hk
                    exact (show ∀ (q : Int) (hq1 : n + 1 - 1 = q) (hq2 : q = n) (w : (D.mod (n + 1 - 1)).carrier),
                      ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).smul r w) = (D.mod n).smul r (hq2 ▸ (hq1 ▸ w))
                      from fun _ hq1 hq2 _ => by subst hq1; have heq : hq2 = Int.add_sub_cancel n 1 := Subsingleton.elim _ _; rw [heq]; exact (show ∀ (m : Int) (hm : m = n) (u : (D.mod m).carrier), (hm ▸ (D.mod m).smul r u) = (D.mod n).smul r (hm ▸ u) from fun _ hm _ => by subst hm; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _) (0 - 1 - p) h1' h2' _
                  )
                  (0 - p) hpn1 (by omega) hq2 _ d
              rw [hlhs_c]
              congr 1
              -- Compare scalars: epsP(signAct n y tensor h c) = epsP((-y) tensor h(signAct p c))
              have hsh : (h p).toFun (signAct p (P.mod p) c) = signAct p (P.mod (p + 1)) ((h p).toFun c) := by
                dsimp only [signAct]; split; · rfl
                · exact hom_map_neg (h p) c
              rw [hsh]
              have hc_sa : ((by omega : p + 1 = 0 - n) ▸ signAct p (P.mod (p + 1)) ((h p).toFun c)) =
                  signAct p (P.mod (0 - n)) ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) :=
                (show ∀ (k : Int) (hk : p + 1 = k),
                  (hk ▸ signAct p (P.mod (p + 1)) ((h p).toFun c)) = signAct p (P.mod k) (hk ▸ (h p).toFun c)
                  from fun _ hk => by subst hk; rfl) (0 - n) (by omega)
              rw [hc_sa]
              dsimp only [signAct]
              by_cases hn2 : n % 2 = 0
              · have hp2 : ¬ p % 2 = 0 := by omega
                simp only [if_pos hn2, if_neg hp2]
                have hneg_r : pureTensor (n := 0) n ((D.mod n).neg y) ((P.mod (0 - n)).neg ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) =
                    pureTensor (n := 0) n y ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c) := by
                  have h1 : pureTensor (n := 0) n ((D.mod n).neg y) ((P.mod (0 - n)).neg ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) =
                      (tensorMod D P 0).neg (pureTensor (n := 0) n y ((P.mod (0 - n)).neg ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))) := rfl
                  have h2 : pureTensor (n := 0) n y ((P.mod (0 - n)).neg ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) =
                      (tensorMod D P 0).neg (pureTensor (n := 0) n y ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c)) := by
                    apply mod_neg_eq_of_add_eq_zero (tensorMod D P 0)
                    have ha := (Quot.sound (TensorRel.add_right (C := D) (D := P) (n := 0) n y
                      ((P.mod (0 - n)).neg ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))
                      ((by omega : p + 1 = 0 - n) ▸ (h p).toFun c))).symm
                    rw [(P.mod (0 - n)).add_left_neg] at ha
                    exact ha.trans (Quot.sound (TensorRel.zero_right n y))
                  rw [h1, h2, mod_neg_neg]
                rw [hneg_r]
              · have hp2 : p % 2 = 0 := by omega
                simp only [if_neg hn2, if_pos hp2]
            · have hne2 : ¬ 0 - p = n - 1 + 1 := by omega
              have hq1 : ¬ 0 - 1 - (p - 1) = n := by omega
              have hq2 : ¬ 0 - 1 - p = n := by omega
              simp only [dif_neg hpn1, dif_neg hne2, dif_neg hq1, dif_neg hq2, dif_neg hpn,
                hom_map_zero (D.d (n + 1)), mod_neg_zero, (D.mod n).zero_add]
              have hc1 : ((Int.add_sub_cancel n 1) ▸ (D.mod (n + 1 - 1)).zero) = (D.mod n).zero :=
                (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
              have hc2 : ((Int.sub_add_cancel n 1) ▸ (D.mod (n - 1 + 1)).zero) = (D.mod n).zero :=
                (show ∀ (k : Int) (hk : k = n), (hk ▸ (D.mod k).zero) = (D.mod n).zero from fun _ hk => by subst hk; rfl) _ _
              rw [hc1, hc2, (D.mod n).zero_add]
    have hfinal := hRT_eval ((etaP.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))
    rw [hQ0, (D.mod n).zero_add] at hfinal
    exact hfinal

/-! ## Section 6: Part 2 (=>) — Dold-Puppe Constructive Replacement -/

/-- Submodule of an R-module cut out by a predicate closed under 0, +, -, smul. -/
private abbrev subMod {R : CommRingData} (M : RMod R) (P : M.carrier -> Prop)
    (h0 : P M.zero)
    (hadd : ∀ a b, P a -> P b -> P (M.add a b))
    (hneg : ∀ a, P a -> P (M.neg a))
    (hsmul : ∀ r a, P a -> P (M.smul r a)) : RMod R where
  carrier := { x : M.carrier // P x }
  zero := ⟨M.zero, h0⟩
  add a b := ⟨M.add a.val b.val, hadd a.val b.val a.property b.property⟩
  neg a := ⟨M.neg a.val, hneg a.val a.property⟩
  smul r a := ⟨M.smul r a.val, hsmul r a.val a.property⟩
  add_assoc _ _ _ := Subtype.ext (M.add_assoc _ _ _)
  zero_add _ := Subtype.ext (M.zero_add _)
  add_comm _ _ := Subtype.ext (M.add_comm _ _)
  add_left_neg _ := Subtype.ext (M.add_left_neg _)
  smul_add r _ _ := Subtype.ext (M.smul_add r _ _)
  add_smul r s _ := Subtype.ext (M.add_smul r s _)
  mul_smul r s _ := Subtype.ext (M.mul_smul r s _)
  one_smul _ := Subtype.ext (M.one_smul _)

/-- Kernel submodule of an R-module homomorphism. -/
private abbrev kerMod {R : CommRingData} {M N : RMod R} (f : RModHom M N) : RMod R :=
  subMod M (fun x => f.toFun x = N.zero)
    (hom_map_zero f)
    (fun a b ha hb => by rw [f.map_add, ha, hb, N.zero_add])
    (fun a ha => by rw [hom_map_neg f, ha, mod_neg_zero])
    (fun r a ha => by rw [f.map_smul, ha, mod_smul_zero])

/-- Direct sum of two R-modules. -/
private abbrev directSumMod {R : CommRingData} (M N : RMod R) : RMod R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add a b := (M.add a.1 b.1, N.add a.2 b.2)
  neg a := (M.neg a.1, N.neg a.2)
  smul r a := (M.smul r a.1, N.smul r a.2)
  add_assoc _ _ _ := Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add _ := Prod.ext (M.zero_add _) (N.zero_add _)
  add_comm _ _ := Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  add_left_neg _ := Prod.ext (M.add_left_neg _) (N.add_left_neg _)
  smul_add r _ _ := Prod.ext (M.smul_add r _ _) (N.smul_add r _ _)
  add_smul r s _ := Prod.ext (M.add_smul r s _) (N.add_smul r s _)
  mul_smul r s _ := Prod.ext (M.mul_smul r s _) (N.mul_smul r s _)
  one_smul _ := Prod.ext (M.one_smul _) (N.one_smul _)

/-- Finite free R-module R^r. -/
private abbrev freeMod (R : CommRingData) (r : Nat) : RMod R where
  carrier := Fin r -> R.α
  zero := fun _ => R.zero
  add a b := fun i => R.add (a i) (b i)
  neg a := fun i => R.neg (a i)
  smul s a := fun i => R.mul s (a i)
  add_assoc _ _ _ := funext (fun _ => R.add_assoc _ _ _)
  zero_add _ := funext (fun _ => R.zero_add _)
  add_comm _ _ := funext (fun _ => R.add_comm _ _)
  add_left_neg _ := funext (fun _ => R.add_left_neg _)
  smul_add s _ _ := funext (fun _ => R.left_distrib s _ _)
  add_smul s t _ := funext (fun _ => ring_right_distrib R s t _)
  mul_smul s t _ := funext (fun _ => R.mul_assoc s t _)
  one_smul _ := funext (fun _ => R.one_mul _)

private theorem isFGProj_freeMod (R : CommRingData) (r : Nat) : IsFGProj (freeMod R r) := by
  refine ⟨r,
    fun i j => if i = j then R.one else R.zero,
    fun i => { toFun := fun v => v i, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl },
    fun v => ?_⟩
  funext j
  have hev : ∀ (n : Nat) (f : Fin n -> (Fin r -> R.α)),
      (finSum (freeMod R r) f) j = finSum (regMod R) (fun i => f i j) := by
    intro n f
    induction n with
    | zero => rfl
    | succ k ih =>
      dsimp only [finSum]
      exact congrArg (R.add (f ⟨0, Nat.zero_lt_succ k⟩ j)) (ih _)
  rw [hev]
  -- Evaluate finSum of (if i = j then v i * 1 else v i * 0)
  have hsingle : ∀ (n : Nat) (k : Fin n) (g : Fin n -> R.α),
      (∀ i : Fin n, i ≠ k -> g i = R.zero) -> finSum (regMod R) g = g k := by
    intro n
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      intro k g hg
      dsimp only [finSum]
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk0
        subst hk
        have htail : finSum (regMod R) (fun i : Fin m => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = R.zero := by
          rw [finSum_congr (regMod R) (g := fun _ => R.zero) (fun i =>
            hg _ (fun heq => by have hv := congrArg Fin.val heq; dsimp only at hv; omega)), finSum_zero (regMod R)]
        rw [htail, ring_add_zero]
      · have h0 : g ⟨0, Nat.zero_lt_succ m⟩ = R.zero := by
          apply hg
          intro heq
          exact hk0 (congrArg Fin.val heq.symm)
        rw [h0, R.zero_add]
        let k' : Fin m := ⟨k.val - 1, by omega⟩
        have hih := ih k' (fun i : Fin m => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i hi => by
          apply hg
          intro heq
          apply hi
          apply Fin.ext
          have hv := congrArg Fin.val heq
          dsimp only at hv
          dsimp only [k']
          omega)
        rw [hih]
        congr 1
        apply Fin.ext
        dsimp only [k']
        omega
  rw [hsingle r j _ (fun i hi => by
    dsimp only [freeMod]
    rw [if_neg hi, ring_mul_zero])]
  dsimp only [freeMod]
  rw [if_pos rfl, ring_mul_one]

private theorem isFGProj_directSum {R : CommRingData} {M N : RMod R}
    (hM : IsFGProj M) (hN : IsFGProj N) : IsFGProj (directSumMod M N) := by
  rcases hM with ⟨r1, e1, phi1, h1⟩
  rcases hN with ⟨r2, e2, phi2, h2⟩
  let phi : Fin (r1 + r2) -> RModHom (directSumMod M N) (regMod R) := fun i =>
    if h : i.val < r1 then
      { toFun := fun x => (phi1 ⟨i.val, h⟩).toFun x.1
        map_add := fun a b => (phi1 ⟨i.val, h⟩).map_add a.1 b.1
        map_smul := fun r a => (phi1 ⟨i.val, h⟩).map_smul r a.1 }
    else
      { toFun := fun x => (phi2 ⟨i.val - r1, by omega⟩).toFun x.2
        map_add := fun a b => (phi2 ⟨i.val - r1, by omega⟩).map_add a.2 b.2
        map_smul := fun r a => (phi2 ⟨i.val - r1, by omega⟩).map_smul r a.2 }
  refine ⟨r1 + r2,
    fun i => if h : i.val < r1 then (e1 ⟨i.val, h⟩, N.zero) else (M.zero, e2 ⟨i.val - r1, by omega⟩),
    phi, fun x => ?_⟩
  have happ := finSum_append (directSumMod M N)
    (fun i : Fin r1 => (M.smul ((phi1 i).toFun x.1) (e1 i), N.zero))
    (fun i : Fin r2 => (M.zero, N.smul ((phi2 i).toFun x.2) (e2 i)))
  have hcongr :
      finSum (directSumMod M N) (fun i : Fin (r1 + r2) =>
        (directSumMod M N).smul ((phi i).toFun x)
          (if h : i.val < r1 then (e1 ⟨i.val, h⟩, N.zero) else (M.zero, e2 ⟨i.val - r1, by omega⟩))) =
      finSum (directSumMod M N) (fun i : Fin (r1 + r2) =>
        if h : i.val < r1 then (M.smul ((phi1 ⟨i.val, h⟩).toFun x.1) (e1 ⟨i.val, h⟩), N.zero)
        else (M.zero, N.smul ((phi2 ⟨i.val - r1, by omega⟩).toFun x.2) (e2 ⟨i.val - r1, by omega⟩))) := by
    apply finSum_congr
    intro i
    dsimp only [phi]
    by_cases h : i.val < r1
    · simp only [dif_pos h]
      exact Prod.ext rfl (mod_smul_zero N _)
    · simp only [dif_neg h]
      exact Prod.ext (mod_smul_zero M _) rfl
  rw [hcongr, happ]
  have hfst : ∀ {k : Nat} (f : Fin k -> M.carrier × N.carrier),
      (finSum (directSumMod M N) f).1 = finSum M (fun i => (f i).1) := by
    intro k f; induction k with
    | zero => rfl
    | succ m ih => dsimp only [finSum]; exact congrArg (M.add (f ⟨0, Nat.zero_lt_succ m⟩).1) (ih _)
  have hsnd : ∀ {k : Nat} (f : Fin k -> M.carrier × N.carrier),
      (finSum (directSumMod M N) f).2 = finSum N (fun i => (f i).2) := by
    intro k f; induction k with
    | zero => rfl
    | succ m ih => dsimp only [finSum]; exact congrArg (N.add (f ⟨0, Nat.zero_lt_succ m⟩).2) (ih _)
  apply Prod.ext
  · dsimp only [directSumMod]
    rw [hfst, hfst, h1 x.1, finSum_zero M, mod_add_zero]
  · dsimp only [directSumMod]
    rw [hsnd, hsnd, finSum_zero N, h2 x.2, N.zero_add]

private theorem isFGProj_of_zero {R : CommRingData} {M : RMod R}
    (hz : ∀ x : M.carrier, x = M.zero) : IsFGProj M :=
  ⟨0, Fin.elim0, Fin.elim0, fun x => (hz x).symm⟩

/-- Finite-rank factorization datum for an endomorphism of M. -/
private structure FinFactor {R : CommRingData} (M : RMod R) where
  rank : Nat
  gen : Fin rank -> M.carrier
  coord : Fin rank -> RModHom M (regMod R)

private def FinFactor.eval {R : CommRingData} {M : RMod R} (F : FinFactor M) : RModHom M M where
  toFun x := finSum M (fun i => M.smul ((F.coord i).toFun x) (F.gen i))
  map_add x y := by
    rw [← finSum_add]
    apply finSum_congr
    intro i
    rw [(F.coord i).map_add, M.add_smul]
  map_smul r x := by
    rw [← finSum_smul]
    apply finSum_congr
    intro i
    rw [(F.coord i).map_smul, M.mul_smul]

private def FinFactor.conj {R : CommRingData} {M N : RMod R}
    (u : RModHom M N) (v : RModHom N M) (F : FinFactor M) : FinFactor N where
  rank := F.rank
  gen i := u.toFun (F.gen i)
  coord i := RModHom.comp (F.coord i) v

private theorem FinFactor.conj_eval {R : CommRingData} {M N : RMod R}
    (u : RModHom M N) (v : RModHom N M) (F : FinFactor M) (y : N.carrier) :
    (F.conj u v).eval.toFun y = u.toFun (F.eval.toFun (v.toFun y)) := by
  dsimp only [FinFactor.eval, FinFactor.conj, RModHom.comp]
  rw [finSum_map u]
  apply finSum_congr
  intro i
  exact (u.map_smul _ _).symm

/-- A chain complex equipped with a homotopy contraction modulo finite-rank endomorphisms:
    d_{n+1}(t_n x) + t_{n-1}(d_n x) + F_n.eval(x) = x. -/
private def HasFinFactorHomotopy {R : CommRingData} (X : ChainComplex R) : Prop :=
  ∃ (t : ∀ n : Int, RModHom (X.mod n) (X.mod (n + 1))) (F : ∀ n : Int, FinFactor (X.mod n)),
    ∀ (n : Int) (x : (X.mod n).carrier),
      (X.mod n).add
        ((X.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (X.d (n + 1)).toFun ((t n).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((X.d n).toFun x)))
        ((F n).eval.toFun x) = x

/-- Transferring a finite-factor homotopy along a chain homotopy equivalence (preserving degreewise vanishing of F). -/
private theorem transfer_finFactorHomotopy {R : CommRingData} {X Y : ChainComplex R}
    (u : ChainMap X Y) (v : ChainMap Y X)
    (huv : ChainHomotopy (ChainMap.comp u v) (ChainMap.id Y))
    (t : ∀ n : Int, RModHom (X.mod n) (X.mod (n + 1)))
    (F : ∀ n : Int, FinFactor (X.mod n))
    (ht : ∀ (n : Int) (x : (X.mod n).carrier),
      (X.mod n).add
        ((X.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (X.d (n + 1)).toFun ((t n).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((X.d n).toFun x)))
        ((F n).eval.toFun x) = x) :
    ∃ (t' : ∀ n : Int, RModHom (Y.mod n) (Y.mod (n + 1))),
      ∀ (n : Int) (y : (Y.mod n).carrier),
        (Y.mod n).add
          ((Y.mod n).add
            ((Int.add_sub_cancel n 1) ▸ (Y.d (n + 1)).toFun ((t' n).toFun y))
            ((Int.sub_add_cancel n 1) ▸ (t' (n - 1)).toFun ((Y.d n).toFun y)))
          (((F n).conj (u.f n) (v.f n)).eval.toFun y) = y := by
  rcases huv with ⟨h, hh⟩
  refine ⟨fun n => addHom (negHom (h n)) (RModHom.comp (u.f (n + 1)) (RModHom.comp (t n) (v.f n))),
    fun n y => ?_⟩
  rw [FinFactor.conj_eval]
  dsimp only [addHom, negHom, RModHom.comp]
  rw [(Y.d (n + 1)).map_add, hom_map_neg (Y.d (n + 1)), u.comm (n + 1), ← v.comm n]
  have hc_add1 : ∀ a b, ((Int.add_sub_cancel n 1) ▸ (Y.mod (n + 1 - 1)).add a b) =
      (Y.mod n).add ((Int.add_sub_cancel n 1) ▸ a) ((Int.add_sub_cancel n 1) ▸ b) :=
    (show ∀ (k : Int) (hk : k = n) (a b : (Y.mod k).carrier),
      (hk ▸ (Y.mod k).add a b) = (Y.mod n).add (hk ▸ a) (hk ▸ b)
      from fun _ hk _ _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1)
  have hc_neg1 : ∀ a, ((Int.add_sub_cancel n 1) ▸ (Y.mod (n + 1 - 1)).neg a) =
      (Y.mod n).neg ((Int.add_sub_cancel n 1) ▸ a) :=
    (show ∀ (k : Int) (hk : k = n) (a : (Y.mod k).carrier),
      (hk ▸ (Y.mod k).neg a) = (Y.mod n).neg (hk ▸ a)
      from fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1)
  have hc_add2 : ∀ a b, ((Int.sub_add_cancel n 1) ▸ (Y.mod (n - 1 + 1)).add a b) =
      (Y.mod n).add ((Int.sub_add_cancel n 1) ▸ a) ((Int.sub_add_cancel n 1) ▸ b) :=
    (show ∀ (k : Int) (hk : k = n) (a b : (Y.mod k).carrier),
      (hk ▸ (Y.mod k).add a b) = (Y.mod n).add (hk ▸ a) (hk ▸ b)
      from fun _ hk _ _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1)
  have hc_neg2 : ∀ a, ((Int.sub_add_cancel n 1) ▸ (Y.mod (n - 1 + 1)).neg a) =
      (Y.mod n).neg ((Int.sub_add_cancel n 1) ▸ a) :=
    (show ∀ (k : Int) (hk : k = n) (a : (Y.mod k).carrier),
      (hk ▸ (Y.mod k).neg a) = (Y.mod n).neg (hk ▸ a)
      from fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1)
  have hc_u1 : ∀ z, ((Int.add_sub_cancel n 1) ▸ (u.f (n + 1 - 1)).toFun z) =
      (u.f n).toFun ((Int.add_sub_cancel n 1) ▸ z) :=
    (show ∀ (k : Int) (hk : k = n) (z : (X.mod k).carrier),
      (hk ▸ (u.f k).toFun z) = (u.f n).toFun (hk ▸ z)
      from fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1)
  have hc_u2 : ∀ z, ((Int.sub_add_cancel n 1) ▸ (u.f (n - 1 + 1)).toFun z) =
      (u.f n).toFun ((Int.sub_add_cancel n 1) ▸ z) :=
    (show ∀ (k : Int) (hk : k = n) (z : (X.mod k).carrier),
      (hk ▸ (u.f k).toFun z) = (u.f n).toFun (hk ▸ z)
      from fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1)
  rw [hc_add1, hc_neg1, hc_add2, hc_neg2, hc_u1, hc_u2]
  rw [mod_add_four (Y.mod n), ← mod_neg_add (Y.mod n), hh n y]
  dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id]
  rw [(Y.mod n).add_assoc, ← (u.f n).map_add, ← (u.f n).map_add, ht n ((v.f n).toFun y)]
  rw [mod_neg_add, mod_neg_neg, (Y.mod n).add_comm ((Y.mod n).neg _) y, (Y.mod n).add_assoc,
      (Y.mod n).add_left_neg, mod_add_zero]


/-- Transport an R-module homomorphism along module equalities. -/
private def castModHom {R : CommRingData} {A B A' B' : RMod R}
    (hA : A' = A) (hB : B' = B) (f : RModHom A B) : RModHom A' B' where
  toFun x := congrArg RMod.carrier hB.symm ▸ f.toFun (congrArg RMod.carrier hA ▸ x)
  map_add x1 x2 := by subst hA; subst hB; exact f.map_add x1 x2
  map_smul r x1 := by subst hA; subst hB; exact f.map_smul r x1

private theorem castModHom_comp {R : CommRingData} {A B C A' B' C' : RMod R}
    (hA : A' = A) (hB1 hB2 : B' = B) (hC : C' = C) (g : RModHom B C) (f : RModHom A B) (x : A'.carrier) :
    (castModHom hB2 hC g).toFun ((castModHom hA hB1 f).toFun x) =
    (castModHom hA hC (RModHom.comp g f)).toFun x := by
  subst hA; subst hB1; subst hC; rfl

private theorem castModHom_zero {R : CommRingData} {A B A' B' : RMod R}
    (hA : A' = A) (hB : B' = B) (f : RModHom A B) (x : A'.carrier)
    (hz : f.toFun (congrArg RMod.carrier hA ▸ x) = B.zero) :
    (castModHom hA hB f).toFun x = B'.zero := by
  subst hA; subst hB; exact hz

private theorem castModHom_id_eq {R : CommRingData} {A A' : RMod R}
    (hA : A' = A) (f : RModHom A A) (hf : ∀ a, f.toFun a = a) (x : A'.carrier) :
    (castModHom hA hA f).toFun x = x := by
  subst hA; exact hf x

private theorem castModHom_left_eq {R : CommRingData} {A B C A' : RMod R}
    (hA : A' = A) (g : RModHom B C) (f : RModHom A B) (h : RModHom A C)
    (heq : ∀ a, g.toFun (f.toFun a) = h.toFun a) (x : A'.carrier) :
    g.toFun ((castModHom hA rfl f).toFun x) = (castModHom hA rfl h).toFun x := by
  subst hA; exact heq x

private theorem cast_zero_mod {R : CommRingData} (f : Int -> RMod R) {m n : Int} (h : m = n) :
    (h ▸ (f m).zero : (f n).carrier) = (f n).zero := by
  subst h; rfl

private theorem chain_d_d_cast {R : CommRingData} (C : ChainComplex R) (n : Int) (x : (C.mod (n + 1)).carrier) :
    (C.d n).toFun ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun x) = (C.mod (n - 1)).zero := by
  have h : ∀ (k : Int) (hk : k = n) (h1 : k - 1 = n - 1) (z : (C.mod k).carrier),
      (C.d n).toFun (hk ▸ z) = h1 ▸ (C.d k).toFun z := by intro k hk h1 z; subst hk; rfl
  rw [h (n + 1 - 1) (Int.add_sub_cancel n 1) (by omega), C.d_sq (n + 1)]
  exact (show ∀ (k : Int) (hk : k = n - 1), (hk ▸ (C.mod k).zero) = (C.mod (n - 1)).zero from fun _ hk => by subst hk; rfl) _ (by omega)

private def truncAboveMod {R : CommRingData} (C : ChainComplex R) (b : Int)
    (e : RModHom (C.mod b) (C.mod b)) (n : Int) : RMod R :=
  if n < b then C.mod n else if n = b then kerMod e else zeroMod R

private def truncAboveDB {R : CommRingData} (C : ChainComplex R) (b : Int)
    (e : RModHom (C.mod b) (C.mod b)) : RModHom (kerMod e) (C.mod (b - 1)) where
  toFun x := (C.d b).toFun x.val
  map_add a b' := (C.d b).map_add a.val b'.val
  map_smul r a := (C.d b).map_smul r a.val

private def truncAboveComplex {R : CommRingData} (C : ChainComplex R) (b : Int)
    (e : RModHom (C.mod b) (C.mod b)) : ChainComplex R where
  mod := truncAboveMod C b e
  d n :=
    if hlt : n < b then
      castModHom
        (show truncAboveMod C b e n = C.mod n by dsimp only [truncAboveMod]; rw [if_pos hlt])
        (show truncAboveMod C b e (n - 1) = C.mod (n - 1) by dsimp only [truncAboveMod]; rw [if_pos (by omega)])
        (C.d n)
    else if heq : n = b then
      castModHom
        (show truncAboveMod C b e n = kerMod e by dsimp only [truncAboveMod]; rw [if_neg hlt, if_pos heq])
        (show truncAboveMod C b e (n - 1) = C.mod (b - 1) by subst n; dsimp only [truncAboveMod]; rw [if_pos (by omega)])
        (truncAboveDB C b e)
    else
      zeroHom (truncAboveMod C b e n) (truncAboveMod C b e (n - 1))
  d_sq n x := by
    by_cases hlt : n < b
    · have hlt1 : n - 1 < b := by omega
      simp only [dif_pos hlt, dif_pos hlt1]
      rw [castModHom_comp]
      exact castModHom_zero _ _ _ x (C.d_sq n _)
    · by_cases heq : n = b
      · subst n
        have hlt1 : b - 1 < b := by omega
        simp only [dif_neg hlt, dite_true, dif_pos hlt1]
        rw [castModHom_comp]
        exact castModHom_zero _ _ _ x (C.d_sq b _)
      · simp only [dif_neg hlt, dif_neg heq]
        exact hom_map_zero _

/-- Step A: Upper truncation above degree b. -/
private theorem truncate_above {R : CommRingData} (C : ChainComplex R) (b : Int)
    (t : ∀ n : Int, RModHom (C.mod n) (C.mod (n + 1)))
    (F : ∀ n : Int, FinFactor (C.mod n))
    (ht : ∀ (n : Int) (x : (C.mod n).carrier),
      (C.mod n).add
        ((C.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((t n).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((C.d n).toFun x)))
        ((F n).eval.toFun x) = x)
    (hhi : ∀ n : Int, b < n -> ∀ x : (C.mod n).carrier, (F n).eval.toFun x = (C.mod n).zero) :
    ∃ (C' : ChainComplex R) (u : ChainMap C C') (v : ChainMap C' C),
      ChainHomotopy (ChainMap.comp v u) (ChainMap.id C) ∧
      ChainHomotopy (ChainMap.comp u v) (ChainMap.id C') ∧
      (∀ n : Int, b < n -> ∀ x : (C'.mod n).carrier, x = (C'.mod n).zero) := by
  let e : RModHom (C.mod b) (C.mod b) :=
    { toFun := fun x => (Int.add_sub_cancel b 1) ▸ (C.d (b + 1)).toFun ((t b).toFun x)
      map_add := fun x1 x2 => by
        rw [(t b).map_add, (C.d (b + 1)).map_add]
        exact (show ∀ (k : Int) (hk : k = b) (a b' : (C.mod k).carrier),
          (hk ▸ (C.mod k).add a b') = (C.mod b).add (hk ▸ a) (hk ▸ b')
          from fun _ hk _ _ => by subst hk; rfl) (b + 1 - 1) (Int.add_sub_cancel b 1) _ _
      map_smul := fun r x => by
        rw [(t b).map_smul, (C.d (b + 1)).map_smul]
        exact (show ∀ (k : Int) (hk : k = b) (a : (C.mod k).carrier),
          (hk ▸ (C.mod k).smul r a) = (C.mod b).smul r (hk ▸ a)
          from fun _ hk _ => by subst hk; rfl) (b + 1 - 1) (Int.add_sub_cancel b 1) _ }
  have hde : ∀ x, (C.d b).toFun (e.toFun x) = (C.mod (b - 1)).zero := fun x =>
    chain_d_d_cast C b ((t b).toFun x)
  have hed : ∀ y : (C.mod (b + 1)).carrier,
      e.toFun ((Int.add_sub_cancel b 1) ▸ (C.d (b + 1)).toFun y) =
      ((Int.add_sub_cancel b 1) ▸ (C.d (b + 1)).toFun y) := by
    intro y
    have h1 := ht (b + 1) y
    rw [hhi (b + 1) (by omega) y, mod_add_zero] at h1
    have h2 := congrArg (C.d (b + 1)).toFun h1
    rw [(C.d (b + 1)).map_add, chain_d_d_cast C (b + 1) ((t (b + 1)).toFun y), (C.mod (b + 1 - 1)).zero_add] at h2
    have hcast_t : ((Int.sub_add_cancel (b + 1) 1) ▸ (t (b + 1 - 1)).toFun ((C.d (b + 1)).toFun y)) =
        (t b).toFun ((Int.add_sub_cancel b 1) ▸ (C.d (b + 1)).toFun y) :=
      (show ∀ (k : Int) (hk : k = b) (h1' : k + 1 = b + 1) (z : (C.mod k).carrier),
        (h1' ▸ (t k).toFun z) = (t b).toFun (hk ▸ z)
        from fun _ hk _ _ => by subst hk; rfl) (b + 1 - 1) (Int.add_sub_cancel b 1) (Int.sub_add_cancel (b + 1) 1) _
    rw [hcast_t] at h2
    exact congrArg (fun z => (Int.add_sub_cancel b 1) ▸ z) h2
  have hidem : ∀ x, e.toFun (e.toFun x) = e.toFun x := fun x => hed ((t b).toFun x)
  let dB := truncAboveDB C b e
  let projB : RModHom (C.mod b) (kerMod e) := {
    toFun := fun x => ⟨(C.mod b).add x ((C.mod b).neg (e.toFun x)), by
      dsimp only; rw [e.map_add, hom_map_neg e, hidem, mod_add_right_neg]⟩
    map_add := fun a b' => Subtype.ext (by dsimp only [kerMod, subMod]; rw [e.map_add, mod_neg_add, mod_add_four])
    map_smul := fun r a => Subtype.ext (by dsimp only [kerMod, subMod]; rw [e.map_smul, (C.mod b).smul_add, mod_smul_neg])
  }
  let inclB : RModHom (kerMod e) (C.mod b) := {
    toFun := fun x => x.val
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  let u : ChainMap C (truncAboveComplex C b e) := {
    f := fun n =>
      if hlt : n < b then
        castModHom rfl (show truncAboveMod C b e n = C.mod n by dsimp only [truncAboveMod]; rw [if_pos hlt]) (RModHom.id (C.mod n))
      else if heq : n = b then
        castModHom (by subst n; rfl) (show truncAboveMod C b e n = kerMod e by dsimp only [truncAboveMod]; rw [if_neg hlt, if_pos heq]) projB
      else
        zeroHom (C.mod n) (truncAboveMod C b e n)
    comm := fun n x => by
      by_cases hlt : n < b
      · have hlt1 : n - 1 < b := by omega
        dsimp only [truncAboveComplex] at x ⊢
        simp only [dif_pos hlt, dif_pos hlt1]
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod (n - 1)),
            (castModHom rfl hM (RModHom.comp (C.d n) (RModHom.id (C.mod n)))).toFun x =
            (castModHom rfl hM (RModHom.id (C.mod (n - 1)))).toFun ((C.d n).toFun x) := by
          intro M hM; subst hM; rfl
        exact hstep _ _
      · by_cases heq : n = b
        · subst n
          have hlt1 : b - 1 < b := by omega
          dsimp only [truncAboveComplex] at x ⊢
          simp only [dif_neg hlt, dite_true, dif_pos hlt1]
          rw [castModHom_comp]
          have hstep : ∀ (M : RMod R) (hM : M = C.mod (b - 1)),
              (castModHom rfl hM (RModHom.comp dB projB)).toFun x =
              (castModHom rfl hM (RModHom.id (C.mod (b - 1)))).toFun ((C.d b).toFun x) := by
            intro M hM; subst hM
            dsimp only [castModHom, RModHom.comp, dB, truncAboveDB, projB, RModHom.id]
            rw [(C.d b).map_add, hom_map_neg (C.d b), hde x, mod_neg_zero, mod_add_zero]
          exact hstep _ _
        · dsimp only [truncAboveComplex]
          simp only [dif_neg hlt, dif_neg heq]
          by_cases h1 : n - 1 = b
          · have hlt1 : ¬ n - 1 < b := by omega
            have hn : n = b + 1 := by omega
            subst hn
            simp only [dif_neg hlt1, dif_pos h1]
            dsimp only [zeroHom]
            exact (castModHom_zero (show C.mod (b + 1 - 1) = C.mod b from congrArg C.mod h1) _ projB ((C.d (b + 1)).toFun x) (by
              apply Subtype.ext
              dsimp only [projB, kerMod, subMod]
              have hc : (congrArg RMod.carrier (congrArg C.mod h1) ▸ (C.d (b + 1)).toFun x) =
                  ((Int.add_sub_cancel b 1) ▸ (C.d (b + 1)).toFun x) :=
                (show ∀ (k : Int) (hk : k = b) (z : (C.mod k).carrier),
                  (congrArg RMod.carrier (congrArg C.mod hk) ▸ z) = (hk ▸ z)
                  from fun _ hk _ => by subst hk; rfl) (b + 1 - 1) h1 _
              rw [hc, hed x, mod_add_right_neg])).symm
          · have hlt1 : ¬ n - 1 < b := by omega
            simp only [dif_neg hlt1, dif_neg h1]; rfl
  }
  let v : ChainMap (truncAboveComplex C b e) C := {
    f := fun n =>
      if hlt : n < b then
        castModHom (show truncAboveMod C b e n = C.mod n by dsimp only [truncAboveMod]; rw [if_pos hlt]) rfl (RModHom.id (C.mod n))
      else if heq : n = b then
        castModHom (show truncAboveMod C b e n = kerMod e by dsimp only [truncAboveMod]; rw [if_neg hlt, if_pos heq]) (by subst n; rfl) inclB
      else
        zeroHom (truncAboveMod C b e n) (C.mod n)
    comm := fun n x => by
      by_cases hlt : n < b
      · have hlt1 : n - 1 < b := by omega
        dsimp only [truncAboveComplex] at x ⊢
        simp only [dif_pos hlt, dif_pos hlt1]
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod n) (z : M.carrier),
            (C.d n).toFun ((castModHom hM rfl (RModHom.id (C.mod n))).toFun z) =
            (castModHom hM rfl (RModHom.comp (RModHom.id (C.mod (n - 1))) (C.d n))).toFun z := by
          intro M hM z; subst hM; rfl
        exact hstep _ _ x
      · by_cases heq : n = b
        · subst n
          have hlt1 : b - 1 < b := by omega
          dsimp only [truncAboveComplex] at x ⊢
          simp only [dif_neg hlt, dite_true, dif_pos hlt1]
          rw [castModHom_comp]
          exact castModHom_left_eq _ _ _ _ (fun _ => rfl) x
        · dsimp only [truncAboveComplex]
          simp only [dif_neg hlt, dif_neg heq]
          exact (hom_map_zero (C.d n)).trans (hom_map_zero _).symm
  }
  refine ⟨(truncAboveComplex C b e), u, v, ?_, ?_, ?_⟩
  · refine ⟨fun n => if b ≤ n then negHom (t n) else zeroHom (C.mod n) (C.mod (n + 1)), fun n x => ?_⟩
    dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, u, v, truncAboveComplex]
    by_cases hlt : n < b
    · have hge : ¬ b ≤ n := by omega
      have hge1 : ¬ b ≤ n - 1 := by omega
      simp only [if_neg hge, if_neg hge1, dif_pos hlt]
      rw [castModHom_comp]
      dsimp only [zeroHom, castModHom, RModHom.comp, RModHom.id]
      have hz1 : ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun (C.mod (n + 1)).zero) = (C.mod n).zero := by
        rw [hom_map_zero (C.d (n + 1))]
        exact (show ∀ (k : Int) (hk : k = n), (hk ▸ (C.mod k).zero) = (C.mod n).zero from fun _ hk => by subst hk; rfl) _ _
      have hz2 : ((Int.sub_add_cancel n 1) ▸ (C.mod (n - 1 + 1)).zero) = (C.mod n).zero :=
        (show ∀ (k : Int) (hk : k = n), (hk ▸ (C.mod k).zero) = (C.mod n).zero from fun _ hk => by subst hk; rfl) _ _
      rw [hz1, hz2, (C.mod n).zero_add, mod_add_right_neg]
    · by_cases heq : n = b
      · subst n
        have hge : b ≤ b := Int.le_refl b
        have hge1 : ¬ b ≤ b - 1 := by omega
        simp only [if_pos hge, if_neg hge1, dif_neg hlt, dite_true]
        rw [castModHom_comp]
        dsimp only [negHom, zeroHom, castModHom, RModHom.comp, inclB, projB]
        rw [hom_map_neg (C.d (b + 1))]
        have hz2 : ((Int.sub_add_cancel b 1) ▸ (C.mod (b - 1 + 1)).zero) = (C.mod b).zero :=
          (show ∀ (k : Int) (hk : k = b), (hk ▸ (C.mod k).zero) = (C.mod b).zero from fun _ hk => by subst hk; rfl) _ _
        have hc_neg : ((Int.add_sub_cancel b 1) ▸ (C.mod (b + 1 - 1)).neg ((C.d (b + 1)).toFun ((t b).toFun x))) =
            (C.mod b).neg (e.toFun x) :=
          (show ∀ (k : Int) (hk : k = b) (a : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg a) = (C.mod b).neg (hk ▸ a)
            from fun _ hk _ => by subst hk; rfl) (b + 1 - 1) (Int.add_sub_cancel b 1) _
        rw [hz2, mod_add_zero, hc_neg, (C.mod b).add_comm x ((C.mod b).neg (e.toFun x)),
            (C.mod b).add_assoc, mod_add_right_neg, mod_add_zero]
      · have hgt : b < n := by omega
        have hge : b ≤ n := by omega
        have hge1 : b ≤ n - 1 := by omega
        simp only [if_pos hge, if_pos hge1, dif_neg hlt, dif_neg heq]
        dsimp only [negHom, zeroHom]
        rw [hom_map_neg (C.d (n + 1)), (C.mod n).zero_add]
        have hc_neg1 : ((Int.add_sub_cancel n 1) ▸ (C.mod (n + 1 - 1)).neg ((C.d (n + 1)).toFun ((t n).toFun x))) =
            (C.mod n).neg ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((t n).toFun x)) :=
          (show ∀ (k : Int) (hk : k = n) (a : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg a) = (C.mod n).neg (hk ▸ a)
            from fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _
        have hc_neg2 : ((Int.sub_add_cancel n 1) ▸ (C.mod (n - 1 + 1)).neg ((t (n - 1)).toFun ((C.d n).toFun x))) =
            (C.mod n).neg ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((C.d n).toFun x)) :=
          (show ∀ (k : Int) (hk : k = n) (a : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg a) = (C.mod n).neg (hk ▸ a)
            from fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _
        rw [hc_neg1, hc_neg2, ← mod_neg_add (C.mod n)]
        have htx := ht n x
        rw [hhi n hgt x, mod_add_zero] at htx
        rw [htx]
  · have hEq : ChainMap.comp u v = ChainMap.id (truncAboveComplex C b e) := by
      apply chainMap_ext
      intro n x
      dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, u, v, truncAboveComplex] at x ⊢
      by_cases hlt : n < b
      · simp only [dif_pos hlt]
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod n) (z : M.carrier),
            (castModHom hM hM (RModHom.comp (RModHom.id (C.mod n)) (RModHom.id (C.mod n)))).toFun z = z := by
          intro M hM z; subst hM; rfl
        exact hstep _ _ x
      · by_cases heq : n = b
        · subst n
          simp only [dif_neg hlt, dite_true]
          rw [castModHom_comp]
          have hstep : ∀ (M : RMod R) (hM : M = kerMod e) (z : M.carrier),
              (castModHom hM hM (RModHom.comp projB inclB)).toFun z = z := by
            intro M hM z; subst hM
            apply Subtype.ext
            dsimp only [castModHom, RModHom.comp, projB, inclB]
            rw [z.property, mod_neg_zero, mod_add_zero]
          exact hstep _ _ x
        · simp only [dif_neg hlt, dif_neg heq]
          have he : truncAboveMod C b e n = zeroMod R := by dsimp only [truncAboveMod]; rw [if_neg hlt, if_neg heq]
          exact (show ∀ (M : RMod R) (h : M = zeroMod R) (z : M.carrier), M.zero = z
            from fun _ h z => by subst h; rfl) (truncAboveMod C b e n) he x
    rw [hEq]
    exact chainHomotopy_refl _
  · intro n hgt x
    have hlt : ¬ n < b := by omega
    have hne : ¬ n = b := by omega
    have he : (truncAboveComplex C b e).mod n = zeroMod R := by dsimp only [truncAboveComplex, truncAboveMod]; rw [if_neg hlt, if_neg hne]
    exact (show ∀ (M : RMod R) (h : M = zeroMod R) (z : M.carrier), z = M.zero
      from fun _ h z => by subst h; rfl) ((truncAboveComplex C b e).mod n) he x

private def truncBelowMod {R : CommRingData} (C : ChainComplex R) (a : Int)
    (e : RModHom (C.mod a) (C.mod a)) (n : Int) : RMod R :=
  if a < n then C.mod n else if n = a then kerMod e else zeroMod R

private def truncBelowDAp1 {R : CommRingData} (C : ChainComplex R) (a : Int)
    (e : RModHom (C.mod a) (C.mod a))
    (hed : ∀ y : (C.mod (a + 1)).carrier, e.toFun ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun y) = (C.mod a).zero) :
    RModHom (C.mod (a + 1)) (kerMod e) where
  toFun y := ⟨(Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun y, hed y⟩
  map_add y1 y2 := Subtype.ext (by
    dsimp only [kerMod, subMod]
    rw [(C.d (a + 1)).map_add]
    exact (show ∀ (k : Int) (hk : k = a) (w1 w2 : (C.mod k).carrier),
      (hk ▸ (C.mod k).add w1 w2) = (C.mod a).add (hk ▸ w1) (hk ▸ w2)
      from fun _ hk _ _ => by subst hk; rfl) (a + 1 - 1) (Int.add_sub_cancel a 1) _ _)
  map_smul r y1 := Subtype.ext (by
    dsimp only [kerMod, subMod]
    rw [(C.d (a + 1)).map_smul]
    exact (show ∀ (k : Int) (hk : k = a) (w1 : (C.mod k).carrier),
      (hk ▸ (C.mod k).smul r w1) = (C.mod a).smul r (hk ▸ w1)
      from fun _ hk _ => by subst hk; rfl) (a + 1 - 1) (Int.add_sub_cancel a 1) _)

private def truncBelowComplex {R : CommRingData} (C : ChainComplex R) (a : Int)
    (e : RModHom (C.mod a) (C.mod a))
    (hed : ∀ y : (C.mod (a + 1)).carrier, e.toFun ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun y) = (C.mod a).zero) :
    ChainComplex R where
  mod := truncBelowMod C a e
  d n :=
    if hgt1 : a + 1 < n then
      castModHom
        (show truncBelowMod C a e n = C.mod n by dsimp only [truncBelowMod]; rw [if_pos (by omega)])
        (show truncBelowMod C a e (n - 1) = C.mod (n - 1) by dsimp only [truncBelowMod]; rw [if_pos (by omega)])
        (C.d n)
    else if heq1 : n = a + 1 then
      castModHom
        (show truncBelowMod C a e n = C.mod (a + 1) by subst n; dsimp only [truncBelowMod]; rw [if_pos (by omega)])
        (show truncBelowMod C a e (n - 1) = kerMod e by subst n; dsimp only [truncBelowMod]; rw [if_neg (by omega), if_pos (by omega)])
        (truncBelowDAp1 C a e hed)
    else
      zeroHom (truncBelowMod C a e n) (truncBelowMod C a e (n - 1))
  d_sq n x := by
    by_cases hgt2 : a + 2 < n
    · have hgt1 : a + 1 < n := by omega
      have hgt1' : a + 1 < n - 1 := by omega
      simp only [dif_pos hgt1, dif_pos hgt1']
      rw [castModHom_comp]
      exact castModHom_zero _ _ _ x (C.d_sq n _)
    · by_cases heq2 : n = a + 2
      · subst n
        have hgt1 : a + 1 < a + 2 := by omega
        have hngt1' : ¬ a + 1 < a + 2 - 1 := by omega
        have heq1' : a + 2 - 1 = a + 1 := by omega
        simp only [dif_pos hgt1, dif_neg hngt1', dif_pos heq1']
        have hstep : ∀ (M1 M2 M3 : RMod R) (e1 : M1 = C.mod (a + 2)) (e2 : M2 = C.mod (a + 2 - 1))
            (e2' : M2 = C.mod (a + 1)) (e3 : M3 = kerMod e) (z : M1.carrier),
            (castModHom e2' e3 (truncBelowDAp1 C a e hed)).toFun ((castModHom e1 e2 (C.d (a + 2))).toFun z) = M3.zero := by
          intro M1 M2 M3 e1 e2 e2' e3 z
          subst e1; subst e3
          dsimp only [castModHom, truncBelowDAp1]
          apply Subtype.ext
          dsimp only [kerMod, subMod]
          have hc1 : ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun (congrArg RMod.carrier e2' ▸ (congrArg RMod.carrier e2.symm ▸ (C.d (a + 2)).toFun z))) =
              ((by omega : a + 2 - 1 - 1 = a) ▸ (C.d (a + 2 - 1)).toFun ((C.d (a + 2)).toFun z)) :=
            (show ∀ (k : Int) (hk : k = a + 1) (h1' : k - 1 = a) (M : RMod R) (p1 : M = C.mod k) (p2 : M = C.mod (a + 1)) (w : (C.mod k).carrier),
              ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun (congrArg RMod.carrier p2 ▸ (congrArg RMod.carrier p1.symm ▸ w))) =
              (h1' ▸ (C.d k).toFun w)
              from fun _ hk _ _ p1 _ _ => by subst hk; subst p1; rfl) (a + 2 - 1) heq1' (by omega) M2 e2 e2' ((C.d (a + 2)).toFun z)
          rw [hc1, C.d_sq (a + 2)]
          exact (show ∀ (k : Int) (hk : k = a), (hk ▸ (C.mod k).zero) = (C.mod a).zero from fun _ hk => by subst hk; rfl) _ _
        exact hstep _ _ _ _ _ _ _ x
      · have hngt1' : ¬ a + 1 < n - 1 := by omega
        have hneq1' : ¬ n - 1 = a + 1 := by omega
        simp only [dif_neg hngt1', dif_neg hneq1']; rfl

/-- Step B: Lower truncation below degree a (preserving upper bound b). -/
private theorem truncate_below {R : CommRingData} (C : ChainComplex R) (a b : Int)
    (t : ∀ n : Int, RModHom (C.mod n) (C.mod (n + 1)))
    (F : ∀ n : Int, FinFactor (C.mod n))
    (ht : ∀ (n : Int) (x : (C.mod n).carrier),
      (C.mod n).add
        ((C.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((t n).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((C.d n).toFun x)))
        ((F n).eval.toFun x) = x)
    (hlo : ∀ n : Int, n < a -> ∀ x : (C.mod n).carrier, (F n).eval.toFun x = (C.mod n).zero)
    (hhi : ∀ n : Int, b < n -> ∀ x : (C.mod n).carrier, x = (C.mod n).zero) :
    ∃ (C' : ChainComplex R) (u : ChainMap C C') (v : ChainMap C' C),
      ChainHomotopy (ChainMap.comp v u) (ChainMap.id C) ∧
      ChainHomotopy (ChainMap.comp u v) (ChainMap.id C') ∧
      (∀ n : Int, (n < a ∨ b < n) -> ∀ x : (C'.mod n).carrier, x = (C'.mod n).zero) := by
  let e : RModHom (C.mod a) (C.mod a) :=
    { toFun := fun x => (Int.sub_add_cancel a 1) ▸ (t (a - 1)).toFun ((C.d a).toFun x)
      map_add := fun x1 x2 => by
        rw [(C.d a).map_add, (t (a - 1)).map_add]
        exact (show ∀ (k : Int) (hk : k = a) (u1 u2 : (C.mod k).carrier),
          (hk ▸ (C.mod k).add u1 u2) = (C.mod a).add (hk ▸ u1) (hk ▸ u2)
          from fun _ hk _ _ => by subst hk; rfl) (a - 1 + 1) (Int.sub_add_cancel a 1) _ _
      map_smul := fun r x => by
        rw [(C.d a).map_smul, (t (a - 1)).map_smul]
        exact (show ∀ (k : Int) (hk : k = a) (u1 : (C.mod k).carrier),
          (hk ▸ (C.mod k).smul r u1) = (C.mod a).smul r (hk ▸ u1)
          from fun _ hk _ => by subst hk; rfl) (a - 1 + 1) (Int.sub_add_cancel a 1) _ }
  have hed : ∀ y : (C.mod (a + 1)).carrier,
      e.toFun ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun y) = (C.mod a).zero := by
    intro y
    dsimp only [e]
    rw [chain_d_d_cast C a y, hom_map_zero (t (a - 1))]
    exact (show ∀ (k : Int) (hk : k = a), (hk ▸ (C.mod k).zero) = (C.mod a).zero
      from fun _ hk => by subst hk; rfl) _ _
  have hde : ∀ x : (C.mod a).carrier, (C.d a).toFun (e.toFun x) = (C.d a).toFun x := by
    intro x
    have h1 := ht (a - 1) ((C.d a).toFun x)
    rw [hlo (a - 1) (by omega), mod_add_zero, C.d_sq a, hom_map_zero (t (a - 1 - 1))] at h1
    have hz2 : ((Int.sub_add_cancel (a - 1) 1) ▸ (C.mod (a - 1 - 1 + 1)).zero) = (C.mod (a - 1)).zero :=
      (show ∀ (k : Int) (hk : k = a - 1), (hk ▸ (C.mod k).zero) = (C.mod (a - 1)).zero
        from fun _ hk => by subst hk; rfl) _ _
    rw [hz2, mod_add_zero] at h1
    have hc : ((Int.add_sub_cancel (a - 1) 1) ▸ (C.d (a - 1 + 1)).toFun ((t (a - 1)).toFun ((C.d a).toFun x))) =
        (C.d a).toFun (e.toFun x) :=
      (show ∀ (k : Int) (hk : k = a) (h1' : k - 1 = a - 1) (z : (C.mod k).carrier),
        (h1' ▸ (C.d k).toFun z) = (C.d a).toFun (hk ▸ z)
        from fun _ hk _ _ => by subst hk; rfl) (a - 1 + 1) (Int.sub_add_cancel a 1) (Int.add_sub_cancel (a - 1) 1) _
    rw [← hc]
    exact h1
  have hidem : ∀ x, e.toFun (e.toFun x) = e.toFun x := by
    intro x; dsimp only [e]; rw [hde x]
  let dAp1 := truncBelowDAp1 C a e hed
  let projA : RModHom (C.mod a) (kerMod e) := {
    toFun := fun x => ⟨(C.mod a).add x ((C.mod a).neg (e.toFun x)), by
      dsimp only; rw [e.map_add, hom_map_neg e, hidem, mod_add_right_neg]⟩
    map_add := fun x1 x2 => Subtype.ext (by dsimp only [kerMod, subMod]; rw [e.map_add, mod_neg_add, mod_add_four])
    map_smul := fun r x1 => Subtype.ext (by dsimp only [kerMod, subMod]; rw [e.map_smul, (C.mod a).smul_add, mod_smul_neg])
  }
  let inclA : RModHom (kerMod e) (C.mod a) := {
    toFun := fun x => x.val
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  let u : ChainMap C (truncBelowComplex C a e hed) := {
    f := fun n =>
      if hgt : a < n then
        castModHom rfl (show truncBelowMod C a e n = C.mod n by dsimp only [truncBelowMod]; rw [if_pos hgt]) (RModHom.id (C.mod n))
      else if heq : n = a then
        castModHom (by subst n; rfl) (show truncBelowMod C a e n = kerMod e by dsimp only [truncBelowMod]; rw [if_neg hgt, if_pos heq]) projA
      else
        zeroHom (C.mod n) (truncBelowMod C a e n)
    comm := fun n x => by
      by_cases hgt1 : a + 1 < n
      · have hgt : a < n := by omega
        have hgt' : a < n - 1 := by omega
        dsimp only [truncBelowComplex] at x ⊢
        simp only [dif_pos hgt1, dif_pos hgt, dif_pos hgt']
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod (n - 1)),
            (castModHom rfl hM (RModHom.comp (C.d n) (RModHom.id (C.mod n)))).toFun x =
            (castModHom rfl hM (RModHom.id (C.mod (n - 1)))).toFun ((C.d n).toFun x) := by
          intro M hM; subst hM; rfl
        exact hstep _ _
      · by_cases heq1 : n = a + 1
        · subst n
          have hgt : a < a + 1 := by omega
          have hngt' : ¬ a < a + 1 - 1 := by omega
          have heq' : a + 1 - 1 = a := by omega
          dsimp only [truncBelowComplex] at x ⊢
          simp only [dif_neg hgt1, dite_true, dif_pos hgt, dif_neg hngt', dif_pos heq']
          rw [castModHom_comp]
          have hstep : ∀ (M : RMod R) (hM : M = kerMod e) (h1' : C.mod (a + 1 - 1) = C.mod a),
              (castModHom rfl hM (RModHom.comp dAp1 (RModHom.id (C.mod (a + 1))))).toFun x =
              (castModHom h1' hM projA).toFun ((C.d (a + 1)).toFun x) := by
            intro M hM h1'; subst hM
            apply Subtype.ext
            dsimp only [castModHom, RModHom.comp, dAp1, truncBelowDAp1, projA, RModHom.id]
            have hc : (congrArg RMod.carrier h1' ▸ (C.d (a + 1)).toFun x) =
                ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun x) :=
              (show ∀ (k : Int) (hk : k = a) (z : (C.mod k).carrier),
                (congrArg RMod.carrier (congrArg C.mod hk) ▸ z) = (hk ▸ z)
                from fun _ hk _ => by subst hk; rfl) (a + 1 - 1) heq' _
            rw [hc, hed x, mod_neg_zero, mod_add_zero]
          exact hstep _ _ _
        · have hngt' : ¬ a < n - 1 := by omega
          have hneq' : ¬ n - 1 = a := by omega
          dsimp only [truncBelowComplex]
          simp only [dif_neg hgt1, dif_neg heq1, dif_neg hngt', dif_neg hneq']; rfl
  }
  let v : ChainMap (truncBelowComplex C a e hed) C := {
    f := fun n =>
      if hgt : a < n then
        castModHom (show truncBelowMod C a e n = C.mod n by dsimp only [truncBelowMod]; rw [if_pos hgt]) rfl (RModHom.id (C.mod n))
      else if heq : n = a then
        castModHom (show truncBelowMod C a e n = kerMod e by dsimp only [truncBelowMod]; rw [if_neg hgt, if_pos heq]) (by subst n; rfl) inclA
      else
        zeroHom (truncBelowMod C a e n) (C.mod n)
    comm := fun n x => by
      by_cases hgt1 : a + 1 < n
      · have hgt : a < n := by omega
        have hgt' : a < n - 1 := by omega
        dsimp only [truncBelowComplex] at x ⊢
        simp only [dif_pos hgt1, dif_pos hgt, dif_pos hgt']
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod n) (z : M.carrier),
            (C.d n).toFun ((castModHom hM rfl (RModHom.id (C.mod n))).toFun z) =
            (castModHom hM rfl (RModHom.comp (RModHom.id (C.mod (n - 1))) (C.d n))).toFun z := by
          intro M hM z; subst hM; rfl
        exact hstep _ _ x
      · by_cases heq1 : n = a + 1
        · subst n
          have hgt : a < a + 1 := by omega
          have hngt' : ¬ a < a + 1 - 1 := by omega
          have heq' : a + 1 - 1 = a := by omega
          dsimp only [truncBelowComplex] at x ⊢
          simp only [dif_neg hgt1, dite_true, dif_pos hgt, dif_neg hngt', dif_pos heq']
          rw [castModHom_comp]
          have hstep : ∀ (M : RMod R) (hM : M = C.mod (a + 1)) (h1' : C.mod (a + 1 - 1) = C.mod a) (z : M.carrier),
              (C.d (a + 1)).toFun ((castModHom hM rfl (RModHom.id (C.mod (a + 1)))).toFun z) =
              (castModHom hM h1' (RModHom.comp inclA dAp1)).toFun z := by
            intro M hM h1' z; subst hM
            dsimp only [castModHom, RModHom.comp, inclA, dAp1, RModHom.id]
            exact (show ∀ (k : Int) (hk : k = a) (w : (C.mod k).carrier),
              w = congrArg RMod.carrier (congrArg C.mod hk).symm ▸ (hk ▸ w)
              from fun _ hk _ => by subst hk; rfl) (a + 1 - 1) heq' _
          exact hstep _ _ _ x
        · by_cases heq : n = a
          · subst n
            have hngt : ¬ a < a := by omega
            have hngt' : ¬ a < a - 1 := by omega
            have hneq' : ¬ a - 1 = a := by omega
            dsimp only [truncBelowComplex]
            simp only [dif_neg hgt1, dif_neg heq1, dif_neg hngt, dite_true, dif_neg hngt', dif_neg hneq']
            dsimp only [zeroHom]
            have hstep : ∀ (M : RMod R) (hM : M = kerMod e) (z : M.carrier),
                (C.d a).toFun ((castModHom hM rfl inclA).toFun z) = (C.mod (a - 1)).zero := by
              intro M hM z; subst hM
              dsimp only [castModHom, inclA]
              rw [← hde z.val, z.property, hom_map_zero (C.d a)]
            exact hstep _ _ x
          · have hngt : ¬ a < n := by omega
            have hngt' : ¬ a < n - 1 := by omega
            have hneq' : ¬ n - 1 = a := by omega
            dsimp only [truncBelowComplex]
            simp only [dif_neg hgt1, dif_neg heq1, dif_neg hngt, dif_neg heq, dif_neg hngt', dif_neg hneq']
            dsimp only [zeroHom]
            exact hom_map_zero (C.d n)
  }
  refine ⟨(truncBelowComplex C a e hed), u, v, ?_, ?_, ?_⟩
  · refine ⟨fun n => if n < a then negHom (t n) else zeroHom (C.mod n) (C.mod (n + 1)), fun n x => ?_⟩
    dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, u, v, truncBelowComplex]
    by_cases hgt : a < n
    · have hnlt : ¬ n < a := by omega
      have hnlt1 : ¬ n - 1 < a := by omega
      simp only [if_neg hnlt, if_neg hnlt1, dif_pos hgt]
      rw [castModHom_comp]
      dsimp only [zeroHom, castModHom, RModHom.comp, RModHom.id]
      have hz1 : ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun (C.mod (n + 1)).zero) = (C.mod n).zero := by
        rw [hom_map_zero (C.d (n + 1))]
        exact (show ∀ (k : Int) (hk : k = n), (hk ▸ (C.mod k).zero) = (C.mod n).zero from fun _ hk => by subst hk; rfl) _ _
      have hz2 : ((Int.sub_add_cancel n 1) ▸ (C.mod (n - 1 + 1)).zero) = (C.mod n).zero :=
        (show ∀ (k : Int) (hk : k = n), (hk ▸ (C.mod k).zero) = (C.mod n).zero from fun _ hk => by subst hk; rfl) _ _
      rw [hz1, hz2, (C.mod n).zero_add, mod_add_right_neg]
    · by_cases heq : n = a
      · subst n
        have hnlt : ¬ a < a := by omega
        have hlt1 : a - 1 < a := by omega
        simp only [if_neg hnlt, if_pos hlt1, dif_neg hgt, dite_true]
        rw [castModHom_comp]
        dsimp only [negHom, zeroHom, castModHom, RModHom.comp, inclA, projA]
        have hz1 : ((Int.add_sub_cancel a 1) ▸ (C.d (a + 1)).toFun (C.mod (a + 1)).zero) = (C.mod a).zero := by
          rw [hom_map_zero (C.d (a + 1))]
          exact (show ∀ (k : Int) (hk : k = a), (hk ▸ (C.mod k).zero) = (C.mod a).zero from fun _ hk => by subst hk; rfl) _ _
        have hc_neg : ((Int.sub_add_cancel a 1) ▸ (C.mod (a - 1 + 1)).neg ((t (a - 1)).toFun ((C.d a).toFun x))) =
            (C.mod a).neg (e.toFun x) :=
          (show ∀ (k : Int) (hk : k = a) (z : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg z) = (C.mod a).neg (hk ▸ z)
            from fun _ hk _ => by subst hk; rfl) (a - 1 + 1) (Int.sub_add_cancel a 1) _
        rw [hz1, (C.mod a).zero_add, hc_neg, (C.mod a).add_comm x ((C.mod a).neg (e.toFun x)),
            (C.mod a).add_assoc, mod_add_right_neg, mod_add_zero]
      · have hlt : n < a := by omega
        have hlt1 : n - 1 < a := by omega
        simp only [if_pos hlt, if_pos hlt1, dif_neg hgt, dif_neg heq]
        dsimp only [negHom, zeroHom]
        rw [hom_map_neg (C.d (n + 1)), (C.mod n).zero_add]
        have hc_neg1 : ((Int.add_sub_cancel n 1) ▸ (C.mod (n + 1 - 1)).neg ((C.d (n + 1)).toFun ((t n).toFun x))) =
            (C.mod n).neg ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((t n).toFun x)) :=
          (show ∀ (k : Int) (hk : k = n) (z : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg z) = (C.mod n).neg (hk ▸ z)
            from fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _
        have hc_neg2 : ((Int.sub_add_cancel n 1) ▸ (C.mod (n - 1 + 1)).neg ((t (n - 1)).toFun ((C.d n).toFun x))) =
            (C.mod n).neg ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((C.d n).toFun x)) :=
          (show ∀ (k : Int) (hk : k = n) (z : (C.mod k).carrier),
            (hk ▸ (C.mod k).neg z) = (C.mod n).neg (hk ▸ z)
            from fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _
        rw [hc_neg1, hc_neg2, ← mod_neg_add (C.mod n)]
        have htx := ht n x
        rw [hlo n hlt x, mod_add_zero] at htx
        rw [htx]
  · have hEq : ChainMap.comp u v = ChainMap.id (truncBelowComplex C a e hed) := by
      apply chainMap_ext
      intro n x
      dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, u, v, truncBelowComplex] at x ⊢
      by_cases hgt : a < n
      · simp only [dif_pos hgt]
        rw [castModHom_comp]
        have hstep : ∀ (M : RMod R) (hM : M = C.mod n) (z : M.carrier),
            (castModHom hM hM (RModHom.comp (RModHom.id (C.mod n)) (RModHom.id (C.mod n)))).toFun z = z := by
          intro M hM z; subst hM; rfl
        exact hstep _ _ x
      · by_cases heq : n = a
        · subst n
          simp only [dif_neg hgt, dite_true]
          rw [castModHom_comp]
          exact castModHom_id_eq _ _ (fun z => Subtype.ext (by
            dsimp only [RModHom.comp, projA, inclA]
            rw [z.property, mod_neg_zero, mod_add_zero])) x
        · simp only [dif_neg hgt, dif_neg heq]
          have he : truncBelowMod C a e n = zeroMod R := by dsimp only [truncBelowMod]; rw [if_neg hgt, if_neg heq]
          exact (show ∀ (M : RMod R) (h : M = zeroMod R) (z : M.carrier), M.zero = z
            from fun _ h z => by subst h; rfl) (truncBelowMod C a e n) he x
    rw [hEq]
    exact chainHomotopy_refl _
  · intro n hnb x
    rcases hnb with hlt | hgtb
    · have hngt : ¬ a < n := by omega
      have hneq : ¬ n = a := by omega
      have he : (truncBelowComplex C a e hed).mod n = zeroMod R := by dsimp only [truncBelowComplex, truncBelowMod]; rw [if_neg hngt, if_neg hneq]
      exact (show ∀ (M : RMod R) (h : M = zeroMod R) (z : M.carrier), z = M.zero
        from fun _ h z => by subst h; rfl) ((truncBelowComplex C a e hed).mod n) he x
    · by_cases hgt : a < n
      · have he : (truncBelowComplex C a e hed).mod n = C.mod n := by dsimp only [truncBelowComplex, truncBelowMod]; rw [if_pos hgt]
        exact (show ∀ (M : RMod R) (h : M = C.mod n) (z : M.carrier), z = M.zero
          from fun _ h z => by subst h; exact hhi n hgtb z) ((truncBelowComplex C a e hed).mod n) he x
      · by_cases heq : n = a
        · subst n
          have he : (truncBelowComplex C a e hed).mod a = kerMod e := by dsimp only [truncBelowComplex, truncBelowMod]; rw [if_neg hgt, if_pos rfl]
          exact (show ∀ (M : RMod R) (h : M = kerMod e) (z : M.carrier), z = M.zero
            from fun _ h z => by subst h; apply Subtype.ext; exact hhi a hgtb z.val) ((truncBelowComplex C a e hed).mod a) he x
        · have he : (truncBelowComplex C a e hed).mod n = zeroMod R := by dsimp only [truncBelowComplex, truncBelowMod]; rw [if_neg hgt, if_neg heq]
          exact (show ∀ (M : RMod R) (h : M = zeroMod R) (z : M.carrier), z = M.zero
            from fun _ h z => by subst h; rfl) ((truncBelowComplex C a e hed).mod n) he x

/-- Step C (Single induction step): Replace degree k of a bounded complex X (with X_j f.g. projective for j > k)
    by the f.g. projective module Q = X_{k+1} (+) R^{r_k}, preserving homotopy equivalence and bounds [a, b]. -/
private def doldPuppeMod {R : CommRingData} (X : ChainComplex R) (k : Int)
    (Q K : RMod R) (n : Int) : RMod R :=
  if n = k then Q else if n = k - 1 then K else X.mod n

private def doldPuppeComplex {R : CommRingData} (X : ChainComplex R) (k : Int)
    (Q K : RMod R)
    (dKp1 : RModHom (X.mod (k + 1)) Q)
    (dK : RModHom Q K)
    (dKm1 : RModHom K (X.mod (k - 1 - 1)))
    (hsq1 : ∀ (z : (X.mod (k + 2)).carrier), dKp1.toFun ((by omega : k + 2 - 1 = k + 1) ▸ (X.d (k + 2)).toFun z) = Q.zero)
    (hsq2 : ∀ (z : (X.mod (k + 1)).carrier), dK.toFun (dKp1.toFun z) = K.zero)
    (hsq3 : ∀ (z : Q.carrier), dKm1.toFun (dK.toFun z) = (X.mod (k - 1 - 1)).zero)
    (hsq4 : ∀ (z : K.carrier), (X.d (k - 1 - 1)).toFun (dKm1.toFun z) = (X.mod (k - 1 - 1 - 1)).zero) :
    ChainComplex R where
  mod := doldPuppeMod X k Q K
  d n :=
    if h1 : n = k + 1 then
      castModHom
        (show doldPuppeMod X k Q K n = X.mod (k + 1) by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_neg (by omega)])
        (show doldPuppeMod X k Q K (n - 1) = Q by subst n; dsimp only [doldPuppeMod]; rw [if_pos (by omega)])
        dKp1
    else if h2 : n = k then
      castModHom
        (show doldPuppeMod X k Q K n = Q by subst n; dsimp only [doldPuppeMod]; rw [if_pos rfl])
        (show doldPuppeMod X k Q K (n - 1) = K by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_pos rfl])
        dK
    else if h3 : n = k - 1 then
      castModHom
        (show doldPuppeMod X k Q K n = K by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_pos rfl])
        (show doldPuppeMod X k Q K (n - 1) = X.mod (k - 1 - 1) by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_neg (by omega)])
        dKm1
    else
      castModHom
        (show doldPuppeMod X k Q K n = X.mod n by dsimp only [doldPuppeMod]; rw [if_neg h2, if_neg h3])
        (show doldPuppeMod X k Q K (n - 1) = X.mod (n - 1) by dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_neg (by omega)])
        (X.d n)
  d_sq n x := by
    by_cases h1 : n = k + 2
    · subst n
      have ha : ¬ k + 2 = k + 1 := by omega
      have hb : ¬ k + 2 = k := by omega
      have hc : ¬ k + 2 = k - 1 := by omega
      have hd : k + 2 - 1 = k + 1 := by omega
      simp only [dif_neg ha, dif_neg hb, dif_neg hc, dif_pos hd]
      have hcomp : ∀ (M1 M2 M3 : RMod R) (e1 : M1 = X.mod (k + 2)) (e2 : M2 = X.mod (k + 2 - 1))
          (e2' : M2 = X.mod (k + 1)) (e3 : M3 = Q) (z : M1.carrier),
          (castModHom e2' e3 dKp1).toFun ((castModHom e1 e2 (X.d (k + 2))).toFun z) = M3.zero := by
        intro M1 M2 M3 e1 e2 e2' e3 z
        subst e1; subst e3
        dsimp only [castModHom]
        have hcast : (congrArg RMod.carrier e2' ▸ (congrArg RMod.carrier e2.symm ▸ (X.d (k + 2)).toFun z)) =
            ((by omega : k + 2 - 1 = k + 1) ▸ (X.d (k + 2)).toFun z) :=
          (show ∀ (m : Int) (hm : m = k + 1) (M : RMod R) (p1 : M = X.mod m) (p2 : M = X.mod (k + 1)) (w : (X.mod m).carrier),
            (congrArg RMod.carrier p2 ▸ (congrArg RMod.carrier p1.symm ▸ w)) = (hm ▸ w)
            from fun _ hm _ p1 _ _ => by subst hm; subst p1; rfl) (k + 2 - 1) hd M2 e2 e2' _
        rw [hcast]
        exact hsq1 z
      exact hcomp _ _ _ _ _ _ _ x
    · by_cases h2 : n = k + 1
      · subst n
        have hd : k + 1 - 1 = k := by omega
        have hd1 : ¬ k + 1 - 1 = k + 1 := by omega
        simp only [dite_true, dif_neg hd1, dif_pos hd]
        rw [castModHom_comp]
        exact castModHom_zero _ _ _ x (hsq2 _)
      · by_cases h3 : n = k
        · subst n
          have hd1 : ¬ k - 1 = k + 1 := by omega
          have hd2 : ¬ k - 1 = k := by omega
          simp only [dif_neg h2, dite_true, dif_neg hd1, dif_neg hd2]
          rw [castModHom_comp]
          exact castModHom_zero _ _ _ x (hsq3 _)
        · by_cases h4 : n = k - 1
          · subst n
            have hd1 : ¬ k - 1 - 1 = k + 1 := by omega
            have hd2 : ¬ k - 1 - 1 = k := by omega
            have hd3 : ¬ k - 1 - 1 = k - 1 := by omega
            simp only [dif_neg h2, dif_neg h3, dite_true, dif_neg hd1, dif_neg hd2, dif_neg hd3]
            rw [castModHom_comp]
            exact castModHom_zero _ _ _ x (hsq4 _)
          · have hd1 : ¬ n - 1 = k + 1 := by omega
            have hd2 : ¬ n - 1 = k := by omega
            have hd3 : ¬ n - 1 = k - 1 := by omega
            simp only [dif_neg h2, dif_neg h3, dif_neg h4, dif_neg hd1, dif_neg hd2, dif_neg hd3]
            rw [castModHom_comp]
            exact castModHom_zero _ _ _ x (X.d_sq n _)

private structure DPK {R : CommRingData} (X : ChainComplex R) (k : Int) where
  t : ∀ n : Int, RModHom (X.mod n) (X.mod (n + 1))
  F : ∀ n : Int, FinFactor (X.mod n)
  ht : ∀ (n : Int) (x : (X.mod n).carrier),
    (X.mod n).add
      ((X.mod n).add
        ((Int.add_sub_cancel n 1) ▸ (X.d (n + 1)).toFun ((t n).toFun x))
        ((Int.sub_add_cancel n 1) ▸ (t (n - 1)).toFun ((X.d n).toFun x)))
      ((F n).eval.toFun x) = x

private def dpQ {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RMod R :=
  directSumMod (X.mod (k + 1)) (freeMod R (D.F k).rank)

private def dpAlpha {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (X.mod k) (dpQ D) := {
  toFun := fun x => ((D.t k).toFun x, fun i => ((D.F k).coord i).toFun x)
  map_add := fun x1 x2 => Prod.ext ((D.t k).map_add x1 x2) (funext (fun i => ((D.F k).coord i).map_add x1 x2))
  map_smul := fun r x1 => Prod.ext ((D.t k).map_smul r x1) (funext (fun i => ((D.F k).coord i).map_smul r x1))
}

private def dpBeta {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (dpQ D) (X.mod k) := {
  toFun := fun q =>
    (X.mod k).add
      ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun q.1)
      (finSum (X.mod k) (fun i => (X.mod k).smul (q.2 i) ((D.F k).gen i)))
  map_add := fun q1 q2 => by
    dsimp only [dpQ, directSumMod, freeMod]
    rw [(X.d (k + 1)).map_add]
    have hc : ((Int.add_sub_cancel k 1) ▸ (X.mod (k + 1 - 1)).add ((X.d (k + 1)).toFun q1.1) ((X.d (k + 1)).toFun q2.1)) =
        (X.mod k).add ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun q1.1) ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun q2.1) :=
      (show ∀ (m : Int) (hm : m = k) (u1 u2 : (X.mod m).carrier),
        (hm ▸ (X.mod m).add u1 u2) = (X.mod k).add (hm ▸ u1) (hm ▸ u2)
        from fun _ hm _ _ => by subst hm; rfl) (k + 1 - 1) (Int.add_sub_cancel k 1) _ _
    have hf : finSum (X.mod k) (fun i => (X.mod k).smul (R.add (q1.2 i) (q2.2 i)) ((D.F k).gen i)) =
        (X.mod k).add
          (finSum (X.mod k) (fun i => (X.mod k).smul (q1.2 i) ((D.F k).gen i)))
          (finSum (X.mod k) (fun i => (X.mod k).smul (q2.2 i) ((D.F k).gen i))) := by
      rw [← finSum_add]; apply finSum_congr; intro i; exact (X.mod k).add_smul _ _ _
    rw [hc, hf, mod_add_four]
  map_smul := fun r q => by
    dsimp only [dpQ, directSumMod, freeMod]
    rw [(X.d (k + 1)).map_smul]
    have hc : ((Int.add_sub_cancel k 1) ▸ (X.mod (k + 1 - 1)).smul r ((X.d (k + 1)).toFun q.1)) =
        (X.mod k).smul r ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun q.1) :=
      (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
        (hm ▸ (X.mod m).smul r u) = (X.mod k).smul r (hm ▸ u)
        from fun _ hm _ => by subst hm; rfl) (k + 1 - 1) (Int.add_sub_cancel k 1) _
    have hf : finSum (X.mod k) (fun i => (X.mod k).smul (R.mul r (q.2 i)) ((D.F k).gen i)) =
        (X.mod k).smul r (finSum (X.mod k) (fun i => (X.mod k).smul (q.2 i) ((D.F k).gen i))) := by
      rw [← finSum_smul]; apply finSum_congr; intro i; exact (X.mod k).mul_smul _ _ _
    rw [hc, hf, (X.mod k).smul_add]
}
-- Key identity: (dpBeta D)((dpAlpha D) x) + t_{k-1}(d_k x) = x

private theorem dpHba {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ x : (X.mod k).carrier,
    (X.mod k).add ((dpBeta D).toFun ((dpAlpha D).toFun x))
      ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun x)) = x := by
  intro x
  have htk := D.ht k x
  dsimp only [dpBeta, dpAlpha, FinFactor.eval] at htk ⊢
  rw [(X.mod k).add_assoc, (X.mod k).add_comm (finSum (X.mod k) _) _, ← (X.mod k).add_assoc]
  exact htk

private def dpPiKm1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (directSumMod (X.mod (k - 1)) (dpQ D)) (X.mod k) := {
  toFun := fun p =>
    (X.mod k).add ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun p.1) ((dpBeta D).toFun p.2)
  map_add := fun p1 p2 => by
    dsimp only [directSumMod]
    rw [(D.t (k - 1)).map_add, (dpBeta D).map_add]
    have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).add ((D.t (k - 1)).toFun p1.1) ((D.t (k - 1)).toFun p2.1)) =
        (X.mod k).add ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun p1.1) ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun p2.1) :=
      (show ∀ (m : Int) (hm : m = k) (u1 u2 : (X.mod m).carrier),
        (hm ▸ (X.mod m).add u1 u2) = (X.mod k).add (hm ▸ u1) (hm ▸ u2)
        from fun _ hm _ _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _ _
    rw [hc]; exact mod_add_four (X.mod k) _ _ _ _
  map_smul := fun r p => by
    dsimp only [directSumMod]
    rw [(D.t (k - 1)).map_smul, (dpBeta D).map_smul]
    have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).smul r ((D.t (k - 1)).toFun p.1)) =
        (X.mod k).smul r ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun p.1) :=
      (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
        (hm ▸ (X.mod m).smul r u) = (X.mod k).smul r (hm ▸ u)
        from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _
    rw [hc]; exact ((X.mod k).smul_add r _ _).symm
}

private theorem dpHba_d {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ w : (X.mod (k + 1)).carrier,
    (dpBeta D).toFun ((dpAlpha D).toFun ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w)) =
    ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w) := by
  intro w
  have h1 := (dpHba D) ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w)
  have hdsq : (X.d k).toFun ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w) = (X.mod (k - 1)).zero := chain_d_d_cast X k w
  rw [hdsq, hom_map_zero (D.t (k - 1))] at h1
  have hz : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).zero) = (X.mod k).zero :=
    (show ∀ (m : Int) (hm : m = k), (hm ▸ (X.mod m).zero) = (X.mod k).zero from fun _ hm => by subst hm; rfl) _ _
  rw [hz, mod_add_zero] at h1
  exact h1
-- Define (dpX' D).mod

private def dpDK {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (dpQ D) (kerMod (dpPiKm1 D)) := {
  toFun := fun q =>
    ⟨((X.mod (k - 1)).neg ((X.d k).toFun ((dpBeta D).toFun q)),
      (dpQ D).add q ((dpQ D).neg ((dpAlpha D).toFun ((dpBeta D).toFun q)))), by
      dsimp only [dpPiKm1]
      rw [hom_map_neg (D.t (k - 1)), (dpBeta D).map_add, hom_map_neg (dpBeta D)]
      have hc_neg : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).neg ((D.t (k - 1)).toFun ((X.d k).toFun ((dpBeta D).toFun q)))) =
          (X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun ((dpBeta D).toFun q))) :=
        (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
          (hm ▸ (X.mod m).neg u) = (X.mod k).neg (hm ▸ u)
          from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _
      rw [hc_neg, (X.mod k).add_comm ((dpBeta D).toFun q) ((X.mod k).neg ((dpBeta D).toFun ((dpAlpha D).toFun ((dpBeta D).toFun q)))),
          ← (X.mod k).add_assoc, ← mod_neg_add (X.mod k),
          (X.mod k).add_comm _ ((dpBeta D).toFun ((dpAlpha D).toFun ((dpBeta D).toFun q))),
          (dpHba D) ((dpBeta D).toFun q), (X.mod k).add_left_neg]⟩
  map_add := fun q1 q2 => by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(dpBeta D).map_add, (X.d k).map_add, mod_neg_add]
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(dpBeta D).map_add, (dpAlpha D).map_add, mod_neg_add, mod_add_four]
  map_smul := fun r q => by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(dpBeta D).map_smul, (X.d k).map_smul, mod_smul_neg]
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(dpBeta D).map_smul, (dpAlpha D).map_smul, (dpQ D).smul_add, mod_smul_neg]
}

private def dpDKp1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (X.mod (k + 1)) (dpQ D) := {
  toFun := fun w => (dpQ D).neg ((dpAlpha D).toFun ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w))
  map_add := fun w1 w2 => by
    rw [(X.d (k + 1)).map_add]
    have hc : ((Int.add_sub_cancel k 1) ▸ (X.mod (k + 1 - 1)).add ((X.d (k + 1)).toFun w1) ((X.d (k + 1)).toFun w2)) =
        (X.mod k).add ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w1) ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w2) :=
      (show ∀ (m : Int) (hm : m = k) (u1 u2 : (X.mod m).carrier),
        (hm ▸ (X.mod m).add u1 u2) = (X.mod k).add (hm ▸ u1) (hm ▸ u2)
        from fun _ hm _ _ => by subst hm; rfl) (k + 1 - 1) (Int.add_sub_cancel k 1) _ _
    rw [hc, (dpAlpha D).map_add, mod_neg_add]
  map_smul := fun r w => by
    rw [(X.d (k + 1)).map_smul]
    have hc : ((Int.add_sub_cancel k 1) ▸ (X.mod (k + 1 - 1)).smul r ((X.d (k + 1)).toFun w)) =
        (X.mod k).smul r ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun w) :=
      (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
        (hm ▸ (X.mod m).smul r u) = (X.mod k).smul r (hm ▸ u)
        from fun _ hm _ => by subst hm; rfl) (k + 1 - 1) (Int.add_sub_cancel k 1) _
    rw [hc, (dpAlpha D).map_smul, mod_smul_neg]
}

private def dpDKm1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (kerMod (dpPiKm1 D)) (X.mod (k - 1 - 1)) := {
  toFun := fun p => (X.d (k - 1)).toFun p.val.1
  map_add := fun p1 p2 => (X.d (k - 1)).map_add p1.val.1 p2.val.1
  map_smul := fun r p => (X.d (k - 1)).map_smul r p.val.1
}


private theorem dpHsq1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ (z : (X.mod (k + 2)).carrier), (dpDKp1 D).toFun ((by omega : k + 2 - 1 = k + 1) ▸ (X.d (k + 2)).toFun z) = (dpQ D).zero := by
  intro z
  dsimp only [dpDKp1]
  have hdz : ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun ((by omega : k + 2 - 1 = k + 1) ▸ (X.d (k + 2)).toFun z)) = (X.mod k).zero := by
    have h1' : (X.d (k + 1)).toFun ((by omega : k + 2 - 1 = k + 1) ▸ (X.d (k + 2)).toFun z) =
        ((by omega : k + 2 - 1 - 1 = k + 1 - 1) ▸ (X.d (k + 2 - 1)).toFun ((X.d (k + 2)).toFun z)) :=
      (show ∀ (m : Int) (hm : m = k + 1) (h2 : m - 1 = k + 1 - 1) (w : (X.mod m).carrier),
        (X.d (k + 1)).toFun (hm ▸ w) = (h2 ▸ (X.d m).toFun w)
        from fun _ hm _ _ => by subst hm; rfl) (k + 2 - 1) (by omega) (by omega) _
    rw [h1', X.d_sq (k + 2)]
    have hz1 : ((by omega : k + 2 - 1 - 1 = k + 1 - 1) ▸ (X.mod (k + 2 - 1 - 1)).zero) = (X.mod (k + 1 - 1)).zero :=
      (show ∀ (m : Int) (hm : m = k + 1 - 1), (hm ▸ (X.mod m).zero) = (X.mod (k + 1 - 1)).zero from fun _ hm => by subst hm; rfl) _ _
    rw [hz1]
    exact (show ∀ (m : Int) (hm : m = k), (hm ▸ (X.mod m).zero) = (X.mod k).zero from fun _ hm => by subst hm; rfl) _ _
  rw [hdz, hom_map_zero (dpAlpha D), mod_neg_zero]

private theorem dpHsq2 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ (z : (X.mod (k + 1)).carrier), (dpDK D).toFun ((dpDKp1 D).toFun z) = (kerMod (dpPiKm1 D)).zero := by
  intro z
  apply Subtype.ext
  dsimp only [dpDK, dpDKp1, kerMod, subMod, directSumMod]
  apply Prod.ext
  · dsimp only
    rw [hom_map_neg (dpBeta D), (dpHba_d D) z, hom_map_neg (X.d k), mod_neg_neg, chain_d_d_cast X k z]
  · dsimp only
    rw [hom_map_neg (dpBeta D), (dpHba_d D) z, hom_map_neg (dpAlpha D), mod_neg_neg, (dpQ D).add_left_neg]

private theorem dpHsq3 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ (z : (dpQ D).carrier), (dpDKm1 D).toFun ((dpDK D).toFun z) = (X.mod (k - 1 - 1)).zero := by
  intro z
  dsimp only [dpDKm1, dpDK]
  rw [hom_map_neg (X.d (k - 1)), X.d_sq k ((dpBeta D).toFun z), mod_neg_zero]

private theorem dpHsq4 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ∀ (z : (kerMod (dpPiKm1 D)).carrier), (X.d (k - 1 - 1)).toFun ((dpDKm1 D).toFun z) = (X.mod (k - 1 - 1 - 1)).zero := by
  intro z
  dsimp only [dpDKm1]
  exact X.d_sq (k - 1) z.val.1

private abbrev dpX' {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ChainComplex R :=
  doldPuppeComplex X k (dpQ D) (kerMod (dpPiKm1 D)) (dpDKp1 D) (dpDK D) (dpDKm1 D) (dpHsq1 D) (dpHsq2 D) (dpHsq3 D) (dpHsq4 D)

private def dpUK {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (X.mod k) (dpQ D) :=
  negHom (dpAlpha D)

private def dpUKm1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (X.mod (k - 1)) (kerMod (dpPiKm1 D)) := {
  toFun := fun y =>
    ⟨((X.mod (k - 1)).add y ((X.mod (k - 1)).neg ((X.d k).toFun ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y))),
      (dpQ D).neg ((dpAlpha D).toFun ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y))), by
      dsimp only [dpPiKm1]
      rw [(D.t (k - 1)).map_add, hom_map_neg (D.t (k - 1)), hom_map_neg (dpBeta D)]
      have hc_add : ∀ a b', ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).add a b') =
          (X.mod k).add ((Int.sub_add_cancel k 1) ▸ a) ((Int.sub_add_cancel k 1) ▸ b') :=
        (show ∀ (m : Int) (hm : m = k) (a b' : (X.mod m).carrier),
          (hm ▸ (X.mod m).add a b') = (X.mod k).add (hm ▸ a) (hm ▸ b')
          from fun _ hm _ _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1)
      have hc_neg : ∀ a, ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).neg a) =
          (X.mod k).neg ((Int.sub_add_cancel k 1) ▸ a) :=
        (show ∀ (m : Int) (hm : m = k) (a : (X.mod m).carrier),
          (hm ▸ (X.mod m).neg a) = (X.mod k).neg (hm ▸ a)
          from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1)
      rw [hc_add, hc_neg, (X.mod k).add_assoc, ← mod_neg_add (X.mod k),
          (X.mod k).add_comm _ ((dpBeta D).toFun ((dpAlpha D).toFun _)), (dpHba D) _, mod_add_right_neg]⟩
  map_add := fun y1 y2 => by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(D.t (k - 1)).map_add]
      have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).add ((D.t (k - 1)).toFun y1) ((D.t (k - 1)).toFun y2)) =
          (X.mod k).add ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y1) ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y2) :=
        (show ∀ (m : Int) (hm : m = k) (u1 u2 : (X.mod m).carrier),
          (hm ▸ (X.mod m).add u1 u2) = (X.mod k).add (hm ▸ u1) (hm ▸ u2)
          from fun _ hm _ _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _ _
      rw [hc, (X.d k).map_add, mod_neg_add, mod_add_four]
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(D.t (k - 1)).map_add]
      have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).add ((D.t (k - 1)).toFun y1) ((D.t (k - 1)).toFun y2)) =
          (X.mod k).add ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y1) ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y2) :=
        (show ∀ (m : Int) (hm : m = k) (u1 u2 : (X.mod m).carrier),
          (hm ▸ (X.mod m).add u1 u2) = (X.mod k).add (hm ▸ u1) (hm ▸ u2)
          from fun _ hm _ _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _ _
      rw [hc, (dpAlpha D).map_add, mod_neg_add]
  map_smul := fun r y => by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(D.t (k - 1)).map_smul]
      have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).smul r ((D.t (k - 1)).toFun y)) =
          (X.mod k).smul r ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y) :=
        (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
          (hm ▸ (X.mod m).smul r u) = (X.mod k).smul r (hm ▸ u)
          from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _
      rw [hc, (X.d k).map_smul, (X.mod (k - 1)).smul_add, mod_smul_neg]
    · dsimp only [kerMod, subMod, directSumMod]
      rw [(D.t (k - 1)).map_smul]
      have hc : ((Int.sub_add_cancel k 1) ▸ (X.mod (k - 1 + 1)).smul r ((D.t (k - 1)).toFun y)) =
          (X.mod k).smul r ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun y) :=
        (show ∀ (m : Int) (hm : m = k) (u : (X.mod m).carrier),
          (hm ▸ (X.mod m).smul r u) = (X.mod k).smul r (hm ▸ u)
          from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _
      rw [hc, (dpAlpha D).map_smul, mod_smul_neg]
}

private def dpU {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ChainMap X (dpX' D) := {
  f := fun n =>
    if h2 : n = k then
      castModHom (by subst n; rfl) (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = (dpQ D) by subst n; dsimp only [doldPuppeMod]; rw [if_pos rfl]) (dpUK D)
    else if h3 : n = k - 1 then
      castModHom (by subst n; rfl) (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = kerMod (dpPiKm1 D) by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_pos rfl]) (dpUKm1 D)
    else
      castModHom rfl (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = X.mod n by dsimp only [doldPuppeMod]; rw [if_neg h2, if_neg h3]) (RModHom.id (X.mod n))
  comm := fun n x => by
    by_cases h1 : n = k + 1
    · subst n
      have h2 : ¬ k + 1 = k := by omega
      have h3 : ¬ k + 1 = k - 1 := by omega
      have hd : k + 1 - 1 = k := by omega
      dsimp only [dpX', doldPuppeComplex]
      simp only [dite_true, dif_neg h2, dif_neg h3, dif_pos hd]
      have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = X.mod (k + 1)) (e2 : M2 = (dpQ D)) (h1' : X.mod (k + 1 - 1) = X.mod k),
          (castModHom e1 e2 (dpDKp1 D)).toFun ((castModHom rfl e1 (RModHom.id (X.mod (k + 1)))).toFun x) =
          (castModHom h1' e2 (dpUK D)).toFun ((X.d (k + 1)).toFun x) := by
        intro M1 M2 e1 e2 h1'; subst e1; subst e2
        dsimp only [castModHom, dpDKp1, dpUK, negHom, RModHom.id]
        congr 2
        exact (show ∀ (m : Int) (hm : m = k) (z : (X.mod m).carrier),
          (hm ▸ z) = (congrArg RMod.carrier (congrArg X.mod hm) ▸ z)
          from fun _ hm _ => by subst hm; rfl) (k + 1 - 1) hd _
      exact hstep _ _ _ _ _
    · by_cases h2 : n = k
      · subst n
        have hd2 : ¬ k - 1 = k := by omega
        dsimp only [dpX', doldPuppeComplex]
        simp only [dif_neg h1, dite_true, dif_neg hd2]
        have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = (dpQ D)) (e2 : M2 = kerMod (dpPiKm1 D)),
            (castModHom e1 e2 (dpDK D)).toFun ((castModHom rfl e1 (dpUK D)).toFun x) =
            (castModHom rfl e2 (dpUKm1 D)).toFun ((X.d k).toFun x) := by
          intro M1 M2 e1 e2; subst e1; subst e2
          dsimp only [castModHom, dpDK, dpUK, dpUKm1, negHom]
          apply Subtype.ext
          have hba_eq : (dpBeta D).toFun ((dpAlpha D).toFun x) =
              (X.mod k).add x ((X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun x))) := by
            have h1' := congrArg (fun z => (X.mod k).add z ((X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun x)))) ((dpHba D) x)
            rw [(X.mod k).add_assoc, mod_add_right_neg, mod_add_zero] at h1'
            exact h1'
          apply Prod.ext
          · dsimp only
            rw [hom_map_neg (dpBeta D), hom_map_neg (X.d k), mod_neg_neg, hba_eq, (X.d k).map_add, hom_map_neg (X.d k)]
          · dsimp only
            rw [hom_map_neg (dpBeta D), hom_map_neg (dpAlpha D), mod_neg_neg, hba_eq, (dpAlpha D).map_add, hom_map_neg (dpAlpha D),
                ← (dpQ D).add_assoc, (dpQ D).add_left_neg, (dpQ D).zero_add]
        exact hstep _ _ _ _
      · by_cases h3 : n = k - 1
        · subst n
          have hd1 : ¬ k - 1 - 1 = k := by omega
          have hd2 : ¬ k - 1 - 1 = k - 1 := by omega
          dsimp only [dpX', doldPuppeComplex]
          simp only [dif_neg h1, dif_neg h2, dite_true, dif_neg hd1, dif_neg hd2]
          have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = kerMod (dpPiKm1 D)) (e2 : M2 = X.mod (k - 1 - 1)),
              (castModHom e1 e2 (dpDKm1 D)).toFun ((castModHom rfl e1 (dpUKm1 D)).toFun x) =
              (castModHom rfl e2 (RModHom.id (X.mod (k - 1 - 1)))).toFun ((X.d (k - 1)).toFun x) := by
            intro M1 M2 e1 e2; subst e1; subst e2
            dsimp only [castModHom, dpDKm1, dpUKm1, RModHom.id]
            rw [(X.d (k - 1)).map_add, hom_map_neg (X.d (k - 1)), X.d_sq k, mod_neg_zero, mod_add_zero]
          exact hstep _ _ _ _
        · have hd2 : ¬ n - 1 = k := by omega
          have hd3 : ¬ n - 1 = k - 1 := by omega
          dsimp only [dpX', doldPuppeComplex]
          simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hd2, dif_neg hd3]
          have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = X.mod n) (e2 : M2 = X.mod (n - 1)),
              (castModHom e1 e2 (X.d n)).toFun ((castModHom rfl e1 (RModHom.id (X.mod n))).toFun x) =
              (castModHom rfl e2 (RModHom.id (X.mod (n - 1)))).toFun ((X.d n).toFun x) := by
            intro M1 M2 e1 e2; subst e1; subst e2; rfl
          exact hstep _ _ _ _
}
-- Chain map v : (dpX' D) -> X

private def dpVK {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (dpQ D) (X.mod k) :=
  negHom (dpBeta D)

private def dpVKm1 {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (kerMod (dpPiKm1 D)) (X.mod (k - 1)) := {
  toFun := fun p => p.val.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
}

private def dpV {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ChainMap (dpX' D) X := {
  f := fun n =>
    if h2 : n = k then
      castModHom (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = (dpQ D) by subst n; dsimp only [doldPuppeMod]; rw [if_pos rfl]) (by subst n; rfl) (dpVK D)
    else if h3 : n = k - 1 then
      castModHom (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = kerMod (dpPiKm1 D) by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_pos rfl]) (by subst n; rfl) (dpVKm1 D)
    else
      castModHom (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = X.mod n by dsimp only [doldPuppeMod]; rw [if_neg h2, if_neg h3]) rfl (RModHom.id (X.mod n))
  comm := fun n x => by
    by_cases h1 : n = k + 1
    · subst n
      have h2 : ¬ k + 1 = k := by omega
      have h3 : ¬ k + 1 = k - 1 := by omega
      have hd : k + 1 - 1 = k := by omega
      dsimp only [dpX', doldPuppeComplex]
      simp only [dite_true, dif_neg h2, dif_neg h3, dif_pos hd]
      have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = X.mod (k + 1)) (e2 : M2 = (dpQ D)) (h1' : X.mod (k + 1 - 1) = X.mod k) (z : M1.carrier),
          (X.d (k + 1)).toFun ((castModHom e1 rfl (RModHom.id (X.mod (k + 1)))).toFun z) =
          (castModHom e2 h1' (dpVK D)).toFun ((castModHom e1 e2 (dpDKp1 D)).toFun z) := by
        intro M1 M2 e1 e2 h1' z; subst e1; subst e2
        dsimp only [castModHom, dpVK, dpDKp1, negHom, RModHom.id]
        rw [hom_map_neg (dpBeta D), mod_neg_neg, (dpHba_d D) z]
        exact (show ∀ (m : Int) (hm : m = k) (w : (X.mod m).carrier),
          w = congrArg RMod.carrier (congrArg X.mod hm).symm ▸ (hm ▸ w)
          from fun _ hm _ => by subst hm; rfl) (k + 1 - 1) hd _
      exact hstep _ _ _ _ _ x
    · by_cases h2 : n = k
      · subst n
        have hd2 : ¬ k - 1 = k := by omega
        dsimp only [dpX', doldPuppeComplex]
        simp only [dif_neg h1, dite_true, dif_neg hd2]
        have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = (dpQ D)) (e2 : M2 = kerMod (dpPiKm1 D)) (z : M1.carrier),
            (X.d k).toFun ((castModHom e1 rfl (dpVK D)).toFun z) =
            (castModHom e2 rfl (dpVKm1 D)).toFun ((castModHom e1 e2 (dpDK D)).toFun z) := by
          intro M1 M2 e1 e2 z; subst e1; subst e2
          dsimp only [castModHom, dpVK, dpVKm1, dpDK, negHom]
          exact hom_map_neg (X.d k) _
        exact hstep _ _ _ _ x
      · by_cases h3 : n = k - 1
        · subst n
          have hd1 : ¬ k - 1 - 1 = k := by omega
          have hd2 : ¬ k - 1 - 1 = k - 1 := by omega
          dsimp only [dpX', doldPuppeComplex]
          simp only [dif_neg h1, dif_neg h2, dite_true, dif_neg hd1, dif_neg hd2]
          have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = kerMod (dpPiKm1 D)) (e2 : M2 = X.mod (k - 1 - 1)) (z : M1.carrier),
              (X.d (k - 1)).toFun ((castModHom e1 rfl (dpVKm1 D)).toFun z) =
              (castModHom e2 rfl (RModHom.id (X.mod (k - 1 - 1)))).toFun ((castModHom e1 e2 (dpDKm1 D)).toFun z) := by
            intro M1 M2 e1 e2 z; subst e1; subst e2; rfl
          exact hstep _ _ _ _ x
        · have hd2 : ¬ n - 1 = k := by omega
          have hd3 : ¬ n - 1 = k - 1 := by omega
          dsimp only [dpX', doldPuppeComplex]
          simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hd2, dif_neg hd3]
          have hstep : ∀ (M1 M2 : RMod R) (e1 : M1 = X.mod n) (e2 : M2 = X.mod (n - 1)) (z : M1.carrier),
              (X.d n).toFun ((castModHom e1 rfl (RModHom.id (X.mod n))).toFun z) =
              (castModHom e2 rfl (RModHom.id (X.mod (n - 1)))).toFun ((castModHom e1 e2 (X.d n)).toFun z) := by
            intro M1 M2 e1 e2 z; subst e1; subst e2; rfl
          exact hstep _ _ _ _ x
}

private theorem dpHvu {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ChainHomotopy (ChainMap.comp (dpV D) (dpU D)) (ChainMap.id X) := by
  refine ⟨fun n =>
    if hn : n = k - 1 then
      castModHom (by subst n; rfl) (by subst n; rfl) (negHom (D.t (k - 1)))
    else zeroHom (X.mod n) (X.mod (n + 1)), fun n x => ?_⟩
  dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, dpU, dpV, dpX', doldPuppeComplex] at x ⊢
  by_cases h2 : n = k
  · subst n
    have hne : ¬ k = k - 1 := by omega
    simp only [dif_neg hne, dite_true]
    have hz1 : ((Int.add_sub_cancel k 1) ▸ (X.d (k + 1)).toFun (X.mod (k + 1)).zero) = (X.mod k).zero := by
      rw [hom_map_zero (X.d (k + 1))]
      exact (show ∀ (m : Int) (hm : m = k), (hm ▸ (X.mod m).zero) = (X.mod k).zero from fun _ hm => by subst hm; rfl) _ _
    dsimp only [zeroHom]
    rw [hz1, (X.mod k).zero_add]
    have hstep : ∀ (M : RMod R) (e1 e2 : M = (dpQ D)),
        (X.mod k).add ((castModHom e2 rfl (dpVK D)).toFun ((castModHom rfl e1 (dpUK D)).toFun x)) ((X.mod k).neg x) =
        (X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun x)) := by
      intro M e1 e2; subst e1
      dsimp only [castModHom, dpVK, dpUK, negHom]
      rw [hom_map_neg (dpBeta D), mod_neg_neg]
      have h1' := congrArg (fun z => (X.mod k).add z ((X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun ((X.d k).toFun x)))) ((dpHba D) x)
      rw [(X.mod k).add_assoc, mod_add_right_neg, mod_add_zero] at h1'
      rw [h1', (X.mod k).add_comm x _, (X.mod k).add_assoc, mod_add_right_neg, mod_add_zero]
    rw [hstep _ _ _]
    dsimp only [castModHom, negHom]
    exact (show ∀ (m : Int) (hm : m = k) (z : (X.mod m).carrier),
      (hm ▸ (X.mod m).neg z) = (X.mod k).neg (hm ▸ z)
      from fun _ hm _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) _
  · by_cases h3 : n = k - 1
    · subst n
      have hne1 : ¬ k - 1 - 1 = k - 1 := by omega
      simp only [dite_true, dif_neg hne1, dif_neg h2]
      dsimp only [zeroHom, negHom]
      have hz2 : ((Int.sub_add_cancel (k - 1) 1) ▸ (X.mod (k - 1 - 1 + 1)).zero) = (X.mod (k - 1)).zero :=
        cast_zero_mod X.mod (Int.sub_add_cancel (k - 1) 1)
      have hstep : ∀ (M : RMod R) (e1 e2 : M = kerMod (dpPiKm1 D)),
          (X.mod (k - 1)).add ((castModHom e2 rfl (dpVKm1 D)).toFun ((castModHom rfl e1 (dpUKm1 D)).toFun x)) ((X.mod (k - 1)).neg x) =
          (X.mod (k - 1)).neg ((X.d k).toFun ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun x)) := by
        intro M e1 e2; subst e1
        dsimp only [castModHom, dpVKm1, dpUKm1]
        rw [(X.mod (k - 1)).add_comm x _, (X.mod (k - 1)).add_assoc, mod_add_right_neg, mod_add_zero]
      rw [hstep _ _ _, hz2, mod_add_zero]
      dsimp only [castModHom, negHom]
      rw [hom_map_neg (X.d (k - 1 + 1))]
      exact (show ∀ (m : Int) (hm : m = k) (h1' : m - 1 = k - 1) (z : (X.mod m).carrier),
        (h1' ▸ (X.mod (m - 1)).neg ((X.d m).toFun z)) = (X.mod (k - 1)).neg ((X.d k).toFun (hm ▸ z))
        from fun _ hm _ _ => by subst hm; rfl) (k - 1 + 1) (Int.sub_add_cancel k 1) (Int.add_sub_cancel (k - 1) 1) _
    · have hne1 : ¬ n - 1 = k - 1 := by omega
      simp only [dif_neg h3, dif_neg hne1, dif_neg h2]
      dsimp only [zeroHom]
      have hz1 : ((Int.add_sub_cancel n 1) ▸ (X.d (n + 1)).toFun (X.mod (n + 1)).zero) = (X.mod n).zero := by
        rw [hom_map_zero (X.d (n + 1))]
        exact (show ∀ (m : Int) (hm : m = n), (hm ▸ (X.mod m).zero) = (X.mod n).zero from fun _ hm => by subst hm; rfl) _ _
      have hz2 : ((Int.sub_add_cancel n 1) ▸ (X.mod (n - 1 + 1)).zero) = (X.mod n).zero :=
        (show ∀ (m : Int) (hm : m = n), (hm ▸ (X.mod m).zero) = (X.mod n).zero from fun _ hm => by subst hm; rfl) _ _
      rw [hz1, hz2, (X.mod n).zero_add]
      rw [castModHom_comp]
      dsimp only [castModHom, RModHom.comp]
      rw [mod_add_right_neg]

private def dpHKm1' {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : RModHom (kerMod (dpPiKm1 D)) (dpQ D) := {
  toFun := fun p => (dpQ D).neg p.val.2
  map_add := fun p1 p2 => mod_neg_add (dpQ D) p1.val.2 p2.val.2
  map_smul := fun r p => (mod_smul_neg (dpQ D) r p.val.2).symm
}

private theorem dpHuv {R : CommRingData} {X : ChainComplex R} {k : Int} (D : DPK X k) : ChainHomotopy (ChainMap.comp (dpU D) (dpV D)) (ChainMap.id (dpX' D)) := by
  refine ⟨fun n =>
    if hn : n = k - 1 then
      castModHom
        (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n = kerMod (dpPiKm1 D) by subst n; dsimp only [doldPuppeMod]; rw [if_neg (by omega), if_pos rfl])
        (show doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) (n + 1) = (dpQ D) by subst n; dsimp only [doldPuppeMod]; rw [if_pos (by omega)])
        (dpHKm1' D)
    else zeroHom (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n) (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) (n + 1)), fun n x => ?_⟩
  dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, dpU, dpV, dpX', doldPuppeComplex] at x ⊢
  by_cases h2 : n = k
  · subst n
    have hne : ¬ k = k - 1 := by omega
    have hne1 : ¬ k = k + 1 := by omega
    simp only [dif_neg hne, dite_true, dif_neg hne1]
    dsimp only [zeroHom]
    rw [hom_map_zero, cast_zero_mod (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) (Int.add_sub_cancel k 1), (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) k).zero_add]
    have hstep : ∀ (f : Int -> RMod R) (n1 n2 : Int) (hn : n2 = n1) (M2 : RMod R)
        (e1 : f n1 = (dpQ D)) (e2 : M2 = kerMod (dpPiKm1 D)) (e3 : f n2 = (dpQ D)) (z : (f n1).carrier),
        (hn ▸ (castModHom e2 e3 (dpHKm1' D)).toFun ((castModHom e1 e2 (dpDK D)).toFun z)) =
        (f n1).add ((castModHom rfl e1 (dpUK D)).toFun ((castModHom e1 rfl (dpVK D)).toFun z)) ((f n1).neg z) := by
      intro f n1 n2 hn M2 e1 e2 e3 z
      subst hn
      exact (show ∀ (M1 : RMod R) (e1' : M1 = dpQ D) (e3' : M1 = dpQ D) (z' : M1.carrier),
        (castModHom e2 e3' (dpHKm1' D)).toFun ((castModHom e1' e2 (dpDK D)).toFun z') =
        M1.add ((castModHom rfl e1' (dpUK D)).toFun ((castModHom e1' rfl (dpVK D)).toFun z')) (M1.neg z')
        from fun M1 e1' e3' z' => by
          subst e1'; subst e2
          dsimp only [castModHom, dpHKm1', dpDK, dpUK, dpVK, negHom]
          rw [mod_neg_add, mod_neg_neg, hom_map_neg (dpAlpha D), mod_neg_neg, (dpQ D).add_comm]) (f n2) e1 e3 z
    exact hstep (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) k (k - 1 + 1) (Int.sub_add_cancel k 1)
      (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) (k - 1)) _ _ _ x
  · by_cases h3 : n = k - 1
    · subst n
      have hne1 : ¬ k - 1 - 1 = k - 1 := by omega
      have h1p : k - 1 + 1 = k := by omega
      have h1p' : ¬ k - 1 + 1 = k + 1 := by omega
      simp only [dite_true, dif_neg hne1, dif_neg h2, dif_neg h1p', dif_pos h1p]
      dsimp only [zeroHom]
      rw [cast_zero_mod (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) (Int.sub_add_cancel (k - 1) 1), mod_add_zero]
      have hstep : ∀ (f : Int -> RMod R) (n1 n2 : Int) (hn : n2 = n1) (M2 : RMod R)
          (e1 : f n1 = kerMod (dpPiKm1 D)) (e2 : M2 = (dpQ D)) (e3 : f n2 = kerMod (dpPiKm1 D)) (z : (f n1).carrier),
          (hn ▸ (castModHom e2 e3 (dpDK D)).toFun ((castModHom e1 e2 (dpHKm1' D)).toFun z)) =
          (f n1).add ((castModHom rfl e1 (dpUKm1 D)).toFun ((castModHom e1 rfl (dpVKm1 D)).toFun z)) ((f n1).neg z) := by
        intro f n1 n2 hn M2 e1 e2 e3 z
        subst hn
        exact (show ∀ (M1 : RMod R) (e1' : M1 = kerMod (dpPiKm1 D)) (e3' : M1 = kerMod (dpPiKm1 D)) (z' : M1.carrier),
          (castModHom e2 e3' (dpDK D)).toFun ((castModHom e1' e2 (dpHKm1' D)).toFun z') =
          M1.add ((castModHom rfl e1' (dpUKm1 D)).toFun ((castModHom e1' rfl (dpVKm1 D)).toFun z')) (M1.neg z')
          from fun M1 e1' e3' z' => by
            subst e1'; subst e2
            dsimp only [castModHom, dpDK, dpHKm1', dpUKm1, dpVKm1]
            apply Subtype.ext
            have hbeta : (dpBeta D).toFun z'.val.2 = (X.mod k).neg ((Int.sub_add_cancel k 1) ▸ (D.t (k - 1)).toFun z'.val.1) := by
              have hz := z'.property
              dsimp only [dpPiKm1] at hz
              rw [(X.mod k).add_comm] at hz
              exact mod_neg_eq_of_add_eq_zero (X.mod k) hz
            apply Prod.ext
            · dsimp only [kerMod, subMod, directSumMod]
              rw [hom_map_neg (dpBeta D), hbeta, mod_neg_neg,
                  (X.mod (k - 1)).add_comm z'.val.1 _, (X.mod (k - 1)).add_assoc, mod_add_right_neg, mod_add_zero]
            · dsimp only [kerMod, subMod, directSumMod]
              rw [hom_map_neg (dpBeta D), hbeta, mod_neg_neg, (dpQ D).add_comm]) (f n2) e1 e3 z
      exact hstep (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) (k - 1) (k - 1 + 1 - 1) (Int.add_sub_cancel (k - 1) 1)
        (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) (k - 1 + 1)) _ _ _ x
    · have hne1 : ¬ n - 1 = k - 1 := by omega
      simp only [dif_neg h3, dif_neg hne1, dif_neg h2]
      dsimp only [zeroHom]
      rw [hom_map_zero, cast_zero_mod (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) (Int.add_sub_cancel n 1),
          cast_zero_mod (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D))) (Int.sub_add_cancel n 1),
          (doldPuppeMod X k (dpQ D) (kerMod (dpPiKm1 D)) n).zero_add, castModHom_comp]
      rw [castModHom_id_eq _ _ (fun _ => rfl) x, mod_add_right_neg]

private theorem dold_puppe_step {R : CommRingData} (X : ChainComplex R) (a b k : Int)
    (hka : a < k) (hkb : k ≤ b)
    (hbd : ∀ n : Int, (n < a ∨ b < n) -> ∀ x : (X.mod n).carrier, x = (X.mod n).zero)
    (hfg : ∀ j : Int, k < j -> IsFGProj (X.mod j))
    (hff : HasFinFactorHomotopy X) :
    ∃ X' : ChainComplex R,
      ChainHomotopyEquiv X X' ∧
      (∀ n : Int, (n < a ∨ b < n) -> ∀ x : (X'.mod n).carrier, x = (X'.mod n).zero) ∧
      (∀ j : Int, k - 1 < j -> IsFGProj (X'.mod j)) ∧
      HasFinFactorHomotopy X' := by
  rcases hff with ⟨t, F, ht⟩
  let D : DPK X k := ⟨t, F, ht⟩
  have hfgQ : IsFGProj (dpQ D) := isFGProj_directSum (hfg (k + 1) (by omega)) (isFGProj_freeMod R (D.F k).rank)
  refine ⟨dpX' D, ⟨dpU D, dpV D, dpHvu D, dpHuv D⟩, ?_, ?_, ?_⟩
  · intro n hnb x
    have hne1 : ¬ n = k := by omega
    have hne2 : ¬ n = k - 1 := by omega
    have he : (dpX' D).mod n = X.mod n := by dsimp only [dpX', doldPuppeComplex, doldPuppeMod]; rw [if_neg hne1, if_neg hne2]
    exact (show ∀ (M : RMod R) (e : M = X.mod n) (z : M.carrier), z = M.zero
      from fun _ e z => by subst e; exact hbd n hnb z) ((dpX' D).mod n) he x
  · intro j hj
    by_cases hjk : j = k
    · subst j
      have he : (dpX' D).mod k = dpQ D := by dsimp only [dpX', doldPuppeComplex, doldPuppeMod]; rw [if_pos rfl]
      rw [he]; exact hfgQ
    · have hgt : k < j := by omega
      have he : (dpX' D).mod j = X.mod j := by dsimp only [dpX', doldPuppeComplex, doldPuppeMod]; rw [if_neg hjk, if_neg (by omega)]
      rw [he]; exact hfg j hgt
  · have ⟨t', ht'⟩ := transfer_finFactorHomotopy (dpU D) (dpV D) (dpHuv D) D.t D.F D.ht
    exact ⟨t', fun n => (D.F n).conj ((dpU D).f n) ((dpV D).f n), ht'⟩

/-- Top-down induction over m = (k - a).toNat from k = b down to k = a. -/
private theorem dold_puppe_ind {R : CommRingData} (a b : Int) :
    ∀ (m : Nat) (X : ChainComplex R),
      a + m ≤ b ->
      (∀ n : Int, (n < a ∨ b < n) -> ∀ x : (X.mod n).carrier, x = (X.mod n).zero) ->
      (∀ j : Int, a + m < j -> IsFGProj (X.mod j)) ->
      HasFinFactorHomotopy X ->
      ∃ P : ChainComplex R, IsBoundedFGProj P ∧ ChainHomotopyEquiv X P
  | 0, X, _, hbd, hfg, hff => by
    -- Base case: X_j is f.g. projective for all j > a, and X_{a-1} = 0, so X_a is also f.g. projective!
    rcases hff with ⟨t, F, ht⟩
    have hfg_a : IsFGProj (X.mod a) := by
      have ⟨r1, e1, phi1, h1⟩ := hfg (a + 1) (by omega)
      let r2 := (F a).rank
      refine ⟨r1 + r2,
        fun i => if h : i.val < r1 then
          (Int.add_sub_cancel a 1) ▸ (X.d (a + 1)).toFun (e1 ⟨i.val, h⟩)
        else (F a).gen ⟨i.val - r1, by omega⟩,
        fun i => if h : i.val < r1 then
          RModHom.comp (phi1 ⟨i.val, h⟩) (t a)
        else (F a).coord ⟨i.val - r1, by omega⟩,
        fun x => ?_⟩
      have happ := finSum_append (X.mod a)
        (fun i : Fin r1 => (X.mod a).smul ((phi1 i).toFun ((t a).toFun x))
          ((Int.add_sub_cancel a 1) ▸ (X.d (a + 1)).toFun (e1 i)))
        (fun i : Fin r2 => (X.mod a).smul (((F a).coord i).toFun x) ((F a).gen i))
      have hcongr :
          finSum (X.mod a) (fun i : Fin (r1 + r2) =>
            (X.mod a).smul
              ((if h : i.val < r1 then RModHom.comp (phi1 ⟨i.val, h⟩) (t a) else (F a).coord ⟨i.val - r1, by omega⟩).toFun x)
              (if h : i.val < r1 then (Int.add_sub_cancel a 1) ▸ (X.d (a + 1)).toFun (e1 ⟨i.val, h⟩) else (F a).gen ⟨i.val - r1, by omega⟩)) =
          finSum (X.mod a) (fun i : Fin (r1 + r2) =>
            if h : i.val < r1 then
              (X.mod a).smul ((phi1 ⟨i.val, h⟩).toFun ((t a).toFun x)) ((Int.add_sub_cancel a 1) ▸ (X.d (a + 1)).toFun (e1 ⟨i.val, h⟩))
            else (X.mod a).smul (((F a).coord ⟨i.val - r1, by omega⟩).toFun x) ((F a).gen ⟨i.val - r1, by omega⟩)) := by
        apply finSum_congr
        intro i
        by_cases h : i.val < r1
        · simp only [dif_pos h]; rfl
        · simp only [dif_neg h]
      rw [hcongr, happ]
      -- First sum equals (Int.add_sub_cancel a 1) ▸ d_{a+1}(t_a x)
      let dc : RModHom (X.mod (a + 1)) (X.mod a) := {
        toFun := fun y => (Int.add_sub_cancel a 1) ▸ (X.d (a + 1)).toFun y
        map_add := fun y1 y2 => by
          rw [(X.d (a + 1)).map_add]
          exact (show ∀ (k : Int) (hk : k = a) (u1 u2 : (X.mod k).carrier),
            (hk ▸ (X.mod k).add u1 u2) = (X.mod a).add (hk ▸ u1) (hk ▸ u2)
            from fun _ hk _ _ => by subst hk; rfl) (a + 1 - 1) (Int.add_sub_cancel a 1) _ _
        map_smul := fun r y => by
          rw [(X.d (a + 1)).map_smul]
          exact (show ∀ (k : Int) (hk : k = a) (u : (X.mod k).carrier),
            (hk ▸ (X.mod k).smul r u) = (X.mod a).smul r (hk ▸ u)
            from fun _ hk _ => by subst hk; rfl) (a + 1 - 1) (Int.add_sub_cancel a 1) _
      }
      have hsum1 : finSum (X.mod a) (fun i : Fin r1 => (X.mod a).smul ((phi1 i).toFun ((t a).toFun x)) (dc.toFun (e1 i))) =
          dc.toFun ((t a).toFun x) := by
        have hmap := finSum_map dc (fun i : Fin r1 => (X.mod (a + 1)).smul ((phi1 i).toFun ((t a).toFun x)) (e1 i))
        rw [h1 ((t a).toFun x)] at hmap
        rw [hmap]
        apply finSum_congr
        intro i
        exact (dc.map_smul _ _).symm
      change (X.mod a).add (finSum (X.mod a) (fun i : Fin r1 => (X.mod a).smul ((phi1 i).toFun ((t a).toFun x)) (dc.toFun (e1 i))))
          ((F a).eval.toFun x) = x
      rw [hsum1]
      have hta := ht a x
      have hzam1 : (X.d a).toFun x = (X.mod (a - 1)).zero := hbd (a - 1) (Or.inl (by omega)) _
      rw [hzam1, hom_map_zero (t (a - 1))] at hta
      have hz2 : ((Int.sub_add_cancel a 1) ▸ (X.mod (a - 1 + 1)).zero) = (X.mod a).zero :=
        (show ∀ (k : Int) (hk : k = a), (hk ▸ (X.mod k).zero) = (X.mod a).zero from fun _ hk => by subst hk; rfl) _ _
      rw [hz2, mod_add_zero] at hta
      exact hta
    refine ⟨X, ⟨⟨a, b, hbd⟩, fun j => ?_⟩, chainHomotopyEquiv_refl X⟩
    by_cases hlt : j < a
    · exact isFGProj_of_zero (hbd j (Or.inl hlt))
    · by_cases heq : j = a
      · subst heq; exact hfg_a
      · exact hfg j (by omega)
  | m + 1, X, hmb, hbd, hfg, hff => by
    have ⟨X', hEq1, hbd', hfg', hff'⟩ :=
      dold_puppe_step X a b (a + (m + 1 : Nat)) (by omega) hmb hbd hfg hff
    have hfg_m : ∀ j : Int, a + (m : Nat) < j -> IsFGProj (X'.mod j) := fun j hj =>
      hfg' j (by omega)
    have ⟨P, hP, hEq2⟩ := dold_puppe_ind a b m X' (by omega) hbd' hfg_m hff'
    exact ⟨P, hP, chainHomotopyEquiv_trans hEq1 hEq2⟩

/-- Part 2 (=>): Dold-Puppe constructive replacement theorem. -/
private theorem stronglyDualizableHo_imp_exists_ch {R : CommRingData} (C : ChainComplex R)
    (h : StronglyDualizableHo C) :
    ∃ P : ChainComplex R, StronglyDualizableCh P ∧ ChainHomotopyEquiv C P := by
  rcases h with ⟨D, eta, eps, ⟨sL, hsL⟩, _⟩
  have hlt_eq : ∀ (n : Int) (x : (C.mod n).carrier),
      (C.mod n).add
        ((C.mod n).add
          ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((negHom (sL n)).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (negHom (sL (n - 1))).toFun ((C.d n).toFun x)))
        ((leftTriangleEval eps n x).toFun ((eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier))) = x := by
    intro n x
    have hs := hsL n x
    dsimp only [leftTriangleMap, ChainMap.id, RModHom.id] at hs
    dsimp only [negHom]
    rw [hom_map_neg (C.d (n + 1))]
    have hc1 : ((Int.add_sub_cancel n 1) ▸ (C.mod (n + 1 - 1)).neg ((C.d (n + 1)).toFun ((sL n).toFun x))) =
        (C.mod n).neg ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((sL n).toFun x)) :=
      (show ∀ (k : Int) (hk : k = n) (z : (C.mod k).carrier), (hk ▸ (C.mod k).neg z) = (C.mod n).neg (hk ▸ z)
        from fun _ hk _ => by subst hk; rfl) (n + 1 - 1) (Int.add_sub_cancel n 1) _
    have hc2 : ((Int.sub_add_cancel n 1) ▸ (C.mod (n - 1 + 1)).neg ((sL (n - 1)).toFun ((C.d n).toFun x))) =
        (C.mod n).neg ((Int.sub_add_cancel n 1) ▸ (sL (n - 1)).toFun ((C.d n).toFun x)) :=
      (show ∀ (k : Int) (hk : k = n) (z : (C.mod k).carrier), (hk ▸ (C.mod k).neg z) = (C.mod n).neg (hk ▸ z)
        from fun _ hk _ => by subst hk; rfl) (n - 1 + 1) (Int.sub_add_cancel n 1) _
    rw [hc1, hc2, ← mod_neg_add (C.mod n), hs, mod_neg_add, mod_neg_neg,
        (C.mod n).add_comm ((C.mod n).neg _) x, (C.mod n).add_assoc, (C.mod n).add_left_neg, mod_add_zero]
  generalize hq : (eta.f 0).toFun (R.one : ((unitComplex R).mod 0).carrier) = q at hlt_eq
  clear hq hsL
  induction q using Quot.ind with
  | _ lst =>
    let a : Int := listMinDeg lst
    let b : Int := listMaxDeg lst
    let t0 : ∀ n : Int, RModHom (C.mod n) (C.mod (n + 1)) := fun n => negHom (sL n)
    let F0 : ∀ n : Int, FinFactor (C.mod n) := fun n => {
      rank := lst.length
      gen := fun i => if h : (lst.get i).1 = n then h ▸ (lst.get i).2.1 else (C.mod n).zero
      coord := fun i => {
        toFun := fun x =>
          if h : (lst.get i).1 = n then
            (eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
              ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x))
          else R.zero
        map_add := fun x1 x2 => by
          by_cases h : (lst.get i).1 = n
          · simp only [dif_pos h]
            have hcast : ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).add x1 x2) =
                (C.mod (0 - (0 - (lst.get i).1))).add
                  ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x1)
                  ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x2) :=
              (show ∀ (k : Int) (hk : k = n),
                (hk ▸ (C.mod n).add x1 x2) = (C.mod k).add (hk ▸ x1) (hk ▸ x2)
                from fun _ hk => by subst hk; rfl) (0 - (0 - (lst.get i).1)) (by omega)
            have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                  ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).add x1 x2) =
                (tensorMod D C 0).add
                  (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x1))
                  (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x2)) := by
              rw [hcast]; exact Quot.sound (TensorRel.add_right _ _ _ _)
            rw [htp]; exact (eps.f 0).map_add _ _
          · simp only [dif_neg h]; exact (R.zero_add R.zero).symm
        map_smul := fun r x => by
          by_cases h : (lst.get i).1 = n
          · simp only [dif_pos h]
            have hcast : ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).smul r x) =
                (C.mod (0 - (0 - (lst.get i).1))).smul r ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x) :=
              (show ∀ (k : Int) (hk : k = n),
                (hk ▸ (C.mod n).smul r x) = (C.mod k).smul r (hk ▸ x)
                from fun _ hk => by subst hk; rfl) (0 - (0 - (lst.get i).1)) (by omega)
            have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                  ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ (C.mod n).smul r x) =
                (tensorMod D C 0).smul r
                  (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 - (0 - (lst.get i).1) = n) ▸ x)) := by
              rw [hcast]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
            rw [htp]; exact (eps.f 0).map_smul r _
          · simp only [dif_neg h]; exact (ring_mul_zero R r).symm
      }
    }
    have hF0_eq : ∀ (n : Int) (x : (C.mod n).carrier),
        (F0 n).eval.toFun x = (leftTriangleEval eps n x).toFun (Quot.mk (TensorRel C D 0) lst) := by
      intro n x
      dsimp only [F0, FinFactor.eval, leftTriangleEval, tensorLift]
      rw [evalTensorRaw_eq_listSum, listSum_eq_finSum]
      apply finSum_congr
      intro i
      by_cases h : (lst.get i).1 = n
      · simp only [dif_pos h]
      · simp only [dif_neg h, mod_zero_smul]
    have ht0 : ∀ (n : Int) (x : (C.mod n).carrier),
        (C.mod n).add
          ((C.mod n).add
            ((Int.add_sub_cancel n 1) ▸ (C.d (n + 1)).toFun ((t0 n).toFun x))
            ((Int.sub_add_cancel n 1) ▸ (t0 (n - 1)).toFun ((C.d n).toFun x)))
          ((F0 n).eval.toFun x) = x := by
      intro n x; rw [hF0_eq]; exact hlt_eq n x
    have hF0_zero : ∀ (n : Int), (n < a ∨ b < n) -> ∀ x : (C.mod n).carrier, (F0 n).eval.toFun x = (C.mod n).zero := by
      intro n hnb x
      rw [hF0_eq]
      dsimp only [leftTriangleEval, tensorLift]
      rw [evalTensorRaw_eq_listSum]
      apply listSum_zero
      intro t ht
      have ⟨hlo, hhi⟩ := mem_deg_bounds lst t ht
      have hne : ¬ t.1 = n := by omega
      simp only [dif_neg hne]
    -- Step A: Truncate above b
    have ⟨C1, u1, v1, hvu1, huv1, hhi1⟩ := truncate_above C b t0 F0 ht0 (fun n hgt => hF0_zero n (Or.inr hgt))
    have ⟨t1, ht1⟩ := transfer_finFactorHomotopy u1 v1 huv1 t0 F0 ht0
    let F1 : ∀ n : Int, FinFactor (C1.mod n) := fun n => (F0 n).conj (u1.f n) (v1.f n)
    have hF1_lo : ∀ (n : Int), n < a -> ∀ x : (C1.mod n).carrier, (F1 n).eval.toFun x = (C1.mod n).zero := by
      intro n hlt x
      dsimp only [F1]
      rw [FinFactor.conj_eval, hF0_zero n (Or.inl hlt), hom_map_zero]
    -- Step B: Truncate below a
    have ⟨C2, u2, v2, hvu2, huv2, hbd2⟩ := truncate_below C1 a b t1 F1 ht1 hF1_lo hhi1
    have ⟨t2, ht2⟩ := transfer_finFactorHomotopy u2 v2 huv2 t1 F1 ht1
    let F2 : ∀ n : Int, FinFactor (C2.mod n) := fun n => (F1 n).conj (u2.f n) (v2.f n)
    have hEqC2 : ChainHomotopyEquiv C C2 :=
      chainHomotopyEquiv_trans ⟨u1, v1, hvu1, huv1⟩ ⟨u2, v2, hvu2, huv2⟩
    -- Step C: Top-down induction (or direct if b < a, where C2 = 0 everywhere!)
    by_cases hab : a ≤ b
    · let m : Nat := (b - a).toNat
      have hm : a + m = b := by dsimp only [m]; omega
      have hfg_top : ∀ j : Int, a + m < j -> IsFGProj (C2.mod j) := fun j hj =>
        isFGProj_of_zero (hbd2 j (Or.inr (by omega)))
      have ⟨P, hP, hEq2P⟩ := dold_puppe_ind a b m C2 (by omega) hbd2 hfg_top ⟨t2, F2, ht2⟩
      exact ⟨P, boundedFGProj_imp_stronglyDualizableCh P hP, chainHomotopyEquiv_trans hEqC2 hEq2P⟩
    · have hC2_zero : ∀ (n : Int) (x : (C2.mod n).carrier), x = (C2.mod n).zero :=
        fun n x => hbd2 n (by omega) x
      have hP : IsBoundedFGProj C2 :=
        ⟨⟨0, 0, fun n _ x => hC2_zero n x⟩, fun n => isFGProj_of_zero (hC2_zero n)⟩
      exact ⟨C2, boundedFGProj_imp_stronglyDualizableCh C2 hP, hEqC2⟩

private theorem part2_dold_puppe (R : CommRingData) (C : ChainComplex R) :
    StronglyDualizableHo C ↔
      ∃ P : ChainComplex R, StronglyDualizableCh P ∧ ChainHomotopyEquiv C P := by
  constructor
  · exact stronglyDualizableHo_imp_exists_ch C
  · rintro ⟨P, hP, hEq⟩
    exact stronglyDualizableHo_of_homotopyEquiv hP hEq

/-! ## Section 7: Part 3 — Concrete Separation and Non-Degeneracy Witnesses over Z -/

/-- Infinitely generated free Z-module Z^{(N)} of eventually-zero sequences N -> Z. -/
private abbrev infFreeZ : RMod ZRing where
  carrier := { f : Nat -> Int // ∃ N : Nat, ∀ k : Nat, N ≤ k -> f k = 0 }
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  add a b := ⟨fun k => a.val k + b.val k, by
    rcases a.property with ⟨Na, ha⟩
    rcases b.property with ⟨Nb, hb⟩
    refine ⟨Na + Nb, fun k hk => ?_⟩
    dsimp only; rw [ha k (by omega), hb k (by omega)]; rfl⟩
  neg a := ⟨fun k => -(a.val k), by
    rcases a.property with ⟨Na, ha⟩
    refine ⟨Na, fun k hk => ?_⟩
    dsimp only; rw [ha k hk]; rfl⟩
  smul r a := ⟨fun k => Int.mul r (a.val k), by
    rcases a.property with ⟨Na, ha⟩
    refine ⟨Na, fun k hk => ?_⟩
    dsimp only; rw [ha k hk]; exact Int.mul_zero r⟩
  add_assoc a b c := Subtype.ext (funext (fun k => Int.add_assoc (a.val k) (b.val k) (c.val k)))
  zero_add a := Subtype.ext (funext (fun k => Int.zero_add (a.val k)))
  add_comm a b := Subtype.ext (funext (fun k => Int.add_comm (a.val k) (b.val k)))
  add_left_neg a := Subtype.ext (funext (fun k => Int.add_left_neg (a.val k)))
  smul_add r a b := Subtype.ext (funext (fun k => Int.mul_add r (a.val k) (b.val k)))
  add_smul r s a := Subtype.ext (funext (fun k => Int.add_mul r s (a.val k)))
  mul_smul r s a := Subtype.ext (funext (fun k => Int.mul_assoc r s (a.val k)))
  one_smul a := Subtype.ext (funext (fun k => Int.one_mul (a.val k)))

/-- Standard basis vector delta_m in Z^{(N)}. -/
private def basisVecZ (m : Nat) : infFreeZ.carrier :=
  ⟨fun k => if k = m then 1 else 0, ⟨m + 1, fun k hk => if_neg (by omega)⟩⟩

/-- Z^{(N)} is NOT finitely generated projective (uniform support bound contradiction). -/
private theorem not_isFGProj_infFreeZ : ¬ IsFGProj infFreeZ := by
  rintro ⟨r, e, phi, hbasis⟩
  -- Construct a uniform upper bound M for the supports of all e i (i : Fin r)
  have hbound : ∀ (n : Nat) (g : Fin n -> infFreeZ.carrier),
      ∃ M : Nat, ∀ (i : Fin n) (k : Nat), M ≤ k -> (g i).val k = 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro g
      rcases (g ⟨0, Nat.zero_lt_succ m⟩).property with ⟨N0, hN0⟩
      rcases ih (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with ⟨N1, hN1⟩
      refine ⟨N0 + N1, fun i k hk => ?_⟩
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
        subst hi
        exact hN0 k (by omega)
      · have hgt : 0 < i.val := by omega
        let j : Fin m := ⟨i.val - 1, by omega⟩
        have hij : i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
          apply Fin.ext; dsimp only [j]; omega
        rw [hij]
        exact hN1 j k (by omega)
  rcases hbound r e with ⟨M, hM⟩
  have hval := congrArg (fun v : infFreeZ.carrier => v.val M) (hbasis (basisVecZ M))
  have hsum_zero : ∀ (n : Nat) (g : Fin n -> infFreeZ.carrier),
      (∀ i : Fin n, (g i).val M = 0) -> (finSum infFreeZ g).val M = 0 := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro g hg
      dsimp only [finSum, infFreeZ]
      rw [hg ⟨0, Nat.zero_lt_succ m⟩, ih _ (fun i => hg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
      rfl
  have hlhs : (finSum infFreeZ (fun i => infFreeZ.smul ((phi i).toFun (basisVecZ M)) (e i))).val M = 0 := by
    apply hsum_zero
    intro i
    dsimp only [infFreeZ]
    rw [hM i M (Nat.le_refl M)]; exact Int.mul_zero _
  rw [hlhs] at hval
  dsimp only [basisVecZ] at hval
  rw [if_pos rfl] at hval
  exact (by decide : (0 : Int) ≠ 1) hval

/-- Disk complex D_1(M): M in degrees 1 and 0 with d_1 = id_M, zero elsewhere. -/
private def diskComplex {R : CommRingData} (M : RMod R) : ChainComplex R where
  mod n := if n = 1 ∨ n = 0 then M else zeroMod R
  d n :=
    if h1 : n = 1 then
      { toFun := fun x =>
          (show M.carrier = (if n - 1 = 1 ∨ n - 1 = 0 then M else zeroMod R).carrier from by subst h1; rfl) ▸
          ((show (if n = 1 ∨ n = 0 then M else zeroMod R).carrier = M.carrier from by subst h1; rfl) ▸ x)
        map_add := fun a b => by subst h1; rfl
        map_smul := fun r a => by subst h1; rfl }
    else
      zeroHom _ _
  d_sq n x := by
    by_cases h1 : n = 1
    · subst h1
      have hne : ¬ (1 - 1 : Int) = 1 := by omega
      simp only [dite_true, dif_neg hne]
      rfl
    · simp only [dif_neg h1]
      exact hom_map_zero _

/-- Zero chain complex. -/
private def zeroComplex (R : CommRingData) : ChainComplex R where
  mod _ := zeroMod R
  d _ := zeroHom (zeroMod R) (zeroMod R)
  d_sq _ _ := rfl

/-- Disk complex D_1(M) is contractible (chain homotopy equivalent to zeroComplex). -/
private theorem diskComplex_homotopyEquiv_zero {R : CommRingData} (M : RMod R) :
    ChainHomotopyEquiv (diskComplex M) (zeroComplex R) := by
  let u : ChainMap (diskComplex M) (zeroComplex R) :=
    { f := fun n => zeroHom _ _, comm := fun _ _ => rfl }
  let v : ChainMap (zeroComplex R) (diskComplex M) :=
    { f := fun n => zeroHom _ _, comm := fun n _ => hom_map_zero ((diskComplex M).d n) }
  refine ⟨u, v, ?_, ?_⟩
  · -- v o u ≃ id_{diskComplex M} via h 0 = -id_M, 0 elsewhere
    refine ⟨fun n =>
      if h0 : n = 0 then
        { toFun := fun x =>
            (show M.carrier = ((diskComplex M).mod (n + 1)).carrier from by subst h0; rfl) ▸
            M.neg ((show ((diskComplex M).mod n).carrier = M.carrier from by subst h0; rfl) ▸ x)
          map_add := fun a b => by subst h0; exact mod_neg_add M a b
          map_smul := fun r a => by subst h0; exact (mod_smul_neg M r a).symm }
      else zeroHom _ _, fun n x => ?_⟩
    dsimp only [ChainMap.comp, RModHom.comp, ChainMap.id, RModHom.id, u, v, zeroHom]
    by_cases h1 : n = 1
    · subst h1
      have hne : ¬ (1 : Int) = 0 := by omega
      have h0 : (1 - 1 : Int) = 0 := rfl
      simp only [dif_neg hne, dif_pos h0]
      change M.add M.zero (M.neg x) = M.add M.zero (M.neg x)
      rfl
    · by_cases h0 : n = 0
      · subst h0
        have hne : ¬ (0 - 1 : Int) = 0 := by omega
        simp only [dite_true, dif_neg hne]
        change M.add (M.neg x) M.zero = M.add M.zero (M.neg x)
        rw [M.zero_add, mod_add_zero]
      · have hne1 : ¬ n - 1 = 0 := by omega
        simp only [dif_neg h0, dif_neg hne1]
        have hz : ∀ y : ((diskComplex M).mod n).carrier, y = ((diskComplex M).mod n).zero := by
          intro y
          have he : (diskComplex M).mod n = zeroMod R := by dsimp only [diskComplex]; rw [if_neg (by omega)]
          exact (show ∀ (N : RMod R) (h : N = zeroMod R) (z : N.carrier), z = N.zero
            from fun _ h _ => by subst h; rfl) ((diskComplex M).mod n) he y
        exact (hz _).trans (hz _).symm
  · refine ⟨fun _ => zeroHom _ _, fun _ _ => rfl⟩

/-- Concentrated complex M[0] in degree 0. -/
private def concComplex {R : CommRingData} (M : RMod R) : ChainComplex R where
  mod n := if n = 0 then M else zeroMod R
  d _ := zeroHom _ _
  d_sq _ _ := rfl

private theorem part3_witnesses :
    (∃ C_sep : ChainComplex ZRing,
        StronglyDualizableHo C_sep ∧ ¬ StronglyDualizableCh C_sep) ∧
    (∃ C_non : ChainComplex ZRing,
        ¬ StronglyDualizableHo C_non) ∧
    (StronglyDualizableCh (unitComplex ZRing) ∧
     StronglyDualizableHo (unitComplex ZRing) ∧
     ¬ ChainHomotopy (ChainMap.id (unitComplex ZRing))
       { f := fun n => { toFun := fun _ => ((unitComplex ZRing).mod n).zero
                         map_add := fun _ _ => (((unitComplex ZRing).mod n).zero_add _).symm
                         map_smul := fun r _ => by
                           have hz : ∀ M : RMod ZRing, M.zero = M.smul r M.zero := by
                             intro M
                             have h1 := M.smul_add r M.zero M.zero
                             rw [M.zero_add] at h1
                             have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
                             rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
                             exact h2
                           exact hz ((unitComplex ZRing).mod n) }
         comm := fun _ _ => rfl }) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness 1: C_sep = diskComplex infFreeZ
    refine ⟨diskComplex infFreeZ, ?_, ?_⟩
    · have h0ch : StronglyDualizableCh (zeroComplex ZRing) :=
        boundedFGProj_imp_stronglyDualizableCh (zeroComplex ZRing)
          ⟨⟨0, 0, fun _ _ _ => rfl⟩, fun _ => isFGProj_of_zero (fun _ => rfl)⟩
      exact stronglyDualizableHo_of_homotopyEquiv h0ch (diskComplex_homotopyEquiv_zero infFreeZ)
    · intro hch
      have ⟨_, hfg⟩ := stronglyDualizableCh_imp_boundedFGProj (diskComplex infFreeZ) hch
      exact not_isFGProj_infFreeZ (hfg 0)
  · -- Witness 2: C_non = concComplex infFreeZ
    refine ⟨concComplex infFreeZ, fun hho => ?_⟩
    rcases hho with ⟨D, eta, eps, ⟨sL, hsL⟩, _⟩
    -- At degree 0, differentials of concComplex are 0, so leftTriangleMap eta eps = id in degree 0!
    have heta0 : ∀ x : ((concComplex infFreeZ).mod 0).carrier,
        (leftTriangleEval eps 0 x).toFun ((eta.f 0).toFun (ZRing.one : ((unitComplex ZRing).mod 0).carrier)) = x := by
      intro x
      have h0 := hsL 0 x
      dsimp only [leftTriangleMap, ChainMap.id, RModHom.id] at h0
      have hd0 : ((concComplex infFreeZ).d (0 + 1)).toFun ((sL 0).toFun x) = ((concComplex infFreeZ).mod (0 + 1 - 1)).zero := rfl
      have hdm : ((concComplex infFreeZ).d 0).toFun x = ((concComplex infFreeZ).mod (0 - 1)).zero := rfl
      rw [hd0, hdm, hom_map_zero (sL (0 - 1))] at h0
      change ((concComplex infFreeZ).mod 0).add ((concComplex infFreeZ).mod 0).zero ((concComplex infFreeZ).mod 0).zero = _ at h0
      rw [((concComplex infFreeZ).mod 0).zero_add] at h0
      have hadd := congrArg (fun z => ((concComplex infFreeZ).mod 0).add z x) h0
      rw [((concComplex infFreeZ).mod 0).zero_add, ((concComplex infFreeZ).mod 0).add_assoc, ((concComplex infFreeZ).mod 0).add_left_neg, mod_add_zero] at hadd
      exact hadd.symm
    generalize hq : (eta.f 0).toFun (ZRing.one : ((unitComplex ZRing).mod 0).carrier) = q at heta0
    clear hq hsL
    induction q using Quot.ind with
    | _ lst =>
      have hmod0 : (concComplex infFreeZ).mod 0 = infFreeZ := rfl
      apply not_isFGProj_infFreeZ
      rw [← hmod0]
      refine ⟨lst.length,
        fun i => if h : (lst.get i).1 = 0 then h ▸ (lst.get i).2.1 else ((concComplex infFreeZ).mod 0).zero,
        fun i => {
          toFun := fun x =>
            if h : (lst.get i).1 = 0 then
              (eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x))
            else ZRing.zero
          map_add := fun x1 x2 => by
            by_cases h : (lst.get i).1 = 0
            · simp only [dif_pos h]
              have hcast : ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ ((concComplex infFreeZ).mod 0).add x1 x2) =
                  ((concComplex infFreeZ).mod (0 - (0 - (lst.get i).1))).add
                    ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x1)
                    ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x2) :=
                (show ∀ (k : Int) (hk : 0 = k),
                  (hk ▸ ((concComplex infFreeZ).mod 0).add x1 x2) =
                  ((concComplex infFreeZ).mod k).add (hk ▸ x1) (hk ▸ x2)
                  from fun k hk => by subst k; rfl) (0 - (0 - (lst.get i).1)) (by omega)
              have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                    ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ ((concComplex infFreeZ).mod 0).add x1 x2) =
                  (tensorMod D (concComplex infFreeZ) 0).add
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x1))
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x2)) := by
                rw [hcast]; exact Quot.sound (TensorRel.add_right _ _ _ _)
              rw [htp]; exact (eps.f 0).map_add _ _
            · simp only [dif_neg h]; rfl
          map_smul := fun r x => by
            by_cases h : (lst.get i).1 = 0
            · simp only [dif_pos h]
              have hcast : ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ ((concComplex infFreeZ).mod 0).smul r x) =
                  ((concComplex infFreeZ).mod (0 - (0 - (lst.get i).1))).smul r
                    ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x) :=
                (show ∀ (k : Int) (hk : 0 = k),
                  (hk ▸ ((concComplex infFreeZ).mod 0).smul r x) =
                  ((concComplex infFreeZ).mod k).smul r (hk ▸ x)
                  from fun k hk => by subst k; rfl) (0 - (0 - (lst.get i).1)) (by omega)
              have htp : pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                    ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ ((concComplex infFreeZ).mod 0).smul r x) =
                  (tensorMod D (concComplex infFreeZ) 0).smul r
                    (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2 ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x)) := by
                rw [hcast]; exact (Quot.sound (TensorRel.smul_bilin _ _ _ _)).symm
              rw [htp]; exact (eps.f 0).map_smul r _
            · simp only [dif_neg h]; exact (Int.mul_zero r).symm
        }, fun x => ?_⟩
      have hx := heta0 x
      dsimp only [leftTriangleEval, tensorLift] at hx
      rw [evalTensorRaw_eq_listSum, listSum_eq_finSum] at hx
      have hgoal : finSum ((concComplex infFreeZ).mod 0) (fun i =>
          ((concComplex infFreeZ).mod 0).smul
            (if h : (lst.get i).1 = 0 then
              (eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x))
            else ZRing.zero)
            (if h : (lst.get i).1 = 0 then h ▸ (lst.get i).2.1 else ((concComplex infFreeZ).mod 0).zero)) =
          finSum ((concComplex infFreeZ).mod 0) (fun i =>
            if h : (lst.get i).1 = 0 then
              ((concComplex infFreeZ).mod 0).smul ((eps.f 0).toFun (pureTensor (n := 0) (0 - (lst.get i).1) (lst.get i).2.2
                ((by omega : 0 = 0 - (0 - (lst.get i).1)) ▸ x))) (h ▸ (lst.get i).2.1)
            else ((concComplex infFreeZ).mod 0).zero) := by
        apply finSum_congr
        intro i
        by_cases h : (lst.get i).1 = 0
        · simp only [dif_pos h]
        · simp only [dif_neg h, mod_zero_smul]
      exact hgoal.trans hx
  · -- Witness 3: unitComplex ZRing is strongly dualizable in Ch and Ho, and not contractible
    have hunitCh : StronglyDualizableCh (unitComplex ZRing) := by
      apply boundedFGProj_imp_stronglyDualizableCh
      refine ⟨⟨0, 0, fun n hn x => ?_⟩, fun n => ?_⟩
      · have hne : ¬ n = 0 := by omega
        have he : (unitComplex ZRing).mod n = zeroMod ZRing := by dsimp only [unitComplex]; rw [if_neg hne]
        exact (show ∀ (N : RMod ZRing) (h : N = zeroMod ZRing) (z : N.carrier), z = N.zero
          from fun _ h _ => by subst h; rfl) ((unitComplex ZRing).mod n) he x
      · by_cases h0 : n = 0
        · subst h0
          refine ⟨1, fun _ => (1 : Int), fun _ => RModHom.id (regMod ZRing), fun x => ?_⟩
          dsimp only [finSum, RModHom.id, unitComplex, regMod, ZRing]
          exact (Int.add_zero (Int.mul x 1)).trans (Int.mul_one x)
        · exact isFGProj_of_zero (fun x => by
            have he : (unitComplex ZRing).mod n = zeroMod ZRing := by dsimp only [unitComplex]; rw [if_neg h0]
            exact (show ∀ (N : RMod ZRing) (h : N = zeroMod ZRing) (z : N.carrier), z = N.zero
              from fun _ h _ => by subst h; rfl) ((unitComplex ZRing).mod n) he x)
    refine ⟨hunitCh, stronglyDualizableHo_of_homotopyEquiv hunitCh (chainHomotopyEquiv_refl _), ?_⟩
    rintro ⟨h, hh⟩
    have h0 := hh 0 (1 : Int)
    dsimp only [ChainMap.id, RModHom.id] at h0
    simp only [hom_map_zero] at h0
    change (0 : Int) + 0 = 1 + -0 at h0
    exact (by decide : (0 : Int) + 0 ≠ 1 + -0) h0

theorem main_proof : type_of% @OMA.S_mo_311346.main := by
  exact ⟨part1_characterization, part2_dold_puppe, part3_witnesses⟩

end OMA.P_mo_311346

theorem OMA.solution : type_of% @OMA.S_mo_311346.main := OMA.P_mo_311346.main_proof
